#!/usr/bin/env python3
"""Per-module ttok tracker & single-file upstream bendtt.lean bundler."""
import argparse
import re
import subprocess
import sys
from pathlib import Path

CAP = 64000

MODULES_FULL = [
    "BendCore/Resource.lean",
    "BendCore/Syntax.lean",
    "BendCore/Parser.lean",
    "BendCore/Eval.lean",
    "BendCore/Checker.lean",
    "BendCore/Termination/LexGuard.lean",
    "BendCore/Main.lean",
    "BendCore/Spec.lean",
    "BendCore/Autosubst.lean",
    "BendCore/Proof/Confluence.lean",
    "BendCore/Proof/Typing.lean",
    "BendCore/Proof/Checker.lean",
    "BendCore/Proof/SubjectReduction.lean",
    "BendCore/Proof/ValueLemmas.lean",
    "BendCore/Proof/Progress.lean",
    "BendCore/Proof/Termination.lean",
    "BendCore/Termination/Interface.lean",
    "BendCore/Proof/Assembly.lean",
]

# Minimal upstream-compatible distillation (drops experimental GradedQuan/ResourceAlgebra/checkWith/Interface wrappers
# when targeting upstream's strict 64k ttok cap; keeps full modular BendTT + all 8 proofs).
STRIP_MARKERS = [
    ("-- Extension hook:", None),
    ("-- QTT {0, 1, ω}", None),
]


def ttok_count(text: str) -> int:
    res = subprocess.run(
        ["ttok", "-m", "gpt-3.5-turbo"],
        input=text.encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=True,
    )
    return int(res.stdout.decode().strip())


def strip_module_boilerplate(text: str, mod: str, distill: bool) -> str:
    out_lines = []
    skip_rest = False
    for line in text.splitlines():
        if re.match(r"^import\s+", line):
            continue
        if line.strip() == "open Quan Term" and mod != "BendCore/Syntax.lean":
            continue
        if distill and mod == "BendCore/Resource.lean":
            if line.startswith("class ResourceAlgebra") or line.startswith("class LawfulResourceAlgebra"):
                skip_rest = True
            if line.startswith("inductive Quan where"):
                skip_rest = False
            if line.startswith("instance : ResourceAlgebra Quan"):
                skip_rest = True
            if skip_rest:
                continue
        if distill and mod == "BendCore/Termination/LexGuard.lean":
            if line.startswith("-- Parameterized validator"):
                break
        if distill and mod == "BendCore/Proof/Checker.lean":
            if line.startswith("theorem check_fromWith_ok"):
                out_lines.append("end")
                break
        if distill and mod == "BendCore/Autosubst.lean":
            if line.startswith("-- Reusable de Bruijn"):
                break
        out_lines.append(line)
    return "\n".join(out_lines).strip()


def bundle(foundations: Path, out_file: Path, distill: bool) -> int:
    mods = [m for m in MODULES_FULL if not (distill and m == "BendCore/Termination/Interface.lean")]
    chunks = ["import Std.Data.HashMap\n"]
    opened = False
    print(f"{'Module':40s} {'Lines':>6s} {'ttok':>7s}")
    print("-" * 55)
    total_mod_tok = 0
    for mod in mods:
        p = foundations / mod
        raw = p.read_text(encoding="utf-8")
        c = ttok_count(raw)
        total_mod_tok += c
        print(f"{mod:40s} {len(raw.splitlines()):6d} {c:7d}")
        if distill and mod == "BendCore/Proof/Assembly.lean":
            body = """
theorem reach (ok : Book.check bk = .ok ()) (hc : Closed t) (hl : Live bk t) (ht : Typed bk [] t T) :
    ∃ u, Value bk u ∧ Typed bk [] u T := by
  have ⟨wt, lv⟩ := book_check bk ok
  induction halts bk t lv hc hl; rename_i t _ ih
  exact (progress bk t _ wt lv ht).elim (⟨t, ·, ht⟩) fun ⟨u, e⟩ =>
    ih u e (pars_closed (eval_pars lv.1 e) hc) (ev lv e (closed_ren hc) hl).1 (pars_sr wt ht (eval_pars lv.1 e))

theorem consistent : Claim.consistent := fun bk _ _ ok get hc =>
  have ⟨i, hi⟩ := index_of_get get
  have ⟨u, v, h⟩ := reach ok (fun _ => rfl) (by simp [Live, Term.live, called, unspine, hi, index_lt hi])
    (.conv (.ref get) (.conv (conv_sub (σ := Var) hc)))
  empty bk u (book_check bk ok).1 v h

theorem adequate : Claim.adequate := fun bk _ _ _ _ _ ok hc hl ht c =>
  have ⟨_, v, h⟩ := reach ok hc hl ht; (canon_eql (book_check bk ok).1 v (.conv h (.conv c))).2
""".strip()
        else:
            body = strip_module_boilerplate(raw, mod, distill)
        if mod == "BendCore/Syntax.lean" and not opened:
            # open Quan Term is already inside Syntax.lean after Term
            opened = True
        chunks.append(f"\n-- [{mod}]\n" + body)

    combined = "\n".join(chunks).strip() + "\n"
    out_file.parent.mkdir(parents=True, exist_ok=True)
    out_file.write_text(combined, encoding="utf-8", newline="\n")
    tok = ttok_count(combined)
    print("-" * 55)
    print(f"{'Sum of modules':40s} {'':6s} {total_mod_tok:7d}")
    print(f"{'Bundled ' + out_file.name:40s} {len(combined.splitlines()):6d} {tok:7d} / {CAP} cap")
    if tok > CAP:
        print(f"FAIL: bundled file exceeds upstream 64k ttok cap by {tok - CAP} tokens", file=sys.stderr)
        return 1
    if re.search(r"\b(sorry|admit)\b", combined):
        print("FAIL: found sorry/admit in bundled file", file=sys.stderr)
        return 1
    print(f"PASS: under cap by {CAP - tok} tokens, zero sorry/admit")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--foundations", default=".", type=Path)
    ap.add_argument("--out", default="dist/bendtt.lean", type=Path)
    ap.add_argument("--distill", action="store_true", help="Strip exploratory interfaces for upstream 64k cap")
    ap.add_argument("--verify-lean", action="store_true", help="Run `lean` on bundled output")
    args = ap.parse_args()
    rc = bundle(args.foundations.resolve(), (args.foundations / args.out).resolve(), args.distill)
    if rc != 0:
        return rc
    if args.verify_lean:
        out_p = (args.foundations / args.out).resolve()
        print(f"Verifying {out_p} with lean...")
        r = subprocess.run(["lean", str(out_p)], capture_output=True, text=True)
        if r.returncode != 0:
            print(r.stdout)
            print(r.stderr, file=sys.stderr)
            return r.returncode
        print("PASS: bundled bendtt.lean verified cleanly by Lean 4!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
