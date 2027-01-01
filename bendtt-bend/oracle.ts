#!/usr/bin/env bun
// 3-Way Differential Oracle & Native Speed Benchmark (Phase B):
//   bend.ts / safe.ts  <-->  Lean 4 bendtt-sct  <-->  Native Bend-in-Bend (bendtt-bend)
//
// Usage:
//   bun bendtt-bend/oracle.ts --tier 0-sct --bend-bin /dev/shm/bendtt-bend [--lean-bin ...]
//   bun bendtt-bend/oracle.ts --tier 1 --bend-bin /dev/shm/bendtt-bend [--lean-bin ...] [--limit N]

import * as child from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { encodeBendTT } from "./encode.ts";

const ROOT = path.resolve(import.meta.dir, "..");
const TMP = fs.existsSync("/dev/shm") ? "/dev/shm/bendtt-oracle" : path.join(os.tmpdir(), "bendtt-oracle");
fs.mkdirSync(TMP, { recursive: true });

function arg(flag: string, def = ""): string {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1]! : def;
}

const tier = arg("--tier", "0-sct");
const bendBin = path.resolve(arg("--bend-bin", "/dev/shm/bendtt-bend"));
const leanBin = arg("--lean-bin", "");
const limit = Number(arg("--limit", "0"));
const rawMode = process.argv.includes("--raw");

if (!fs.existsSync(bendBin)) {
  console.error(`Missing native bendtt-bend binary: ${bendBin}`);
  process.exit(2);
}

const TIER0_SCT: Array<{ name: string; expectOk: boolean; src: string }> = [
  {
    name: "nat_add_sound",
    expectOk: true,
    src: `
Nat.arms : ∀t : <Zero, Succ> -> *2 =
  λ{.Zero: <()>; λ{.Succ: Σp : Nat -> <()>; λ{}}}
Nat : *2 = Σt : <Zero, Succ> -> (Nat.arms t)
add : ∀a : Nat -> ∀b : Nat -> Nat =
  λ{(,): λ{.Zero: λ{(): λb => b; λ{}};
    λ{.Succ: λ{(,): λp => λ{(): λb => (.Succ, ((add p b), ())); λ{}}}; λ{}}}}
`,
  },
  {
    name: "curry_paradox_rejected",
    expectOk: false,
    src: `
R.arms : ∀t : <Fold> -> *1 = λ{.Fold: Σf : ∀r : R -> <> -> <()>; λ{}}
R : *1 = Σt : <Fold> -> (R.arms t)
app : ∀r : R -> <> =
  λ{(,): λ{.Fold: λ{(,): λf => λ{(): (f (.Fold, (f, ()))); λ{}}}; λ{}}}
`,
  },
  {
    name: "girard_dead_accepted",
    expectOk: true,
    src: `
P : ∀S : *1 -> *1 = λS => ∀x : S -> *1
Bot : *1 = ∀A : *1 -> A
Not : ∀A : *1 -> *1 = λA => ∀h : A -> Bot
U : *1 = ∀X : *1 -> ∀f : (∀g : (P (P X)) -> X) -> (P (P X))
girard : <()> =
  !-tau = {λt => λX => λf => λp => (t λx => (p (f (x X f)))) : ∀t : (P (P U)) -> U};
  !-sigma = {λs => (s U tau) : ∀s : U -> (P (P U))};
  !-Delta = {λy => (Not ∀p : (P U) -> ∀h : (sigma y p) -> (p (tau (sigma y)))) : (P U)};
  !-Omega = {(tau λp => ∀x : U -> ∀h : (sigma x p) -> (p x)) : U};
  !-lemma1 = {λp => λH1 => (H1 Omega λx => (H1 (tau (sigma x))))
    : ∀p : (P U) -> ∀H1 : (∀x : U -> ∀h : (sigma x p) -> (p x)) -> (p Omega)};
  !-lemma2 = {λH0 => (H0 Delta (λx => λH2 => λH3 => (H3 Delta H2 λp => (H3 λy => (p (tau (sigma y))))))
                              λp => (H0 λy => (p (tau (sigma y)))))
    : (Not ∀p : (P U) -> ∀H1 : (∀x : U -> ∀h : (sigma x p) -> (p x)) -> (p Omega))};
  !-false = {(lemma2 lemma1 <>) : <>};
  ()
`,
  },
  {
    name: "girard_live_rejected",
    expectOk: false,
    src: `
P : ∀S : *1 -> *1 = λS => ∀x : S -> *1
Bot : *1 = ∀A : *1 -> A
Not : ∀A : *1 -> *1 = λA => ∀h : A -> Bot
U : *1 = ∀X : *1 -> ∀f : (∀g : (P (P X)) -> X) -> (P (P X))
girard : <> =
  !tau = {λt => λX => λf => λp => (t λx => (p (f (x X f)))) : ∀t : (P (P U)) -> U};
  !sigma = {λs => (s U tau) : ∀s : U -> (P (P U))};
  !Delta = {λy => (Not ∀p : (P U) -> ∀h : (sigma y p) -> (p (tau (sigma y)))) : (P U)};
  !Omega = {(tau λp => ∀x : U -> ∀h : (sigma x p) -> (p x)) : U};
  !lemma1 = {λp => λH1 => (H1 Omega λx => (H1 (tau (sigma x))))
    : ∀p : (P U) -> ∀H1 : (∀x : U -> ∀h : (sigma x p) -> (p x)) -> (p Omega)};
  !lemma2 = {λH0 => (H0 Delta (λx => λH2 => λH3 => (H3 Delta H2 λp => (H3 λy => (p (tau (sigma y))))))
                              λp => (H0 λy => (p (tau (sigma y)))))
    : (Not ∀p : (P U) -> ∀H1 : (∀x : U -> ∀h : (sigma x p) -> (p x)) -> (p Omega))};
  (lemma2 lemma1 <>)
`,
  },
  { name: "direct_loop_rejected", expectOk: false, src: `loop : <> = loop\n` },
  { name: "dead_scrutinee_rejected", expectOk: false, src: `bad : ∀-e : <> -> <()> = λ-e => (λ{} -e)\n` },
  { name: "dupf_rejected", expectOk: false, src: `dupf : ∀+f : (∀x : <()> -> <()>) -> <()> = λ+f => (f (f ()))\n` },
  {
    name: "ackermann_accepted",
    expectOk: true,
    src: `
Nat.arms : ∀t : <Zero, Succ> -> *2 =
  λ{.Zero: <()>; λ{.Succ: Σp : Nat -> <()>; λ{}}}
Nat : *2 = Σt : <Zero, Succ> -> (Nat.arms t)
ack : ∀+m : Nat -> ∀n : Nat -> Nat =
  λ{(,): λ{.Zero: λ{(): λn => (.Succ, (n, ())); λ{}};
    λ{.Succ: λ{(,): λ+p => λ{(): λ{(,):
      λ{.Zero: λ{(): (ack +p (.Succ, ((.Zero, ()), ()))); λ{}};
      λ{.Succ: λ{(,): λq => λ{(): (ack +p (ack +(.Succ, (p, ())) q)); λ{}}};
      λ{}}}}; λ{}}}; λ{}}}}
`,
  },
  {
    name: "sct_mutual_even_odd_accepted",
    expectOk: true,
    src: `
Nat.arms : ∀t : <Zero, Succ> -> *2 =
  λ{.Zero: <()>; λ{.Succ: Σp : Nat -> <()>; λ{}}}
Nat : *2 = Σt : <Zero, Succ> -> (Nat.arms t)
even : ∀n : Nat -> <T, F> =
  λ{(,): λ{.Zero: λ{(): .T; λ{}};
    λ{.Succ: λ{(,): λp => λ{(): (odd p); λ{}}}; λ{}}}}
odd : ∀n : Nat -> <T, F> =
  λ{(,): λ{.Zero: λ{(): .F; λ{}};
    λ{.Succ: λ{(,): λp => λ{(): (even p); λ{}}}; λ{}}}}
`,
  },
  {
    name: "sct_right_arg_descent_770_accepted",
    expectOk: true,
    src: `
Nat.arms : ∀t : <Zero, Succ> -> *2 =
  λ{.Zero: <()>; λ{.Succ: Σp : Nat -> <()>; λ{}}}
Nat : *2 = Σt : <Zero, Succ> -> (Nat.arms t)
add_right : ∀+a : Nat -> ∀b : Nat -> Nat =
  λ+a => λ{(,): λ{.Zero: λ{(): a; λ{}};
    λ{.Succ: λ{(,): λq => λ{(): (add_right +(.Succ, (a, ())) q); λ{}}}; λ{}}}}
`,
  },
  {
    name: "sct_arg_swap_descent_accepted",
    expectOk: true,
    src: `
Nat.arms : ∀t : <Zero, Succ> -> *2 =
  λ{.Zero: <()>; λ{.Succ: Σp : Nat -> <()>; λ{}}}
Nat : *2 = Σt : <Zero, Succ> -> (Nat.arms t)
swap_dec : ∀x : Nat -> ∀y : Nat -> <()> =
  λ{(,): λ{.Zero: λ{(): λy => (); λ{}};
    λ{.Succ: λ{(,): λp => λ{(): λy => (swap_dec y p); λ{}}}; λ{}}}}
`,
  },
  {
    name: "sct_mutual_loop_rejected",
    expectOk: false,
    src: `
Nat.arms : ∀t : <Zero, Succ> -> *2 =
  λ{.Zero: <()>; λ{.Succ: Σp : Nat -> <()>; λ{}}}
Nat : *2 = Σt : <Zero, Succ> -> (Nat.arms t)
bad_a : ∀n : Nat -> <> = λn => (bad_b n)
bad_b : ∀n : Nat -> <> = λn => (bad_a n)
`,
  },
  {
    name: "sct_infinite_swap_rejected",
    expectOk: false,
    src: `
Nat.arms : ∀t : <Zero, Succ> -> *2 =
  λ{.Zero: <()>; λ{.Succ: Σp : Nat -> <()>; λ{}}}
Nat : *2 = Σt : <Zero, Succ> -> (Nat.arms t)
bad_swap : ∀x : Nat -> ∀y : Nat -> <> = λx => λy => (bad_swap y x)
`,
  },
];

function runBin(bin: string, file: string, timeout = 15000): { ok: boolean; ms: number; status: number | null; out: string } {
  const t0 = performance.now();
  const r = child.spawnSync(bin, [file], { encoding: "utf8", timeout });
  const ms = performance.now() - t0;
  const out = (r.stdout || "") + (r.stderr || "");
  const ok = r.status === 0 && out.includes("ALL PROOFS CHECK");
  return { ok, ms, status: r.status, out };
}

async function spawnAsync(cmd: string[], cwd: string, timeoutMs = 20000): Promise<{ status: number | null; ms: number; out: string }> {
  const t0 = performance.now();
  const p = Bun.spawn(cmd, { cwd, stdout: "pipe", stderr: "pipe" });
  let timedOut = false;
  const timer = setTimeout(() => { timedOut = true; try { p.kill(); } catch {} }, timeoutMs);
  const [so, se, code] = await Promise.all([
    new Response(p.stdout).text(),
    new Response(p.stderr).text(),
    p.exited,
  ]);
  clearTimeout(timer);
  return { status: timedOut ? null : code, ms: performance.now() - t0, out: so + se };
}

function runTier0(): number {
  let fails = 0;
  let bendTotal = 0;
  let leanTotal = 0;
  for (const tc of TIER0_SCT) {
    const fTxt = path.join(TMP, `${tc.name}.bendtt`);
    const fBin = path.join(TMP, `${tc.name}.bendttb`);
    fs.writeFileSync(fTxt, tc.src);
    if (!rawMode) fs.writeFileSync(fBin, encodeBendTT(tc.src));

    const rb = runBin(bendBin, rawMode ? fTxt : fBin);
    bendTotal += rb.ms;
    let leanTag = "";
    let leanAgree = true;
    if (leanBin && fs.existsSync(leanBin)) {
      const rl = runBin(leanBin, fTxt);
      leanTotal += rl.ms;
      leanAgree = rl.ok === rb.ok;
      leanTag = ` | lean=${rl.ok ? "ok" : "rej"} (${rl.ms.toFixed(1)}ms)`;
    }
    if (rb.ok !== tc.expectOk || !leanAgree) {
      console.error(`FAIL ${tc.name}: expect=${tc.expectOk} bend=${rb.ok} (status=${rb.status})${leanTag}\n  out: ${rb.out.trim()}`);
      fails++;
    } else {
      console.log(`PASS ${tc.name.padEnd(36)} bend=${rb.ok ? "ok " : "rej"} (${rb.ms.toFixed(1)}ms)${leanTag}`);
    }
  }
  const leanSummary = leanBin && fs.existsSync(leanBin) ? ` | lean_total=${leanTotal.toFixed(1)}ms` : "";
  console.log(`\nTier 0-SCT: ${TIER0_SCT.length - fails}/${TIER0_SCT.length} passed | bend_total=${bendTotal.toFixed(1)}ms${leanSummary}`);
  return fails === 0 ? 0 : 1;
}

async function runTier1(): Promise<number> {
  const t0 = performance.now();
  const findOut = child.spawnSync("find", ["tests", "-name", "*.bend"], { cwd: ROOT, encoding: "utf8" });
  let files = findOut.stdout.split("\n").filter((l) => l.length > 0).sort();
  if (limit > 0) files = files.slice(0, limit);

  const hasLean = Boolean(leanBin && fs.existsSync(leanBin));
  const par = Math.min(os.cpus().length, 16);
  let idx = 0;

  let agree3 = 0, skippedEmit = 0, disagree = 0, encErr = 0, timeoutCount = 0;
  let bendMs = 0, leanMs = 0, encMs = 0;
  const bad: string[] = [];

  async function worker(wid: number) {
    const fTxt = path.join(TMP, `w${wid}.bendtt`);
    const fBin = path.join(TMP, `w${wid}.bendttb`);
    while (true) {
      const i = idx++;
      if (i >= files.length) break;
      const rel = files[i]!;
      try { fs.unlinkSync(fTxt); } catch {}
      const em = await spawnAsync([process.execPath, "bend2/main.ts", rel, "-o", fTxt], ROOT, 20000);
      if (em.status !== 0 || !fs.existsSync(fTxt)) {
        skippedEmit++;
        continue;
      }
      const txt = fs.readFileSync(fTxt, "utf8");
      let bendArg = fTxt;
      if (!rawMode) {
        let binBytes: Uint8Array;
        const te0 = performance.now();
        try {
          binBytes = encodeBendTT(txt);
        } catch (e: any) {
          encErr++;
          bad.push(`ENC ${rel}: ${e?.message || e}`);
          continue;
        }
        encMs += performance.now() - te0;
        fs.writeFileSync(fBin, binBytes);
        bendArg = fBin;
      }

      const rbRaw = await spawnAsync([bendBin, bendArg], ROOT, 120000);
      const rb = { ok: rbRaw.status === 0 && rbRaw.out.includes("ALL PROOFS CHECK"), ...rbRaw };
      bendMs += rb.ms;
      if (rb.status === null) {
        timeoutCount++;
        bad.push(`TOUT_BEND ${rel}`);
        continue;
      }

      if (hasLean) {
        const rlRaw = await spawnAsync([leanBin, fTxt], ROOT, 120000);
        const rl = { ok: rlRaw.status === 0 && rlRaw.out.includes("ALL PROOFS CHECK"), ...rlRaw };
        leanMs += rl.ms;
        if (rl.status === null) {
          timeoutCount++;
          bad.push(`TOUT_LEAN ${rel}`);
          continue;
        }
        if (rb.ok !== rl.ok) {
          disagree++;
          bad.push(`DISAGREE ${rel}: bend=${rb.ok} (${rb.out.trim().slice(0, 80)}) vs lean=${rl.ok} (${rl.out.trim().slice(0, 80)})`);
          continue;
        }
      } else if (!rb.ok) {
        disagree++;
        bad.push(`REJ ${rel}: ${rb.out.trim().slice(0, 120)}`);
        continue;
      }
      agree3++;
    }
  }

  await Promise.all(Array.from({ length: par }, (_, w) => worker(w)));
  const wall = performance.now() - t0;
  console.log(
    `Tier 1 (${files.length} files, ${par} workers, wall=${(wall / 1000).toFixed(2)}s): ` +
    `agree=${agree3}, skipped_non_core=${skippedEmit}, disagree=${disagree}, encErr=${encErr}, timeout=${timeoutCount}`,
  );
  if (agree3 > 0) {
    console.log(
      `Speed (${agree3} verified .bendtt books): ` +
      `bendtt-bend=${(bendMs / agree3).toFixed(2)}ms/book (sum ${(bendMs / 1000).toFixed(2)}s)` +
      (hasLean ? ` | lean bendtt-sct=${(leanMs / agree3).toFixed(2)}ms/book (sum ${(leanMs / 1000).toFixed(2)}s) | speedup=${(leanMs / bendMs).toFixed(2)}x` : "") +
      ` | encode=${(encMs / agree3).toFixed(2)}ms/book`,
    );
  }
  for (const b of bad.slice(0, 25)) console.error("  " + b);
  return disagree === 0 && encErr === 0 && timeoutCount === 0 ? 0 : 1;
}

const code = tier === "0-sct" ? runTier0() : await runTier1();
process.exit(code);
