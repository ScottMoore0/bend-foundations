#!/usr/bin/env bun
// Local 3-tier fast-fail gate for BendCore (replaces 48-mini SSH cluster).
// Uses all local CPU cores + /dev/shm tmpfs.
//   bun foundations/scripts/gate_local.ts --tier 0 [--bin <bendtt-core>]
//   bun foundations/scripts/gate_local.ts --tier 1 [--bin <bendtt-core>] [--limit N]

import * as child from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

const ROOT = path.resolve(import.meta.dir, "../..");
const TMP_BASE = fs.existsSync("/dev/shm") ? "/dev/shm/bend-gate" : path.join(os.tmpdir(), "bend-gate");
fs.mkdirSync(TMP_BASE, { recursive: true });

function arg(flag: string, def = ""): string {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1]! : def;
}

const tier = arg("--tier", "0");
const bin = path.resolve(arg("--bin", path.join(ROOT, "foundations/.lake/build/bin/bendtt-core")));
const limit = Number(arg("--limit", "0"));

if (!fs.existsSync(bin)) {
  console.error(`Missing kernel binary: ${bin} (run: cd foundations && lake build bendtt-core)`);
  process.exit(2);
}

// Tier 0: Fast (<2s) direct .bendtt paradox & core kernel regressions
const TIER0: Array<{ name: string; expectOk: boolean; src: string }> = [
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
  {
    name: "direct_loop_rejected",
    expectOk: false,
    src: `loop : <> = loop\n`,
  },
  {
    name: "dead_scrutinee_rejected",
    expectOk: false,
    src: `bad : ∀-e : <> -> <()> = λ-e => (λ{} -e)\n`,
  },
  {
    name: "dupf_rejected",
    expectOk: false,
    src: `dupf : ∀+f : (∀x : <()> -> <()>) -> <()> = λ+f => (f (f ()))\n`,
  },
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
];

const TIER0_SCT: Array<{ name: string; expectOk: boolean; src: string }> = [
  ...TIER0,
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

function runTier0(cases = TIER0): number {
  const t0 = performance.now();
  let fails = 0;
  for (const tc of cases) {
    const f = path.join(TMP_BASE, `${tc.name}.bendtt`);
    fs.writeFileSync(f, tc.src);
    const r = child.spawnSync(bin, [f], { encoding: "utf8", timeout: 10000 });
    const ok = r.status === 0 && r.stdout.includes("ALL PROOFS CHECK");
    if (ok !== tc.expectOk) {
      console.error(`FAIL ${tc.name}: expected ok=${tc.expectOk}, got status=${r.status}\n${r.stdout}${r.stderr}`);
      fails++;
    } else {
      console.log(`PASS ${tc.name} (${tc.expectOk ? "accepted" : "rejected"})`);
    }
  }
  console.log(`Tier ${tier}: ${cases.length - fails}/${cases.length} passed in ${(performance.now() - t0).toFixed(0)} ms`);
  return fails === 0 ? 0 : 1;
}

async function runTier1(): Promise<number> {
  const t0 = performance.now();
  const findOut = child.spawnSync("find", ["tests", "-name", "*.bend"], { cwd: ROOT, encoding: "utf8" });
  let files = findOut.stdout.split("\n").filter((l) => l.length > 0).sort();
  if (limit > 0) files = files.slice(0, limit);
  const par = Math.max(1, os.cpus().length);
  const chunks: string[][] = Array.from({ length: par }, () => []);
  files.forEach((f, i) => chunks[i % par]!.push(f));

  const results: Array<{ f: string; code: number; out: string; timeout: boolean }> = [];
  await Promise.all(
    chunks.filter((c) => c.length > 0).map(async (chunk) => {
      const p = Bun.spawn([process.execPath, "gates/safe_node.ts"], {
        cwd: ROOT,
        env: { ...process.env, BENDTT: bin, PAR: "1" },
        stdin: new TextEncoder().encode(chunk.join("\n") + "\n"),
        stdout: "pipe",
        stderr: "pipe",
      });
      const out = await new Response(p.stdout).text();
      await p.exited;
      try {
        results.push(...JSON.parse(out));
      } catch {
        for (const f of chunk) results.push({ f, code: -1, out: "parse error: " + out.slice(0, 120), timeout: false });
      }
    }),
  );

  let agree = 0, unsafe = 0, b2rej = 0, oos = 0, falseRej = 0, tout = 0, err = 0;
  const bad: string[] = [];
  for (const r of results) {
    if (r.timeout) { tout++; bad.push(`t ${r.f}`); continue; }
    if (r.code < 0) { err++; bad.push(`e ${r.f}: ${r.out}`); continue; }
    if (r.out.includes("ALL PROOFS CHECK")) { agree++; }
    else if (r.out.includes("out of scope")) { oos++; }
    else if (r.out.includes("@unsafe") || r.out.includes("foreign def")) { unsafe++; }
    else if (r.out.includes("SOME PROOFS FAIL")) {
      if (r.out.includes("In ")) { falseRej++; bad.push(`! ${r.f}: ${r.out.split("\n").slice(0, 3).join(" | ")}`); }
      else { b2rej++; }
    } else { b2rej++; }
  }
  console.log(
    `Tier 1 (${files.length} files, ${par} cores, ${(performance.now() - t0).toFixed(0)} ms): ` +
    `agree=${agree}, unsafe=${unsafe}, b2rej=${b2rej}, oos=${oos}, falseRej=${falseRej}, timeout=${tout}, err=${err}`,
  );
  for (const b of bad.slice(0, 20)) console.error("  " + b);
  return falseRej === 0 && tout === 0 && err === 0 ? 0 : 1;
}

const code = tier === "0" ? runTier0(TIER0) : tier === "0-sct" ? runTier0(TIER0_SCT) : await runTier1();
process.exit(code);
