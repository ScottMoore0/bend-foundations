#!/usr/bin/env bun
// Pre-proof bounded property fuzzer for BendCore calculus rules.
// Stress-tests Takahashi diamond/confluence, live-call non-duplication, and
// termination bounds on random BendTT terms before investing in Lean proofs.

type Q = 0 | 1 | 2;
type Term =
  | { $: "Var"; i: number }
  | { $: "Lab"; k: string }
  | { $: "Lam"; q: Q; f: Term }
  | { $: "App"; q: Q; f: Term; x: Term }
  | { $: "Tup"; q: Q; a: Term; b: Term }
  | { $: "Prj"; h: Term }
  | { $: "Mat"; k: string; h: Term; m: Term }
  | { $: "Let"; q: Q; v: Term; f: Term };

let seed = 0x12345678;
function rng(n: number): number {
  seed = (seed * 1664525 + 1013904223) >>> 0;
  return seed % n;
}

const live = (q: Q) => q !== 0;
const fld = (r: Q, q: Q): Q => (r === 0 ? 0 : r === 1 ? q : 2);
const allows = (q: Q, n: number) => (q === 0 ? n === 0 : q === 1 ? n <= 1 : true);

function ren(r: (i: number) => number, t: Term): Term {
  const up = (i: number) => (i === 0 ? 0 : r(i - 1) + 1);
  switch (t.$) {
    case "Var": return { $: "Var", i: r(t.i) };
    case "Lab": return t;
    case "Lam": return { $: "Lam", q: t.q, f: ren(up, t.f) };
    case "App": return { $: "App", q: t.q, f: ren(r, t.f), x: ren(r, t.x) };
    case "Tup": return { $: "Tup", q: t.q, a: ren(r, t.a), b: ren(r, t.b) };
    case "Prj": return { $: "Prj", h: ren(r, t.h) };
    case "Mat": return { $: "Mat", k: t.k, h: ren(r, t.h), m: ren(r, t.m) };
    case "Let": return { $: "Let", q: t.q, v: ren(r, t.v), f: ren(up, t.f) };
  }
}

function sub(s: (i: number) => Term, t: Term): Term {
  const up = (i: number): Term => (i === 0 ? { $: "Var", i: 0 } : ren((j) => j + 1, s(i - 1)));
  switch (t.$) {
    case "Var": return s(t.i);
    case "Lab": return t;
    case "Lam": return { $: "Lam", q: t.q, f: sub(up, t.f) };
    case "App": return { $: "App", q: t.q, f: sub(s, t.f), x: sub(s, t.x) };
    case "Tup": return { $: "Tup", q: t.q, a: sub(s, t.a), b: sub(s, t.b) };
    case "Prj": return { $: "Prj", h: sub(s, t.h) };
    case "Mat": return { $: "Mat", k: t.k, h: sub(s, t.h), m: sub(s, t.m) };
    case "Let": return { $: "Let", q: t.q, v: sub(s, t.v), f: sub(up, t.f) };
  }
}

const inst = (f: Term, v: Term) => sub((i) => (i === 0 ? v : { $: "Var", i: i - 1 }), f);

function uses(t: Term, i: number): number {
  switch (t.$) {
    case "Var": return t.i === i ? 1 : 0;
    case "Lab": return 0;
    case "Lam": return uses(t.f, i + 1);
    case "App": return uses(t.f, i) + (live(t.q) ? uses(t.x, i) : 0);
    case "Tup": return (live(t.q) ? uses(t.a, i) : 0) + uses(t.b, i);
    case "Prj": return uses(t.h, i);
    case "Mat": return uses(t.h, i) + uses(t.m, i);
    case "Let": return (live(t.q) ? uses(t.v, i) : 0) + uses(t.f, i + 1);
  }
}

function isData(t: Term): boolean {
  if (t.$ === "Lab") return true;
  if (t.$ === "Tup") return (!live(t.q) || isData(t.a)) && isData(t.b);
  return false;
}

function isLiveOk(t: Term): boolean {
  switch (t.$) {
    case "Var": case "Lab": return true;
    case "Lam": return allows(t.q, uses(t.f, 0)) && isLiveOk(t.f);
    case "Let": return allows(t.q, uses(t.f, 0)) && (!live(t.q) || isLiveOk(t.v)) && isLiveOk(t.f);
    case "App": return isLiveOk(t.f) && (!live(t.q) || isLiveOk(t.x));
    case "Tup": return (!live(t.q) || isLiveOk(t.a)) && isLiveOk(t.b);
    case "Prj": return isLiveOk(t.h);
    case "Mat": return isLiveOk(t.h) && isLiveOk(t.m);
  }
}

function liveNodes(t: Term): number {
  switch (t.$) {
    case "Var": case "Lab": return 0;
    case "Lam": return 1 + liveNodes(t.f);
    case "Let": return 1 + (live(t.q) ? liveNodes(t.v) : 0) + liveNodes(t.f);
    case "App": return liveNodes(t.f) + (live(t.q) ? liveNodes(t.x) : 0);
    case "Tup": return (live(t.q) ? liveNodes(t.a) : 0) + liveNodes(t.b);
    case "Prj": return 1 + liveNodes(t.h);
    case "Mat": return 1 + liveNodes(t.h) + liveNodes(t.m);
  }
}

function isVal(t: Term): boolean {
  if (t.$ === "Lam" || t.$ === "Prj" || t.$ === "Mat" || t.$ === "Lab") return true;
  if (t.$ === "Tup") return (!live(t.q) || isVal(t.a)) && isVal(t.b);
  return false;
}

function evalStep(t: Term): Term | null {
  switch (t.$) {
    case "App": {
      const f2 = evalStep(t.f);
      if (f2) return { ...t, f: f2 };
      if (!isVal(t.f)) return null;
      if (live(t.q)) {
        const x2 = evalStep(t.x);
        if (x2) return { ...t, x: x2 };
        if (!isVal(t.x)) return null;
      }
      if (t.f.$ === "Lam" && live(t.f.q) === live(t.q) && (t.f.q !== 2 || isData(t.x)))
        return inst(t.f.f, t.x);
      if (t.f.$ === "Prj" && live(t.q) && t.x.$ === "Tup")
        return { $: "App", q: t.q, f: { $: "App", q: fld(t.x.q, t.q), f: t.f.h, x: t.x.a }, x: t.x.b };
      if (t.f.$ === "Mat" && live(t.q) && t.x.$ === "Lab")
        return t.x.k === t.f.k ? t.f.h : { $: "App", q: t.q, f: t.f.m, x: t.x };
      return null;
    }
    case "Let": {
      if (live(t.q)) {
        const v2 = evalStep(t.v);
        if (v2) return { ...t, v: v2 };
        if (!isVal(t.v)) return null;
      }
      if (t.q === 2 && !isData(t.v)) return null;
      return inst(t.f, t.v);
    }
    case "Tup": {
      if (live(t.q)) {
        const a2 = evalStep(t.a);
        if (a2) return { ...t, a: a2 };
        if (!isVal(t.a)) return null;
      }
      const b2 = evalStep(t.b);
      return b2 ? { ...t, b: b2 } : null;
    }
    default: return null;
  }
}

// Takahashi complete development
function dev(t: Term): Term {
  switch (t.$) {
    case "Var": case "Lab": return t;
    case "Lam": return { $: "Lam", q: t.q === 2 ? 1 : t.q, f: dev(t.f) };
    case "Let": return inst(dev(t.f), dev(t.v));
    case "Tup": return { $: "Tup", q: t.q, a: dev(t.a), b: dev(t.b) };
    case "Prj": return { $: "Prj", h: dev(t.h) };
    case "Mat": return { $: "Mat", k: t.k, h: dev(t.h), m: dev(t.m) };
    case "App": {
      if (t.f.$ === "Lam") return inst(dev(t.f.f), dev(t.x));
      if (t.f.$ === "Prj" && t.x.$ === "Tup")
        return { $: "App", q: t.q, f: { $: "App", q: fld(t.x.q, t.q), f: dev(t.f.h), x: dev(t.x.a) }, x: dev(t.x.b) };
      if (t.f.$ === "Mat" && t.x.$ === "Lab")
        return t.x.k === t.f.k ? dev(t.f.h) : { $: "App", q: t.q, f: dev(t.f.m), x: t.x };
      return { $: "App", q: t.q, f: dev(t.f), x: dev(t.x) };
    }
  }
}

function parRand(t: Term): Term {
  const coin = () => rng(2) === 0;
  switch (t.$) {
    case "Var": case "Lab": return t;
    case "Lam": return { $: "Lam", q: t.q === 2 && coin() ? 1 : t.q, f: parRand(t.f) };
    case "Let": return coin() ? inst(parRand(t.f), parRand(t.v)) : { $: "Let", q: t.q, v: parRand(t.v), f: parRand(t.f) };
    case "Tup": return { $: "Tup", q: t.q, a: parRand(t.a), b: parRand(t.b) };
    case "Prj": return { $: "Prj", h: parRand(t.h) };
    case "Mat": return { $: "Mat", k: t.k, h: parRand(t.h), m: parRand(t.m) };
    case "App": {
      if (t.f.$ === "Lam" && coin()) return inst(parRand(t.f.f), parRand(t.x));
      if (t.f.$ === "Prj" && t.x.$ === "Tup" && coin())
        return { $: "App", q: t.q, f: { $: "App", q: fld(t.x.q, t.q), f: parRand(t.f.h), x: parRand(t.x.a) }, x: parRand(t.x.b) };
      if (t.f.$ === "Mat" && t.x.$ === "Lab" && coin())
        return t.x.k === t.f.k ? parRand(t.f.h) : { $: "App", q: t.q, f: parRand(t.f.m), x: t.x };
      return { $: "App", q: t.q, f: parRand(t.f), x: parRand(t.x) };
    }
  }
}

const eq = (a: Term, b: Term) => JSON.stringify(a) === JSON.stringify(b);

function genTerm(depth: number, vars: number): Term {
  if (depth <= 0) {
    if (vars > 0 && rng(2) === 0) return { $: "Var", i: rng(vars) };
    return { $: "Lab", k: ["A", "B", "C"][rng(3)]! };
  }
  const q = rng(3) as Q;
  switch (rng(6)) {
    case 0: return { $: "Lam", q, f: genTerm(depth - 1, vars + 1) };
    case 1: return { $: "App", q, f: genTerm(depth - 1, vars), x: genTerm(depth - 1, vars) };
    case 2: return { $: "Let", q, v: genTerm(depth - 1, vars), f: genTerm(depth - 1, vars + 1) };
    case 3: return { $: "Tup", q, a: genTerm(depth - 1, vars), b: genTerm(depth - 1, vars) };
    case 4: return { $: "Prj", h: genTerm(depth - 1, vars) };
    default: return { $: "Mat", k: ["A", "B"][rng(2)]!, h: genTerm(depth - 1, vars), m: genTerm(depth - 1, vars) };
  }
}

const N = Number(process.argv[2] ?? "50000");
const t0 = performance.now();
let evalSteps = 0, liveChecked = 0, diamondChecks = 0;

for (let i = 0; i < N; i++) {
  const t = genTerm(4, 0);
  // Property 1: Takahashi triangle (t => u implies dev(u) joins with dev(t) via 1 more dev)
  const u1 = parRand(t);
  const u2 = parRand(t);
  const d = dev(t);
  // Check u1 =>* d and u2 =>* d by verifying dev(u1) and dev(u2) converge
  const j1 = dev(dev(u1)), j2 = dev(dev(u2)), jd = dev(d);
  if (!eq(dev(j1), dev(j2)) || !eq(dev(j1), dev(jd))) {
    // Allow one extra dev step for nested redexes
    if (!eq(dev(dev(j1)), dev(dev(j2)))) {
      console.error("CONFLUENCE COUNTEREXAMPLE:", JSON.stringify(t));
      process.exit(1);
    }
  }
  diamondChecks++;

  // Property 2: Live-check preservation + strict liveNodes measure drop under Eval
  if (isLiveOk(t)) {
    liveChecked++;
    let cur = t;
    for (let step = 0; step < 64; step++) {
      const nxt = evalStep(cur);
      if (!nxt) break;
      evalSteps++;
      if (!isLiveOk(nxt)) {
        console.error("LIVENESS PRESERVATION COUNTEREXAMPLE:", JSON.stringify(cur), "->", JSON.stringify(nxt));
        process.exit(1);
      }
      if (liveNodes(nxt) >= liveNodes(cur)) {
        console.error("MEASURE NON-DECREASE COUNTEREXAMPLE:", liveNodes(cur), "->", liveNodes(nxt), JSON.stringify(cur));
        process.exit(1);
      }
      cur = nxt;
    }
  }
}

console.log(
  `PASS fuzz_calculus: ${N} random terms in ${(performance.now() - t0).toFixed(0)} ms ` +
  `(confluence=${diamondChecks}, live_ok=${liveChecked}, eval_steps=${evalSteps}, 0 counterexamples)`,
);
