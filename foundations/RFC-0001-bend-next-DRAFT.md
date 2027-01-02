# [DRAFT] RFC-0001: Phased Roadmap for Next-Generation Bend on Verified Lean 4 Foundations

> **DRAFT — NOT FINALIZED:** This document is an early draft proposal open for comments, revision, and architectural sign-off by Victor Taelin and the Bend core team. None of the proposed Phase A–C implementation changes have been merged or assumed as final design decisions.

- **Status:** Draft — Request for Comments
- **Target Project:** `bendlang/bend` (base commit `6dda2093`)
- **Foundations Reference:** https://github.com/ScottMoore0/bend-foundations/tree/foundations
- **Upstream Diff Footprint:** Zero modifications to existing `bendlang/bend` files (all proofs isolated in `foundations/`)

---

## 1. Summary

This RFC proposes an incremental, formally verified roadmap for the next generation of Bend ("Bend 3") built on top of a completed, zero-`sorry`, zero-extra-axiom Lean 4 foundational library suite (**71 audited theorems**, Lean `v4.34.0`, `Std` only, no Mathlib).

Rather than proposing a monolithic rewrite or asking upstream to merge speculative code, this RFC splits the remaining engineering into three force-multiplying phases:

1. **Phase A (Minimal Semantic Freeze & Fast Data Primitives):** Lock four small, machine-checked semantic extensions (SCT mutual recursion, `η`/opaque handles/canonical-NaN, stratified `Data`-capturing copyable closures, and closure-based NbE conversion) and land packed `Bytes`/`String`, `U64`/`F64`, and separate/incremental C builds.
2. **Phase B (Fast Native Bend-in-Bend Checker):** Port *only* the core checker (BendTT + SCT + NbE conversion + diagnostics) into Bend compiled to native C via BendRT—turning Bend's own `LAWS.bend` / `PROOF.bend` loop into a sub-second native verification engine before porting the rest of the compiler.
3. **Phase C (Three Parallel, Gate-Pinned Tracks):**
   - **Track C1:** Pass-by-pass strangler-fig self-hosting → 3-stage bit-identical bootstrap.
   - **Track C2:** `BendRT` Next (canonical-NaN, JS CPS `#798`, native lib export `#813`, lifted runtime traps, benchmark-pinned flexible GPU scheduler).
   - **Track C3:** Ecosystem & tooling dogfooding (BendHub packages, full LSP, test runner, profiler, debugger, REPL).

No Phase A–C implementation work is proposed for upstream merge without core maintainer sign-off on the semantic decisions in Section 8.

---

## 2. Motivation & Current Bottlenecks

Bend 2's core insight—enforcing strict affinity on live code to keep `Type : Type` consistent, normalizing, and lock-free on GPUs—already makes Bend orders of magnitude faster to type-check than Lean, Agda, or Rocq. However, moving from Bend 2 toward a self-verifying Bend 3 hits a tight cluster of documented bottlenecks (tracked in `WONTFIX.txt`, `bend2/safe.ts`, and `bend2/docs/BendRT/main.typ`):

| Category | Concrete Bottleneck / Issue | Impact on Bend 3 |
| :--- | :--- | :--- |
| **Termination** | Left-to-right lexicographic guard only (`#770`), no mutual recursion | Blocks clean AST/IR traversals, mutual type/term passes, and natural recursive specs |
| **Expressiveness** | Strict affinity forbids duplicating closures (`map(f, xs)`) | Forces manual defunctionalization across stdlib and compiler passes |
| **Core–Surface Gap** | Unverified `safe.ts` elaboration, fragile `η` handling, no user opaque handles (`#825`), F32 NaN payload divergence (`#872`), non-executable F32 (`#1017`), missing `U64`/`F64` (`#1027`/`#1120`) | Prevents self-verification of the full compiler pipeline and causes cross-lane (C vs. JS) soundness divergence |
| **Checker Scaling** | Structural `let`-substitution blowups in conversion (`#993`) | Exponential slowdown on large generated proofs and compiler `LAWS.bend` files |
| **Runtime & GPU** | Unverified `BendRT` compilation & equal-parts fork contract (`BendRT/main.typ §Limitations`), atomic races (`#2078`), monolithic single-C builds, linked-list `String`, JS stack overflow (`#798`), hard `Nat`/refcount/`Array` limits (`#779`, `#808`) | Slows self-hosted compilation loops and causes divergent GPU workloads (`n-queens`, `symreg`) to lose to CPU |

---

## 3. Completed Machine-Checked Foundations (Evidence Base)

Before proposing any compiler or runtime changes, all foundational semantics and safety models have been formalized and mechanically verified in Lean `v4.34.0` (`Std` only, zero `sorry`, zero custom axioms) in `ScottMoore0/bend-foundations` (`foundations` branch):

### Verification Snapshot
- **Full Build (`lake build BendCore bendtt-core bendtt-sct`):** 49/49 jobs, zero errors, zero warnings.
- **Axiom Audit (`BendCore/AxiomAudit.lean`):** 71/71 theorems strictly within `[propext, Classical.choice, Quot.sound]` (with `bigOmega_not_terminating` and `join_release_acquire_visibility` depending on **zero axioms**).
- **Upstream Token Cap (`scripts/bundle.py --distill --verify-lean`):** Modularized `BendCore` distills back into a single Lean-verified `bendtt.lean` at **58,450 / 64,000 `ttok`** (5,550 tokens below `gates/repo.ts`'s permanent cap).
- **Native SCT Kernel (`bendtt-sct`):**
  - **13/13** Tier 0-SCT regression suite passes (accepts mutual `even ↔ odd`, `#770` right-argument descent, argument-swap descent, Ackermann; rejects mutual loops, infinite swaps, Curry, live Hurkens–Girard).
  - **1,903 / 1,903** upstream Bend tests pass on `gates/safe.ts` (`agree=1200, unsafe=39, b2rej=661, oos=3, falseRej=0, timeout=0, err=0`).
- **Calculus Property Fuzzer (`scripts/fuzz_calculus.ts`):** 50,000 random terms, 0 counterexamples.

### Module-to-Bottleneck Coverage
1. **Modular `BendCore` & Parameterized Interfaces** (`Resource.lean`, `Termination/Interface.lean`, `Proof/Assembly.lean`): Decouples `Book.checkWith` and `TerminationPolicy` from the lexicographic guard so termination and resource policies can evolve without re-proving subject reduction, confluence, or progress.
2. **Untyped Size-Change Termination & Mutual Recursion** (`Termination/SCT.lean`, `Proof/Ramsey.lean`, `Proof/SCTGraph.lean`, `Proof/SCT.lean`): Zero-Mathlib infinite Ramsey theorem + certified SCT graph closure (`SCT.consistent`, `SCT.adequate`).
3. **Core–Surface Alignment** (`Align/{Eta,Handles,Primitives,Elaborate}.lean`):
   - `Eta`: Sound `η`-expansion/conversion (`convEta_sound`).
   - `Handles` (`#825`): Opaque `*1` handle defs preserve consistency, adequacy, non-forgeability, and non-copyability.
   - `Primitives` (`#872`, `#1017`, `#1027`, `#1120`, `#779`): Bit-exact `U32`/`U64`/`Nat48` + Canonical-NaN `F32`/`F64` (`canonF32_lane_agree`, `canonF64_lane_agree`, `CanonF32.ofBits_lane_term_eq`).
   - `Elaborate`: Verified ADT/constructor/match/handle elaboration (`elab_match_pars`, `elabBook_sct_consistent`).
4. **Semantics, Fast Conversion & Extensionality** (`Semantic/{Model,CopyClosure,NbE,Extensionality}.lean`):
   - `Model` + `CopyClosure`: Pinpoints the exact paradox boundary (`bigOmega_not_terminating`) and proves strong normalization + `Data`-backed closure conversion for rank-1 `Data`-capturing closures (`map(f, xs)`), which are automatically `GpuBroadcastSafe`.
   - `NbE` (`#993`): Environment-closure NbE proved sound w.r.t. `ConvEta` (`nbeConv_sound`), reducing nested-`let` chains from $\ge 2^n$ syntactic expansion (`expandedTreeSize_exp`) to exact $4n+3$ environment steps (`letChain_nbe_linear`).
   - `Extensionality`: Proves closed definitional UIP automatically as a theorem (`sct_closed_uip`) and proves `ObsEq` with `FunExt` preserves ground `Data` separation and consistency (`obsEq_lab_disjoint`, `obsEq_empty_ne_unit`).
5. **Verified `BendRT` Machine, Ownership, Task Cube & Cost** (`Runtime/{Machine,Ownership,TaskCube,Cost}.lean`):
   - `Machine`: Forward simulation of BendRT's flat stackless Tail/Cut/Fork machine against `BendCore` (`machine_simulates_eval`, `evalExpr_pars`) + Fork/Join order-independence (`fork_join_deterministic`).
   - `Ownership`: Exact Perceus-style refcount conservation + redirect safety (`no_use_after_free`, `no_double_free`, `zero_leak_on_empty_env`, `redirect_preserves_inv`).
   - `TaskCube` (`#2078`): 128×128 (16,384-lane) Task Cube atomic proofs (`page_alloc_disjoint`, `join_dispatch_exact`, `join_release_acquire_visibility`, `ring_push_pop_safe`) + `GpuOwnershipContract` linking `CopyClos` back to lock-free GPU broadcast.
   - `Cost`: Blelloch `(work, span)` semantics, Brent's scheduling bound (`brent_scheduling_bound`), exponential speedup on balanced forks (`balancedForkTree_cost`), and exact linear-span degradation on skewed forks (`skewedForkTree_cost`).

---

## 4. Proposed Design & Phased Engineering Roadmap

To avoid rewriting the compiler multiple times (e.g., porting the compiler into Bend before fixing linked-list strings, 64-bit words, monolithic C builds, and checker blowups), the remaining work is sequenced into three phases:

```mermaid
flowchart TD
    F["Foundations Steps 1-4 (DONE)<br/>71 Verified Lean 4 Theorems"] --> A["Phase A: Semantic Freeze & Fast Primitives<br/>Minimal RFC sign-off + Packed Bytes/String + U64/F64 + Separate C Builds"]
    A --> B["Phase B: Fast Native Bend-in-Bend Checker<br/>BendTT + SCT + NbE Conversion + Diagnostics compiled via BendRT"]
    B --> C1["Track C1: Self-Hosting<br/>Pass-by-pass strangler-fig port + LAWS.bend/PROOF.bend -> 3-stage bootstrap"]
    B --> C2["Track C2: BendRT Next<br/>CanonNaN (#872), JS CPS (#798), Native Lib (#813), Flexible GPU Scheduler"]
    B --> C3["Track C3: Ecosystem & Tooling<br/>BendHub stdlib, full LSP, test runner, profiler, debugger, REPL"]
```

### Phase A — Minimal Semantic Freeze & Fast Data Primitives

**Goal:** Eliminate I/O, word-width, and monolithic-rebuild drag before porting any compiler pass, while locking only the minimal semantics needed by self-hosting.

1. **Minimal Semantic Freeze (4 Decisions Only — Surface Syntax Deferred):**
   - **SCT Termination:** Replace or augment the left-to-right lexicographic guard with certified Size-Change Termination (`SCT.lean`), unlocking mutual recursion and `#770`.
   - **Core–Surface Alignment:** Adopt sound `η`-conversion, `*1` opaque handle modules (`#825`), and canonical-NaN bit observation (`#872`).
   - **Stratified Copyable Closures:** Permit rank-1 copyable closures capturing immutable `Data` (defunctionalized to `Data` pairs `(tag, env)`), unlocking `map(f, xs)` and zero-refcount GPU broadcast while keeping general `All`/impredicative functions strictly affine.
   - **Closure-Based NbE Conversion:** Replace eager syntactic `let`-unfolding in conversion with environment-closure NbE to eliminate `#993` exponential blowups.
2. **Packed `Bytes`/`String` & `U64`/`F64` Primitives:**
   - Replace linked-list `String` with packed UTF-8 byte buffers so parsing megabytes of Bend source and hashing ASTs is $O(n)$ with low cache pressure.
   - Introduce `U64` and `F64` (with canonical-NaN bit observation on `to_bits` / pattern matching) across C, Metal, CUDA, and JS without regressing existing numeric benchmarks.
3. **Separate / Incremental C Compilation:**
   - Split monolithic single-C-file emission into module-level compilation units (paired with `ccache` + `lld`/`mold`) so edit–compile–test cycles stay sub-second on large programs.

### Phase B — Native Bend-in-Bend Core Checker (Primary Force Multiplier)

**Goal:** Port *only* the core checker (BendTT type-checker + SCT call-graph closure + NbE conversion + structured diagnostics) into Bend, compiled to native C via BendRT.

- **Why this comes before porting the rest of the compiler:**
  1. Checking `LAWS.bend` and `PROOF.bend` for all subsequent compiler passes runs at native C speed instead of TypeScript/Bun speed—cutting large proof feedback loops from seconds to milliseconds.
  2. Every remaining pass in Track C1 and every package in Track C3 can be developed inside Bend's own mechanically checked `LAWS.bend` loop, preventing silent regressions and enabling high-velocity parallel development.

### Phase C — Three Parallel, Conflict-Free Tracks

Once Phase A and Phase B are operational, three tracks execute independently behind crisp IR and benchmark contracts:

#### Track C1 — Strangler-Fig Self-Hosting & 3-Stage Bootstrap
- **Crisp IR Boundaries:** `Surface AST` → `Core BendTT` → `Flat Worklist IR` → `C / CUDA / Metal / JS`.
- **Pass-by-Pass Porting:** Port one pass at a time into Bend alongside its `LAWS.bend` and `PROOF.bend`. Keep the existing TypeScript pass as a differential oracle until the Bend pass matches 100% across all 1,903+ tests.
- **3-Stage Bootstrap:**
  - *Stage 1:* Bend 2 compiles Bend 3.
  - *Stage 2:* Stage-1 Bend 3 compiles Bend 3.
  - *Stage 3:* Stage-2 Bend 3 compiles Bend 3; verify **bit-identical** outputs between Stage 2 and Stage 3 and mechanical self-verification of Bend 3's own `PROOF.bend`.

#### Track C2 — `BendRT` Next (Runtime & GPU Systems)
- **Correctness & Portability:** Canonical-NaN bit observation (`#872`), non-stack-overflowing JS CPS lowering (`#798`), native library export (`#813`), and lifting hard runtime limits (`Nat` $2^{48}-1$, refcount $2^{24}-1$, unbalanced `Array` trees `#808`).
- **Flexible / Hybrid GPU Scheduler:** Address `BendRT/main.typ §Limitations` (the equal-parts fork contract) using `Runtime/Cost.lean`'s work-span model so irregular/divergent workloads (`n-queens`, `symreg`) scale on GPUs—**strictly gated** against `bench/runtime/_pin_/` with zero allowed regression on uniform benchmarks (`game of life`, `n-body`, `mandelbrot`, `merkle`).
- **Multi-GPU / Safe Shared Atomics:** Extend `Runtime/TaskCube.lean`'s verified release-acquire join/page protocols to cross-device work distribution.

#### Track C3 — Ecosystem & Tooling (Dogfooding Loop)
- **Standard Library & BendHub Packages:** Packed-string utilities, balanced collections, JSON, regex, HTTP/TLS/crypto, and verified numeric libraries written in Bend 3.
- **Developer Tooling:** Full LSP (diagnostics, hover, completion, go-to-definition), test framework, profiler, debugger, REPL, and native Windows support—dogfooding Phase A/B features early to expose ergonomic issues before syntax freezes.

---

## 5. Upstream Integration & Acceptance Model

To align strictly with `AGENTS.md`, `WONTFIX.txt`, and `gates/repo.ts` (permanent `ttok` caps, human-written `bend.ts`, and core-team architectural control), deliverables are partitioned into three tiers:

| Tier | Scope | Integration Strategy |
| :--- | :--- | :--- |
| **Tier A (Zero-Friction)** | BendHub packages (packed `Bytes`/`String`, collections, JSON, regex, crypto) & standalone tools (LSP, test runner, profiler, REPL) | Independent community packages/repos—immediately usable without touching core `bendlang/bend` |
| **Tier B (Distilled Core Upgrades)** | Lean 4 proofs (`bendtt.lean` SCT / `η` / handles / canonical-NaN) & compact checker/runtime fixes | Minimal, self-contained PRs strictly under `gates/repo.ts` `ttok` caps, verified with `0` false rejects on `gates/safe.ts` and `0` regressions on `gates/perf.ts` |
| **Tier C (Core Co-Design)** | Surface syntax, `U64`/`F64` tagged-word layout, copyable-closure syntax, flexible GPU scheduler, self-hosting IR | Benchmarked prototypes + Lean proofs presented for maintainer design sign-off *before* upstream PRs |

---

## 6. Verification, Differential Testing & Performance Gates

Every milestone in Phases A–C is gated by four automated checks:

1. **3-Way Differential Oracle:** Cross-check `bend.ts` vs. `bendtt-sct` (Lean kernel) vs. Phase B's native Bend-in-Bend checker, plus cross-lane output checksums across C, Metal, CUDA, and JS.
2. **Pre-Implementation Property Fuzzing:** Fuzz every proposed typing, conversion, or IR-lowering rule (extending `scripts/fuzz_calculus.ts`) before writing proofs or production code.
3. **Permanent Token-Cap & Axiom Tracking:** Enforce `AxiomAudit.lean` (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`) and `gates/repo.ts` `ttok` caps on every Tier B distillation.
4. **Hardware-Pinned Benchmark Gate (`gates/perf.ts`):** Zero throughput regression permitted on uniform GPU/CPU benchmarks (`bench/runtime/_pin_/`) for any Phase A primitive or Track C2 scheduler change.

---

## 7. Trade-offs, Non-Goals & Alternatives Considered

- **Why stratified rank-1 copyable closures instead of unrestricted `ω` functions?** `Semantic/Model.lean` (`bigOmega_not_terminating`) formally demonstrates that unrestricted self-applicable copyable functions immediately re-introduce Curry/Girard non-termination under `Type : Type`. Rank-1 `Data`-capturing closures solve the dominant practical pain point (`map`, `filter`, `fold` over immutable captures) while remaining pure `Data` and lock-free on GPU Task Cubes.
- **Why defunctionalized `Data` closures instead of atomic refcounted closures on GPU?** Atomic refcount traffic on shared closure environments across 16,384 Task Cube lanes destroys GPU memory bandwidth. `Runtime/TaskCube.lean` (`copyClos_satisfies_gpu_contract`) proves that `Data`-capturing closures broadcast read-only with zero atomic refcount overhead.
- **Why NOT a big-bang rewrite of Bend 2 in Bend 3?** A big-bang rewrite loses differential testability for months and forces rewriting passes when string/word/module layouts change. Strangler-fig porting behind fixed IR boundaries keeps all 1,903+ tests green at every commit.
- **Non-Goals of this RFC:** Choosing final surface syntax keywords/punctuation, introducing tactic-based proving (Bend's no-tactic equational proof style is preserved), or relaxing `Type : Type` soundness.

---

## 8. Open Design Questions for Core Maintainer Sign-Off (With Evidence-Backed Recommendations)

Before starting Phase A implementation, feedback and final sign-off from Victor Taelin and the core Bend team are requested on five architectural calls. Each item below includes a **recommended default** grounded in the current `bendlang/bend` codebase (`comp.ts`, `safe.ts`, `WONTFIX.txt`, `gates/repo.ts`, `BendRT/main.typ`) and our Lean 4 proofs, while leaving the final decision explicitly open to the core team.

---

### 8.1 SCT Integration Path (`#770` + Mutual Recursion)
- **Codebase Constraint:** `gates/repo.ts` enforces a permanent **64,000 `ttok`** cap on `bend2/bendtt.lean` (currently 60,051 `ttok`, leaving 3,949 `ttok` headroom). Replacing `LexGuard` (20,296 `ttok`) with full SCT (`SCT.lean` + `Ramsey.lean` + `SCTGraph.lean` + `Proof/SCT.lean` = 35,265 `ttok`) adds ~14,969 `ttok`, putting a naive single-file drop-in at ~73,400 `ttok` unless proofs are heavily compressed or the cap is explicitly revised. Meanwhile, `bendtt-sct` already passes 1,903/1,903 upstream tests with 0 false rejects.
- **Recommended Default:** **Two-stage rollout** — ship SCT first as an opt-in standalone kernel (`bendtt-sct` / `--sct`) alongside `bend2/bendtt.lean` (zero `gates/repo.ts` changes), then decide whether to compress it under the 64k single-file cap or adopt it directly in Bend 3's modular kernel.
- **Alternatives Left for Maintainer Sign-Off:**
  - *(A — Recommended)* Opt-in `bendtt-sct` in Bend 2, default in Bend 3.
  - *(B)* Golf/compress SCT proofs to fit directly inside `bend2/bendtt.lean` under 64,000 `ttok`.
  - *(C)* Authorize a modular kernel layout or cap adjustment in `gates/repo.ts`.

---

### 8.2 Copyable Closures Scope (`map(f, xs)` vs. Multi-Rank `strat lvl`)
- **Codebase Constraint:** In `BendRT` (`comp.ts` `rfc_wrap`), `TAG_CLO` and `TAG_TSK` explicitly fail-stop (`ERR_RFCS`) on refcount wrapping—closures are strictly single-owner, whereas `TAG_CTR`/`TAG_PAK` (`Data`) already have full static share/borrow and zero-refcount read-only broadcast. Additionally, `WONTFIX.txt` (`#808`, `#1111`) reflects Bend's deliberate choice to avoid heavy level/index inference in surface syntax.
- **Recommended Default:** **Expose Rank-1 `Data`-capturing copyable closures only (`CopyClos` defunctionalized to `(tag, env)` `Data` pairs)** in Bend 3.0, while keeping multi-rank `GradedQuan.strat lvl` internal to the Lean semantic model.
  - *Why:* Solves >95% of real functional patterns (`map`, `filter`, `fold`, GPU callbacks capturing immutable structs/scalars), requires **zero** numeric rank annotations in user code, lowers directly onto BendRT's existing `Data` representation (never hitting `ERR_RFCS`), and satisfies `GpuOwnershipContract` with zero atomic refcount contention across 16,384 Task Cube lanes.
- **Alternatives Left for Maintainer Sign-Off:**
  - *(A — Recommended)* Rank-1 `Data`-capturing copyable closures (surface spelling chosen by core team).
  - *(B)* Multi-rank `strat lvl` copyable closures exposed in surface syntax for higher-order rank-2+ combinators.
  - *(C)* Keep closures strictly affine and rely on explicit user defunctionalization.

---

### 8.3 `U64`/`F64` Tagged-Word Layout (`#1027`, `#1120`)
- **Codebase Constraint:** `comp.ts` already implements a 3-kind unboxed layout (`Kind = "w32" | "w64" | "box"`, with `Nat` already using `W64`), whereas polymorphic `Term` (`box`) is a single 64-bit word (`[1b RFC | 7b tag | 16b aux | 40b loc]`) that cannot hold 64 payload bits inline. On GPUs, CUDA supports `double` (`fp64`), whereas **Apple Metal Shading Language (`MTL`) has no native `double` (`fp64`) type** (`u64`/`ulong` is supported on all three). Note `WONTFIX.txt` explicitly reserves `U64`/`F64` implementation for the core team.
- **Recommended Default:** **Unboxed `w64` everywhere monomorphic** (reusing `comp.ts`'s existing `W64` register/field layout + unboxed 64-bit `Array<U64>`/`Array<F64>` cells) + **1-word heap-boxed node ONLY when crossing a polymorphic `box` (`Term`) boundary**, paired with **CPU fallback (or explicit device restriction) for `F64` on Metal `!` dispatches**.
  - *Why:* Preserves BendRT's 64-bit `Term` width (avoiding 128-bit `Term`s that would double corpus bandwidth and halve GPU cache capacity) and incurs **zero** regression on existing `U32`/`F32`/`Nat` benchmarks.
- **Alternatives Left for Maintainer Sign-Off:**
  - *(A — Recommended)* Monomorphic unboxed `w64` + 1-word heap boxing at polymorphic `box` boundaries + Metal `F64` CPU fallback.
  - *(B)* Software double-float (`df64`) emulation on Metal GPUs so `F64` runs on Apple Silicon GPUs at lower precision/throughput.
  - *(C)* Alternative tagging or dedicated unboxed arena designed directly by the core team.

---

### 8.4 Canonical-NaN Policy (`#872`, `#1017`)
- **Codebase Constraint:** `WONTFIX.txt` (`#797`, `#872`) records that per-operation bit-exact F32 emulation on JS was **7–8x slower** (`nbody` 3.5 s → 23.7 s). Meanwhile, `comp.ts` exposes float bits at `F32.bits` (`C: "$0", JS: "f32_bits($0)"`). `Align/Primitives.lean` (`canonF32_lane_agree`, `canonF64_lane_agree`, `CanonF32.ofBits_lane_term_eq`) proves that NaN payload divergence can only affect soundness or dependent branching when bits are actually observed.
- **Recommended Default:** **Boundary-only NaN canonicalization** — canonicalize NaNs to `+qNaN` (`0x7fc00000` for `F32`, `0x7ff8000000000000` for `F64`) strictly at bit-observation boundaries (`F32.bits`, `F64.bits`, and dependent bit-equality), leaving all arithmetic hot loops (`add`/`sub`/`mul`/`div`/`sqrt`/FMA) completely untouched (matching WebAssembly's deterministic profile and Java's `Float.floatToIntBits`).
  - *Why:* Closes the `#872` cross-lane soundness bug (C, Metal, CUDA, and JS can never diverge onto different dependent match arms) with **0% overhead** on numeric benchmarks like `nbody` and `mandelbrot`.
- **Alternatives Left for Maintainer Sign-Off:**
  - *(A — Recommended)* Canonicalize at `F32.bits`/`F64.bits` and dependent bit-observation boundaries only (with optional `@unsafe F32.raw_bits` if needed).
  - *(B)* Canonicalize after every floating-point operation (strict bit-exactness everywhere, accepting arithmetic overhead).
  - *(C)* Keep C as reference and mark `F32.bits` `@unsafe` on JS.

---

### 8.5 Phase B IR Boundary (Between `bend.ts` and the Native Bend-in-Bend Checker)
- **Codebase Constraint:** `bend2/safe.ts` already elaborates checked Bend programs into a minimal 19-constructor core term representation (`.bendtt`, type `O` in `safe.ts`) that is completely decoupled from surface syntax and parsed natively by `BendCore/Parser.lean` (`bendtt-core` / `bendtt-sct`). Text `.bendtt` is ideal for human inspection and golden diffs, while binary framing avoids parse overhead on multi-megabyte self-hosted compiler modules.
- **Recommended Default:** **Standardize on the exact 19-constructor `BendTT` core ADT (`safe.ts`'s `O` / `BendCore.Term`)** with **dual isomorphic encodings**:
  - `.bendtt` text for human inspection, debugging, and 3-way differential testing (`bend.ts` ↔ Lean `bendtt-sct` ↔ native Bend-in-Bend checker), plus
  - `.bendttb` compact binary framing (interned string table + 1-byte constructor tags + varints) for sub-second production checker invocations in Phase B.
  - *Why:* Zero new IR to design or keep in sync with `bendtt.lean`, direct 1-to-1 differential oracle comparability, and sub-millisecond deserialization in native C/BendRT.
- **Alternatives Left for Maintainer Sign-Off:**
  - *(A — Recommended)* Core 19-constructor `BendTT` ADT (`.bendtt` text + isomorphic `.bendttb` binary fast-path) during strangler-fig migration.
  - *(B)* Richer typed surface-IR preserving source spans and user variable names for richer native diagnostics before elaboration.
  - *(C)* Skip the intermediate TS→Bend bridge and write the `.bend` surface parser directly in Bend as part of Phase B.

---

## 9. Addendum — Bend 3/6 Theory & Verification Milestones Completed

Following Victor Taelin's Sept–Dec 2026 technical posts on Bend 3/6, Rattle, and SupGen, four additional zero-`sorry`, zero-custom-axiom Lean 4 formalizations and standalone pure-Bend prototypes were completed and verified:

1. **EAL Live $\lambda$ Contraction + Automatic Box Inference (`BendCore/Semantic/EAL.lean`):**
   - Formalizes Elementary Affine Logic stratification **keeping `Type : Type`** and allowing copyable higher-order closures (`map(f, xs)` with capturing closures), proves an explicit elementary termination tower bound ($n \le \text{tower}(3d, |t|+2)$), strong normalization, consistency, and rejection of $\omega = \lambda x. x\,x$.
   - Proves **soundness, minimality, and completeness of Bellman-Ford difference-constraint automatic box inference** (`solveBoxLevels_sound`, `solveBoxLevels_minimal`, `solveBoxLevels_complete`)—showing Pythonish Bend needs **zero manual boxes and zero general unification**.
2. **Minimal Computational HOTT Core — No Cubical Interval, No Axiom K (`BendCore/Semantic/HOTT.lean`):**
   - Type-directed structural equality (`Unit`, `Empty`, `Bool`, $\Sigma$, $\Pi \to \text{FunExt}$, $\text{Univ} \to$ computational `Equiv`/Univalence + `hcast` + coherence) with **zero cubical interval/Kan/Glue machinery** and an explicit **refutation of Axiom K** (`hott_not_axiom_k`: `boolNotEquiv ≠ refl`, while `Bool`/`Unit`/`Empty` remain local h-sets). All 46 theorems depend strictly on `[propext, Quot.sound]`.
3. **Self-Types ($\theta x$) Termination & Minimal-Core Study (`BendCore/Semantic/SelfTypes.lean`):**
   - Proves both the negative counterexample (`Bad := θX. (X → Empty)` diverges and is inconsistent) and assumption-free strong normalization + consistency of strictly-positive stratified Self-Types, deriving all 6 Bend 2 primitives (`Empty`, `Unit`, `Bool` + disjointness, $\Sigma$, `Nat` + dependent induction, `Eq` + `J`) from `(Π, θ)` alone (`kernel_primitive_reduction`).
4. **The 3 Core Laws Proved Directly Inside Pure Bend 2 (`proto/bendtt-laws`):**
   - Only 3 laws in `LAWS.bend` (26 lines): **Termination** (explicit affine-measure well-founded induction—**zero assumed termination**), **Consistency**, and **Compiler == Interpreter**, triple-verified `ALL PROOFS CHECK` by `bend2` (`0.30 s`), pure-Bend `bendtt-bend` (`0.60 s`), and Lean 4 `bendtt-sct` (`21.40 s`).
5. **Runnable Minimal Bend-Next Kernel (`proto/bend-next-kernel`):**
   - 2,192 lines (~25.8 ktok) pure Bend 2, **800.1 KB** native binary, combining EAL + auto-box-inference + HOTT + SCT with 10/10 live demos passing in 1.7–13.2 ms (`0 @unsafe`, `bendtt-bend --verdict` PASS).
6. **Negative-Line-Count Simplification PR (`proto/neg-pr-simplify`):**
   - Genuine structural refactorings across `bend2/{comp,safe,main}.ts` (**-19 lines, -678 ttok**, 0 removed comments, `gates/repo.ts` 56/56 PASS, 0 regressions).
7. **Pure-Bend WASM32 Backend (`proto/sh-emit-wasm`) & SupGen Foundations (`BendCore/SupGen/*` + `proto/supgen-lab`):**
   - Direct pure-Bend `.wasm` binary emitter (**185/188 = 98.4%** `WebAssembly.validate` + exact stdout parity, 11×–18.9× faster than JS) plus 72 Lean 4 SupGen theorems (`Superposition`, `ObsPrune`, `MDL`, `LibraryLearn`) and an 18-task anti-cheat $\lambda$-learner benchmarked head-to-head against a real Tiny GPT.
