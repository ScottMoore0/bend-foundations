# BendCore Foundations (Lean 4)

Modular, zero-`sorry`, zero-extra-axiom Lean 4 foundational libraries (`v4.34.0`, `Std` only — no Mathlib) supporting formal verification and next-generation design work for Bend, isolated cleanly in `foundations/` with zero modifications to upstream `bendlang/bend` files.

> **Draft Roadmap RFC:** See [`RFC-0001-bend-next-DRAFT.md`](./RFC-0001-bend-next-DRAFT.md) for the draft phased proposal and open architectural sign-off questions.

## Quick Verification (2 minutes)

Prerequisites: Lean `v4.34.0` (`elan`), Python 3 (`ttok` optional for token-cap bundling), and `bun` (for the fuzzer / local gate).

```bash
cd foundations

# 1. Build all modules + native kernels (bendtt-core, bendtt-sct)
lake build BendCore bendtt-core bendtt-sct

# 2. Mechanically audit all 82 core theorems (strictly [propext, Classical.choice, Quot.sound])
lake env lean BendCore/AxiomAudit.lean

# 3. Run kernel & executable regression tests
lake env lean BendCore/Align/Tests.lean
lake env lean BendCore/Step4Tests.lean

# 4. Run SCT kernel gate (13/13) and calculus fuzzer (50,000 random terms)
bun scripts/gate_local.ts --tier 0-sct --bin .lake/build/bin/bendtt-sct
bun scripts/fuzz_calculus.ts

# 5. Verify upstream single-file distillation stays under the 64,000 ttok cap
python3 scripts/bundle.py --distill --verify-lean
```

## Issue & Bottleneck → Verified Lean 4 Theorem Map

| Bend Issue / Bottleneck | Lean 4 Module | Key Verified Theorems |
| :--- | :--- | :--- |
| Modular kernel & parameterized termination/resources | `BendCore/Resource.lean`, `BendCore/Termination/Interface.lean`, `BendCore/Proof/Assembly.lean` | `book_checkWith_sound`, `TerminationPolicy.consistent`, `TerminationPolicy.adequate` |
| Mutual recursion & non-left-to-right descent (`#770`) | `BendCore/Termination/SCT.lean`, `BendCore/Proof/Ramsey.lean`, `BendCore/Proof/SCTGraph.lean`, `BendCore/Proof/SCT.lean` | `Ramsey.infinite_ramsey`, `SCT.sctLt_wf`, `SCT.sct_halts`, `SCT.checkBook_sound`, `SCT.consistent`, `SCT.adequate` (`bendtt-sct`: 0 false rejects across 1,903 upstream tests) |
| Sound `η`-conversion (surface vs. core) | `BendCore/Align/Eta.lean` | `typed_eta_expand`, `eval_eta_app`, `uses_etaExpand_body`, `convEta_sound` |
| Safe user-defined opaque handles (`#825`) | `BendCore/Align/Handles.lean` | `handle_distinct_rigid`, `handle_not_unit_opaque`, `handle_type_not_data`, `installHandles_sct_consistent`, `installHandles_sct_adequate` |
| Bit-exact `U32`/`U64`/`F32`/`F64` & Canonical-NaN cross-lane determinism (`#872`, `#1017`, `#1027`, `#1120`, `#779`) | `BendCore/Align/Primitives.lean` | `canonF32_lane_agree`, `canonF64_lane_agree`, `CanonF32.ofBits_lane_term_eq` |
| Verified ADT/match/handle elaboration (`safe.ts` trust gap) | `BendCore/Align/Elaborate.lean` | `elab_match_pars`, `elabBook_sct_consistent`, `elabBook_sct_adequate` |
| Pattern-match flattening soundness & affinity (`match_flatten`) | `BendCore/Align/MatchFlatten.lean` | `match_flatten_terminates`, `match_flatten_sound`, `match_flatten_affine` |
| Copyable closures (`map(f, xs)`) without Curry/Girard paradox | `BendCore/Semantic/Model.lean`, `BendCore/Semantic/CopyClosure.lean` | `bigOmega_not_terminating` (0 axioms), `fundamental_logical_relation`, `stratified_strong_normalization`, `copyClos_data`, `applyClos_pars`, `copyClos_dup_eval`, `mapClosTerm_pars` |
| Exponential checker blowups on nested `let`s (`#993`) | `BendCore/Semantic/NbE.lean` | `nbeNorm_sound`, `nbeConv_sound`, `expandedTreeSize_exp` ($\ge 2^n$) vs. `letChain_nbe_linear` ($4n+3$ steps) & `letChain_nbe_succeeds` ($n+3$ fuel) |
| Extensionality (`FunExt`) & automatic closed UIP | `BendCore/Semantic/Extensionality.lean` | `closed_uip`, `sct_closed_uip`, `pureData_conv_iff`, `conv_obsEq`, `obsEq_funExt`, `obsEq_lab_disjoint`, `obsEq_empty_ne_unit` |
| Flat stackless `BendRT` Tail/Cut/Fork simulation (`BendRT/main.typ`) | `BendCore/Runtime/Machine.lean` | `machine_simulates_eval`, `evalExpr_pars`, `fork_join_deterministic` |
| Perceus-style share/borrow & redirect refcount safety | `BendCore/Runtime/Ownership.lean` | `no_use_after_free`, `no_double_free`, `zero_leak_on_empty_env`, `alloc`/`dup`/`drop`/`redirect_preserves_inv` |
| 128×128 lock-free Task Cube & release/acquire atomics (`#2078`) | `BendCore/Runtime/TaskCube.lean` | `laneId_linear_inj`, `page_alloc_disjoint`, `join_dispatch_exact`, `join_release_acquire_visibility` (0 axioms), `ring_push_pop_safe`, `copyClos_satisfies_gpu_contract` |
| Work-span parallelism & balanced vs. skewed fork contract | `BendCore/Runtime/Cost.lean` | `exprCost_span_le_work`, `brent_scheduling_bound`, `balancedForkTree_cost`, `skewedForkTree_cost`, `skewed_parallelism_lt_two` |
| JS CPS heap trampoline stack-safety (`#798`) | `BendCore/Runtime/JsCps.lean` | `cps_trampoline_equiv`, `cps_host_stack_O1`, `nontailSum_deep_separation` |
| Native C library export FFI lifecycle & heap conservation (`#813`) | `BendCore/Runtime/NativeLib.lean` | `native_export_balanced`, `native_export_idempotent_state`, `bendFree_preserves_inv`, `bendFree_no_double_teardown`, `ffiBorrow_safe` |

## Architecture Overview

- **Step 1 — Modular `BendCore`:** Splits upstream `bend2/bendtt.lean` into a shallow, fast-recompiling module DAG with parameterized `ResourceAlgebra` (`Quan` + `GradedQuan`) and `TerminationPolicy`. Single-file distillation via `scripts/bundle.py --distill` compiles cleanly under Lean 4 at **58,450 / 64,000 `ttok`**.
- **Step 2 — Size-Change Termination (`SCT`):** Zero-Mathlib infinite Ramsey theorem + certified SCT call-graph closure plugged directly into `TerminationPolicy` and `Book.checkWith`, compiled to standalone native binary `bendtt-sct`.
- **Step 3 — Core–Surface Alignment (`Align/*`):** Sound `η`-conversion, affine opaque handle modules, canonical-NaN bit-exact numeric primitives, verified ADT/match elaboration, and `match_flatten` semantic/affinity/termination proofs.
- **Step 4 — Semantics & Runtime (`Semantic/*`, `Runtime/*`):**
  - *Track 4A:* Stratified graded logical relations, `Data`-backed copyable closures, closure-based NbE conversion, and observational equality with `FunExt` + automatic closed UIP.
  - *Track 4B:* Verified flat stackless `BendRT` worklist simulation, exact reference-count conservation with redirects, 128×128 Task Cube release/acquire atomic safety (connected back to Track 4A via `GpuOwnershipContract`), Blelloch work-span cost semantics, JS CPS trampoline O(1) stack equivalence (`#798`), and native C FFI lifecycle soundness (`#813`).

## Isolated Prototype Branches (Cherry-Pickable Off `main`)

Each engineering prototype lives on its own isolated branch off upstream `main` (`6dda2093`) so individual pieces can be evaluated or cherry-picked independently without touching unrelated code:

| Branch | Scope | Verified Results |
| :--- | :--- | :--- |
| [`proto/self-host`](https://github.com/ScottMoore0/bend-foundations/tree/proto/self-host) | Complete 17-module pure Bend 2 self-hosted compiler (`--ast`, `--flatten`, `--check`, `--emit-bendtt`, `--to-js`, `--to-c`; **0 edits** to `bend2/*`, 0 `@unsafe`) | **Three bit-identical self-hosting fixed points:** Native C Stage 2 == Stage 3 (`28,345,528 B`, `sha256=2da3af1d...`), `.bendtt` Stage 1 == Stage 2 (`24,408,819 B`, verified `ALL PROOFS CHECK` by pure-Bend `bendtt-bend` with 0 TS/Bun/Lean!), and JS fixed point (`2,637,517 B`, `sha256=d540f954...`). Corpus parity: **1,904/1,904 (100%)** flatten & typecheck (2.20× faster), **1,331/1,331 (100%)** `.bendtt` Lean `bendtt-sct` pass (4.05× faster on `base.bend`), **312/312 (100%)** JS runtime, **360/360 (100%)** C runtime. |
| [`proto/bendtt-bend`](https://github.com/ScottMoore0/bend-foundations/tree/proto/bendtt-bend) | Standalone pure Bend 2 drop-in `BENDTT` kernel (`.bendtt` UTF-8 parser + BendTT checker + `#993` memoized conv + per-SCC SCT + multi-core parallel def checking; **0 edits** to `bend2/*`, 0 `@unsafe`) | **731 KB** binary (vs. Lean 4's 5.3 MB). **100% self-verified** (all 6 modules, 838 defs, 2.15 MB `.bendtt`, 0 OOS defs) in **477 ms** vs. Lean 4's **127.7 s** (**267.7× faster**). **1,371/1,371** core-scope upstream `.bendtt` books (**0 disagreements**, faster than Lean 4 suite-wide); **5.94×** multi-core scaling on heavy conversion; `gates/safe_node.ts` PASS. |
| [`proto/f32-compute-1017`](https://github.com/ScottMoore0/bend-foundations/tree/proto/f32-compute-1017) | Bit-exact IEEE-754 binary32 RNE `F32` definitions in `bend2/base.bend` (`#1017`; **0 edits** to `bend.ts`/`comp.ts`/`safe.ts`/`main.ts`/`bendtt.lean`, 0 `@unsafe`) | `gates/repo.ts` **56/56 PASS**; **21** F32 ops filled (`add`, `sub`, `mul`, `div`, `mod`, `sqrt`, `floor`, `ceil`, `trunc`, `neg`, `abs`, `bits`, 6 comparisons, `U32.to_f32`, `F32.to_u32`, `F32.from_nat`); **533,887** non-intrinsic differential op checks vs. `clang-19` hardware `float` with **0 mismatches**; `tests/check/f32_compute.bend` & `base.bend` pass Lean 4 `bendtt-sct --verdict` (`ALL PROOFS CHECK`). |
| [`proto/canon-nan-872`](https://github.com/ScottMoore0/bend-foundations/tree/proto/canon-nan-872) | Boundary-only + static-fold/table-row `F32` Canonical-NaN (`0x7fc00000`, `#872`) in `bend2/comp.ts` (`65,972 / 66,000 ttok`) | `gates/repo.ts` **56/56 PASS**; **540/540** adversarial static + dynamic NaN/subnormal/table/bit-inspect fuzzer cases PASS **C == JS** (0 mismatches) + 5/5 `tests/compile/f32_*.bend`; 0 lines added to arithmetic hot loops. |
| [`proto/js-cps-798`](https://github.com/ScottMoore0/bend-foundations/tree/proto/js-cps-798) | JS CPS heap continuation trampoline for deep non-tail recursion (`#798`) in `bend2/comp.ts` (`65,934 / 66,000 ttok`) | `gates/repo.ts` **56/56 PASS**; 250k depth outputs `500000` in **88.7 ms** matching C (baseline overflows stack); **144/144** `tests/compile/*.bend` + **9/9** adversarial deep-CPS tests (up to 250k) pass **C == JS**. |
| [`proto/native-lib-813`](https://github.com/ScottMoore0/bend-foundations/tree/proto/native-lib-813) | Native C library export (`.so`/`.dylib`/`.a` + `.h` header, `#813`) in `bend2/comp.ts` & `bend2/main.ts` | `gates/repo.ts` **56/56 PASS**; verified linking external `clang-19` C caller against both `.so` and `.a`; **80,000** adversarial FFI calls under full `ASan + UBSan + LSan` pass with **0 errors, 0 UB, 0 leaks**. |
| [`proto/separate-c`](https://github.com/ScottMoore0/bend-foundations/tree/proto/separate-c) | Separate incremental C compilation (`ccache` + `clang-19` + `ld.lld` + SHA-256 object cache) in `bend2/main.ts` (`14,967 / 16,000 ttok`) | `gates/repo.ts` **56/56 PASS**; `mandelbrot` warm rebuild **0.24 s** vs. **0.54 s** monolithic (**2.3× faster**), identical runtime output. |
