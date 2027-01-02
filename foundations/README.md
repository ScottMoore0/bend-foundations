# BendCore & SupGen Foundations (Lean 4)

Modular, zero-`sorry`, zero-extra-axiom Lean 4 foundational libraries (`v4.34.0`, `Std` only — no Mathlib) supporting formal verification, next-generation Bend 3/6 type theory (SCT, EAL live $\lambda$ contraction + automatic box inference, computational HOTT without Cubical/Axiom K, Self-Types), and SupGen symbolic $\lambda$-learning—isolated cleanly in `foundations/` with zero modifications to upstream `bendlang/bend` files.

> **Draft Roadmap RFC:** See [`RFC-0001-bend-next-DRAFT.md`](./RFC-0001-bend-next-DRAFT.md) for the phased proposal, open maintainer sign-off questions, and Bend 3/6 addendum.

## Quick Verification (2 minutes)

Prerequisites: Lean `v4.34.0` (`elan`), Python 3 (`ttok` optional for token-cap bundling), and `bun` (for the fuzzer / local gate).

```bash
cd foundations

# 1. Build all modules + native kernels (bendtt-core, bendtt-sct)
lake build BendCore bendtt-core bendtt-sct

# 2. Mechanically audit all 153 core theorems (strictly [propext, Classical.choice, Quot.sound])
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

## Issue & Research Bottleneck → Verified Lean 4 Theorem Map

| Bend / SupGen Bottleneck | Lean 4 Module | Key Verified Theorems |
| :--- | :--- | :--- |
| Modular kernel & parameterized termination/resources | `BendCore/Resource.lean`, `BendCore/Termination/Interface.lean`, `BendCore/Proof/Assembly.lean` | `book_checkWith_sound`, `TerminationPolicy.consistent`, `TerminationPolicy.adequate` |
| Mutual recursion & non-left-to-right descent (`#770`) | `BendCore/Termination/SCT.lean`, `BendCore/Proof/Ramsey.lean`, `BendCore/Proof/SCTGraph.lean`, `BendCore/Proof/SCT.lean` | `Ramsey.infinite_ramsey`, `SCT.sctLt_wf`, `SCT.sct_halts`, `SCT.checkBook_sound`, `SCT.consistent`, `SCT.adequate` (`bendtt-sct`: 0 false rejects across 1,903 upstream tests) |
| Sound `η`-conversion (surface vs. core) | `BendCore/Align/Eta.lean` | `typed_eta_expand`, `eval_eta_app`, `uses_etaExpand_body`, `convEta_sound` |
| Safe user-defined opaque handles (`#825`) | `BendCore/Align/Handles.lean` | `handle_distinct_rigid`, `handle_not_unit_opaque`, `handle_type_not_data`, `installHandles_sct_consistent`, `installHandles_sct_adequate` |
| Bit-exact `U32`/`U64`/`F32`/`F64` & Canonical-NaN cross-lane determinism (`#872`, `#1017`, `#1027`, `#1120`, `#779`) | `BendCore/Align/Primitives.lean` | `canonF32_lane_agree`, `canonF64_lane_agree`, `CanonF32.ofBits_lane_term_eq` |
| Verified ADT/match/handle elaboration (`safe.ts` trust gap) | `BendCore/Align/Elaborate.lean` | `elab_match_pars`, `elabBook_sct_consistent`, `elabBook_sct_adequate` |
| Pattern-match flattening soundness & affinity (`match_flatten`) | `BendCore/Align/MatchFlatten.lean` | `match_flatten_terminates`, `match_flatten_sound`, `match_flatten_affine` |
| **EAL Live $\lambda$ Contraction (`Type : Type`) + Verified Automatic Box Inference** | `BendCore/Semantic/EAL.lean` | `omega_untypable`, `eal_elementary_bound` ($n \le \text{tower}(3d, |t|+2)$), `eal_strong_normalization`, `eal_consistent`, `eal_map_typable`, `eal_capture_map_typable`, `solveBoxLevels_sound`, `solveBoxLevels_minimal`, `solveBoxLevels_complete`, `infer_map_succeeds`, `infer_omega_rejects` |
| **Minimal Computational HOTT Core (No Cubical Interval, No Axiom K)** | `BendCore/Semantic/HOTT.lean` | `hott_funext`, `hott_univalence_compute`, `ua_id`, `hott_coh`, `hott_ap`, `hott_not_axiom_k` (`boolNotEquiv ≠ refl`), `hott_refutes_axiom_k`, `hott_consistent`, `hott_bool_disjoint`, `hott_canonicity_bool` (strictly `[propext, Quot.sound]`) |
| **Self-Types ($\theta x$) Termination, Counterexample & Minimal Core** | `BendCore/Semantic/SelfTypes.lean` | `unguarded_self_loops` (0 axioms), `bad_rejected_by_positivity`, `stratified_self_terminates`, `stratified_self_consistent`, `sNatInd_typed`, `sTrue_ne_sFalse_typed`, `sEqJ_typed`, `kernel_primitive_reduction` (6 Bend 2 primitives → `(Π, θ)`) |
| Stratified `Data`-capturing copyable closures | `BendCore/Semantic/Model.lean`, `BendCore/Semantic/CopyClosure.lean` | `bigOmega_not_terminating` (0 axioms), `fundamental_logical_relation`, `stratified_strong_normalization`, `copyClos_data`, `applyClos_pars`, `mapClosTerm_pars` |
| Exponential checker blowups on nested `let`s (`#993`) | `BendCore/Semantic/NbE.lean` | `nbeNorm_sound`, `nbeConv_sound`, `expandedTreeSize_exp` ($\ge 2^n$) vs. `letChain_nbe_linear` ($4n+3$ steps) & `letChain_nbe_succeeds` ($n+3$ fuel) |
| 1D Observational Equality (`FunExt`) & closed UIP | `BendCore/Semantic/Extensionality.lean` | `closed_uip`, `sct_closed_uip`, `pureData_conv_iff`, `conv_obsEq`, `obsEq_funExt`, `obsEq_lab_disjoint`, `obsEq_empty_ne_unit` |
| Flat stackless `BendRT` Tail/Cut/Fork simulation (`BendRT/main.typ`) | `BendCore/Runtime/Machine.lean` | `machine_simulates_eval`, `evalExpr_pars`, `fork_join_deterministic` |
| Perceus-style share/borrow & redirect refcount safety | `BendCore/Runtime/Ownership.lean` | `no_use_after_free`, `no_double_free`, `zero_leak_on_empty_env`, `alloc`/`dup`/`drop`/`redirect_preserves_inv` |
| 128×128 lock-free Task Cube & release/acquire atomics (`#2078`) | `BendCore/Runtime/TaskCube.lean` | `laneId_linear_inj`, `page_alloc_disjoint`, `join_dispatch_exact`, `join_release_acquire_visibility` (0 axioms), `ring_push_pop_safe`, `copyClos_satisfies_gpu_contract` |
| Work-span parallelism & balanced vs. skewed fork contract | `BendCore/Runtime/Cost.lean` | `exprCost_span_le_work`, `brent_scheduling_bound`, `balancedForkTree_cost`, `skewedForkTree_cost`, `skewed_parallelism_lt_two` |
| JS CPS heap trampoline stack-safety (`#798`) | `BendCore/Runtime/JsCps.lean` | `cps_trampoline_equiv`, `cps_host_stack_O1`, `nontailSum_deep_separation` |
| Native C library export FFI lifecycle & heap conservation (`#813`) | `BendCore/Runtime/NativeLib.lean` | `native_export_balanced`, `native_export_idempotent_state`, `bendFree_preserves_inv`, `bendFree_no_double_teardown`, `ffiBorrow_safe` |
| **SupGen: Superposition Eval & Observational-Equivalence Pruning** | `BendCore/SupGen/Superposition.lean`, `BendCore/SupGen/ObsPrune.lean` | `sup_commute_sound`, `sup_annihilate_sound`, `supEval_project_commutes`, `sup_exponential_compression`, `obsEq_congruence`, `pruneBank_complete_min_size`, `anti_cheat_budget_bound` |
| **SupGen: Kraft Prefix Coding, MDL & Wake–Sleep Library Learning** | `BendCore/SupGen/MDL.lean`, `BendCore/SupGen/LibraryLearn.lean` | `decode_encode_roundtrip`, `encode_prefix_free`, `kraft_sum_le_one`, `eal_synthesis_total`, `mdl_prefers_general_law_any_table`, `abstract_preserves_semantics`, `abstract_strictly_reduces_mdl`, `sleep_round_monotone`, `antiUnify_sound` |

## Isolated Prototype Branches (Cherry-Pickable Off `main`)

Each engineering prototype lives on its own isolated branch off upstream `main` (`6dda2093`) so individual pieces can be evaluated or cherry-picked independently without touching unrelated code:

| Branch | Scope | Verified Results |
| :--- | :--- | :--- |
| [`proto/bendtt-laws`](https://github.com/ScottMoore0/bend-foundations/tree/proto/bendtt-laws) | **Taelin's exact 3 Core Laws** proved directly inside pure Bend 2 (`LAWS.bend`: 26 lines / 3 laws only; **zero assumed termination**, `0` edits to `bend2/*`, `0 @unsafe`) | `law_1_termination` (explicit affine-measure well-founded induction), `law_2_consistency`, `law_3_compiler_agrees` — triple-verified **`ALL PROOFS CHECK`**: `bend2` (**0.30 s**), pure-Bend `bendtt-bend` (**0.60 s**), Lean 4 `bendtt-sct` (**21.40 s**). |
| [`proto/bend-next-kernel`](https://github.com/ScottMoore0/bend-foundations/tree/proto/bend-next-kernel) | Ultra-compact runnable Bend-Next kernel (**2,192 lines**, ~25.8 ktok, **800.1 KB** native binary; **EAL + auto-box-inference + HOTT + SCT**; `0` edits to `bend2/*`, `0 @unsafe`) | Passes `bend2 --check-only` & `bendtt-bend --verdict` (`ALL PROOFS CHECK`). **10/10** live `.bnx` demos in **1.7–13.2 ms**: box-free EAL `map` + capturing closure (`[11,12,13]`), Bellman-Ford positive-cycle rejection of $\omega$, HOTT `funext` + `boolNotEquiv` `hcast`, Axiom-K rejection, SCT mutual `is_even`/`is_odd` & `#770`. |
| [`proto/self-host`](https://github.com/ScottMoore0/bend-foundations/tree/proto/self-host) | Complete **22-module** pure Bend 2 single-binary self-verifying compiler (`--ast`, `--flatten`, `--check`, `--emit-bendtt`, `--verdict`, `--verdict --sct`, `--to-js`, `--to-c` + 30 `LAWS`/`PROOF` invariants; `0` edits to `bend2/*`, `0 @unsafe`) | Stage 2 binary (**8.37 MB**) is **smaller than `bend2` Stage 1 (8.71 MB)**; Stage 2 == Stage 3 C fixed point (`16.43 MB`, 0-byte diff) & JS fixed point; **in-process `--verdict` self-verifies all 22 modules** (0 TS/Bun/Lean). Corpus parity: **1,904/1,904** flatten & typecheck (2.20× faster), **1,331/1,331** `.bendtt` Lean pass (4.05× faster), **312/312** JS, **361/361** C (**22.4× faster** `gameoflife` / **7.47×** `mandelbrot` / **faster than `bend2`** on `queens`). |
| [`proto/bendtt-bend`](https://github.com/ScottMoore0/bend-foundations/tree/proto/bendtt-bend) | Standalone pure Bend 2 drop-in `BENDTT` kernel (`.bendtt` UTF-8 parser + checker + `#993` conv + per-SCC SCT + parallel def checking + **25 kernel `LAWS`/`PROOF` invariants**; `0` edits to `bend2/*`, `0 @unsafe`) | **731 KB** binary (vs. Lean 4's 5.3 MB). **100% self-verified** (all 6 modules, 838 defs) in **477 ms** vs. Lean 4's **127.7 s** (**267.7× faster**); `PROOF.bend` self-verifies in **0.41 s** vs. Lean 4's **91.09 s** (**222× faster**); **1,371/1,371** Tier 1 books (**0 disagreements**, faster than Lean 4 suite-wide); **5.94×** multi-core scaling. |
| [`proto/neg-pr-simplify`](https://github.com/ScottMoore0/bend-foundations/tree/proto/neg-pr-simplify) | Genuine **negative-line / negative-`ttok`** structural simplifications across `bend2/{comp,safe,main}.ts` (**0 comments removed**) | **`-19` lines, `-678 ttok`** (`comp.ts`: `-249`, `safe.ts`: `-408`, `main.ts`: `-21`); `gates/repo.ts` **56/56 PASS**, **153/153** compile (0 JS byte-diffs), **49/49** base, **293/293** check, **392/392** byte-identical `.bendtt`, `gates/safe_node.ts` **60/60**, `queens` **5.1% faster**. |
| [`proto/sh-emit-wasm`](https://github.com/ScottMoore0/bend-foundations/tree/proto/sh-emit-wasm) | Direct pure Bend 2 **WASM32 binary backend** (`--to-wasm`, zero external tools; `0` edits to `bend2/*`, `0 @unsafe`) | **185/188 (98.4%)** `WebAssembly.validate` + exact stdout parity (`tests/base/*`: **45/45 = 100%**, `tests/compile/*`: **140/143 = 97.9%**, 0 invalid WASM, 0 diffs); ~5.5 KB avg `.wasm`, **4×–5× faster emit**, **11×–18.9× faster run** than `bend2` JS. |
| [`proto/f32-compute-1017`](https://github.com/ScottMoore0/bend-foundations/tree/proto/f32-compute-1017) | Bit-exact IEEE-754 binary32 RNE `F32` definitions in `bend2/base.bend` (`#1017`; `0` edits to TS/Lean, `0 @unsafe`) | `gates/repo.ts` **56/56 PASS**; **21** F32 ops filled; **533,887** non-intrinsic differential op checks vs. `clang-19` hardware `float` (**0 mismatches**); `f32_compute.bend` & `base.bend` pass Lean 4 `bendtt-sct --verdict`. |
| [`proto/canon-nan-872`](https://github.com/ScottMoore0/bend-foundations/tree/proto/canon-nan-872) | Boundary + static-fold/table-row `F32` Canonical-NaN (`0x7fc00000`, `#872`) in `bend2/comp.ts` (`65,972 / 66,000 ttok`) | `gates/repo.ts` **56/56 PASS**; **540/540** adversarial static + dynamic NaN/subnormal/table/bit-inspect fuzzer cases PASS **C == JS** (0 mismatches) + 5/5 `tests/compile/f32_*.bend`; 0 hot-loop edits. |
| [`proto/js-cps-798`](https://github.com/ScottMoore0/bend-foundations/tree/proto/js-cps-798) | JS CPS heap continuation trampoline for deep non-tail recursion (`#798`) in `bend2/comp.ts` (`65,934 / 66,000 ttok`) | `gates/repo.ts` **56/56 PASS**; 250k depth outputs `500000` in **88.7 ms** matching C; **144/144** `tests/compile/*.bend` + **9/9** adversarial deep-CPS tests (up to 250k) PASS **C == JS**. |
| [`proto/native-lib-813`](https://github.com/ScottMoore0/bend-foundations/tree/proto/native-lib-813) | Native C library export (`.so`/`.dylib`/`.a` + `.h`, `#813`) with clean worker-pool & `munmap` teardown (`65,995 / 66k ttok`) | `gates/repo.ts` **56/56 PASS**; **100× init/call/free cycles** (10,000+ FFI calls with 4-thread forks) flat to the kB (`VmRSS=1920 kB`, `VmSize=28336 kB`, `Threads=1` at cycles 5/50/100); **0 ASan/UBSan/LSan errors**. |
| [`proto/separate-c`](https://github.com/ScottMoore0/bend-foundations/tree/proto/separate-c) | Separate incremental C compilation (`ccache` + `clang-19` + `ld.lld` + SHA-256 object cache) in `bend2/main.ts` (`14,967 / 16k ttok`) | `gates/repo.ts` **56/56 PASS**; `mandelbrot` warm rebuild **0.24 s** vs. **0.54 s** monolithic (**2.3× faster**), identical runtime output. |
| [`proto/supgen-lab`](https://github.com/ScottMoore0/bend-foundations/tree/proto/supgen-lab) | Non-cheating EAL + Superposition + ObsPrune + Wake–Sleep $\lambda$-learner (`ast_size ≤ 24`, `0` weights) + 18-task benchmark vs. real Tiny GPT (`0` edits to `bend2/*`) | **18/18** solved in **7.50 s** (87.0% ObsPrune, 656/656 superposed bit-exact, 0 ASan/UBSan errors); **Tasks 1–17 (2×–10× OOD):** SupGen **100.0%** (`636` MDL bits) vs. Tiny GPT **19.7%** (`854,902` bits INT8, **1,343×** smaller MDL); **Task 18 (noisy Markov):** honestly reports Tiny GPT `1.589 bpt` vs. pure-discrete SupGen `1.668 bpt`. |
