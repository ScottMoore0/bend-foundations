# Bend-Next Kernel (`bend-next-kernel`)

A self-contained, runnable **pure Bend 2** kernel prototype unifying all three machine-checked Bend-Next pillars in a single native binary (~800 KB, **0 `@unsafe`**, passes both `bend2 --check-only` and `BENDTT=... --verdict` with `ALL PROOFS CHECK`):

1. **Elementary Affine Logic (EAL) with `Type : Type`, Live λ Contraction, and Bellman-Ford Automatic Box Inference** — zero manual box annotations, zero higher-order unification; infers minimal `Nat` box depths in polynomial time and rejects unstratifiable self-application (`ω = λx. x x`) via positive-cycle detection.
2. **Higher Observational Type Theory (HOTT) Structural Equality (`HOEq`) + Computational Univalence (`hcast`)** — zero cubical interval `I`, zero Kan/Glue, zero Axiom K; definitional `FunExt`, O(1) computational `hcast(ua(f, g, ...), x) ~> f(x)`, and explicit Axiom-K rejection (`boolNotEquiv ≠ refl` witnessed by `False ≠ True`).
3. **Size-Change Termination (SCT)** — Lee–Jones–Ben-Amram transitive closure supporting arbitrary mutual recursion (`is_even`/`is_odd`) and non-left-to-right descent (`#770`), while rejecting non-terminating cycles.

## Module Footprint & Lean 4 Spec Alignment

| File | Lines | Bytes | Est. ktok | Lean 4 / Formal Correspondence |
|---|---:|---:|---:|---|
| [`Syntax.bend`](Syntax.bend) | 808 | 38,077 | 9.52 | `.bnx` lexer, 2-pass mutual-rec CEK parser, unified De Bruijn `walk_var`, pretty-printer |
| [`EAL.bend`](EAL.bend) | 415 | 18,511 | 4.63 | `foundations/BendCore/Semantic/EAL.lean`: `DiffConstraint`, `solveBoxLevels`, `boxV`/`rankV`, `genAnnConstraints`, `ealCons`/`ealMap`, `omega_untypable` |
| [`Check.bend`](Check.bend) | 856 | 41,758 | 10.44 | `foundations/BendCore/Semantic/HOTT.lean` (`HOEq`, `hcast`, `hott_funext`, `hott_univalence_compute`, `hott_refutes_axiom_k`, `hott_bool_disjoint`) & `Termination/SCT.lean` (closure + idempotent strict-loop check) |
| [`Main.bend`](Main.bend) | 113 | 4,704 | 1.18 | CLI driver (`--verbose` / `-v`), EAL -> SCT -> HOTT -> `eval` pipeline |
| **Total** | **2,192** | **103,050** | **25.76** | **0 `@unsafe`**, native binary **800.1 KB** (819,288 bytes) |

## Build & Verify

```bash
# Type-check & mathematically verify the kernel itself (0 @unsafe)
bun bend2/main.ts bend-next-kernel/Main.bend --check-only
BENDTT=/dev/shm/bendtt-bend bun bend2/main.ts bend-next-kernel/Main.bend --verdict
# => ALL PROOFS CHECK

# Compile to native binary
CC=clang-19 bun bend2/main.ts bend-next-kernel/Main.bend -o /dev/shm/bnx-kernel

# Run any .bnx program (--verbose prints Bellman-Ford inferred EAL box levels)
/dev/shm/bnx-kernel --verbose bend-next-kernel/examples/01_eal_map_copy_closure.bnx
```

## Verified Benchmark Suite (10/10 Examples)

Measured end-to-end wall-clock runtime of the native `/dev/shm/bnx-kernel --verbose` binary (parse + EAL Bellman-Ford + SCT closure + HOTT check + evaluation):

| # | Example | Pillar(s) | Expected | Result | Key Output / Diagnostic | Time |
|---:|---|---|---|---|---|---:|
| 01 | [`01_eal_map_copy_closure.bnx`](examples/01_eal_map_copy_closure.bnx) | EAL | ACCEPT | **ACCEPT** | `map: param_boxes=[1, 0]`, `add_k: param_boxes=[1, 0]`; `EVAL: [11, 12, 13]` | 8.97 ms |
| 02 | [`02_eal_omega_reject.bnx`](examples/02_eal_omega_reject.bnx) | EAL | REJECT | **REJECT** | `REJECT [EAL]: positive cycle detected in difference constraints for 'omega' (edge v7 -> v3; unstratifiable self-application)` | 1.76 ms |
| 03 | [`03_hott_funext.bnx`](examples/03_hott_funext.bnx) | HOTT | ACCEPT | **ACCEPT** | `not_not_eq : Eq(Bool -> Bool, x => not(not(x)), x => x)` verified; `EVAL: True` | 2.85 ms |
| 04 | [`04_hott_univalence_not.bnx`](examples/04_hott_univalence_not.bnx) | HOTT | ACCEPT | **ACCEPT** | `boolNotEquiv : Eq(Univ, Bool, Bool)` verified; `EVAL: False`, `EVAL: True` | 3.23 ms |
| 05 | [`05_hott_bool_disjoint.bnx`](examples/05_hott_bool_disjoint.bnx) | HOTT | ACCEPT | **ACCEPT** | `HOEq(Bool, True, False) ~> Empty` definitionally | 1.82 ms |
| 06 | [`06_hott_axiom_k_reject.bnx`](examples/06_hott_axiom_k_reject.bnx) | HOTT | REJECT | **REJECT** | `REJECT [HOTT]: in 'bad_axiom_k': Axiom-K rejected: distinct universe paths (boolNotEquiv != refl; hcast(_, True) witnesses False != True)` | 3.17 ms |
| 07 | [`07_sct_mutual_even_odd.bnx`](examples/07_sct_mutual_even_odd.bnx) | SCT | ACCEPT | **ACCEPT** | Mutual `is_even`/`is_odd` verified; `EVAL: True`, `EVAL: False` | 2.46 ms |
| 08 | [`08_sct_770_right_descent.bnx`](examples/08_sct_770_right_descent.bnx) | SCT | ACCEPT | **ACCEPT** | Right-arg descent `add_right(acc, n)` verified (`#770`); `EVAL: 15` | 2.31 ms |
| 09 | [`09_sct_loop_reject.bnx`](examples/09_sct_loop_reject.bnx) | SCT | REJECT | **REJECT** | `REJECT [SCT]: non-terminating recursion cycle involving 'g' (idempotent self-loop lacks a strictly decreasing parameter)` | 1.81 ms |
| 10 | [`10_combined_eal_hott_sct.bnx`](examples/10_combined_eal_hott_sct.bnx) | All 3 | ACCEPT | **ACCEPT** | 8 defs (`map_bool`/`transport_all` `param_boxes=[1, 0]`, `is_even`/`is_odd`, `funext`, `boolNotEquiv`); `EVAL: [False, True, True]` | 13.24 ms |
