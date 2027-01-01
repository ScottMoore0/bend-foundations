# `bendtt-bend` — Native Bend-in-Bend Core Checker (Phase B)

A standalone, 100% pure Bend 2 implementation of the BendTT core bidirectional type checker, evaluator, `#993` memoized conversion engine, and Lee-Jones-Ben-Amram Size-Change Termination (`SCT`) validator — compiled to a **~511 KB native binary** via BendRT, with **zero edits** to upstream `bend2/*` and **zero `@unsafe`**.

## Architecture

| File | Role |
|---|---|
| [Syntax.bend](./Syntax.bend) | 19-constructor `Term` ADT, O(1) 12-bit `BookTrie` lookup, lazy short-circuiting `term_eq`, O(1) `term_shift(delta==0)` DAG sharing, on-demand `ctx_zeta`, and single-pass `.bendttb` v2 RPN binary decoder |
| [Eval.bend](./Eval.bend) | Single tail-recursive CEK evaluator (`wnf`/`run`/`fire`/`val`), sound proven-pair memoized conversion (`#993`), `qge`, `fits`, and rigid-first passes |
| [SCT.bend](./SCT.bend) | Affine case-tree check, CEK `Pat.cmp` (mirroring `LexGuard.lean`), exact cycle-preserving acyclic edge pruning, and certified transitive-closure SCT check (supports mutual recursion, non-left-to-right descent `#770`, and argument permutations) |
| [Checker.bend](./Checker.bend) | Unified tail-recursive bidirectional type checker (`infer` / `check`) + `Book.checkWith(SCT)` validator |
| [Main.bend](./Main.bend) | Native CLI (`bendtt-bend <file.bendttb>`) printing `ALL PROOFS CHECK` (exit 0) or `SOME PROOFS FAIL` (exit 1) |
| [encode.ts](./encode.ts) | Iterative `.bendtt -> .bendttb` v2 binary wire encoder (4-byte LE `u32` + post-order RPN) |
| [oracle.ts](./oracle.ts) | 3-way differential oracle & speed benchmark (`bend.ts`/`safe.ts` <-> Lean 4 `bendtt-sct` <-> native `bendtt-bend`) |

## Build & Run

```bash
# Typecheck all 5 pure Bend 2 modules
bun bend2/main.ts bendtt-bend/Main.bend --check-only

# Compile to native binary (using clang-19 or default cc)
CC=clang-19 bun bend2/main.ts bendtt-bend/Main.bend -o /dev/shm/bendtt-bend

# Encode a .bendtt file and verify natively
bun bend2/main.ts tests/base/list_kit.bend -o /dev/shm/list_kit.bendtt
bun bendtt-bend/encode.ts /dev/shm/list_kit.bendtt /dev/shm/list_kit.bendttb
/dev/shm/bendtt-bend /dev/shm/list_kit.bendttb
```

## Verified Results

- **Pure Bend 2 check:** `ALL PROOFS CHECK` across all 5 modules (0 `@unsafe`, 0 edits to `bend2/*`, `gates/repo.ts` 56/56 PASS).
- **Tier 0-SCT (13/13):** **13/13** exact agreement with Lean 4 `bendtt-sct` (covering Girard dead/live, Curry paradox, Ackermann, mutual `even`/`odd`, `#770` right-arg descent, arg-swap descent, and rejecting mutual/swap non-termination); warm runtime **~1.1 ms/book** vs Lean 4's **~2.3 ms/book** (**~2.1x faster**, **511 KB** vs **5.5 MB** binary).
- **Tier 1 (Full 1,903-file Upstream Test Suite):** **1,371 / 1,371** core-scope `.bendtt` books verified with **0 disagreements** (`bend.ts` <-> Lean 4 `bendtt-sct` <-> native `bendtt-bend`), **0 encode errors**, **0 timeouts** (532 non-core/negative/IO-foreign tests skipped by `safe.ts`).
- **Stress Benchmarks vs Lean 4 `bendtt-sct`:**
  - `tests/check/conversion_shared_cells_three_way.bend` (`#993` shared-cell DAG): **3.94s** (`bendtt-bend`) vs **8.72s** (Lean 4 `bendtt-sct`) — **2.21x faster wall-clock**.
  - `tests/base/list_kit.bend`: **0.03s** (`bendtt-bend`) vs **0.04s** user (Lean 4 `bendtt-sct`).
