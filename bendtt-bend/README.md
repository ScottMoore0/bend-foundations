# `bendtt-bend` — Standalone Native Bend-in-Bend Core Checker (Phase B)

A standalone, **100% pure Bend 2** drop-in replacement for Lean 4's `bendtt` / `bendtt-sct` kernel — implementing the `.bendtt` UTF-8 text parser, `.bendttb` v2 binary decoder, 19-constructor BendTT bidirectional type checker, `#993` memoized conversion engine, and Lee-Jones-Ben-Amram Size-Change Termination (`SCT`) validator. Compiles via BendRT to a **~696 KB native binary** (vs. Lean 4's **5.5 MB**), with **0 edits to upstream `bend2/*`** and **0 `@unsafe`**.

## Architecture

| File | Role |
|---|---|
| [Syntax.bend](./Syntax.bend) | 19-constructor `Term` ADT, O(1) 12-bit `BookTrie` lookup, lazy short-circuiting `term_eq`, O(1) `term_shift(delta==0)` DAG sharing, on-demand `ctx_zeta`, and `.bendttb` v2 RPN binary decoder |
| [Parser.bend](./Parser.bend) | Pure Bend 2 streaming UTF-8 `.bendtt` text parser (1-to-1 with `BendCore/Parser.lean`), single tail-recursive CEK parser + O(1) 12-bit FNV-1a `NameTrie` interner (zero `String` allocations on hot path, `"In <def>:\n..."` diagnostics on failure) |
| [Eval.bend](./Eval.bend) | Single tail-recursive CEK evaluator (`wnf`/`run`/`fire`/`val`), sound proven-pair memoized conversion (`#993`), `qge`, `fits`, and rigid-first passes |
| [SCT.bend](./SCT.bend) | O(N) affine case-tree check, CEK `Pat.cmp` (mirroring `LexGuard.lean`), exact 2-pass O(E) `U32Set` cyclic-core filter, and certified transitive-closure SCT validator (supports mutual recursion, non-left-to-right descent `#770`, and arg permutations) |
| [Checker.bend](./Checker.bend) | Unified tail-recursive bidirectional type checker (`infer` / `check`) + `Book.checkWith(SCT)` validator |
| [Main.bend](./Main.bend) | Drop-in `BENDTT` CLI (`bendtt-bend <file.bendtt|file.bendttb>`) auto-detecting text vs. `"BTTB"` binary, printing `ALL PROOFS CHECK` (exit 0) or `SOME PROOFS FAIL\nIn <def>:\n...` (exit 1) |
| [encode.ts](./encode.ts) | Optional iterative `.bendtt -> .bendttb` v2 binary wire encoder |
| [oracle.ts](./oracle.ts) | 3-way differential oracle & speed benchmark (`bend.ts`/`safe.ts` <-> Lean 4 `bendtt-sct` <-> native `bendtt-bend`, supporting `--raw` direct `.bendtt` mode) |

## Build & Drop-In Usage

```bash
# Typecheck all 6 pure Bend 2 modules
bun bend2/main.ts bendtt-bend/Main.bend --check-only

# Compile to standalone ~696 KB native binary
CC=clang-19 bun bend2/main.ts bendtt-bend/Main.bend -o /dev/shm/bendtt-bend

# Drop-in replacement for upstream --verdict and gates/safe.ts (zero Bun/TS glue!)
BENDTT=/dev/shm/bendtt-bend bun bend2/main.ts tests/base/list_kit.bend --verdict

# Direct standalone verification of any .bendtt file
/dev/shm/bendtt-bend path/to/file.bendtt
```

## Verified Results (Raw `.bendtt` Direct — Zero Pre-Encoding)

- **Pure Bend 2 check:** `ALL PROOFS CHECK` across all 6 modules (0 `@unsafe`, 0 edits to upstream `bend2/*` or any upstream file).
- **Binary size:** **696 KB** (`bendtt-bend`) vs. **5.5 MB** (Lean 4 `bendtt-sct`) — **7.9× smaller**.
- **Tier 0-SCT (13/13 raw `.bendtt`):** **13/13** exact agreement with Lean 4 `bendtt-sct` (Girard dead/live, Curry paradox, Ackermann, mutual `even`/`odd`, `#770` right-arg descent, arg-swap descent, rejecting mutual/swap loops) — **18.1 ms** vs. Lean 4's **36.0 ms** (**1.99× faster**).
- **Tier 1 (Full 1,903-file Upstream Test Suite, raw `.bendtt` direct):**
  - **1,371 / 1,371** core-scope `.bendtt` books verified with **0 disagreements**, **0 errors**, **0 timeouts** (532 non-core/negative/IO-foreign tests skipped by `safe.ts`).
  - **Suite-wide mean speed:** **96.78 ms/book** (`bendtt-bend`, sum 132.69 s) vs. **109.62 ms/book** (Lean 4 `bendtt-sct`, sum 150.29 s) — **1.13× faster than Lean 4 across all 1,371 upstream books**.
- **Headline Stress Benchmarks (raw `.bendtt` direct vs. Lean 4 `bendtt-sct`):**
  - `tests/gfx/window_command_keys.bend` (11 MB `.bendtt`): **1.99 s** vs. **10.46 s** (**5.26× faster**).
  - `tests/check/conversion_shared_cells_three_way.bend` (`#993` shared-cell DAG): **4.99 s** vs. **8.72 s** (**1.75× faster**).
  - Drop-in `BENDTT=/dev/shm/bendtt-bend bun gates/safe_node.ts`: **PASS** (`ALL PROOFS CHECK`).
