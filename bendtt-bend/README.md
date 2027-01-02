# `bendtt-bend` — Standalone Native Bend-in-Bend Core Checker (Phase B)

A standalone, **100% pure Bend 2**, **100% self-verified** drop-in replacement for Lean 4's `bendtt` / `bendtt-sct` kernel — implementing the `.bendtt` UTF-8 text parser, `.bendttb` v2 binary decoder, 19-constructor BendTT bidirectional type checker, `#993` memoized conversion engine, per-SCC Lee-Jones-Ben-Amram Size-Change Termination (`SCT`) validator, and multi-core parallel def checking via Bend 2 parallel lets. Compiles via BendRT to a **~731 KB native binary** (vs. Lean 4's **5.3 MB**), with **0 edits to upstream `bend2/*`** and **0 `@unsafe`**.

## Architecture

| File | Role |
|---|---|
| [Syntax.bend](./Syntax.bend) | 19-constructor `Term` ADT, O(1) 12-bit `BookTrie` lookup, lazy short-circuiting `term_eq`, O(1) `term_shift(delta==0)` DAG sharing, on-demand `ctx_zeta`, and `.bendttb` v2 RPN binary decoder |
| [Parser.bend](./Parser.bend) | Pure Bend 2 streaming UTF-8 `.bendtt` text parser (1-to-1 with `BendCore/Parser.lean`), single tail-recursive CEK parser + O(1) 12-bit FNV-1a `NameTrie` interner (zero `String` allocations on hot path, `"In <def>:\n..."` diagnostics on failure) |
| [Eval.bend](./Eval.bend) | Single tail-recursive CEK evaluator (`wnf`/`run`/`fire`/`val`), sound proven-pair memoized conversion (`#993`), `qge`, `fits`, and rigid-first passes |
| [SCT.bend](./SCT.bend) | O(N) affine case-tree check, CEK `Pat.cmp` (mirroring `LexGuard.lean`), exact 2-pass O(E) `U32Set` cyclic-core filter, exact per-SCC decomposition (`check_edges_scc`), and certified transitive-closure SCT validator (supports mutual recursion, non-left-to-right descent `#770`, and arg permutations) |
| [Checker.bend](./Checker.bend) | Unified tail-recursive bidirectional type checker (`infer` / `check`) + `Book.checkWith(SCT)` validator with deterministic balanced multi-core parallel def checking (`check_defs_par` for books `>= 128` defs, depth-capped at `2`/`3` = 4/8 tasks, striped load balancing, per-lane `book_local` top-trie clone to eliminate shared `+bk` atomic refcount contention, and min-index deterministic error merge) |
| [Main.bend](./Main.bend) | Drop-in `BENDTT` CLI (`bendtt-bend <file.bendtt|file.bendttb>`) auto-detecting text vs. `"BTTB"` binary, printing `ALL PROOFS CHECK` (exit 0) or `SOME PROOFS FAIL\nIn <def>:\n...` (exit 1) |
| [LAWS.bend](./LAWS.bend) | Pure specification of **25 intrinsic kernel invariants** (0 proof bodies) over production `Syntax`, `Eval`, `SCT`, and `Checker` definitions |
| [PROOF.bend](./PROOF.bend) | Constructive proofs of all 25 laws in `LAWS.bend` (0 `@unsafe`, 0 `?TODO`, 0 axioms), triple-verified by `bend2`, `bendtt-bend` itself, and Lean 4 `bendtt-sct` |
| [encode.ts](./encode.ts) | Optional iterative `.bendtt -> .bendttb` v2 binary wire encoder |
| [oracle.ts](./oracle.ts) | 3-way differential oracle & speed benchmark (`bend.ts`/`safe.ts` <-> Lean 4 `bendtt-sct` <-> native `bendtt-bend`, supporting `--raw` direct `.bendtt` mode) |

## Build & Drop-In Usage

```bash
# Typecheck all 6 pure Bend 2 modules
bun bend2/main.ts bendtt-bend/Main.bend --check-only

# Compile to standalone ~731 KB native binary
CC=clang-19 bun bend2/main.ts bendtt-bend/Main.bend -o /dev/shm/bendtt-bend

# Self-verify all 6 modules of bendtt-bend using bendtt-bend itself!
BENDTT=/dev/shm/bendtt-bend bun bend2/main.ts bendtt-bend/Main.bend --verdict

# Drop-in replacement for upstream --verdict and gates/safe.ts (zero Bun/TS glue!)
BENDTT=/dev/shm/bendtt-bend bun bend2/main.ts tests/base/list_kit.bend --verdict

# Direct standalone verification of any .bendtt file
/dev/shm/bendtt-bend path/to/file.bendtt
```

## 100% Self-Verification (`--verdict`, 0 Out-of-Scope Defs)

Every single module of `bendtt-bend` (all 6 modules, 0 `@unsafe`, 0 out-of-scope defs in `bend2/safe.ts`) elaborates cleanly to BendTT and passes `ALL PROOFS CHECK` when checked by `bendtt-bend` itself AND independently by Lean 4 `bendtt-sct`:

| Module | Kernel Defs | `.bendtt` Size | `bendtt-bend` (par) | `bendtt-bend` (`--threads 1`) | Lean 4 `bendtt-sct` | Speedup vs. Lean 4 |
|---|---:|---:|---:|---:|---:|---:|
| `bendtt-bend/Syntax.bend` | 245 | 286 KB | **74 ms** | 93 ms | 773 ms | **10.4×** |
| `bendtt-bend/Parser.bend` | 460 | 936 KB | **213 ms** | 258 ms | 9,562 ms | **44.9×** |
| `bendtt-bend/Eval.bend` | 347 | 738 KB | **144 ms** | 191 ms | 7,383 ms | **51.3×** |
| `bendtt-bend/SCT.bend` | 421 | 774 KB | **168 ms** | 213 ms | 8,409 ms | **50.1×** |
| `bendtt-bend/Checker.bend` | 625 | 1.50 MB | **322 ms** | 386 ms | 66,777 ms | **207.4×** |
| `bendtt-bend/Main.bend` (all 6) | 838 | 2.15 MB | **477 ms** | 700 ms | 127,686 ms* | **267.7×*** |
| `self-host/Main.bend` (ref) | 507 | 1.53 MB | **243 ms** | 336 ms | 16,828 ms | **69.2×** |

*\*Lean 4 `Main.bend` time measured on pre-SCC/par `Main.bend` (798 defs, 1.83 MB); end-to-end `BENDTT=/dev/shm/bendtt-bend bun bend2/main.ts bendtt-bend/Main.bend --verdict` completes in **1.70 s**.*

## Verified Results (Raw `.bendtt` Direct — Zero Pre-Encoding)

- **Pure Bend 2 check:** `ALL PROOFS CHECK` across all 6 modules (0 `@unsafe`, 0 edits to upstream `bend2/*` or any upstream file).
- **Binary size:** **731 KB** (`bendtt-bend`) vs. **5.3 MB** (Lean 4 `bendtt-sct`) — **7.4× smaller**.
- **Deterministic parallel error order:** Verified on 300-def multi-error books (`par`, `--threads 1`, and Lean 4 all report the exact first failing def in book order).
- **Tier 0-SCT (13/13 raw `.bendtt`):** **13/13** exact agreement with Lean 4 `bendtt-sct` (Girard dead/live, Curry paradox, Ackermann, mutual `even`/`odd`, `#770` right-arg descent, arg-swap descent, rejecting mutual/swap loops) — **23.7 ms** vs. Lean 4's **44.7 ms** (**1.89× faster**).
- **Tier 1 (Full 1,903-file Upstream Test Suite, raw `.bendtt` direct):**
  - **1,371 / 1,371** core-scope `.bendtt` books verified with **0 disagreements**, **0 errors**, **0 timeouts** (532 non-core/negative/IO-foreign tests skipped by `safe.ts`).
  - **Apples-to-apples suite-wide speed:** **133.33 ms/book** (sum 182.80 s, wall 101.64 s) vs. Lean 4 `bendtt-sct` **134.01 ms/book** (sum 183.73 s) — **1.01× faster than Lean 4** and **1.50× faster** than sequential pre-SCC `bendtt-bend` (199.70 ms/book, wall 154.51 s).
- **Headline Stress Benchmarks (raw `.bendtt` direct vs. Lean 4 `bendtt-sct`):**
  - `tests/gfx/window_command_keys.bend` (11 MB `.bendtt`): **2.41 s** vs. **11.50 s** (**4.78× faster**).
  - `tests/check/conversion_shared_cells_three_way.bend` (`#993` shared-cell DAG): **7.53 s** vs. **9.48 s** (**1.26× faster**).
  - 8-copy heavy conversion scaling (`conv_8x`, 272 defs): **10.85 s** (8-task parallel) vs. **64.46 s** (`--threads 1`, **5.94× multi-core speedup**).
  - Drop-in `BENDTT=/dev/shm/bendtt-bend bun gates/safe_node.ts`: **PASS** (`exit 0`).

## Intrinsic Kernel Laws & Constructive Proofs (`LAWS.bend` + `PROOF.bend`)

Following Bend 2's `LAWS.bend` / `PROOF.bend` separation, [LAWS.bend](./LAWS.bend) states **25 intrinsic kernel invariants** directly over production `bendtt-bend` definitions (0 proof bodies; standalone `--check-only` reports `25 TODOs`), and [PROOF.bend](./PROOF.bend) proves all 25 constructively with **0 `@unsafe`**, **0 `?TODO`**, and **0 axioms**:

- **Quantity, subtyping & conversion (`Syntax.bend`, `Eval.bend` — 8 laws):** `q_eq_refl_sym`, `q_eq_sound`, `q_fld_assoc`, `q_lin_idem_live`, `qmin_unit_zero`, `qge_leaf_bounds`, `fits_enu_refl`, `fits_enu_trans`.
- **Term, substitution, equality & trie invariants (`Syntax.bend`, `SCT.bend` — 7 laws):** `term_shift_zero` (both O(1) `term_shift` fast path and full 19-constructor `term_shift_go` identity), `u32_list_eq_refl_sym`, `eq_step_atom_refl`, `book_get_empty`, `book_get_singleton`, `us_has_empty`, `us_has_after_add` (for arbitrary `U32Set`).
- **SCT call-matrix & lexicographic algebra (`SCT.bend` — 7 laws):** `rel_comp_laws`, `rel_join_laws`, `ord_then_laws`, `edge_eq_refl_sym`, `edge_comp_endpoints`, `edge_is_idem_self_loop`, `all_idem_safe_sound`.
- **Deterministic parallel merge (`Checker.bend` — 3 laws):** `par_merge_units`, `par_merge_assoc`, `par_merge_min_err` (order-independent min-index first-error preservation across parallel lanes).

```bash
# 1. Bend 2 frontend typecheck (0.37 s)
bun bend2/main.ts bendtt-bend/PROOF.bend --check-only

# 2. Self-verified by bendtt-bend itself (1.19 s end-to-end; 0.41 s standalone kernel on 724 defs / 1.6 MB .bendtt)
BENDTT=/dev/shm/bendtt-bend bun bend2/main.ts bendtt-bend/PROOF.bend --verdict

# 3. Independently certified by Lean 4 bendtt-sct (91.09 s end-to-end)
BENDTT=<path-to-bendtt-sct> bun bend2/main.ts bendtt-bend/PROOF.bend --verdict
```
