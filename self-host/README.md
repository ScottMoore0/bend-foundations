# `self-host` — Pure Bend 2 Frontend: Lexer, Parser, Loader, Resolver & Pattern-Match Flattener (Track C1, Passes 1 / 1.5 / 2)

A standalone, **100% pure Bend 2** frontend for `.bend` projects — mirroring `bend2/bend.ts` lines 250–360, 709–850, 968–1039, and 1557–2885 (lexer, CEK Pratt/recursive-descent surface parser, multi-file `import` loader, name resolver & desugarer, pattern-match flattener, and CEK NbE `LTerm` normalizer), compiled via BendRT to a **~1.13 MiB native binary** (`1,185,480` bytes), with **0 edits to upstream `bend2/*`** and **0 `@unsafe`**.

## Architecture

| File | Role |
|---|---|
| [Ast.bend](./Ast.bend) | Pure `Data` Surface AST covering all Bend 2 syntax (`import`, `type`, `law`, `def`, `@unsafe`, foreign fills, `match`/`case`, single/parallel/typed/array-write `Local`, `do`-notation, lambdas, Pratt infix ops, tuples, lists, arrays, literals, rewrites, equalities, holes) + Pass 1 declaration summary printer |
| [Lexer.bend](./Lexer.bend) | Single tail-recursive streaming UTF-8 byte scanner annotating every token with `(line, col, after_nl, glued)` — handles all Bend 2 keywords, operators, U32/Nat/F32 literals, dotted-name validation, char/string escapes (`\n`, `\t`, `\r`, `\0`, `\\`, `\'`, `\"`, `\u{...}`), and comments |
| [Parser.bend](./Parser.bend) | Leading `import` header parser + single tail-recursive CEK Pratt/recursive-descent parser with O(1) immutable-list backtracking and `ann_bad` rewind memoization (exact mirror of `bend2/bend.ts`'s `p.ann`) |
| [Core.bend](./Core.bend) | Exact pure `Data` Core `LTerm` AST (`CVar`, `CRef`, `CSub`, `CLet`, `CTyp`, `CQnt`, `CQua`, `CMin`, `CAll`, `CLam`, `CApp`, `CADT`, `CCtr`, `CLit*`, `CMat`, `CEfq`, `CEql`, `CRfl`, `CRwt`, `CHol`, `CAnn`, `CPatt`, `CBody`, `CBook`), O(log N) 32-bit binary radix `IntTrie` & FNV-1a `NameMap`, quantity algebra, and tail-recursive CEK alpha-normalized S-expr printer |
| [Flatten.bend](./Flatten.bend) | Pure fuel-indexed CEK port of `word_to_term`, `lit_step`, `body_sub`, `patt_mark`, `patt_term`, `match_flatten`, `body_flatten`, and unified CEK NbE normalizer (`term_higher` + `term_lower` with lazy `VSubThunk` substitution thunks) |
| [Resolve.bend](./Resolve.bend) | Pure fuel-indexed CEK port of scoped binder resolution, `parse_qual`/`parse_reso`/`parse_own`/`parse_fresh`, implicit `Quant` parameter filling (`parse_fill`), operator namespace patching (`parse_term_ns`), `do`-notation/literal/array/tuple/rewrite/law/type/def desugaring, and book lowering |
| [Loader.bend](./Loader.bend) | Pure `IO` CEK multi-file `import` loader matching `book_load`: POSIX path normalization & relative namespace computation, `import Base` + `import <path.bend> as <Alias>`, path/alias validation, cycle detection, and canonical path deduplication |
| [Main.bend](./Main.bend) | Native CLI supporting Pass 1 (`bend-parse [--ast] <file.bend>`) and Pass 1.5 + Pass 2 (`bend-parse --flatten [--base <base.bend>] <file.bend>`) |
| [oracle.ts](./oracle.ts) | Parallel 16-worker differential oracle comparing `bend2/bend.ts` vs. native `bend-parse` in both `--mode ast` and `--mode flatten` (full alpha-normalized core `LTerm` expression trees) across all 1,904 upstream `.bend` files |

## Build & Run

```bash
# Typecheck all 8 pure Bend 2 modules
bun bend2/main.ts self-host/Main.bend --check-only

# Compile to standalone ~1.13 MiB native binary
CC=clang-19 bun bend2/main.ts self-host/Main.bend -o /dev/shm/bend-parse

# Pass 1: surface AST declaration summary
/dev/shm/bend-parse --ast bend2/base.bend

# Pass 1.5 + Pass 2: multi-file load + resolve + desugar + match flatten + canonical core LTerm
/dev/shm/bend-parse --flatten --base bend2/base.bend tests/base/list_kit.bend

# Run full 1,904-file differential oracles against bend2/bend.ts
bun self-host/oracle.ts --mode ast --tier 1 --bin /dev/shm/bend-parse
bun self-host/oracle.ts --mode flatten --tier 1 --bin /dev/shm/bend-parse
```

## Verified Results

- **Pure Bend 2 check + proven Lean 4 kernel (`--verdict`):** `ALL PROOFS CHECK` across all 8 modules (0 `@unsafe`, 0 edits to upstream `bend2/*`).
- **Pass 1 Surface AST Oracle (`--mode ast --tier 1`, 1,904 files):**
  - **1,690 / 1,690 (100.00%)** exact declaration-level AST match across all **14,148** top-level declarations (`0` failures on valid files, `0` mismatches; `111` rejected at syntax level by both, `103` rejected at semantic/import level by `bend2/bend.ts`).
- **Pass 1.5 + Pass 2 Full Core `LTerm` Expression-Tree Oracle (`--mode flatten --tier 1`, 1,904 files):**
  - **1,690 / 1,690 (100.00%)** exact character-for-character alpha-normalized core `LTerm` expression-tree match across all **12,677** top-level declarations (`ADT`, `Def`, `Law`) and all **25,945** core expression trees (every ADT kind, constructor type, law/def type, and flattened + normalized def body) — **`0` failures on valid files, `0` expression-tree mismatches, `0` crashes, `0` out-of-fuel**.
  - **214 / 214 (100.00%)** intentional parse/load/flatten error-test parity (`214` rejected by both, `0` invalid files accepted) — **1,904 / 1,904 (100.00%)** total corpus parity.
- **Native Cold-CLI Speed (median of 5 runs, `--flatten` full load + resolve + flatten + normalize + emit vs. cold Bun `bend2/bend.ts` `book_load`):**
  - `bend2/base.bend` (115 KB, 3,500+ lines): **37.35 ms** (`--flatten`) / **35.64 ms** (`--ast`) vs. **68.26 ms** (Bun `book_load`) — **1.83× faster**.
  - `tests/base/list_kit.bend` (loads `base.bend` + file): **25.78 ms** vs. **75.88 ms** — **2.94× faster**.
  - `tests/parse/annotation_nested.bend` (loads `base.bend` + file): **32.49 ms** vs. **85.86 ms** — **2.64× faster**.
  - `tests/proof/array_perfect_tree.bend` (1,093 lines + `base.bend`): **52.53 ms** vs. **84.09 ms** — **1.60× faster**.
  - `tests/gfx/window_command_keys.bend` (10-row 32-bit `U32` literal pattern matrix): **1,507.05 ms** vs. **376.62 ms** (dense 32-bit `WCon` branch expansion in pure Bend `IntTrie`).
