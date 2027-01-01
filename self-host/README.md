# `self-host` — Pure Bend 2 Surface Lexer & Parser (Track C1, Pass 1)

A standalone, **100% pure Bend 2** surface lexer and CEK Pratt/recursive-descent parser for `.bend` source files — mirroring `bend2/bend.ts` (lines 985–1000 and 1557–2660), compiled via BendRT to a **~446 KB native binary**, with **0 edits to upstream `bend2/*`** and **0 `@unsafe`**.

## Architecture

| File | Role |
|---|---|
| [Ast.bend](./Ast.bend) | Pure `Data` Surface AST covering all Bend 2 syntax (`import`, `type`, `law`, `def`, `@unsafe`, foreign fills, `match`/`case`, single/parallel/typed/array-write `Local`, `do`-notation, lambdas, Pratt infix ops, tuples, lists, arrays, literals, rewrites, equalities, holes) + canonical declaration summary printer |
| [Lexer.bend](./Lexer.bend) | Single tail-recursive streaming UTF-8 byte scanner annotating every token with `(line, col, after_nl, glued)` — handles all Bend 2 keywords, operators, U32/Nat/F32 literals, char/string escapes (`\n`, `\t`, `\r`, `\0`, `\\`, `\'`, `\"`, `\u{...}`), and comments |
| [Parser.bend](./Parser.bend) | Leading `import` header parser + single tail-recursive CEK Pratt/recursive-descent parser with O(1) immutable-list backtracking and `ann_bad` rewind memoization (exact mirror of `bend2/bend.ts`'s `p.ann`) |
| [Main.bend](./Main.bend) | Native CLI (`bend-parse <file.bend>`) printing canonical declaration summaries (exit 0 on valid parse, exit 1 on syntax error) |
| [oracle.ts](./oracle.ts) | Differential oracle & benchmark comparing `bend2/bend.ts` vs. native `bend-parse` across `bend2/base.bend` + all 1,903 `tests/**/*.bend` files |

## Build & Run

```bash
# Typecheck all 4 pure Bend 2 modules
bun bend2/main.ts self-host/Main.bend --check-only

# Compile to standalone ~446 KB native binary
CC=clang-19 bun bend2/main.ts self-host/Main.bend -o /dev/shm/bend-parse

# Parse any .bend file natively
/dev/shm/bend-parse bend2/base.bend

# Run full 1,904-file differential oracle against bend2/bend.ts
bun self-host/oracle.ts --tier 1 --bin /dev/shm/bend-parse
```

## Verified Results

- **Pure Bend 2 check:** `ALL PROOFS CHECK` across all 4 modules (0 `@unsafe`, 0 edits to upstream `bend2/*`).
- **Full Corpus Differential Oracle (`bend2/base.bend` + 1,903 `tests/**/*.bend` = 1,904 files):**
  - **1,690 / 1,690 (100.00%)** exact declaration-level AST match against `bend2/bend.ts` across all **14,148** top-level declarations (`0` parse failures on valid files, `0` AST mismatches; the remaining 214 files are intentional upstream parse/load error tests: 110 rejected at syntax level by both, 104 rejected at semantic/import level by `bend2/bend.ts`).
- **Native Single-File Parse Speed (median of 5 runs):**
  - `bend2/base.bend` (115 KB, 3,500+ lines): **33.54 ms** (`bend-parse`) vs. **66.53 ms** (cold Bun CLI `bend2/bend.ts`) — **1.98× faster**.
  - `tests/base/list_kit.bend`: **1.27 ms**.
  - `tests/parse/annotation_nested.bend` (nested rewind stress test): **1.90 ms**.
  - `tests/gfx/window_command_keys.bend`: **1.37 ms**.
