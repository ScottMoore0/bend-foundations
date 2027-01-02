# `self-host` — Complete Self-Hosted, Self-Verified Pure Bend 2 Compiler (Track C1, Passes 1–4 + 3-Stage Bootstrap)

A complete, standalone, **100% pure Bend 2** compiler for Bend 2 — covering lexing, parsing, multi-file import loading, name resolution, desugaring, pattern-match flattening, surface WNF/conversion/bidirectional type checking, `.bendtt` core elaboration, standalone JS compilation, and native BendRT C compilation — with **0 edits to upstream `bend2/*`** and **0 `@unsafe`** across all **17 pure Bend 2 modules**.

Achieves **three simultaneous bit-identical self-hosting fixed points** and **zero-TypeScript, zero-Lean pure-Bend self-verification** (`ALL PROOFS CHECK`).

## Architecture (17 Pure Bend 2 Modules + BendRT C Runtime)

| File | Pass | Role |
|---|---|---|
| [Ast.bend](./Ast.bend) | Pass 1 | Pure `Data` Surface AST covering all Bend 2 syntax + declaration summary printer |
| [Lexer.bend](./Lexer.bend) | Pass 1 | Single tail-recursive streaming UTF-8 byte scanner (`line`, `col`, `after_nl`, `glued`) |
| [Parser.bend](./Parser.bend) | Pass 1 | Leading `import` parser + tail-recursive CEK Pratt/recursive-descent parser with `ann_bad` rewind memoization |
| [Core.bend](./Core.bend) | Pass 1.5/2 | Pure `Data` Core `LTerm` AST (`CBook`, `CTerm`, `CPatt`, `CBody`), 32-bit binary radix `IntTrie` & FNV-1a `NameMap`, CEK alpha-normalized S-expr printer |
| [Flatten.bend](./Flatten.bend) | Pass 2 | Fuel-indexed CEK port of `word_to_term`, `body_sub`, `patt_mark`, `match_flatten`, `body_flatten`, and CEK NbE normalizer (`VSubThunk`) |
| [Resolve.bend](./Resolve.bend) | Pass 2 | Scoped binder resolution, `parse_qual`/`reso`/`own`/`fresh`, implicit `Quant` filling, `do`-notation/literal/array/tuple/rewrite desugaring |
| [Loader.bend](./Loader.bend) | Pass 1.5/2 | Pure `IO` CEK multi-file `import` loader (POSIX path normalization, aliases, cycle detection, canonical deduplication) |
| [CheckEval.bend](./CheckEval.bend), [Check.bend](./Check.bend) | Pass 3A+B | Surface WNF/SNF evaluator, shared-cell conversion, left-to-right structural termination, and bidirectional dependent/affine type checker (`bend2/bend.ts` lines 2901–4021) |
| [SafeEval.bend](./SafeEval.bend), [SafeO.bend](./SafeO.bend), [Safe.bend](./Safe.bend) | Pass 3C | Pure Bend 2 `.bendtt` core elaborator (`bend2/safe.ts` lines 1–1729), outputting directly into native `bendtt-bend` or Lean 4 `bendtt-sct` |
| [RuntimeJS.bend](./RuntimeJS.bend), [EmitJS.bend](./EmitJS.bend) | Pass 4B | Standalone JS backend compiler with embedded runtime, closure hoisting, tail-call SCC loops, covering-default literal dedup, and foreign `.js` preprocessing |
| [CompIR.bend](./CompIR.bend), [EmitC.bend](./EmitC.bend), [runtime.c](./runtime.c) | Pass 4A | Native BendRT C backend compiler (layout/spine analysis, comptime `~` instantiation, ownership/refcount lowering, foreign `.c` preprocessing, `WL_CASE` emission) |
| [Main.bend](./Main.bend) | Unified CLI | Unified driver exposing `--ast`, `--flatten`/`--core`, `--check`, `--emit-bendtt`, `--to-js`, and `--to-c` |
| [oracle.ts](./oracle.ts), [oracle_check.ts](./oracle_check.ts), [oracle_safe.ts](./oracle_safe.ts), [oracle_js.ts](./oracle_js.ts), [oracle_c.ts](./oracle_c.ts) | Verification | Differential oracles across all 1,904 upstream `.bend` files |

## Build & Usage

```bash
# Typecheck all 17 pure Bend 2 modules (0 @unsafe)
bun bend2/main.ts self-host/Main.bend --check-only

# Stage 1: build native compiler binary via bend2 + clang-19
CC=clang-19 bun bend2/main.ts self-host/Main.bend -o /dev/shm/bend3-s1

# Self-typecheck all 17 compiler modules (0 TypeScript, 0 Bun)
/dev/shm/bend3-s1 --check self-host/Main.bend

# Zero-TS, zero-Lean self-verification (pure Bend -> pure Bend bendtt-bend kernel)
/dev/shm/bend3-s1 --emit-bendtt self-host/Main.bend > /dev/shm/bend3.bendtt
/dev/shm/bendtt-bend /dev/shm/bend3.bendtt

# Native C 3-stage self-hosting bootstrap (Stage 1 -> Stage 2 -> Stage 3)
/dev/shm/bend3-s1 --to-c self-host/Main.bend -o /dev/shm/bend3-s2.c
clang-19 -O2 -Wno-everything -pthread -lm /dev/shm/bend3-s2.c -o /dev/shm/bend3-s2
/dev/shm/bend3-s2 --to-c self-host/Main.bend -o /dev/shm/bend3-s3.c
sha256sum /dev/shm/bend3-s2.c /dev/shm/bend3-s3.c   # bit-identical!

# Standalone JS fixed-point bootstrap driven directly by Stage 2
/dev/shm/bend3-s2 --to-js self-host/Main.bend > /dev/shm/bend3-j1.js
bun /dev/shm/bend3-j1.js --to-js self-host/Main.bend > /dev/shm/bend3-j2.js
sha256sum /dev/shm/bend3-j1.js /dev/shm/bend3-j2.js # bit-identical!
```

## Verified Results

### 1. Three Simultaneous Bit-Identical Self-Hosting Fixed Points + Pure-Bend Self-Verification (All 17 Modules)
- **Upstream surface check:** `bend2/main.ts self-host/Main.bend --check-only` → `ALL PROOFS CHECK` in **1.54 s** (**0 `@unsafe`**, **0 edits** to `bend2/*`).
- **Stage 1 → Stage 2 → Stage 3 Native C Fixed Point:**
  - Stage 1 binary (`7.09 MiB`) `--to-c self-host/Main.bend` → **28,345,528 bytes** (`28.18 s`, `sha256=2da3af1dccf9449cbf02aaf8c6e3fe273361029b04a42868947d05b5ac3a1003`).
  - `clang-19 -O2` → Stage 2 native binary (`13.20 MiB`).
  - Stage 2 `--to-c self-host/Main.bend` → **28,345,528 bytes** (`27.06 s`, **`sha256=2da3af1dccf9449cbf02aaf8c6e3fe273361029b04a42868947d05b5ac3a1003`** — **0-byte diff**!).
  - Stage 2 self-checks all 17 modules in **1.44 s** (`OK`, faster than `bend2/bend.ts`'s `1.54 s`), and compiles & runs `tests/base/list_kit.bend` in **68 ms** (`111111111`, exit 0).
- **Zero-TypeScript, Zero-Lean Self-Verification + `.bendtt` Fixed Point:**
  - Stage 1 `--emit-bendtt self-host/Main.bend` (`19.45 s`) and Stage 2 `--emit-bendtt self-host/Main.bend` (`18.16 s`) emit **bit-identical 24,408,819-byte `.bendtt` core proof terms** (`sha256=2684e50f65e360b3`).
  - Pure Bend 2 `bendtt-bend` verifies that entire 24.41 MB `.bendtt` file in **21.20 s** → **`ALL PROOFS CHECK`** (zero TypeScript, zero Bun, zero Lean in the loop).
- **Unified 17-Module JS Fixed Point (driven directly by Stage 2):**
  - Stage 2 `--to-js self-host/Main.bend` (`1.78 s`) and `bun stage1.js --to-js self-host/Main.bend` (`4.41 s`) emit **bit-identical 2,637,517-byte standalone JS** (`sha256=d540f9544dee7c2c`).

### 2. Per-Pass Full Corpus Differential Oracle Results (vs. Upstream `bend2`)
- **Pass 1 (`--ast`, 1,904 files):** **1,690 / 1,690 (100.00%)** declaration-level AST parity across **14,148** declarations (`0` mismatches).
- **Pass 1.5 + 2 (`--flatten`, 1,904 files):** **1,690 / 1,690 (100.00%)** exact alpha-normalized core `LTerm` match across **12,677** declarations and **25,945** expression trees + **214 / 214 (100.00%)** error-test parity = **1,904 / 1,904 (100.00%)** total parity (**1.83×–2.94× faster** than Bun `book_load`).
- **Pass 3A+B (`--check`, 1,904 files):** **1,904 / 1,904 (100.00%)** exact accept/reject parity (`both_ok=1204`, `both_err=700`, `0` false accept, `0` false reject, `0` timeouts) — **2.20× faster** suite-wide (`95.3 ms/file` vs. `210.0 ms/file`).
- **Pass 3C (`--emit-bendtt`, 1,904 files):** **1,331 / 1,331 (100.0%)** core-scope books verified **`ALL PROOFS CHECK`** by Lean 4 `bendtt-sct` (`0` fails, `0` skips, `0` timeouts) + **51 / 51 (100.0%)** OOS match — **1.97×–4.05× faster** than `bend2/safe.ts` (`base.bend`: `32.1 ms` vs. `130.2 ms`).
- **Pass 4B (`--to-js`):** **312 / 312 (100.0%)** exact stdout + exit-code parity (`tests/compile/*`: `143/143`, `tests/base/*`: `45/45`, `tests/io/*`: `124/124`) — **2.13×–4.54× faster** JS emission.
- **Pass 4A (`--to-c`):** **360 / 360 (100.0%)** exact C runtime stdout + exit-code parity (`tests/compile/*`: `143/143`, `tests/base/*`: `45/45`, `tests/io/*`: `172/172`) — **2.26×–2.84× faster** C emission.
