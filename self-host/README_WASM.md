# Pure Bend 2 Standalone WASM32 Binary Backend (`--to-wasm`)

Standalone WebAssembly 1.0 MVP binary backend written in 100% pure Bend 2 (`0 @unsafe`, `ALL PROOFS CHECK`), emitting `.wasm` binaries directly with zero external tools (`wat2wasm` not required).

## Files
- `self-host/WasmBin.bend` — Direct WASM 1.0 binary encoder (magic/version header, unsigned/signed 32/64-bit LEB128, sections, types, imports, exports, function bodies, opcodes).
- `self-host/WasmRt.bend` — Fixed type/import/CID tables and 55 built-in WASM32 linear-memory runtime helpers (bump allocator with `memory.grow`, indirect closure trampoline, strings, `Word`/`U32`/`F32`/`Nat`/`Array`, pure-`main` display, Base IO).
- `self-host/EmitWasm.bend` — Fuel-indexed CEK compiler from Bend `CBook` to WASM32 binary (`i64` uniform tagged values, `funcref` closure table + `$jmp` trampoline, self/mutual tail-call loops, pattern matching, pure-`main` streaming printer).
- `self-host/Main.bend` — `--to-wasm [--base <path>] [-o <out.wasm>] <file.bend>` CLI wiring.
- `self-host/oracle_wasm.ts` — Differential verification oracle & Bun native `WebAssembly` runner (`--workers 2`, 2 GiB RSS watchdog + 10s timeout).

## Value Representation (`i64`)
- `U32`, `F32` (IEEE-754 bits), `Char` (codepoint), `Bool` (`0`/`1`), `Nat` (`0..2^48-1`): unboxed `i64`.
- `String`: `SNil = 0`, `SCon = ptr` (`[head: i64, tail: i64]`); static literals stored in Data section at offset `1024`.
- `Array<T>`: `ptr` (`[len: i64, data: i64[len]]`), supporting in-place linear ops and `ALeaf`/`ANode` splitting.
- General ADTs & `IO.OP`: `(cid << 32) | ptr` (nullary constructors are zero-allocation immediate constants).
- Closures: heap cell `[table_idx: i32, cap_0: i64, ...]` invoked via `call_indirect` (`(i32, i64) -> i64`) with global `$jmp_flag/$jmp_f/$jmp_x` tail-call trampoline.

## Usage
```bash
CC=clang-19 bun bend2/main.ts self-host/Main.bend -o /dev/shm/sh-wasm-bin
/dev/shm/sh-wasm-bin --to-wasm --base bend2/base.bend -o /dev/shm/out.wasm tests/base/list_kit.bend
bun self-host/oracle_wasm.ts --run /dev/shm/out.wasm
bun self-host/oracle_wasm.ts --workers 2 --suite compile,base
```

## Coverage & Edge Cases
- `tests/base/*.bend`: **45/45** runnable pass `WebAssembly.validate` + exact bit-for-bit stdout parity (**100%**).
- `tests/compile/*.bend`: **140/143** runnable pass `WebAssembly.validate` + exact bit-for-bit stdout parity (**97.9%**; **100%** of non-custom-FFI tests).
- The 3 remaining `tests/compile` files (`closure_slab_drop.bend`, `match_absurd_tail.bend`, `nofk_closure.bend`) import custom test-local `.c`/`.js` FFI modules outside Base IO and cleanly report `unsupported foreign def`.
