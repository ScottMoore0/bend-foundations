import Base
import ./Core.bend as C

# Reverse-order byte buffer helpers (O(1) push, O(n) finalize)

def rev_append(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{b, rest}:
      rev_append(rest, Con{b, acc})

def push_bytes(fwd: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  rev_append(fwd, acc)

def push_rev_bytes(rev: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  rev_append(C.rev_u32(rev, Nil{}), acc)

def b1(a: U32, acc: List<&2, U32>) -> List<&2, U32>:
  Con{a, acc}

def b2(a: U32, b: U32, acc: List<&2, U32>) -> List<&2, U32>:
  Con{b, Con{a, acc}}

def b3(a: U32, b: U32, c: U32, acc: List<&2, U32>) -> List<&2, U32>:
  Con{c, Con{b, Con{a, acc}}}

# LEB128 Encoders

type UlebSt is Data:
  ULCont{n: U32, acc: List<&2, U32>}
  ULDone{acc: List<&2, U32>}

def uleb_step(more: Bool, byte: U32, next_n: U32, acc: List<&2, U32>) -> UlebSt:
  match more:
    case True{}:
      ULCont{next_n, Con{U32.or(byte, 128), acc}}
    case False{}:
      ULDone{Con{byte, acc}}

def uleb_loop(fuel: Nat, st: UlebSt) -> List<&2, U32>:
  match fuel st:
    case 0n ULCont{_, acc}:
      acc
    case 0n ULDone{acc}:
      acc
    case 1n+f ULDone{acc}:
      acc
    case 1n+f ULCont{+n, acc}:
      byte = U32.and(n, 127)
      +next_n = U32.shrn(n, 7n)
      uleb_loop(f, uleb_step(U32.is_ne(next_n, 0), byte, next_n, acc))

def push_uleb(n: U32, acc: List<&2, U32>) -> List<&2, U32>:
  uleb_loop(8n, ULCont{n, acc})

# Signed 32-bit LEB128 (treats U32 as two's complement i32)

def ashr_i32_7_if(neg: Bool, hi: U32) -> U32:
  match neg:
    case True{}: U32.or(hi, 4261412864)
    case False{}: hi

def ashr_i32_7(+n: U32) -> U32:
  ashr_i32_7_if(U32.is_ne(U32.and(n, 2147483648), 0), U32.shrn(n, 7n))

type Sleb32St is Data:
  S32Cont{n: U32, acc: List<&2, U32>}
  S32Done{acc: List<&2, U32>}

def sleb32_step(done: Bool, byte: U32, next_n: U32, acc: List<&2, U32>) -> Sleb32St:
  match done:
    case True{}:
      S32Done{Con{byte, acc}}
    case False{}:
      S32Cont{next_n, Con{U32.or(byte, 128), acc}}

def sleb32_loop(fuel: Nat, st: Sleb32St) -> List<&2, U32>:
  match fuel st:
    case 0n S32Cont{_, acc}:
      acc
    case 0n S32Done{acc}:
      acc
    case 1n+f S32Done{acc}:
      acc
    case 1n+f S32Cont{+n, acc}:
      +byte = U32.and(n, 127)
      +next_n = ashr_i32_7(n)
      +sign = U32.is_ne(U32.and(byte, 64), 0)
      done_pos = Bool.and(U32.is_eq(next_n, 0), Bool.not(sign))
      done_neg = Bool.and(U32.is_eq(next_n, 4294967295), sign)
      sleb32_loop(f, sleb32_step(Bool.or(done_pos, done_neg), byte, next_n, acc))

def push_sleb32(n: U32, acc: List<&2, U32>) -> List<&2, U32>:
  sleb32_loop(8n, S32Cont{n, acc})

# Signed 64-bit LEB128 from (lo, hi) two's complement pair

type Sleb64St is Data:
  S64Cont{lo: U32, hi: U32, acc: List<&2, U32>}
  S64Done{acc: List<&2, U32>}

def sleb64_step(done: Bool, byte: U32, nlo: U32, nhi: U32, acc: List<&2, U32>) -> Sleb64St:
  match done:
    case True{}:
      S64Done{Con{byte, acc}}
    case False{}:
      S64Cont{nlo, nhi, Con{U32.or(byte, 128), acc}}

def sleb64_loop(fuel: Nat, st: Sleb64St) -> List<&2, U32>:
  match fuel st:
    case 0n S64Cont{_, _, acc}:
      acc
    case 0n S64Done{acc}:
      acc
    case 1n+f S64Done{acc}:
      acc
    case 1n+f S64Cont{+lo, +hi, acc}:
      +byte = U32.and(lo, 127)
      +nlo = U32.or(U32.shrn(lo, 7n), U32.shln(hi, 25n))
      +nhi = ashr_i32_7(hi)
      +sign = U32.is_ne(U32.and(byte, 64), 0)
      done_pos = Bool.and(Bool.and(U32.is_eq(nhi, 0), U32.is_eq(nlo, 0)), Bool.not(sign))
      done_neg = Bool.and(Bool.and(U32.is_eq(nhi, 4294967295), U32.is_eq(nlo, 4294967295)), sign)
      sleb64_loop(f, sleb64_step(Bool.or(done_pos, done_neg), byte, nlo, nhi, acc))

def push_sleb64(lo: U32, hi: U32, acc: List<&2, U32>) -> List<&2, U32>:
  sleb64_loop(12n, S64Cont{lo, hi, acc})

def push_u32_le(+x: U32, acc: List<&2, U32>) -> List<&2, U32>:
  b0 = U32.and(x, 255)
  b1v = U32.and(U32.shrn(x, 8n), 255)
  b2v = U32.and(U32.shrn(x, 16n), 255)
  b3v = U32.and(U32.shrn(x, 24n), 255)
  Con{b3v, Con{b2v, Con{b1v, Con{b0, acc}}}}

def push_str(s: String, acc: List<&2, U32>) -> List<&2, U32>:
  +bs = C.str_to_bytes(s)
  push_bytes(bs, push_uleb(C.len_u32(bs), acc))

def push_section(sec_id: U32, body_rev: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  +body = C.rev_u32(body_rev, Nil{})
  +sz = C.len_u32(body)
  push_bytes(body, push_uleb(sz, Con{sec_id, acc}))

def push_vec_header(count: U32, acc: List<&2, U32>) -> List<&2, U32>:
  push_uleb(count, acc)

# WASM Value Types
def VT_I32() -> U32: 127
def VT_I64() -> U32: 126
def VT_F32() -> U32: 125
def VT_VOID() -> U32: 64

# WASM Instruction Emitters (append to reverse byte accumulator)

def op_unreach(acc: List<&2, U32>) -> List<&2, U32>: b1(0, acc)
def op_nop(acc: List<&2, U32>) -> List<&2, U32>: b1(1, acc)
def op_block(bt: U32, acc: List<&2, U32>) -> List<&2, U32>: b2(2, bt, acc)
def op_loop(bt: U32, acc: List<&2, U32>) -> List<&2, U32>: b2(3, bt, acc)
def op_if(bt: U32, acc: List<&2, U32>) -> List<&2, U32>: b2(4, bt, acc)
def op_else(acc: List<&2, U32>) -> List<&2, U32>: b1(5, acc)
def op_end(acc: List<&2, U32>) -> List<&2, U32>: b1(11, acc)
def op_br(d: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(d, b1(12, acc))
def op_br_if(d: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(d, b1(13, acc))
def op_return(acc: List<&2, U32>) -> List<&2, U32>: b1(15, acc)
def op_call(fid: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(fid, b1(16, acc))
def op_call_indirect(tid: U32, acc: List<&2, U32>) -> List<&2, U32>: b1(0, push_uleb(tid, b1(17, acc)))
def op_drop(acc: List<&2, U32>) -> List<&2, U32>: b1(26, acc)
def op_select(acc: List<&2, U32>) -> List<&2, U32>: b1(27, acc)

def op_local_get(idx: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(idx, b1(32, acc))
def op_local_set(idx: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(idx, b1(33, acc))
def op_local_tee(idx: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(idx, b1(34, acc))
def op_global_get(idx: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(idx, b1(35, acc))
def op_global_set(idx: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(idx, b1(36, acc))

def op_i32_load(off: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(off, b2(40, 2, acc))
def op_i64_load(off: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(off, b2(41, 3, acc))
def op_i32_store(off: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(off, b2(54, 2, acc))
def op_i64_store(off: U32, acc: List<&2, U32>) -> List<&2, U32>: push_uleb(off, b2(55, 3, acc))
def op_mem_size(acc: List<&2, U32>) -> List<&2, U32>: b2(63, 0, acc)
def op_mem_grow(acc: List<&2, U32>) -> List<&2, U32>: b2(64, 0, acc)

def op_i32_const(v: U32, acc: List<&2, U32>) -> List<&2, U32>: push_sleb32(v, b1(65, acc))
def op_i64_const(lo: U32, hi: U32, acc: List<&2, U32>) -> List<&2, U32>: push_sleb64(lo, hi, b1(66, acc))
def op_i64_const_u32(v: U32, acc: List<&2, U32>) -> List<&2, U32>: push_sleb64(v, 0, b1(66, acc))
def op_f32_const(bits: U32, acc: List<&2, U32>) -> List<&2, U32>: push_u32_le(bits, b1(67, acc))

# i32 comparison & arithmetic
def op_i32_eqz(acc: List<&2, U32>) -> List<&2, U32>: b1(69, acc)
def op_i32_eq(acc: List<&2, U32>) -> List<&2, U32>: b1(70, acc)
def op_i32_ne(acc: List<&2, U32>) -> List<&2, U32>: b1(71, acc)
def op_i32_lt_s(acc: List<&2, U32>) -> List<&2, U32>: b1(72, acc)
def op_i32_lt_u(acc: List<&2, U32>) -> List<&2, U32>: b1(73, acc)
def op_i32_gt_s(acc: List<&2, U32>) -> List<&2, U32>: b1(74, acc)
def op_i32_gt_u(acc: List<&2, U32>) -> List<&2, U32>: b1(75, acc)
def op_i32_le_s(acc: List<&2, U32>) -> List<&2, U32>: b1(76, acc)
def op_i32_le_u(acc: List<&2, U32>) -> List<&2, U32>: b1(77, acc)
def op_i32_ge_s(acc: List<&2, U32>) -> List<&2, U32>: b1(78, acc)
def op_i32_ge_u(acc: List<&2, U32>) -> List<&2, U32>: b1(79, acc)

def op_i32_add(acc: List<&2, U32>) -> List<&2, U32>: b1(106, acc)
def op_i32_sub(acc: List<&2, U32>) -> List<&2, U32>: b1(107, acc)
def op_i32_mul(acc: List<&2, U32>) -> List<&2, U32>: b1(108, acc)
def op_i32_div_u(acc: List<&2, U32>) -> List<&2, U32>: b1(110, acc)
def op_i32_rem_u(acc: List<&2, U32>) -> List<&2, U32>: b1(112, acc)
def op_i32_and(acc: List<&2, U32>) -> List<&2, U32>: b1(113, acc)
def op_i32_or(acc: List<&2, U32>) -> List<&2, U32>: b1(114, acc)
def op_i32_xor(acc: List<&2, U32>) -> List<&2, U32>: b1(115, acc)
def op_i32_shl(acc: List<&2, U32>) -> List<&2, U32>: b1(116, acc)
def op_i32_shr_u(acc: List<&2, U32>) -> List<&2, U32>: b1(118, acc)

# i64 comparison & arithmetic
def op_i64_eqz(acc: List<&2, U32>) -> List<&2, U32>: b1(80, acc)
def op_i64_eq(acc: List<&2, U32>) -> List<&2, U32>: b1(81, acc)
def op_i64_ne(acc: List<&2, U32>) -> List<&2, U32>: b1(82, acc)
def op_i64_lt_u(acc: List<&2, U32>) -> List<&2, U32>: b1(84, acc)
def op_i64_gt_u(acc: List<&2, U32>) -> List<&2, U32>: b1(86, acc)
def op_i64_le_u(acc: List<&2, U32>) -> List<&2, U32>: b1(88, acc)
def op_i64_ge_u(acc: List<&2, U32>) -> List<&2, U32>: b1(90, acc)

def op_i64_add(acc: List<&2, U32>) -> List<&2, U32>: b1(124, acc)
def op_i64_sub(acc: List<&2, U32>) -> List<&2, U32>: b1(125, acc)
def op_i64_mul(acc: List<&2, U32>) -> List<&2, U32>: b1(126, acc)
def op_i64_div_u(acc: List<&2, U32>) -> List<&2, U32>: b1(128, acc)
def op_i64_rem_u(acc: List<&2, U32>) -> List<&2, U32>: b1(130, acc)
def op_i64_and(acc: List<&2, U32>) -> List<&2, U32>: b1(131, acc)
def op_i64_or(acc: List<&2, U32>) -> List<&2, U32>: b1(132, acc)
def op_i64_xor(acc: List<&2, U32>) -> List<&2, U32>: b1(133, acc)
def op_i64_shl(acc: List<&2, U32>) -> List<&2, U32>: b1(134, acc)
def op_i64_shr_u(acc: List<&2, U32>) -> List<&2, U32>: b1(136, acc)

# f32 comparison & arithmetic
def op_f32_eq(acc: List<&2, U32>) -> List<&2, U32>: b1(91, acc)
def op_f32_ne(acc: List<&2, U32>) -> List<&2, U32>: b1(92, acc)
def op_f32_lt(acc: List<&2, U32>) -> List<&2, U32>: b1(93, acc)
def op_f32_gt(acc: List<&2, U32>) -> List<&2, U32>: b1(94, acc)
def op_f32_le(acc: List<&2, U32>) -> List<&2, U32>: b1(95, acc)
def op_f32_ge(acc: List<&2, U32>) -> List<&2, U32>: b1(96, acc)

def op_f32_abs(acc: List<&2, U32>) -> List<&2, U32>: b1(139, acc)
def op_f32_neg(acc: List<&2, U32>) -> List<&2, U32>: b1(140, acc)
def op_f32_ceil(acc: List<&2, U32>) -> List<&2, U32>: b1(141, acc)
def op_f32_floor(acc: List<&2, U32>) -> List<&2, U32>: b1(142, acc)
def op_f32_trunc(acc: List<&2, U32>) -> List<&2, U32>: b1(143, acc)
def op_f32_sqrt(acc: List<&2, U32>) -> List<&2, U32>: b1(145, acc)
def op_f32_add(acc: List<&2, U32>) -> List<&2, U32>: b1(146, acc)
def op_f32_sub(acc: List<&2, U32>) -> List<&2, U32>: b1(147, acc)
def op_f32_mul(acc: List<&2, U32>) -> List<&2, U32>: b1(148, acc)
def op_f32_div(acc: List<&2, U32>) -> List<&2, U32>: b1(149, acc)

# Conversions & reinterpretations
def op_i32_wrap_i64(acc: List<&2, U32>) -> List<&2, U32>: b1(167, acc)
def op_i32_trunc_f32_u(acc: List<&2, U32>) -> List<&2, U32>: b1(169, acc)
def op_i64_extend_i32_u(acc: List<&2, U32>) -> List<&2, U32>: b1(173, acc)
def op_f32_convert_i32_u(acc: List<&2, U32>) -> List<&2, U32>: b1(179, acc)
def op_f32_convert_i64_u(acc: List<&2, U32>) -> List<&2, U32>: b1(181, acc)
def op_i32_reinterpret_f32(acc: List<&2, U32>) -> List<&2, U32>: b1(188, acc)
def op_f32_reinterpret_i32(acc: List<&2, U32>) -> List<&2, U32>: b1(190, acc)

# Function Type & Body Encoders

def encode_func_type(params: List<&2, U32>, results: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  +ps = params
  +rs = results
  a1 = b1(96, acc)
  a2 = push_bytes(ps, push_uleb(C.len_u32(ps), a1))
  push_bytes(rs, push_uleb(C.len_u32(rs), a2))

def repeat_vt_go(fuel: Nat, +vt: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      repeat_vt_go(f, vt, Con{vt, acc})

def encode_i64_n_type(n: U32, acc: List<&2, U32>) -> List<&2, U32>:
  encode_func_type(repeat_vt_go(U32.to_nat(n), VT_I64(), Nil{}), Con{VT_I64(), Nil{}}, acc)

def encode_import_func(mod_name: String, field_name: String, type_idx: U32, acc: List<&2, U32>) -> List<&2, U32>:
  a1 = push_str(mod_name, acc)
  a2 = push_str(field_name, a1)
  push_uleb(type_idx, b1(0, a2))

def encode_export(name: String, kind: U32, idx: U32, acc: List<&2, U32>) -> List<&2, U32>:
  push_uleb(idx, b1(kind, push_str(name, acc)))

type LocalGroup is Data:
  LocalGroup{count: U32, vt: U32}

def len_lg_go(xs: List<&2, LocalGroup>, acc: U32) -> U32:
  match xs:
    case Nil{}: acc
    case Con{_, rest}: len_lg_go(rest, U32.add(acc, 1))

def push_local_groups(xs: List<&2, LocalGroup>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}: acc
    case Con{LocalGroup{cnt, vt}, rest}:
      push_local_groups(rest, b1(vt, push_uleb(cnt, acc)))

def encode_func_body(lgs: List<&2, LocalGroup>, code_rev: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  +lgs2 = lgs
  b0 = push_local_groups(lgs2, push_uleb(len_lg_go(lgs2, 0), Nil{}))
  b1v = op_end(push_rev_bytes(code_rev, b0))
  +body_fwd = C.rev_u32(b1v, Nil{})
  push_bytes(body_fwd, push_uleb(C.len_u32(body_fwd), acc))

def push_magic_header(acc: List<&2, U32>) -> List<&2, U32>:
  push_bytes([0, 97, 115, 109, 1, 0, 0, 0], acc)
