import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./EmitJS.bend as EJS
import ./WasmBin.bend as W
import ./WasmRt.bend as RT

def NO_LOC() -> U32: 4294967295

def pick_u32(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}: a
    case False{}: b

def pick_bytes(c: Bool, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match c:
    case True{}: a
    case False{}: b

def len_u32s(xs: List<&2, U32>) -> U32:
  C.len_u32(xs)

def rev_u32s(xs: List<&2, U32>) -> List<&2, U32>:
  C.rev_u32(xs, Nil{})

def app_u32s(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  C.rev_u32_app(xs, ys)

# ---- Module Global State ----

type WFunc is Data:
  WFunc{type_idx: U32, body_rev: List<&2, U32>}

type WGlobal is Data:
  WGlobal{
    bk: C.CBook,
    next_fid: U32,
    def_fids: C.NameMap<U32>,
    work: List<&2, List<&2, U32>>,
    funcs: C.IntTrie<WFunc>,
    clo_fids_rev: List<&2, U32>,
    next_clo_idx: U32,
    cids: C.NameMap<U32>,
    next_cid: U32,
    data_rev: List<&2, U32>,
    data_len: U32,
    fresh: U32,
    extra_arities_rev: List<&2, U32>,
    next_type_idx: U32
  }

def wg_book(g: WGlobal) -> C.CBook:
  match g:
    case WGlobal{b, _, _, _, _, _, _, _, _, _, _, _, _, _}: b

def init_cids() -> C.NameMap<U32>:
  m = C.nm_emp(U32)
  m = C.nm_set(U32, m, C.str_to_bytes("Unit"), RT.CID_UNIT())
  m = C.nm_set(U32, m, C.str_to_bytes("LT"), RT.CID_LT())
  m = C.nm_set(U32, m, C.str_to_bytes("EQ"), RT.CID_EQ())
  m = C.nm_set(U32, m, C.str_to_bytes("GT"), RT.CID_GT())
  m = C.nm_set(U32, m, C.str_to_bytes("Tuple"), RT.CID_TUPLE())
  m = C.nm_set(U32, m, C.str_to_bytes("None"), RT.CID_NONE())
  m = C.nm_set(U32, m, C.str_to_bytes("Some"), RT.CID_SOME())
  m = C.nm_set(U32, m, C.str_to_bytes("Nil"), RT.CID_NIL())
  m = C.nm_set(U32, m, C.str_to_bytes("Con"), RT.CID_CON())
  m = C.nm_set(U32, m, C.str_to_bytes("WNil"), RT.CID_WNIL())
  m = C.nm_set(U32, m, C.str_to_bytes("WCon"), RT.CID_WCON())
  m = C.nm_set(U32, m, C.str_to_bytes("Fail"), RT.CID_FAIL())
  m = C.nm_set(U32, m, C.str_to_bytes("Done"), RT.CID_DONE())
  m = C.nm_set(U32, m, C.str_to_bytes("Emit"), RT.CID_EMIT())
  m = C.nm_set(U32, m, C.str_to_bytes("Exit"), RT.CID_EXIT())
  C.nm_set(U32, m, C.str_to_bytes("Halt"), RT.CID_HALT())

def wg_init(bk: C.CBook) -> WGlobal:
  WGlobal{
    bk,
    RT.FN_FIRST_USER(),
    C.nm_emp(U32),
    Nil{},
    C.ITEmp{},
    Nil{},
    1,
    init_cids(),
    RT.CID_FIRST_USER(),
    Nil{},
    0,
    0,
    Nil{},
    RT.T_FIXED_COUNT()
  }

type U32G is Data:
  U32G{v: U32, g: WGlobal}

def u32g_v(x: U32G) -> U32:
  match x:
    case U32G{v, _}: v

def u32g_g(x: U32G) -> WGlobal:
  match x:
    case U32G{_, g}: g

def wg_get_cid_opt(mc: Maybe<&2, U32>, g: WGlobal, k: List<&2, U32>) -> U32G:
  match mc:
    case Some{id}:
      U32G{id, g}
    case None{}:
      match g:
        case WGlobal{bk, nf, df, wk, fns, cf, nci, cids, +ncid, dr, dl, fr, ea, nt}:
          U32G{ncid, WGlobal{bk, nf, df, wk, fns, cf, nci, C.nm_set(U32, cids, k, ncid), U32.add(ncid, 1), dr, dl, fr, ea, nt}}

def wg_get_cid(g: WGlobal, +k: List<&2, U32>) -> U32G:
  match g:
    case WGlobal{bk, nf, df, wk, fns, cf, nci, +cids, ncid, dr, dl, fr, ea, nt}:
      wg_get_cid_opt(C.nm_get(U32, cids, k), WGlobal{bk, nf, df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, ea, nt}, k)

def builtin_foreign_fid_2(is_now: Bool, is_args: Bool, is_open: Bool, is_close: Bool) -> Maybe<&2, U32>:
  match is_now is_args is_open is_close:
    case True{} _ _ _: Some{RT.FN_IO_NOW()}
    case False{} True{} _ _: Some{RT.FN_IO_ARGS()}
    case False{} False{} True{} _: Some{RT.FN_IO_FILE_OPEN()}
    case False{} False{} False{} True{}: Some{RT.FN_IO_FILE_CLOSE()}
    case False{} False{} False{} False{}: None{}

def builtin_foreign_fid_1(is_pr: Bool, is_wr: Bool, is_pe: Bool, +k: List<&2, U32>) -> Maybe<&2, U32>:
  match is_pr is_wr is_pe:
    case True{} _ _: Some{RT.FN_IO_PRINT()}
    case False{} True{} _: Some{RT.FN_IO_WRITE()}
    case False{} False{} True{}: Some{RT.FN_IO_PRINT_ERR()}
    case False{} False{} False{}:
      builtin_foreign_fid_2(
        EJS.bs_eq_str(k, "IO.now"),
        EJS.bs_eq_str(k, "IO.args"),
        EJS.bs_eq_str(k, "File.open"),
        EJS.bs_eq_str(k, "File.close")
      )

def builtin_foreign_fid(+k: List<&2, U32>) -> Maybe<&2, U32>:
  builtin_foreign_fid_1(
    EJS.bs_eq_str(k, "IO.print"),
    EJS.bs_eq_str(k, "IO.write"),
    EJS.bs_eq_str(k, "IO.print_err"),
    k
  )

def wg_get_def_opt(mf: Maybe<&2, U32>, g: WGlobal, +k: List<&2, U32>) -> U32G:
  match mf:
    case Some{fid}:
      U32G{fid, g}
    case None{}:
      match g:
        case WGlobal{bk, +nf, df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, ea, nt}:
          U32G{nf, WGlobal{bk, U32.add(nf, 1), C.nm_set(U32, df, k, nf), Con{k, wk}, fns, cf, nci, cids, ncid, dr, dl, fr, ea, nt}}

def wg_get_def_fid(g: WGlobal, +k: List<&2, U32>) -> U32G:
  match g:
    case WGlobal{bk, nf, +df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, ea, nt}:
      wg_get_def_opt(C.nm_get(U32, df, k), WGlobal{bk, nf, df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, ea, nt}, k)

def wg_set_func(g: WGlobal, fid: U32, tid: U32, body_rev: List<&2, U32>) -> WGlobal:
  match g:
    case WGlobal{bk, nf, df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, ea, nt}:
      WGlobal{bk, nf, df, wk, C.it_set(WFunc, fns, fid, WFunc{tid, body_rev}), cf, nci, cids, ncid, dr, dl, fr, ea, nt}

type CloAlloc is Data:
  CloAlloc{fid: U32, tidx: U32, g: WGlobal}

def ca_fid(x: CloAlloc) -> U32:
  match x:
    case CloAlloc{a, _, _}: a

def ca_tidx(x: CloAlloc) -> U32:
  match x:
    case CloAlloc{_, b, _}: b

def ca_g(x: CloAlloc) -> WGlobal:
  match x:
    case CloAlloc{_, _, c}: c

def wg_alloc_clo(g: WGlobal) -> CloAlloc:
  match g:
    case WGlobal{bk, +nf, df, wk, fns, cf, +nci, cids, ncid, dr, dl, fr, ea, nt}:
      CloAlloc{nf, nci, WGlobal{bk, U32.add(nf, 1), df, wk, fns, Con{nf, cf}, U32.add(nci, 1), cids, ncid, dr, dl, fr, ea, nt}}

def wg_alloc_fid(g: WGlobal) -> U32G:
  match g:
    case WGlobal{bk, +nf, df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, ea, nt}:
      U32G{nf, WGlobal{bk, U32.add(nf, 1), df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, ea, nt}}

def wg_type_for_arity_if(is_fixed: Bool, arity: U32, g: WGlobal) -> U32G:
  match is_fixed:
    case True{}:
      U32G{RT.type_idx_i64_n(arity), g}
    case False{}:
      match g:
        case WGlobal{bk, nf, df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, ea, +nt}:
          U32G{nt, WGlobal{bk, nf, df, wk, fns, cf, nci, cids, ncid, dr, dl, fr, Con{arity, ea}, U32.add(nt, 1)}}

def wg_type_for_arity(g: WGlobal, +arity: U32) -> U32G:
  wg_type_for_arity_if(U32.is_le(arity, RT.T_MAX_FIXED_ARITY()), arity, g)

def push_u32_le_list(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: push_u32_le_list(rest, W.push_u32_le(x, acc))

type DataSlice is Data:
  DataSlice{ptr: U32, len: U32, g: WGlobal}

def ds_ptr(x: DataSlice) -> U32:
  match x:
    case DataSlice{a, _, _}: a

def ds_len(x: DataSlice) -> U32:
  match x:
    case DataSlice{_, b, _}: b

def ds_g(x: DataSlice) -> WGlobal:
  match x:
    case DataSlice{_, _, c}: c

def wg_add_u32_data(g: WGlobal, +cps: List<&2, U32>) -> DataSlice:
  match g:
    case WGlobal{bk, nf, df, wk, fns, cf, nci, cids, ncid, dr, +dl, fr, ea, nt}:
      +n = C.len_u32(cps)
      ptr = U32.add(1024, dl)
      dr2 = push_u32_le_list(cps, dr)
      dl2 = U32.add(dl, U32.mul(n, 4))
      DataSlice{ptr, n, WGlobal{bk, nf, df, wk, fns, cf, nci, cids, ncid, dr2, dl2, fr, ea, nt}}

# ---- Free Variable Collector (WASM Local Indices) ----

type CapVar is Data:
  CapVar{vid: U32, outer_loc: U32}

def rev_caps(xs: List<&2, CapVar>, acc: List<&2, CapVar>) -> List<&2, CapVar>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: rev_caps(rest, Con{x, acc})

def len_caps_go(xs: List<&2, CapVar>, acc: U32) -> U32:
  match xs:
    case Nil{}: acc
    case Con{_, rest}: len_caps_go(rest, U32.add(acc, 1))

type WFVItem is Data:
  WFVItem{t: C.CTerm, bound: C.IntTrie<U32>}

type WFVSt is Data:
  WFVSt{stk: List<&2, WFVItem>, seen: C.IntTrie<U32>, acc: List<&2, CapVar>}

def wfv_push_terms(xs: List<&2, C.CTerm>, +bound: C.IntTrie<U32>, stk: List<&2, WFVItem>) -> List<&2, WFVItem>:
  match xs:
    case Nil{}: stk
    case Con{x, rest}: wfv_push_terms(rest, bound, Con{WFVItem{x, bound}, stk})

def wfv_add_bound(ids: List<&2, U32>, bound: C.IntTrie<U32>) -> C.IntTrie<U32>:
  match ids:
    case Nil{}: bound
    case Con{i, rest}: wfv_add_bound(rest, C.it_set(U32, bound, i, 1))

def wfv_cap_if(live: Bool, vid: U32, loc: U32, rest: List<&2, WFVItem>, seen: C.IntTrie<U32>, acc: List<&2, CapVar>) -> WFVSt:
  match live:
    case False{}: WFVSt{rest, seen, acc}
    case True{}:
      +v = vid
      WFVSt{rest, C.it_set(U32, seen, v, 1), Con{CapVar{v, loc}, acc}}

def wfv_check_seen(ms: Maybe<&2, U32>, vid: U32, loc: U32, rest: List<&2, WFVItem>, seen: C.IntTrie<U32>, acc: List<&2, CapVar>) -> WFVSt:
  match ms:
    case Some{_}: WFVSt{rest, seen, acc}
    case None{}:
      +l = loc
      wfv_cap_if(U32.is_ne(l, NO_LOC()), vid, l, rest, seen, acc)

def wfv_check_vns(mv: Maybe<&2, U32>, +vid: U32, rest: List<&2, WFVItem>, +seen: C.IntTrie<U32>, acc: List<&2, CapVar>) -> WFVSt:
  match mv:
    case None{}: WFVSt{rest, seen, acc}
    case Some{loc}: wfv_check_seen(C.it_get(U32, seen, vid), vid, loc, rest, seen, acc)

def wfv_check_bound(mb: Maybe<&2, U32>, +vid: U32, vns: C.IntTrie<U32>, rest: List<&2, WFVItem>, seen: C.IntTrie<U32>, acc: List<&2, CapVar>) -> WFVSt:
  match mb:
    case Some{_}: WFVSt{rest, seen, acc}
    case None{}: wfv_check_vns(C.it_get(U32, vns, vid), vid, rest, seen, acc)

def wfv_step(t: C.CTerm, +bound: C.IntTrie<U32>, vns: C.IntTrie<U32>, rest: List<&2, WFVItem>, seen: C.IntTrie<U32>, acc: List<&2, CapVar>) -> WFVSt:
  match t:
    case C.CVar{_, +i, False{}, _}:
      wfv_check_bound(C.it_get(U32, bound, i), i, vns, rest, seen, acc)
    case C.CAnn{x, _}:
      WFVSt{Con{WFVItem{x, bound}, rest}, seen, acc}
    case C.CRwt{_, _, b}:
      WFVSt{Con{WFVItem{b, bound}, rest}, seen, acc}
    case C.CApp{fn, x}:
      WFVSt{Con{WFVItem{fn, bound}, Con{WFVItem{x, bound}, rest}}, seen, acc}
    case C.CLam{_, i, _, b}:
      WFVSt{Con{WFVItem{b, C.it_set(U32, bound, i, 1)}, rest}, seen, acc}
    case C.CLet{_, ids, _, vs, b}:
      b2 = wfv_add_bound(ids, bound)
      WFVSt{wfv_push_terms(vs, bound, Con{WFVItem{b, b2}, rest}), seen, acc}
    case C.CCtr{_, xs}:
      WFVSt{wfv_push_terms(xs, bound, rest), seen, acc}
    case C.CMat{_, h, m}:
      WFVSt{Con{WFVItem{h, bound}, Con{WFVItem{m, bound}, rest}}, seen, acc}
    case _:
      WFVSt{rest, seen, acc}

def free_cap_vars_loop(fuel: Nat, +vns: C.IntTrie<U32>, st: WFVSt) -> List<&2, CapVar>:
  match fuel st:
    case 0n WFVSt{_, _, acc}: rev_caps(acc, Nil{})
    case 1n+f WFVSt{Nil{}, _, acc}: rev_caps(acc, Nil{})
    case 1n+f WFVSt{Con{WFVItem{t, bound}, rest}, seen, acc}:
      free_cap_vars_loop(f, vns, wfv_step(t, bound, vns, rest, seen, acc))

def free_cap_vars(tm: C.CTerm, vns: C.IntTrie<U32>) -> List<&2, CapVar>:
  free_cap_vars_loop(2000000n, vns, WFVSt{Con{WFVItem{tm, C.ITEmp{}}, Nil{}}, C.ITEmp{}, Nil{}})

# ---- Intrinsic Bytecode Emitter (args ALREADY pushed on WASM stack as i64) ----

def emit_f32_un_core(op_kind: U32, c: List<&2, U32>) -> List<&2, U32>:
  match op_kind:
    case 0: W.op_f32_neg(c)
    case 1: W.op_f32_sqrt(c)
    case 2: W.op_f32_floor(c)
    case 3: W.op_f32_ceil(c)
    case 4: W.op_f32_trunc(c)
    case 5: W.op_f32_abs(c)
    case imp_id: W.op_call(imp_id, c)

def emit_f32_un_op(op_kind: U32, c: List<&2, U32>) -> List<&2, U32>:
  c1 = W.op_f32_reinterpret_i32(W.op_i32_wrap_i64(c))
  c2 = emit_f32_un_core(op_kind, c1)
  W.op_i64_extend_i32_u(W.op_i32_reinterpret_f32(c2))

def emit_f32_bin_core(op_kind: U32, c: List<&2, U32>) -> List<&2, U32>:
  match op_kind:
    case 0: W.op_f32_add(c)
    case 1: W.op_f32_sub(c)
    case 2: W.op_f32_mul(c)
    case 3: W.op_f32_div(c)
    case imp_id: W.op_call(imp_id, c)

def emit_f32_bin_op(op_kind: U32, +tmp_loc: U32, c: List<&2, U32>) -> List<&2, U32>:
  c = W.op_local_set(tmp_loc, c)
  c = W.op_f32_reinterpret_i32(W.op_i32_wrap_i64(c))
  c = W.op_f32_reinterpret_i32(W.op_i32_wrap_i64(W.op_local_get(tmp_loc, c)))
  c = emit_f32_bin_core(op_kind, c)
  W.op_i64_extend_i32_u(W.op_i32_reinterpret_f32(c))

def emit_f32_cmp_core(op_kind: U32, c: List<&2, U32>) -> List<&2, U32>:
  match op_kind:
    case 0: W.op_f32_eq(c)
    case 1: W.op_f32_ne(c)
    case 2: W.op_f32_lt(c)
    case 3: W.op_f32_le(c)
    case 4: W.op_f32_gt(c)
    case _: W.op_f32_ge(c)

def emit_f32_cmp_op(op_kind: U32, +tmp_loc: U32, c: List<&2, U32>) -> List<&2, U32>:
  c = W.op_local_set(tmp_loc, c)
  c = W.op_f32_reinterpret_i32(W.op_i32_wrap_i64(c))
  c = W.op_f32_reinterpret_i32(W.op_i32_wrap_i64(W.op_local_get(tmp_loc, c)))
  W.op_i64_extend_i32_u(emit_f32_cmp_core(op_kind, c))

def emit_u32_bin_core(op_kind: U32, c: List<&2, U32>) -> List<&2, U32>:
  match op_kind:
    case 0: W.op_i32_add(c)
    case 1: W.op_i32_sub(c)
    case 2: W.op_i32_mul(c)
    case 3: W.op_i32_eq(c)
    case 4: W.op_i32_ne(c)
    case 5: W.op_i32_lt_u(c)
    case 6: W.op_i32_le_u(c)
    case 7: W.op_i32_gt_u(c)
    case _: W.op_i32_ge_u(c)

def emit_u32_bin_op(op_kind: U32, +tmp_loc: U32, c: List<&2, U32>) -> List<&2, U32>:
  c = W.op_local_set(tmp_loc, c)
  c = W.op_i32_wrap_i64(c)
  c = W.op_i32_wrap_i64(W.op_local_get(tmp_loc, c))
  W.op_i64_extend_i32_u(emit_u32_bin_core(op_kind, c))

type IntrOp is Data:
  IOpU32Bin{k: U32}
  IOpU32And{}
  IOpU32Or{}
  IOpU32Xor{}
  IOpU32Inc{}
  IOpU32Shl{}
  IOpU32Shr{}
  IOpU32Not{}
  IOpU32IsZero{}
  IOpU32ToF32{}
  IOpU32FromNat{}
  IOpId{}
  IOpCall{fid: U32}
  IOpF32Bin{k: U32}
  IOpF32Cmp{k: U32}
  IOpF32Un{k: U32}
  IOpF32FromNat{}
  IOpNatAdd{}
  IOpNatDouble{}
  IOpNatIsLt{}
  IOpArrNew{}
  IOpArrAtomic{op: U32, has_v2: Bool}
  IOpUnknown{}

type IntrPair is Data:
  IntrPair{name: String, op: IntrOp}

def scan_intr_step(rest: List<&2, IntrPair>, eq: Bool, op: IntrOp, +sfx: List<&2, U32>) -> IntrOp:
  match rest eq:
    case _ True{}: op
    case Nil{} False{}: IOpUnknown{}
    case Con{IntrPair{n2, o2}, r2} False{}:
      scan_intr_step(r2, EJS.bs_eq_str(sfx, n2), o2, sfx)

def scan_intr(xs: List<&2, IntrPair>, +sfx: List<&2, U32>) -> IntrOp:
  match xs:
    case Nil{}: IOpUnknown{}
    case Con{IntrPair{n, o}, rest}:
      scan_intr_step(rest, EJS.bs_eq_str(sfx, n), o, sfx)

def u32_intr_ops() -> List<&2, IntrPair>:
  [
    IntrPair{"add", IOpU32Bin{0}},
    IntrPair{"sub", IOpU32Bin{1}},
    IntrPair{"mul", IOpU32Bin{2}},
    IntrPair{"and", IOpU32And{}},
    IntrPair{"or", IOpU32Or{}},
    IntrPair{"xor", IOpU32Xor{}},
    IntrPair{"div", IOpCall{RT.FN_U32_DIV()}},
    IntrPair{"mod", IOpCall{RT.FN_U32_MOD()}},
    IntrPair{"is_eq", IOpU32Bin{3}},
    IntrPair{"is_ne", IOpU32Bin{4}},
    IntrPair{"is_lt", IOpU32Bin{5}},
    IntrPair{"is_le", IOpU32Bin{6}},
    IntrPair{"is_gt", IOpU32Bin{7}},
    IntrPair{"is_ge", IOpU32Bin{8}},
    IntrPair{"inc", IOpU32Inc{}},
    IntrPair{"shl", IOpU32Shl{}},
    IntrPair{"shr", IOpU32Shr{}},
    IntrPair{"shln", IOpCall{RT.FN_U32_SHLN()}},
    IntrPair{"shrn", IOpCall{RT.FN_U32_SHRN()}},
    IntrPair{"not", IOpU32Not{}},
    IntrPair{"is_zero", IOpU32IsZero{}},
    IntrPair{"cmp", IOpCall{RT.FN_U32_CMP()}},
    IntrPair{"to_f32", IOpU32ToF32{}},
    IntrPair{"to_nat", IOpId{}},
    IntrPair{"from_nat", IOpU32FromNat{}}
  ]

def f32_intr_ops() -> List<&2, IntrPair>:
  [
    IntrPair{"add", IOpF32Bin{0}},
    IntrPair{"sub", IOpF32Bin{1}},
    IntrPair{"mul", IOpF32Bin{2}},
    IntrPair{"div", IOpF32Bin{3}},
    IntrPair{"neg", IOpF32Un{0}},
    IntrPair{"is_eq", IOpF32Cmp{0}},
    IntrPair{"is_ne", IOpF32Cmp{1}},
    IntrPair{"is_lt", IOpF32Cmp{2}},
    IntrPair{"is_le", IOpF32Cmp{3}},
    IntrPair{"is_gt", IOpF32Cmp{4}},
    IntrPair{"is_ge", IOpF32Cmp{5}},
    IntrPair{"sqrt", IOpF32Un{1}},
    IntrPair{"floor", IOpF32Un{2}},
    IntrPair{"ceil", IOpF32Un{3}},
    IntrPair{"trunc", IOpF32Un{4}},
    IntrPair{"abs", IOpF32Un{5}},
    IntrPair{"exp", IOpF32Un{RT.IMP_F32_EXP()}},
    IntrPair{"log", IOpF32Un{RT.IMP_F32_LOG()}},
    IntrPair{"log2", IOpF32Un{RT.IMP_F32_LOG2()}},
    IntrPair{"log10", IOpF32Un{RT.IMP_F32_LOG10()}},
    IntrPair{"sin", IOpF32Un{RT.IMP_F32_SIN()}},
    IntrPair{"cos", IOpF32Un{RT.IMP_F32_COS()}},
    IntrPair{"tan", IOpF32Un{RT.IMP_F32_TAN()}},
    IntrPair{"asin", IOpF32Un{RT.IMP_F32_ASIN()}},
    IntrPair{"acos", IOpF32Un{RT.IMP_F32_ACOS()}},
    IntrPair{"atan", IOpF32Un{RT.IMP_F32_ATAN()}},
    IntrPair{"sinh", IOpF32Un{RT.IMP_F32_SINH()}},
    IntrPair{"cosh", IOpF32Un{RT.IMP_F32_COSH()}},
    IntrPair{"tanh", IOpF32Un{RT.IMP_F32_TANH()}},
    IntrPair{"atan2", IOpF32Bin{RT.IMP_F32_ATAN2()}},
    IntrPair{"pow", IOpF32Bin{RT.IMP_F32_POW()}},
    IntrPair{"mod", IOpF32Bin{RT.IMP_F32_MOD()}},
    IntrPair{"to_u32", IOpCall{RT.FN_F32_TO_U32()}},
    IntrPair{"bits", IOpId{}},
    IntrPair{"show", IOpCall{RT.FN_F32_SHOW()}},
    IntrPair{"read", IOpCall{RT.FN_F32_READ()}},
    IntrPair{"from_nat", IOpF32FromNat{}}
  ]

def nat_intr_ops() -> List<&2, IntrPair>:
  [
    IntrPair{"add", IOpNatAdd{}},
    IntrPair{"double", IOpNatDouble{}},
    IntrPair{"mul", IOpCall{RT.FN_NAT_MUL()}},
    IntrPair{"cmp", IOpCall{RT.FN_NAT_CMP()}},
    IntrPair{"sub", IOpCall{RT.FN_NAT_SUB()}},
    IntrPair{"is_lt", IOpNatIsLt{}},
    IntrPair{"min", IOpCall{RT.FN_NAT_MIN()}},
    IntrPair{"max", IOpCall{RT.FN_NAT_MAX()}},
    IntrPair{"divmod", IOpCall{RT.FN_NAT_DIVMOD()}}
  ]

def arr_intr_ops() -> List<&2, IntrPair>:
  [
    IntrPair{"new", IOpArrNew{}},
    IntrPair{"set", IOpCall{RT.FN_ARR_SET()}},
    IntrPair{"get", IOpCall{RT.FN_ARR_GET()}},
    IntrPair{"get_unchecked", IOpCall{RT.FN_ARR_GET_UNCHECKED()}},
    IntrPair{"swap", IOpCall{RT.FN_ARR_SWAP()}},
    IntrPair{"size", IOpCall{RT.FN_ARR_SIZE()}},
    IntrPair{"clone", IOpCall{RT.FN_ARR_CLONE()}},
    IntrPair{"atomic.add", IOpArrAtomic{0, False{}}},
    IntrPair{"atomic.min", IOpArrAtomic{1, False{}}},
    IntrPair{"atomic.max", IOpArrAtomic{2, False{}}},
    IntrPair{"atomic.and", IOpArrAtomic{3, False{}}},
    IntrPair{"atomic.or", IOpArrAtomic{4, False{}}},
    IntrPair{"atomic.xor", IOpArrAtomic{5, False{}}},
    IntrPair{"atomic.exch", IOpArrAtomic{6, False{}}},
    IntrPair{"atomic.cas", IOpArrAtomic{7, True{}}},
    IntrPair{"atomic.fadd", IOpArrAtomic{8, False{}}}
  ]

def bool_intr_ops() -> List<&2, IntrPair>:
  [
    IntrPair{"or", IOpU32Or{}},
    IntrPair{"xor", IOpU32Xor{}}
  ]

def str_intr_ops() -> List<&2, IntrPair>:
  [
    IntrPair{"append", IOpCall{RT.FN_STR_APPEND()}},
    IntrPair{"contains", IOpCall{RT.FN_STR_CONTAINS()}},
    IntrPair{"eq", IOpCall{RT.FN_STR_EQ()}},
    IntrPair{"length", IOpCall{RT.FN_STR_LEN()}}
  ]

def lookup_intr_2(is_arr: Bool, is_bool: Bool, is_str: Bool, sfx: List<&2, U32>) -> IntrOp:
  match is_arr is_bool is_str:
    case True{} _ _: scan_intr(arr_intr_ops(), sfx)
    case False{} True{} _: scan_intr(bool_intr_ops(), sfx)
    case False{} False{} True{}: scan_intr(str_intr_ops(), sfx)
    case False{} False{} False{}: IOpUnknown{}

def lookup_intr_1(is_u32: Bool, is_f32: Bool, is_nat: Bool, +pfx: List<&2, U32>, sfx: List<&2, U32>) -> IntrOp:
  match is_u32 is_f32 is_nat:
    case True{} _ _: scan_intr(u32_intr_ops(), sfx)
    case False{} True{} _: scan_intr(f32_intr_ops(), sfx)
    case False{} False{} True{}: scan_intr(nat_intr_ops(), sfx)
    case False{} False{} False{}:
      lookup_intr_2(EJS.bs_eq_str(pfx, "Array"), EJS.bs_eq_str(pfx, "Bool"), EJS.bs_eq_str(pfx, "String"), sfx)

def lookup_intr_dot(ds: C.DotSplit) -> IntrOp:
  match ds:
    case C.DotNone{}: IOpUnknown{}
    case C.DotSome{+pfx, sfx}:
      lookup_intr_1(EJS.bs_eq_str(pfx, "U32"), EJS.bs_eq_str(pfx, "F32"), EJS.bs_eq_str(pfx, "Nat"), pfx, sfx)

def lookup_intr(k: List<&2, U32>) -> IntrOp:
  lookup_intr_dot(C.split_first_dot(k))

def opt_u32_0(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{v}: v
    case None{}: 0

# Emit intrinsic given evaluated arg locals (already popped or on stack).
# For simplicity, we push args onto stack, except Array.atomic which prepends op_id before args!
def push_atomic_v2(has_v2: Bool, c: List<&2, U32>) -> List<&2, U32>:
  match has_v2:
    case True{}: c
    case False{}: W.op_i64_const_u32(0, c)

def emit_intr_op(op: IntrOp, mlgs: Maybe<&2, U32>, tmp_loc: U32, c: List<&2, U32>) -> List<&2, U32>:
  match op:
    case IOpU32Bin{k}: emit_u32_bin_op(k, tmp_loc, c)
    case IOpU32And{}: W.op_i64_and(c)
    case IOpU32Or{}: W.op_i64_or(c)
    case IOpU32Xor{}: W.op_i64_xor(c)
    case IOpU32Inc{}:
      W.op_i64_extend_i32_u(W.op_i32_add(W.op_i32_const(1, W.op_i32_wrap_i64(c))))
    case IOpU32Shl{}:
      W.op_i64_extend_i32_u(W.op_i32_shl(W.op_i32_const(1, W.op_i32_wrap_i64(c))))
    case IOpU32Shr{}:
      W.op_i64_extend_i32_u(W.op_i32_shr_u(W.op_i32_const(1, W.op_i32_wrap_i64(c))))
    case IOpU32Not{}:
      W.op_i64_extend_i32_u(W.op_i32_xor(W.op_i32_const(4294967295, W.op_i32_wrap_i64(c))))
    case IOpU32IsZero{}:
      W.op_i64_extend_i32_u(W.op_i32_eqz(W.op_i32_wrap_i64(c)))
    case IOpU32ToF32{}:
      W.op_i64_extend_i32_u(W.op_i32_reinterpret_f32(W.op_f32_convert_i32_u(W.op_i32_wrap_i64(c))))
    case IOpU32FromNat{}:
      W.op_i64_and(W.op_i64_const(4294967295, 0, c))
    case IOpId{}: c
    case IOpCall{fid}: W.op_call(fid, c)
    case IOpF32Bin{k}: emit_f32_bin_op(k, tmp_loc, c)
    case IOpF32Cmp{k}: emit_f32_cmp_op(k, tmp_loc, c)
    case IOpF32Un{k}: emit_f32_un_op(k, c)
    case IOpF32FromNat{}:
      W.op_i64_extend_i32_u(W.op_i32_reinterpret_f32(W.op_f32_convert_i64_u(c)))
    case IOpNatAdd{}:
      W.op_call(RT.FN_NAT_CHK(), W.op_i64_add(c))
    case IOpNatDouble{}:
      W.op_call(RT.FN_NAT_CHK(), W.op_i64_shl(W.op_i64_const_u32(1, c)))
    case IOpNatIsLt{}:
      W.op_i64_extend_i32_u(W.op_i64_lt_u(c))
    case IOpArrNew{}:
      W.op_call(RT.FN_ARR_NEW(), W.op_i32_const(opt_u32_0(mlgs), c))
    case IOpArrAtomic{_, has_v2}:
      W.op_call(RT.FN_ARR_ATOMIC(), push_atomic_v2(has_v2, c))
    case IOpUnknown{}:
      W.op_unreach(c)

def emit_intr_prefix(op: IntrOp, c: List<&2, U32>) -> List<&2, U32>:
  match op:
    case IOpArrAtomic{aid, _}:
      W.op_i32_const(aid, c)
    case _:
      c

# ---- Match Branch Descriptor ----

type WCond is Data:
  WCAlways{}
  WCBitMask{scrut: U32, bits: U32, val: U32}
  WCBoolFalse{scrut: U32}
  WCBoolTrue{scrut: U32}
  WCZero{scrut: U32}
  WCNonZero{scrut: U32}
  WCArrLeaf{scrut: U32}
  WCArrNode{scrut: U32}
  WCCtrTag{scrut: U32, cid: U32}
  WCIoOpTag{scrut: U32}

type WFieldKind is Data:
  WFNone{}
  WFLitWord{scrut: U32, bits: U32, flds: U32}
  WFNatPred{scrut: U32}
  WFPassLocal{loc: U32}
  WFStrCon{scrut: U32}
  WFArrLeaf{scrut: U32}
  WFArrNode{scrut: U32}
  WFCtrFields{scrut: U32, nfields: U32}

type WBranch is Data:
  WBranch{cond: WCond, fk: WFieldKind, body: C.CTerm, mty: Maybe<&2, C.CTerm>}

def rev_wbranches(xs: List<&2, WBranch>, acc: List<&2, WBranch>) -> List<&2, WBranch>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: rev_wbranches(rest, Con{x, acc})

def app_wbranches(xs: List<&2, WBranch>, ys: List<&2, WBranch>) -> List<&2, WBranch>:
  rev_wbranches(rev_wbranches(xs, Nil{}), ys)

def emit_bitmask_cond(ge32: Bool, is0: Bool, bits: U32, val: U32, c1: List<&2, U32>) -> List<&2, U32>:
  match ge32 is0:
    case True{} _:
      W.op_i32_eq(W.op_i32_const(val, c1))
    case False{} True{}:
      W.op_i32_const(1, W.op_drop(c1))
    case False{} False{}:
      mask = U32.sub(U32.shln(1, U32.to_nat(bits)), 1)
      W.op_i32_eq(W.op_i32_const(val, W.op_i32_and(W.op_i32_const(mask, c1))))

def emit_wcond(cond: WCond, c: List<&2, U32>) -> List<&2, U32>:
  match cond:
    case WCAlways{}: W.op_i32_const(1, c)
    case WCBitMask{s, +bits, val}:
      c1 = W.op_i32_wrap_i64(W.op_local_get(s, c))
      emit_bitmask_cond(U32.is_ge(bits, 32), U32.is_eq(bits, 0), bits, val, c1)
    case WCBoolFalse{s}: W.op_i64_eqz(W.op_local_get(s, c))
    case WCBoolTrue{s}: W.op_i32_wrap_i64(W.op_local_get(s, c))
    case WCZero{s}: W.op_i64_eqz(W.op_local_get(s, c))
    case WCNonZero{s}: W.op_i64_ne(W.op_i64_const_u32(0, W.op_local_get(s, c)))
    case WCArrLeaf{s}:
      c1 = W.op_i64_load(0, W.op_i32_wrap_i64(W.op_local_get(s, c)))
      W.op_i64_eq(W.op_i64_const_u32(1, c1))
    case WCArrNode{s}:
      c1 = W.op_i64_load(0, W.op_i32_wrap_i64(W.op_local_get(s, c)))
      W.op_i64_ne(W.op_i64_const_u32(1, c1))
    case WCCtrTag{s, cid}:
      c1 = W.op_i32_wrap_i64(W.op_i64_shr_u(W.op_i64_const_u32(32, W.op_local_get(s, c))))
      W.op_i32_eq(W.op_i32_const(cid, c1))
    case WCIoOpTag{+s}:
      t0 = W.op_i32_eq(W.op_i32_const(RT.CID_EMIT(), W.op_i32_wrap_i64(W.op_i64_shr_u(W.op_i64_const_u32(32, W.op_local_get(s, c))))))
      t1 = W.op_i32_eq(W.op_i32_const(RT.CID_EXIT(), W.op_i32_wrap_i64(W.op_i64_shr_u(W.op_i64_const_u32(32, W.op_local_get(s, t0))))))
      t2 = W.op_i32_or(t1)
      t3 = W.op_i32_eq(W.op_i32_const(RT.CID_HALT(), W.op_i32_wrap_i64(W.op_i64_shr_u(W.op_i64_const_u32(32, W.op_local_get(s, t2))))))
      W.op_i32_or(t3)

type FieldEmitOut is Data:
  FieldEmitOut{locs: List<&2, U32>, next_loc: U32, code: List<&2, U32>}

def feo_locs(x: FieldEmitOut) -> List<&2, U32>:
  match x:
    case FieldEmitOut{a, _, _}: a

def feo_nloc(x: FieldEmitOut) -> U32:
  match x:
    case FieldEmitOut{_, b, _}: b

def feo_code(x: FieldEmitOut) -> List<&2, U32>:
  match x:
    case FieldEmitOut{_, _, c}: c

def emit_ctr_field_loads(fuel: Nat, +scrut: U32, idx: U32, +nloc: U32, acc_locs: List<&2, U32>, c: List<&2, U32>) -> FieldEmitOut:
  match fuel:
    case 0n:
      FieldEmitOut{rev_u32s(acc_locs), nloc, c}
    case 1n+f:
      +i = idx
      c1 = W.op_local_set(nloc, W.op_i64_load(U32.mul(i, 8), W.op_i32_wrap_i64(W.op_local_get(scrut, c))))
      emit_ctr_field_loads(f, scrut, U32.add(i, 1), U32.add(nloc, 1), Con{nloc, acc_locs}, c1)

def emit_lit_word_flds(is0: Bool, is1: Bool, +s: U32, +bits: U32, +nloc: U32, c: List<&2, U32>) -> FieldEmitOut:
  match is0 is1:
    case True{} _:
      FieldEmitOut{Nil{}, nloc, c}
    case False{} True{}:
      c1 = W.op_local_set(nloc, W.op_call(RT.FN_U32_TO_WORD_AT(), W.op_i32_const(bits, W.op_i32_wrap_i64(W.op_local_get(s, c)))))
      FieldEmitOut{Con{nloc, Nil{}}, U32.add(nloc, 1), c1}
    case False{} False{}:
      +l0 = nloc
      +l1 = U32.add(nloc, 1)
      c1 = W.op_local_set(l0, W.op_i64_extend_i32_u(W.op_i32_and(W.op_i32_const(1, W.op_i32_shr_u(W.op_i32_const(bits, W.op_i32_wrap_i64(W.op_local_get(s, c))))))))
      c2 = W.op_local_set(l1, W.op_call(RT.FN_U32_TO_WORD_AT(), W.op_i32_const(U32.add(bits, 1), W.op_i32_wrap_i64(W.op_local_get(s, c1)))))
      FieldEmitOut{[l0, l1], U32.add(nloc, 2), c2}

def emit_wfields(fk: WFieldKind, +nloc: U32, c: List<&2, U32>) -> FieldEmitOut:
  match fk:
    case WFNone{}:
      FieldEmitOut{Nil{}, nloc, c}
    case WFPassLocal{loc}:
      FieldEmitOut{Con{loc, Nil{}}, nloc, c}
    case WFNatPred{s}:
      c1 = W.op_local_set(nloc, W.op_i64_sub(W.op_i64_const_u32(1, W.op_local_get(s, c))))
      FieldEmitOut{Con{nloc, Nil{}}, U32.add(nloc, 1), c1}
    case WFStrCon{+s}:
      +l0 = nloc
      +l1 = U32.add(nloc, 1)
      c1 = W.op_local_set(l0, W.op_i64_load(0, W.op_i32_wrap_i64(W.op_local_get(s, c))))
      c2 = W.op_local_set(l1, W.op_i64_load(8, W.op_i32_wrap_i64(W.op_local_get(s, c1))))
      FieldEmitOut{[l0, l1], U32.add(nloc, 2), c2}
    case WFArrLeaf{s}:
      c1 = W.op_local_set(nloc, W.op_i64_load(8, W.op_i32_wrap_i64(W.op_local_get(s, c))))
      FieldEmitOut{Con{nloc, Nil{}}, U32.add(nloc, 1), c1}
    case WFArrNode{+s}:
      +lhalf = nloc
      +l0 = U32.add(nloc, 1)
      +l1 = U32.add(nloc, 2)
      c1 = W.op_local_set(lhalf, W.op_i64_shr_u(W.op_i64_const_u32(1, W.op_i64_load(0, W.op_i32_wrap_i64(W.op_local_get(s, c))))))
      c2 = W.op_local_set(l0, W.op_call(RT.FN_ARR_SLICE(), W.op_i32_wrap_i64(W.op_local_get(lhalf, W.op_i32_const(0, W.op_local_get(s, c1))))))
      c3 = W.op_local_set(l1, W.op_call(RT.FN_ARR_SLICE(), W.op_i32_wrap_i64(W.op_local_get(lhalf, W.op_i32_wrap_i64(W.op_local_get(lhalf, W.op_local_get(s, c2)))))))
      FieldEmitOut{[l0, l1], U32.add(nloc, 3), c3}
    case WFLitWord{s, bits, +flds}:
      emit_lit_word_flds(U32.is_eq(flds, 0), U32.is_eq(flds, 1), s, bits, nloc, c)
    case WFCtrFields{s, nf}:
      emit_ctr_field_loads(U32.to_nat(nf), s, 0, nloc, Nil{}, c)

# ---- CEK WASM Codegen Machine ----

type SavedFnCtx is Data:
  SavedFnCtx{
    code: List<&2, U32>,
    nloc: U32,
    loop_depth: U32,
    pc_loc: U32
  }

type WState is Data:
  WFuncSt{tm: C.CTerm, mty: Maybe<&2, C.CTerm>, args: List<&2, U32>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>, tmpl_left: U32}
  WExprSt{tm: C.CTerm, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>}
  WArgListSt{xs: List<&2, EJS.TypedArg>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>}
  WCtrFldsSt{xs: List<&2, EJS.TypedArg>, idx: U32, ptr_loc: U32, cid: U32, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>}
  WLetsSt{bs: List<&2, EJS.LetBind>, body: C.CTerm, is_func: Bool, mty: Maybe<&2, C.CTerm>, args: List<&2, U32>, outer_te: C.IntTrie<C.CTerm>, outer_vns: C.IntTrie<U32>, new_te: C.IntTrie<C.CTerm>, new_vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>}
  WBranchesSt{bs: List<&2, WBranch>, rest_args: List<&2, U32>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>}
  WRetExpr{}
  WRetStmt{}

type WK is Data:
  WKReturn{}
  WKArgMore{more: List<&2, EJS.TypedArg>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>}
  WKCtrFldNext{more: List<&2, EJS.TypedArg>, idx: U32, ptr_loc: U32, cid: U32, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>}
  WKLetVal{lid: U32, v_ty: Maybe<&2, C.CTerm>, rest_bs: List<&2, EJS.LetBind>, body: C.CTerm, is_func: Bool, mty: Maybe<&2, C.CTerm>, args: List<&2, U32>, outer_te: C.IntTrie<C.CTerm>, outer_vns: C.IntTrie<U32>, new_te: C.IntTrie<C.CTerm>, new_vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>}
  WKCallDef{fid: U32, tail: Bool}
  WKCallLoop{at: U32, nargs: U32, multi: Bool}
  WKCallForPart{fid: U32, nargs: U32}
  WKCallIntr{op: IntrOp, mlgs: Maybe<&2, U32>}
  WKCloApplyF{arg: EJS.TypedArg, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, tail: Bool}
  WKCloApplyX{tail: Bool}
  WKCallRt1{fid: U32}
  WKNatAdd{n: U32}
  WKSConH{tl: C.CTerm, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>}
  WKSConT{}
  WKANodeA{b: C.CTerm, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>}
  WKANodeB{}
  WKCloseClo{clo_fid: U32, clo_tidx: U32, caps: List<&2, CapVar>, saved: SavedFnCtx}
  WKBranchElse{brest: List<&2, WBranch>, rest_args: List<&2, U32>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>, old_ld: U32}
  WKBranchEnd{old_ld: U32}

type WMach is Data:
  WMRun{st: WState, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, loop_depth: U32, pc_loc: U32, g: WGlobal}
  WMDone{code: List<&2, U32>, nloc: U32, g: WGlobal}
  WMErr{msg: String}

def emit_pop_args_rev(fuel: Nat, i: U32, c: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n: c
    case 1n+f:
      +i2 = U32.sub(i, 1)
      emit_pop_args_rev(f, i2, W.op_local_set(i2, c))

def emit_store_caps(caps: List<&2, CapVar>, +ptr_loc: U32, idx: U32, c: List<&2, U32>) -> List<&2, U32>:
  match caps:
    case Nil{}: c
    case Con{CapVar{_, oloc}, rest}:
      +i = idx
      c1 = W.op_i64_store(U32.add(8, U32.mul(i, 8)), W.op_local_get(oloc, W.op_i32_wrap_i64(W.op_local_get(ptr_loc, c))))
      emit_store_caps(rest, ptr_loc, U32.add(i, 1), c1)

def emit_load_caps_go(caps: List<&2, CapVar>, idx: U32, +nloc: U32, vns: C.IntTrie<U32>, c: List<&2, U32>) -> FieldEmitOut:
  match caps:
    case Nil{}: FieldEmitOut{Nil{}, nloc, c}
    case Con{CapVar{vid, _}, rest}:
      +i = idx
      c1 = W.op_local_set(nloc, W.op_i64_load(U32.add(8, U32.mul(i, 8)), W.op_local_get(0, c)))
      emit_load_caps_go(rest, U32.add(i, 1), U32.add(nloc, 1), C.it_set(U32, vns, vid, nloc), c1)

def bind_caps_vns(caps: List<&2, CapVar>, +nloc: U32, vns: C.IntTrie<U32>) -> C.IntTrie<U32>:
  match caps:
    case Nil{}: vns
    case Con{CapVar{vid, _}, rest}:
      bind_caps_vns(rest, U32.add(nloc, 1), C.it_set(U32, vns, vid, nloc))

# Emit foreign partial application closure: stack has [arg0, ..., arg_{nargs-1}]
# Creates closure wrapper (env: i32, k: i64) -> call fid(env.cap0.., k)
def emit_for_part_loads(fuel: Nat, idx: U32, c: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n: c
    case 1n+f:
      +i = idx
      c1 = W.op_i64_load(U32.add(8, U32.mul(i, 8)), W.op_local_get(0, c))
      emit_for_part_loads(f, U32.add(i, 1), c1)

def emit_for_part_stores(fuel: Nat, idx: U32, +ptr_loc: U32, +tmp_loc: U32, c: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n: c
    case 1n+f:
      +i = U32.sub(idx, 1)
      c1 = W.op_local_set(tmp_loc, c)
      c2 = W.op_i64_store(U32.add(8, U32.mul(i, 8)), W.op_local_get(tmp_loc, W.op_i32_wrap_i64(W.op_local_get(ptr_loc, c1))))
      emit_for_part_stores(f, i, ptr_loc, tmp_loc, c2)

def finish_for_part(fid: U32, +nargs: U32, ks: List<&2, WK>, code: List<&2, U32>, +nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  +_ca = wg_alloc_clo(g)
  +cfid = ca_fid(_ca)
  +ctidx = ca_tidx(_ca)
  g1 = ca_g(_ca)
  # Build wrapper function body: load nargs caps from env(0), get k(1), call fid
  w0 = emit_for_part_loads(U32.to_nat(nargs), 0, Nil{})
  w1 = W.op_call(fid, W.op_local_get(1, w0))
  wbody = W.encode_func_body(Nil{}, w1, Nil{})
  g2 = wg_set_func(g1, cfid, RT.T_CLO(), wbody)
  # In caller: pop nargs args from stack into fresh locals? Actually pop in reverse directly into alloc!
  # Allocate closure cell: 8 + nargs*8 bytes
  +ptr_loc = nloc
  +tmp_loc = U32.add(nloc, 1)
  # Save args in reverse: wait — we can alloc first? No, args are ALREADY on stack!
  # Pop args in reverse into scratch locals nloc+2 .. nloc+2+nargs-1? Better: alloc ptr AFTER? Wait: alloc takes 0 stack items!
  # Even simpler: i32.const (8 + nargs*8); call $alloc; i64.extend_i32_u; local.set ptr_loc leaves the nargs args untouched below it on the WASM stack!!
  sz = U32.add(8, U32.mul(nargs, 8))
  c1 = W.op_local_set(ptr_loc, W.op_i64_extend_i32_u(W.op_call(RT.FN_ALLOC(), W.op_i32_const(sz, code))))
  c2 = W.op_i32_store(0, W.op_i32_const(ctidx, W.op_i32_wrap_i64(W.op_local_get(ptr_loc, c1))))
  c3 = emit_for_part_stores(U32.to_nat(nargs), nargs, ptr_loc, tmp_loc, c2)
  c4 = W.op_local_get(ptr_loc, c3)
  WMRun{WRetExpr{}, ks, c4, U32.add(nloc, 2), ld, pc_loc, g2}

def emit_loop_set_pc(multi: Bool, pc_loc: U32, at: U32, c: List<&2, U32>) -> List<&2, U32>:
  match multi:
    case True{}: W.op_local_set(pc_loc, W.op_i64_const_u32(at, c))
    case False{}: c

def finish_arg_list(ks: List<&2, WK>, code: List<&2, U32>, +nloc: U32, +ld: U32, +pc_loc: U32, g: WGlobal) -> WMach:
  match ks:
    case Con{WKCallDef{fid, tail}, rest}:
      match tail:
        case True{}:
          c1 = W.op_return(W.op_call(fid, code))
          WMRun{WRetStmt{}, rest, c1, nloc, ld, pc_loc, g}
        case False{}:
          c1 = W.op_call(RT.FN_RUN_LOOP(), W.op_call(fid, code))
          WMRun{WRetExpr{}, rest, c1, nloc, ld, pc_loc, g}
    case Con{WKCallLoop{at, +nargs, multi}, rest}:
      c1 = emit_pop_args_rev(U32.to_nat(nargs), nargs, code)
      c2 = emit_loop_set_pc(multi, pc_loc, at, c1)
      c3 = W.op_br(ld, c2)
      WMRun{WRetStmt{}, rest, c3, nloc, ld, pc_loc, g}
    case Con{WKCallForPart{fid, nargs}, rest}:
      finish_for_part(fid, nargs, rest, code, nloc, ld, pc_loc, g)
    case Con{WKCallIntr{op, mlgs}, rest}:
      c1 = emit_intr_op(op, mlgs, nloc, code)
      WMRun{WRetExpr{}, rest, c1, U32.add(nloc, 1), ld, pc_loc, g}
    case _:
      WMErr{"wasm emit error: unexpected arg list continuation"}

def w_ret_expr(ks: List<&2, WK>, code: List<&2, U32>, +nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match ks:
    case Nil{}:
      WMDone{code, nloc, g}
    case Con{k, rest}:
      match k:
        case WKReturn{}:
          WMRun{WRetStmt{}, rest, W.op_return(code), nloc, ld, pc_loc, g}
        case WKArgMore{more, ty_env, vns}:
          WMRun{WArgListSt{more, ty_env, vns}, rest, code, nloc, ld, pc_loc, g}
        case WKCtrFldNext{more, +idx, ptr_loc, cid, ty_env, vns}:
          c1 = W.op_i64_store(U32.mul(idx, 8), code)
          WMRun{WCtrFldsSt{more, U32.add(idx, 1), ptr_loc, cid, ty_env, vns}, rest, c1, nloc, ld, pc_loc, g}
        case WKLetVal{+lid, mvty, rest_bs, body, is_func, mty, args, outer_te, outer_vns, new_te, new_vns, loop_defs}:
          c1 = W.op_local_set(nloc, code)
          new_te2 = EJS.set_opt_ty(new_te, lid, mvty)
          new_vns2 = C.it_set(U32, new_vns, lid, nloc)
          WMRun{WLetsSt{rest_bs, body, is_func, mty, args, outer_te, outer_vns, new_te2, new_vns2, loop_defs}, rest, c1, U32.add(nloc, 1), ld, pc_loc, g}
        case WKCloApplyF{EJS.TypedArg{ax, amty}, ty_env, vns, tail}:
          WMRun{WExprSt{ax, amty, ty_env, vns}, Con{WKCloApplyX{tail}, rest}, code, nloc, ld, pc_loc, g}
        case WKCloApplyX{tail}:
          match tail:
            case True{}:
              # stack has [f: i64, x: i64] -> set jmp_x = x, jmp_f = f, jmp_flag = 1, return 0
              c1 = W.op_global_set(RT.G_JMP_X(), code)
              c2 = W.op_global_set(RT.G_JMP_F(), c1)
              c3 = W.op_global_set(RT.G_JMP_FLAG(), W.op_i32_const(1, c2))
              c4 = W.op_return(W.op_i64_const_u32(0, c3))
              WMRun{WRetStmt{}, rest, c4, nloc, ld, pc_loc, g}
            case False{}:
              WMRun{WRetExpr{}, rest, W.op_call(RT.FN_APPLY(), code), nloc, ld, pc_loc, g}
        case WKCallRt1{fid}:
          WMRun{WRetExpr{}, rest, W.op_call(fid, code), nloc, ld, pc_loc, g}
        case WKNatAdd{n}:
          c1 = W.op_call(RT.FN_NAT_CHK(), W.op_i64_add(W.op_i64_const_u32(n, code)))
          WMRun{WRetExpr{}, rest, c1, nloc, ld, pc_loc, g}
        case WKSConH{tl, ty_env, vns}:
          WMRun{WExprSt{tl, Some{C.CADT{C.str_to_bytes("String"), Nil{}, Nil{}}}, ty_env, vns}, Con{WKSConT{}, rest}, code, nloc, ld, pc_loc, g}
        case WKSConT{}:
          WMRun{WRetExpr{}, rest, W.op_call(RT.FN_MK_SCON(), code), nloc, ld, pc_loc, g}
        case WKANodeA{b, ty_env, vns}:
          WMRun{WExprSt{b, None{}, ty_env, vns}, Con{WKANodeB{}, rest}, code, nloc, ld, pc_loc, g}
        case WKANodeB{}:
          WMRun{WRetExpr{}, rest, W.op_call(RT.FN_ARR_NODE(), code), nloc, ld, pc_loc, g}
        case _:
          WMErr{"wasm emit error: unexpected expr continuation"}

def make_extra_locals_if(is0: Bool, n_extra: U32) -> List<&2, W.LocalGroup>:
  match is0:
    case True{}: Nil{}
    case False{}: Con{W.LocalGroup{n_extra, W.VT_I64()}, Nil{}}

def make_extra_locals(+n_extra: U32) -> List<&2, W.LocalGroup>:
  make_extra_locals_if(U32.is_eq(n_extra, 0), n_extra)

def w_ret_stmt(ks: List<&2, WK>, code: List<&2, U32>, +nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match ks:
    case Nil{}:
      WMDone{code, nloc, g}
    case Con{WKCloseClo{clo_fid, +clo_tidx, +caps, SavedFnCtx{sc, +snloc, sld, spc}}, rest}:
      # Finalize closure function (params: 0=env:i32, 1=arg:i64, extra locals: 2..nloc-1 are i64)
      extra = pick_u32(U32.is_ge(nloc, 2), U32.sub(nloc, 2), 0)
      cbody = W.encode_func_body(make_extra_locals(extra), W.op_unreach(code), Nil{})
      g1 = wg_set_func(g, clo_fid, RT.T_CLO(), cbody)
      # In caller: allocate closure cell [tidx, cap0, cap1, ...]
      ncaps = len_caps_go(caps, 0)
      sz = U32.add(8, U32.mul(ncaps, 8))
      +ptr_loc = snloc
      c1 = W.op_local_set(ptr_loc, W.op_i64_extend_i32_u(W.op_call(RT.FN_ALLOC(), W.op_i32_const(sz, sc))))
      c2 = W.op_i32_store(0, W.op_i32_const(clo_tidx, W.op_i32_wrap_i64(W.op_local_get(ptr_loc, c1))))
      c3 = emit_store_caps(caps, ptr_loc, 0, c2)
      c4 = W.op_local_get(ptr_loc, c3)
      WMRun{WRetExpr{}, rest, c4, U32.add(snloc, 1), sld, spc, g1}
    case Con{WKBranchElse{brest, rest_args, ty_env, vns, loop_defs, +old_ld}, rest}:
      WMRun{WBranchesSt{brest, rest_args, ty_env, vns, loop_defs}, Con{WKBranchEnd{old_ld}, rest}, W.op_else(code), nloc, U32.add(old_ld, 1), pc_loc, g}
    case Con{WKBranchEnd{old_ld}, rest}:
      WMRun{WRetStmt{}, rest, W.op_end(code), nloc, old_ld, pc_loc, g}
    case _:
      WMErr{"wasm emit error: unexpected stmt continuation"}

# ---- Match Branch Builders ----

def build_wlit_branches(rows: List<&2, EJS.LitRow>, +scrut: U32, +mret: Maybe<&2, C.CTerm>, acc: List<&2, WBranch>) -> List<&2, WBranch>:
  match rows:
    case Nil{}: rev_wbranches(acc, Nil{})
    case Con{EJS.LitRow{arm, +bits, val, +flds}, rest}:
      bty = EJS.pick_opt_ty(U32.is_eq(flds, 0), mret)
      br : WBranch = WBranch{WCBitMask{scrut, bits, val}, WFLitWord{scrut, bits, flds}, arm, bty}
      build_wlit_branches(rest, scrut, mret, Con{br, acc})

def wb_str(is_nil: Bool, +scrut: U32, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> WBranch:
  match is_nil:
    case True{}: WBranch{WCZero{scrut}, WFNone{}, h, h_ty}
    case False{}: WBranch{WCNonZero{scrut}, WFStrCon{scrut}, h, h_ty}

def wb_arr(is_leaf: Bool, +scrut: U32, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> WBranch:
  match is_leaf:
    case True{}: WBranch{WCArrLeaf{scrut}, WFArrLeaf{scrut}, h, h_ty}
    case False{}: WBranch{WCArrNode{scrut}, WFArrNode{scrut}, h, h_ty}

def wb_bool(is_false: Bool, scrut: U32, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> WBranch:
  match is_false:
    case True{}: WBranch{WCBoolFalse{scrut}, WFNone{}, h, h_ty}
    case False{}: WBranch{WCBoolTrue{scrut}, WFNone{}, h, h_ty}

def wb_nat(is_zero: Bool, +scrut: U32, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> WBranch:
  match is_zero:
    case True{}: WBranch{WCZero{scrut}, WFNone{}, h, h_ty}
    case False{}: WBranch{WCNonZero{scrut}, WFNatPred{scrut}, h, h_ty}

def build_native_wbranch_2(is_str: Bool, is_arr: Bool, ck: List<&2, U32>, scrut: U32, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> Maybe<&2, WBranch>:
  match is_str is_arr:
    case True{} _: Some{wb_str(EJS.bs_eq_str(ck, "SNil"), scrut, h, h_ty)}
    case False{} True{}: Some{wb_arr(EJS.bs_eq_str(ck, "ALeaf"), scrut, h, h_ty)}
    case False{} False{}: None{}

def build_native_wbranch_1(is_bool: Bool, is_nat: Bool, is_chr: Bool, +adt_k: List<&2, U32>, ck: List<&2, U32>, scrut: U32, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> Maybe<&2, WBranch>:
  match is_bool is_nat is_chr:
    case True{} _ _: Some{wb_bool(EJS.bs_eq_str(ck, "False"), scrut, h, h_ty)}
    case False{} True{} _: Some{wb_nat(EJS.bs_eq_str(ck, "Zero"), scrut, h, h_ty)}
    case False{} False{} True{}: Some{WBranch{WCAlways{}, WFPassLocal{scrut}, h, h_ty}}
    case False{} False{} False{}:
      build_native_wbranch_2(EJS.bs_eq_str(adt_k, "String"), EJS.bs_eq_str(adt_k, "Array"), ck, scrut, h, h_ty)

def build_native_wbranch(+adt_k: List<&2, U32>, ck: List<&2, U32>, scrut: U32, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> Maybe<&2, WBranch>:
  build_native_wbranch_1(EJS.bs_eq_str(adt_k, "Bool"), EJS.bs_eq_str(adt_k, "Nat"), EJS.bs_eq_str(adt_k, "Char"), adt_k, ck, scrut, h, h_ty)

def count_live_doms(doms: List<&2, EJS.CDom>, +acc: U32) -> U32:
  match doms:
    case Nil{}: acc
    case Con{EJS.CDom{q, _, _, _}, rest}:
      count_live_doms(rest, pick_u32(EJS.quan_is_live(q), U32.add(acc, 1), acc))

type WBBuildOut is Data:
  WBBuildOut{bs: List<&2, WBranch>, g: WGlobal}

def wbb_bs(x: WBBuildOut) -> List<&2, WBranch>:
  match x:
    case WBBuildOut{a, _}: a

def wbb_g(x: WBBuildOut) -> WGlobal:
  match x:
    case WBBuildOut{_, b}: b

type WBOOne is Data:
  WBOOne{br: WBranch, g: WGlobal}

def wbo_br(x: WBOOne) -> WBranch:
  match x:
    case WBOOne{a, _}: a

def wbo_g(x: WBOOne) -> WGlobal:
  match x:
    case WBOOne{_, b}: b

def ma_arms(x: EJS.MatArmsOut) -> List<&2, EJS.MatArm>:
  match x:
    case EJS.MatArmsOut{a, _}: a

def ma_end(x: EJS.MatArmsOut) -> C.CTerm:
  match x:
    case EJS.MatArmsOut{_, b}: b

def pick_wbranch_one(mnb: Maybe<&2, WBranch>, ck: List<&2, U32>, +scrut: U32, doms: List<&2, EJS.CDom>, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>, g: WGlobal) -> WBOOne:
  match mnb:
    case Some{nb}: WBOOne{nb, g}
    case None{}:
      +_cg = wg_get_cid(g, ck)
      cid = u32g_v(_cg)
      g1 = u32g_g(_cg)
      nf = count_live_doms(doms, 0)
      WBOOne{WBranch{WCCtrTag{scrut, cid}, WFCtrFields{scrut, nf}, h, h_ty}, g1}

def build_wctr_branches_go(+bk: C.CBook, +adt_k: List<&2, U32>, +madt_xs: Maybe<&2, List<&2, C.CTerm>>, +mret: Maybe<&2, C.CTerm>, +scrut: U32, arms: List<&2, EJS.MatArm>, acc: List<&2, WBranch>, g: WGlobal) -> WBBuildOut:
  match arms:
    case Nil{}: WBBuildOut{rev_wbranches(acc, Nil{}), g}
    case Con{EJS.MatArm{+ck, +h}, rest}:
      +doms = EJS.ctr_doms_opt(bk, C.nm_get(C.CCtrInfo, EJS.bk_ctrs(bk), ck), madt_xs)
      +h_ty = EJS.wrap_opt_ret(doms, mret)
      +_one = pick_wbranch_one(build_native_wbranch(adt_k, ck, scrut, h, h_ty), ck, scrut, doms, h, h_ty, g)
      build_wctr_branches_go(bk, adt_k, madt_xs, mret, scrut, rest, Con{wbo_br(_one), acc}, wbo_g(_one))

def wmatch_io_op_end(is_efq: Bool, bs0: List<&2, WBranch>, end: C.CTerm, +mty: Maybe<&2, C.CTerm>, +scrut: U32) -> List<&2, WBranch>:
  match is_efq:
    case True{}:
      app_wbranches(bs0, Con{WBranch{WCAlways{}, WFPassLocal{scrut}, end, mty}, Nil{}})
    case False{}:
      app_wbranches(bs0, [WBranch{WCIoOpTag{scrut}, WFPassLocal{scrut}, end, mty}, WBranch{WCAlways{}, WFPassLocal{scrut}, C.CEfq{}, mty}])

def wmatch_add_def(need: Bool, bs0: List<&2, WBranch>, end: C.CTerm, mty: Maybe<&2, C.CTerm>, scrut: U32) -> List<&2, WBranch>:
  match need:
    case True{}: app_wbranches(bs0, Con{WBranch{WCAlways{}, WFPassLocal{scrut}, end, mty}, Nil{}})
    case False{}: bs0

def wmatch_ctr_finish(is_io_op: Bool, bs0: List<&2, WBranch>, n_arms: U32, tot: U32, +end: C.CTerm, mty: Maybe<&2, C.CTerm>, scrut: U32) -> List<&2, WBranch>:
  match is_io_op:
    case True{}: wmatch_io_op_end(EJS.is_efq_term(end), bs0, end, mty, scrut)
    case False{}: wmatch_add_def(U32.is_lt(n_arms, tot), bs0, end, mty, scrut)

def w_match_dispatch(is_word: Bool, +bk: C.CBook, +adt_k: List<&2, U32>, mat_x: C.CTerm, mty: Maybe<&2, C.CTerm>, madt_xs: Maybe<&2, List<&2, C.CTerm>>, mret: Maybe<&2, C.CTerm>, +scrut: U32, rest_args: List<&2, U32>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_word:
    case True{}:
      bs = build_wlit_branches(EJS.mat_lits(mat_x), scrut, mret, Nil{})
      WMRun{WBranchesSt{bs, rest_args, ty_env, vns, loop_defs}, ks, code, nloc, ld, pc_loc, g}
    case False{}:
      +_ma = EJS.mat_arms(mat_x)
      +arms = ma_arms(_ma)
      end = ma_end(_ma)
      +_wb = build_wctr_branches_go(bk, adt_k, madt_xs, mret, scrut, arms, Nil{}, g)
      bs0 = wbb_bs(_wb)
      g1 = wbb_g(_wb)
      bs = wmatch_ctr_finish(EJS.bs_eq_str(adt_k, "IO.OP"), bs0, EJS.len_mat_arms_go(arms, 0), EJS.adt_ctr_count(bk, adt_k), end, mty, scrut)
      WMRun{WBranchesSt{bs, rest_args, ty_env, vns, loop_defs}, ks, code, nloc, ld, pc_loc, g1}

def w_start_match(+bk: C.CBook, x: C.CTerm, +mty: Maybe<&2, C.CTerm>, args: List<&2, U32>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match x:
    case C.CEfq{}:
      c1 = W.op_unreach(W.op_call(RT.IMP_TRAP(), W.op_i32_const(0, code)))
      WMRun{WRetStmt{}, ks, c1, nloc, ld, pc_loc, g}
    case C.CMat{+ck0, h0, m0}:
      match args:
        case Nil{}:
          WMErr{"wasm emit error: match with no scrutinee"}
        case Con{scrut, rest_args}:
          +adt_k = EJS.ctr_fam_of(C.nm_get(C.CCtrInfo, EJS.bk_ctrs(bk), ck0))
          +mopen = EJS.tele_open_maybe(bk, mty)
          madt_xs = EJS.open_adt_xs(bk, mopen)
          mret = EJS.open_ret_ty(mopen)
          is_word = Bool.or(EJS.bs_eq_str(adt_k, "U32"), EJS.bs_eq_str(adt_k, "F32"))
          w_match_dispatch(is_word, bk, adt_k, C.CMat{ck0, h0, m0}, mty, madt_xs, mret, scrut, rest_args, ty_env, vns, loop_defs, ks, code, nloc, ld, pc_loc, g)
    case _:
      WMErr{"wasm emit error: expected Mat or Efq"}

# ---- Expression & Function Step Helpers ----

def w_make_clo(+clo_tm: C.CTerm, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  +_ca = wg_alloc_clo(g)
  cfid = ca_fid(_ca)
  ctidx = ca_tidx(_ca)
  g1 = ca_g(_ca)
  +caps = free_cap_vars(clo_tm, vns)
  +_fo = emit_load_caps_go(caps, 0, 2, C.ITEmp{}, Nil{})
  c_nloc = feo_nloc(_fo)
  c_init = feo_code(_fo)
  inner_vns = bind_caps_vns(caps, 2, C.ITEmp{})
  saved : SavedFnCtx = SavedFnCtx{code, nloc, ld, pc_loc}
  WMRun{WFuncSt{clo_tm, mty, Con{1, Nil{}}, ty_env, inner_vns, Nil{}, 0}, Con{WKCloseClo{cfid, ctidx, caps, saved}, ks}, c_init, c_nloc, 0, 0, g1}

def w_emit_str_lit(cps: List<&2, U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match cps:
    case Nil{}:
      WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}
    case non_empty:
      +_ds = wg_add_u32_data(g, non_empty)
      c1 = W.op_call(RT.FN_STR_FROM_U32S(), W.op_i32_const(ds_len(_ds), W.op_i32_const(ds_ptr(_ds), code)))
      WMRun{WRetExpr{}, ks, c1, nloc, ld, pc_loc, ds_g(_ds)}

def w_resolve_for_opt(mf: Maybe<&2, U32>, g: WGlobal) -> Maybe<&2, U32G>:
  match mf:
    case Some{fid}: Some{U32G{fid, g}}
    case None{}: None{}

def w_resolve_def_fid(is_for: Bool, g: WGlobal, +k: List<&2, U32>) -> Maybe<&2, U32G>:
  match is_for:
    case True{}: w_resolve_for_opt(builtin_foreign_fid(k), g)
    case False{}: Some{wg_get_def_fid(g, k)}

def w_expr_sp_def(mres: Maybe<&2, U32G>, k: List<&2, U32>, args: List<&2, EJS.TypedArg>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32) -> WMach:
  match mres:
    case None{}: WMErr{C.flatten_rev_chunks(Con{C.bytes_to_str(k), Con{"wasm emit error: unsupported foreign def ", Nil{}}}, SNil{})}
    case Some{U32G{fid, g1}}:
      WMRun{WArgListSt{args, ty_env, vns}, Con{WKCallDef{fid, False{}}, ks}, code, nloc, ld, pc_loc, g1}

def w_expr_sp_for_part(mf: Maybe<&2, U32>, k: List<&2, U32>, +args: List<&2, EJS.TypedArg>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match mf:
    case None{}: WMErr{C.flatten_rev_chunks(Con{C.bytes_to_str(k), Con{"wasm emit error: unsupported foreign def ", Nil{}}}, SNil{})}
    case Some{fid}:
      WMRun{WArgListSt{args, ty_env, vns}, Con{WKCallForPart{fid, EJS.len_targs(args)}, ks}, code, nloc, ld, pc_loc, g}

def w_expr_spine_res(sp: EJS.SpineRes, bk: C.CBook, x: C.CTerm, mty: Maybe<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match sp:
    case EJS.SpADT{}:
      WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}
    case EJS.SpErr{msg}:
      WMErr{msg}
    case EJS.SpDropErased{inner}:
      WMRun{WExprSt{inner, mty, ty_env, vns}, ks, code, nloc, ld, pc_loc, g}
    case EJS.SpUnder{_, +n_eta, rem_ty, dx_rem}:
      match g:
        case WGlobal{gbk, gnf, gdf, gwk, gfns, gcf, gnci, gcids, gncid, gdr, gdl, +gfr, gea, gnt}:
          eta = EJS.term_eta(bk, x, rem_ty, n_eta, dx_rem, gfr)
          g2 : WGlobal = WGlobal{gbk, gnf, gdf, gwk, gfns, gcf, gnci, gcids, gncid, gdr, gdl, U32.add(gfr, n_eta), gea, gnt}
          WMRun{WExprSt{eta, mty, ty_env, vns}, ks, code, nloc, ld, pc_loc, g2}
    case EJS.SpDef{+k, args, is_for}:
      w_expr_sp_def(w_resolve_def_fid(is_for, g, k), k, args, ty_env, vns, ks, code, nloc, ld, pc_loc)
    case EJS.SpForeignPartial{+k, args}:
      w_expr_sp_for_part(builtin_foreign_fid(k), k, args, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case EJS.SpIntr{+k, _, all_args, args}:
      +op = lookup_intr(k)
      mlgs = EJS.array_lgs_opt(EJS.bs_eq_str(k, "Array.new"), bk, all_args)
      c1 = emit_intr_prefix(op, code)
      WMRun{WArgListSt{args, ty_env, vns}, Con{WKCallIntr{op, mlgs}, ks}, c1, nloc, ld, pc_loc, g}
    case EJS.SpCloApply{fn_part, arg}:
      WMRun{WExprSt{fn_part, None{}, ty_env, vns}, Con{WKCloApplyF{arg, ty_env, vns, False{}}, ks}, code, nloc, ld, pc_loc, g}

def w_ctr_u32(mu: Maybe<&2, U32>, xs: List<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match mu:
    case Some{u}: WMRun{WRetExpr{}, ks, W.op_i64_const_u32(u, code), nloc, ld, pc_loc, g}
    case None{}:
      match xs:
        case Con{w, _}:
          WMRun{WExprSt{w, None{}, ty_env, vns}, Con{WKCallRt1{RT.FN_WORD_TO_U32()}, ks}, code, nloc, ld, pc_loc, g}
        case Nil{}:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}

def w_ctr_nat(np: EJS.NatPeel, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match np:
    case EJS.NatPeel{None{}, n}:
      WMRun{WRetExpr{}, ks, W.op_i64_const_u32(n, code), nloc, ld, pc_loc, g}
    case EJS.NatPeel{Some{b}, n}:
      WMRun{WExprSt{b, Some{C.CADT{C.str_to_bytes("Nat"), Nil{}, Nil{}}}, ty_env, vns}, Con{WKNatAdd{n}, ks}, code, nloc, ld, pc_loc, g}

def w_ctr_char(mcp: Maybe<&2, U32>, xs: List<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match mcp:
    case Some{cp}: WMRun{WRetExpr{}, ks, W.op_i64_const_u32(cp, code), nloc, ld, pc_loc, g}
    case None{}:
      match xs:
        case Con{c_arg, _}:
          WMRun{WExprSt{c_arg, Some{C.CADT{C.str_to_bytes("U32"), Nil{}, Nil{}}}, ty_env, vns}, ks, code, nloc, ld, pc_loc, g}
        case Nil{}:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}

def w_ctr_str_nc(is_nil: Bool, xs: List<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_nil:
    case True{}:
      WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}
    case False{}:
      match xs:
        case Con{ch, Con{tl, _}}:
          WMRun{WExprSt{ch, Some{C.CADT{C.str_to_bytes("Char"), Nil{}, Nil{}}}, ty_env, vns}, Con{WKSConH{tl, ty_env, vns}, ks}, code, nloc, ld, pc_loc, g}
        case _:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}

def w_ctr_str(mcps: Maybe<&2, List<&2, U32>>, ck: List<&2, U32>, xs: List<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match mcps:
    case Some{cps}:
      w_emit_str_lit(cps, ks, code, nloc, ld, pc_loc, g)
    case None{}:
      w_ctr_str_nc(EJS.bs_eq_str(ck, "SNil"), xs, ty_env, vns, ks, code, nloc, ld, pc_loc, g)

def w_ctr_arr(is_leaf: Bool, xs: List<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_leaf:
    case True{}:
      match xs:
        case Con{v, _}:
          WMRun{WExprSt{v, None{}, ty_env, vns}, Con{WKCallRt1{RT.FN_ARR_LEAF()}, ks}, code, nloc, ld, pc_loc, g}
        case Nil{}:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}
    case False{}:
      match xs:
        case Con{a, Con{b, _}}:
          WMRun{WExprSt{a, None{}, ty_env, vns}, Con{WKANodeA{b, ty_env, vns}, ks}, code, nloc, ld, pc_loc, g}
        case _:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}

def w_ctr_gen_if(is0: Bool, targs: List<&2, EJS.TypedArg>, nf: U32, cid: U32, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, +nloc: U32, ld: U32, pc_loc: U32, g1: WGlobal) -> WMach:
  match is0:
    case True{}:
      WMRun{WRetExpr{}, ks, W.op_i64_const(0, cid, code), nloc, ld, pc_loc, g1}
    case False{}:
      +ptr_loc = nloc
      c1 = W.op_local_set(ptr_loc, W.op_i64_extend_i32_u(W.op_call(RT.FN_ALLOC(), W.op_i32_const(U32.mul(nf, 8), code))))
      WMRun{WCtrFldsSt{targs, 0, ptr_loc, cid, ty_env, vns}, ks, c1, U32.add(nloc, 1), ld, pc_loc, g1}

def w_ctr_general(+bk: C.CBook, +ck: List<&2, U32>, cn: U32, cT: C.CTerm, fam: List<&2, U32>, xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  doms = EJS.ctr_tail(bk, C.CCtrInfo{ck, cn, cT, fam}, EJS.adt_xs_from_mty(bk, mty))
  live_fs = EJS.zip_ctr_live_fields(xs, doms)
  +targs = EJS.ctr_targs_of(live_fs)
  +nf = EJS.len_targs(targs)
  +_cg = wg_get_cid(g, ck)
  w_ctr_gen_if(U32.is_eq(nf, 0), targs, nf, u32g_v(_cg), ty_env, vns, ks, code, nloc, ld, pc_loc, u32g_g(_cg))

def w_ctr_dispatch_2(is_chr: Bool, is_str: Bool, is_arr: Bool, bk: C.CBook, +ck: List<&2, U32>, cn: U32, cT: C.CTerm, fam: List<&2, U32>, +xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_chr is_str is_arr:
    case True{} _ _:
      w_ctr_char(EJS.const_char_cp(C.CCtr{ck, xs}), xs, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case False{} True{} _:
      w_ctr_str(EJS.const_str_cps(C.CCtr{ck, xs}), ck, xs, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case False{} False{} True{}:
      w_ctr_arr(EJS.bs_eq_str(ck, "ALeaf"), xs, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case False{} False{} False{}:
      w_ctr_general(bk, ck, cn, cT, fam, xs, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)

def w_ctr_dispatch_1(is_bool: Bool, is_u32: Bool, is_f32: Bool, is_nat: Bool, bk: C.CBook, +ck: List<&2, U32>, cn: U32, cT: C.CTerm, +fam: List<&2, U32>, +xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_bool is_u32 is_f32 is_nat:
    case True{} _ _ _:
      bv = pick_u32(EJS.bs_eq_str(ck, "True"), 1, 0)
      WMRun{WRetExpr{}, ks, W.op_i64_const_u32(bv, code), nloc, ld, pc_loc, g}
    case False{} True{} _ _:
      w_ctr_u32(EJS.u32_from_term(C.CCtr{ck, xs}, False{}), xs, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case False{} False{} True{} _:
      w_ctr_u32(EJS.u32_from_term(C.CCtr{ck, xs}, True{}), xs, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case False{} False{} False{} True{}:
      w_ctr_nat(EJS.nat_peel(C.CCtr{ck, xs}), ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case False{} False{} False{} False{}:
      w_ctr_dispatch_2(EJS.bs_eq_str(fam, "Char"), EJS.bs_eq_str(fam, "String"), EJS.bs_eq_str(fam, "Array"), bk, ck, cn, cT, fam, xs, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)

def w_expr_ctr_lookup(mctr: Maybe<&2, C.CCtrInfo>, bk: C.CBook, ck: List<&2, U32>, xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match mctr:
    case None{}: WMErr{"wasm emit error: unknown constructor"}
    case Some{C.CCtrInfo{_, cn, cT, +fam}}:
      w_ctr_dispatch_1(EJS.bs_eq_str(fam, "Bool"), EJS.bs_eq_str(fam, "U32"), EJS.bs_eq_str(fam, "F32"), EJS.bs_eq_str(fam, "Nat"), bk, ck, cn, cT, fam, xs, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)

def w_expr_ctr(+bk: C.CBook, +ck: List<&2, U32>, xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  w_expr_ctr_lookup(C.nm_get(C.CCtrInfo, EJS.bk_ctrs(bk), ck), bk, ck, xs, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)

def emit_var_loc_if(is_no: Bool, loc: U32, code: List<&2, U32>) -> List<&2, U32>:
  match is_no:
    case True{}: W.op_i64_const_u32(0, code)
    case False{}: W.op_local_get(loc, code)

def emit_var_loc(mv: Maybe<&2, U32>, code: List<&2, U32>) -> List<&2, U32>:
  match mv:
    case None{}: W.op_i64_const_u32(0, code)
    case Some{+loc}: emit_var_loc_if(U32.is_eq(loc, NO_LOC()), loc, code)

def w_expr_lam_if(is_live: Bool, bk: C.CBook, lk: List<&2, U32>, +li: U32, lq: A.Quan, lb: C.CTerm, +mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_live:
    case False{}:
      +mopen = EJS.tele_open_maybe(bk, mty)
      ty_env2 = EJS.open_bind_ty(mopen, ty_env, li)
      mty2 = EJS.open_body_ty_real(mopen, lk, li)
      WMRun{WExprSt{lb, mty2, ty_env2, C.it_set(U32, vns, li, NO_LOC())}, ks, code, nloc, ld, pc_loc, g}
    case True{}:
      w_make_clo(C.CLam{lk, li, lq, lb}, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)

def w_step_expr_peeled(+bk: C.CBook, ta: EJS.TypedArg, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match ta:
    case EJS.TypedArg{x, +mty}:
      match x:
        case C.CVar{_, i, _, _}:
          WMRun{WRetExpr{}, ks, emit_var_loc(C.it_get(U32, vns, i), code), nloc, ld, pc_loc, g}
        case C.CLitNat{v}:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(v, code), nloc, ld, pc_loc, g}
        case C.CLitU32{v}:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(v, code), nloc, ld, pc_loc, g}
        case C.CLitF32{bits}:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(bits, code), nloc, ld, pc_loc, g}
        case C.CLitStr{cs}:
          w_emit_str_lit(cs, ks, code, nloc, ld, pc_loc, g)
        case C.CRef{+rk, +off}:
          w_expr_spine_res(EJS.analyze_spine(bk, ty_env, C.CRef{rk, off}), bk, C.CRef{rk, off}, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
        case C.CApp{fn, ax}:
          +app_tm : C.CTerm = C.CApp{fn, ax}
          w_expr_spine_res(EJS.analyze_spine(bk, ty_env, app_tm), bk, app_tm, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
        case C.CCtr{ck, xs}:
          w_expr_ctr(bk, ck, xs, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
        case C.CLet{lks, lids, lqs, vs, body}:
          bs = EJS.zip_let_binds(lks, lids, lqs, vs)
          WMRun{WLetsSt{bs, body, False{}, mty, Nil{}, ty_env, vns, ty_env, vns, Nil{}}, ks, code, nloc, ld, pc_loc, g}
        case C.CLam{+lk, +li, +lq, +lb}:
          w_expr_lam_if(EJS.fun_live(bk, C.CLam{lk, li, lq, lb}, mty, False{}), bk, lk, li, lq, lb, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
        case C.CMat{mk, mh, mm}:
          w_make_clo(C.CMat{mk, mh, mm}, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
        case C.CEfq{}:
          w_make_clo(C.CEfq{}, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
        case _:
          WMRun{WRetExpr{}, ks, W.op_i64_const_u32(0, code), nloc, ld, pc_loc, g}

def w_step_expr(bk: C.CBook, tm: C.CTerm, mty0: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  w_step_expr_peeled(bk, EJS.peel_term_ty(tm, mty0), ty_env, vns, ks, code, nloc, ld, pc_loc, g)

def w_tail_def_res(mres: Maybe<&2, U32G>, k: List<&2, U32>, cargs: List<&2, EJS.TypedArg>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32) -> WMach:
  match mres:
    case None{}: WMErr{C.flatten_rev_chunks(Con{C.bytes_to_str(k), Con{"wasm emit error: unsupported foreign def ", Nil{}}}, SNil{})}
    case Some{U32G{fid, g1}}:
      WMRun{WArgListSt{cargs, ty_env, vns}, Con{WKCallDef{fid, True{}}, ks}, code, nloc, ld, pc_loc, g1}

def w_tail_def_idx(mat: Maybe<&2, U32>, +k: List<&2, U32>, +cargs: List<&2, EJS.TypedArg>, is_for: Bool, loop_defs: List<&2, List<&2, U32>>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match mat:
    case Some{at}:
      WMRun{WArgListSt{cargs, ty_env, vns}, Con{WKCallLoop{at, EJS.len_targs(cargs), EJS.list_has_gt1(loop_defs)}, ks}, code, nloc, ld, pc_loc, g}
    case None{}:
      w_tail_def_res(w_resolve_def_fid(is_for, g, k), k, cargs, ty_env, vns, ks, code, nloc, ld, pc_loc)

def w_func_tail_spine(sp: EJS.SpineRes, x: C.CTerm, mty: Maybe<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<U32>, +loop_defs: List<&2, List<&2, U32>>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match sp:
    case EJS.SpDef{+k, cargs, is_for}:
      w_tail_def_idx(EJS.name_list_index(loop_defs, k), k, cargs, is_for, loop_defs, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case EJS.SpCloApply{fn_part, arg}:
      WMRun{WExprSt{fn_part, None{}, ty_env, vns}, Con{WKCloApplyF{arg, ty_env, vns, True{}}, ks}, code, nloc, ld, pc_loc, g}
    case _:
      WMRun{WExprSt{x, mty, ty_env, vns}, Con{WKReturn{}, ks}, code, nloc, ld, pc_loc, g}

def w_is_ret_clo(args: List<&2, U32>, bk: C.CBook, x: C.CTerm, mty: Maybe<&2, C.CTerm>, tmpl_left: U32) -> Bool:
  match args:
    case Nil{}: EJS.fun_live(bk, x, mty, U32.is_gt(tmpl_left, 0))
    case Con{_, _}: False{}

def w_func_lam_live(is_live: Bool, lk: List<&2, U32>, li: U32, lq: A.Quan, lb: C.CTerm, mty: Maybe<&2, C.CTerm>, mty2: Maybe<&2, C.CTerm>, args: List<&2, U32>, ty_env: C.IntTrie<C.CTerm>, ty_env2: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>, tl2: U32, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_live:
    case False{}:
      WMRun{WFuncSt{lb, mty2, args, ty_env2, C.it_set(U32, vns, li, NO_LOC()), loop_defs, tl2}, ks, code, nloc, ld, pc_loc, g}
    case True{}:
      match args:
        case Nil{}:
          WMRun{WExprSt{C.CLam{lk, li, lq, lb}, mty, ty_env, vns}, Con{WKReturn{}, ks}, code, nloc, ld, pc_loc, g}
        case Con{aloc, rest}:
          WMRun{WFuncSt{lb, mty2, rest, ty_env2, C.it_set(U32, vns, li, aloc), loop_defs, tl2}, ks, code, nloc, ld, pc_loc, g}

def w_func_body(is_ret_clo: Bool, +bk: C.CBook, +x: C.CTerm, +mty: Maybe<&2, C.CTerm>, args: List<&2, U32>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<U32>, +loop_defs: List<&2, List<&2, U32>>, +tmpl_left: U32, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_ret_clo:
    case True{}:
      WMRun{WExprSt{x, mty, ty_env, vns}, Con{WKReturn{}, ks}, code, nloc, ld, pc_loc, g}
    case False{}:
      match x:
        case C.CLam{+lk, +li, +lq, lb}:
          +mopen = EJS.tele_open_maybe(bk, mty)
          +is_t = U32.is_gt(tmpl_left, 0)
          tl2 = pick_u32(is_t, U32.sub(tmpl_left, 1), 0)
          is_live = EJS.fun_live_open(bk, mopen, lq, is_t)
          ty_env2 = EJS.open_bind_ty(mopen, ty_env, li)
          mty2 = EJS.open_body_ty_real(mopen, lk, li)
          w_func_lam_live(is_live, lk, li, lq, lb, mty, mty2, args, ty_env, ty_env2, vns, loop_defs, tl2, ks, code, nloc, ld, pc_loc, g)
        case C.CMat{mk, mh, mm}:
          w_start_match(bk, C.CMat{mk, mh, mm}, mty, args, ty_env, vns, loop_defs, ks, code, nloc, ld, pc_loc, g)
        case C.CEfq{}:
          w_start_match(bk, C.CEfq{}, mty, args, ty_env, vns, loop_defs, ks, code, nloc, ld, pc_loc, g)
        case C.CLet{lks, lids, lqs, vs, body}:
          bs = EJS.zip_let_binds(lks, lids, lqs, vs)
          WMRun{WLetsSt{bs, body, True{}, mty, args, ty_env, vns, ty_env, vns, loop_defs}, ks, code, nloc, ld, pc_loc, g}
        case _:
          match args:
            case Con{a0, ar}:
              match g:
                case WGlobal{gbk, gnf, gdf, gwk, gfns, gcf, gnci, gcids, gncid, gdr, gdl, +gfr, gea, gnt}:
                  eta = EJS.term_eta(bk, x, EJS.opt_ty_or_typ(mty), 1, tmpl_left, gfr)
                  g2 : WGlobal = WGlobal{gbk, gnf, gdf, gwk, gfns, gcf, gnci, gcids, gncid, gdr, gdl, U32.add(gfr, 1), gea, gnt}
                  WMRun{WFuncSt{eta, mty, Con{a0, ar}, ty_env, vns, loop_defs, 0}, ks, code, nloc, ld, pc_loc, g2}
            case Nil{}:
              w_func_tail_spine(EJS.analyze_spine(bk, ty_env, x), x, mty, ty_env, vns, loop_defs, ks, code, nloc, ld, pc_loc, g)

def w_step_func_peeled(+bk: C.CBook, ta: EJS.TypedArg, +args: List<&2, U32>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>, +tmpl_left: U32, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match ta:
    case EJS.TypedArg{+x, +mty}:
      w_func_body(w_is_ret_clo(args, bk, x, mty, tmpl_left), bk, x, mty, args, ty_env, vns, loop_defs, tmpl_left, ks, code, nloc, ld, pc_loc, g)

def w_step_func(bk: C.CBook, tm: C.CTerm, mty0: Maybe<&2, C.CTerm>, args: List<&2, U32>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>, tmpl_left: U32, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  w_step_func_peeled(bk, EJS.peel_term_ty(tm, mty0), args, ty_env, vns, loop_defs, tmpl_left, ks, code, nloc, ld, pc_loc, g)

def w_let_one(is_on: Bool, +lid: U32, lv: C.CTerm, +mvty: Maybe<&2, C.CTerm>, rest: List<&2, EJS.LetBind>, body: C.CTerm, is_func: Bool, mty: Maybe<&2, C.CTerm>, args: List<&2, U32>, +outer_te: C.IntTrie<C.CTerm>, +outer_vns: C.IntTrie<U32>, new_te: C.IntTrie<C.CTerm>, new_vns: C.IntTrie<U32>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, g: WGlobal) -> WMach:
  match is_on:
    case False{}:
      new_te2 = EJS.set_opt_ty(new_te, lid, mvty)
      new_vns2 = C.it_set(U32, new_vns, lid, NO_LOC())
      WMRun{WLetsSt{rest, body, is_func, mty, args, outer_te, outer_vns, new_te2, new_vns2, loop_defs}, ks, code, nloc, ld, pc_loc, g}
    case True{}:
      WMRun{WExprSt{lv, mvty, outer_te, outer_vns}, Con{WKLetVal{lid, mvty, rest, body, is_func, mty, args, outer_te, outer_vns, new_te, new_vns, loop_defs}, ks}, code, nloc, ld, pc_loc, g}

def w_step_with_bk(st: WState, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, +ld: U32, pc_loc: U32, g: WGlobal, +bk: C.CBook) -> WMach:
  match st:
    case WRetExpr{}:
      w_ret_expr(ks, code, nloc, ld, pc_loc, g)
    case WRetStmt{}:
      w_ret_stmt(ks, code, nloc, ld, pc_loc, g)
    case WArgListSt{xs, +ty_env, +vns}:
      match xs:
        case Nil{}:
          finish_arg_list(ks, code, nloc, ld, pc_loc, g)
        case Con{EJS.TypedArg{ax, amty}, rest}:
          WMRun{WExprSt{ax, amty, ty_env, vns}, Con{WKArgMore{rest, ty_env, vns}, ks}, code, nloc, ld, pc_loc, g}
    case WCtrFldsSt{xs, idx, +ptr_loc, cid, +ty_env, +vns}:
      match xs:
        case Nil{}:
          c1 = W.op_i64_or(W.op_local_get(ptr_loc, W.op_i64_const(0, cid, code)))
          WMRun{WRetExpr{}, ks, c1, nloc, ld, pc_loc, g}
        case Con{EJS.TypedArg{ax, amty}, rest}:
          c1 = W.op_i32_wrap_i64(W.op_local_get(ptr_loc, code))
          WMRun{WExprSt{ax, amty, ty_env, vns}, Con{WKCtrFldNext{rest, idx, ptr_loc, cid, ty_env, vns}, ks}, c1, nloc, ld, pc_loc, g}
    case WLetsSt{bs, +body, is_func, mty, args, +outer_te, +outer_vns, new_te, new_vns, loop_defs}:
      match bs:
        case Nil{}:
          match is_func:
            case True{}: WMRun{WFuncSt{body, mty, args, new_te, new_vns, loop_defs, 0}, ks, code, nloc, ld, pc_loc, g}
            case False{}: WMRun{WExprSt{body, mty, new_te, new_vns}, ks, code, nloc, ld, pc_loc, g}
        case Con{EJS.LetBind{_, +lid, lq, +lv}, rest}:
          is_on = EJS.let_is_on_if(EJS.quan_is_live(lq), lid, body)
          mvty = EJS.infer_ty(bk, outer_te, lv)
          w_let_one(is_on, lid, lv, mvty, rest, body, is_func, mty, args, outer_te, outer_vns, new_te, new_vns, loop_defs, ks, code, nloc, ld, pc_loc, g)
    case WBranchesSt{bs, +rest_args, +ty_env, +vns, +loop_defs}:
      match bs:
        case Nil{}:
          WMRun{WRetStmt{}, ks, code, nloc, ld, pc_loc, g}
        case Con{WBranch{cond, fk, b_body, b_mty}, Nil{}}:
          +_fo = emit_wfields(fk, nloc, code)
          b_args = app_u32s(feo_locs(_fo), rest_args)
          WMRun{WFuncSt{b_body, b_mty, b_args, ty_env, vns, loop_defs, 0}, ks, feo_code(_fo), feo_nloc(_fo), ld, pc_loc, g}
        case Con{WBranch{cond, fk, b_body, b_mty}, Con{b2, br}}:
          c1 = W.op_if(W.VT_VOID(), emit_wcond(cond, code))
          +_fo = emit_wfields(fk, nloc, c1)
          b_args = app_u32s(feo_locs(_fo), rest_args)
          WMRun{WFuncSt{b_body, b_mty, b_args, ty_env, vns, loop_defs, 0}, Con{WKBranchElse{Con{b2, br}, rest_args, ty_env, vns, loop_defs, ld}, ks}, feo_code(_fo), feo_nloc(_fo), U32.add(ld, 1), pc_loc, g}
    case WExprSt{tm, mty, ty_env, vns}:
      w_step_expr(bk, tm, mty, ty_env, vns, ks, code, nloc, ld, pc_loc, g)
    case WFuncSt{tm, mty, args, ty_env, vns, loop_defs, tmpl_left}:
      w_step_func(bk, tm, mty, args, ty_env, vns, loop_defs, tmpl_left, ks, code, nloc, ld, pc_loc, g)

def w_step(st: WState, ks: List<&2, WK>, code: List<&2, U32>, nloc: U32, ld: U32, pc_loc: U32, +g: WGlobal) -> WMach:
  w_step_with_bk(st, ks, code, nloc, ld, pc_loc, g, wg_book(g))

type WBodyRes is Data:
  WBOk{code: List<&2, U32>, nloc: U32, g: WGlobal}
  WBErr{msg: String}

def w_loop(fuel: Nat, m: WMach) -> WBodyRes:
  match fuel:
    case 0n: WBErr{"wasm emit error: w_loop out of fuel"}
    case 1n+f:
      match m:
        case WMDone{code, nloc, g}: WBOk{code, nloc, g}
        case WMErr{msg}: WBErr{msg}
        case WMRun{st, ks, code, nloc, ld, pc_loc, g}:
          w_loop(f, w_step(st, ks, code, nloc, ld, pc_loc, g))

# ---- Top-Level Def Emitter ----

def iota_u32_go(fuel: Nat, i: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n: rev_u32s(acc)
    case 1n+f:
      +i2 = i
      iota_u32_go(f, U32.add(i2, 1), Con{i2, acc})

def emit_multi_loop_ends(fuel: Nat, c: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n: c
    case 1n+f: emit_multi_loop_ends(f, W.op_end(c))

type MLCSt is Data:
  MLCCont{rem: List<&2, List<&2, U32>>, idx: U32, code: List<&2, U32>, nloc: U32, ld: U32, g: WGlobal}
  MLCDone{res: WBodyRes}

def mlc_after(rb: WBodyRes, rest: List<&2, List<&2, U32>>, idx: U32, ld: U32, was_last: Bool) -> MLCSt:
  match rb:
    case WBErr{msg}: MLCDone{WBErr{msg}}
    case WBOk{c2, nl2, g2}:
      match was_last:
        case True{}: MLCDone{WBOk{c2, nl2, g2}}
        case False{}: MLCCont{rest, U32.add(idx, 1), W.op_else(c2), nl2, ld, g2}

def emit_multi_case_fun(mf: Maybe<&2, EJS.FunInfo>, loop: List<&2, List<&2, U32>>, +pc_loc: U32, rest: List<&2, List<&2, U32>>, +idx: U32, code: List<&2, U32>, nloc: U32, +ld: U32, g: WGlobal) -> MLCSt:
  match mf rest:
    case Some{EJS.FunInfo{_, _, ll, _, False{}, Some{body}, dT, dx}} Nil{}:
      ps = iota_u32_go(U32.to_nat(ll), 0, Nil{})
      rb = w_loop(10000000n, WMRun{WFuncSt{body, Some{dT}, ps, C.ITEmp{}, C.ITEmp{}, loop, dx}, Nil{}, code, nloc, ld, pc_loc, g})
      mlc_after(rb, Nil{}, idx, ld, True{})
    case Some{EJS.FunInfo{_, _, ll, _, False{}, Some{body}, dT, dx}} Con{r0, rr}:
      ps = iota_u32_go(U32.to_nat(ll), 0, Nil{})
      c1 = W.op_if(W.VT_VOID(), W.op_i64_eq(W.op_i64_const_u32(idx, W.op_local_get(pc_loc, code))))
      +ld1 = U32.add(ld, 1)
      rb = w_loop(10000000n, WMRun{WFuncSt{body, Some{dT}, ps, C.ITEmp{}, C.ITEmp{}, loop, dx}, Nil{}, c1, nloc, ld1, pc_loc, g})
      mlc_after(rb, Con{r0, rr}, idx, ld1, False{})
    case _ _:
      MLCDone{WBErr{"wasm emit error: missing loop def"}}

def emit_multi_cases_loop(fuel: Nat, +bk: C.CBook, +loop: List<&2, List<&2, U32>>, +pc_loc: U32, st: MLCSt) -> WBodyRes:
  match fuel st:
    case 0n _: WBErr{"wasm emit error: loop cases out of fuel"}
    case 1n+f MLCDone{res}: res
    case 1n+f MLCCont{Nil{}, _, code, nloc, _, g}: WBOk{code, nloc, g}
    case 1n+f MLCCont{Con{d, rest}, idx, code, nloc, ld, g}:
      emit_multi_cases_loop(f, bk, loop, pc_loc, emit_multi_case_fun(EJS.fun_of(bk, d), loop, pc_loc, rest, idx, code, nloc, ld, g))

def len_names_go(xs: List<&2, List<&2, U32>>, acc: U32) -> U32:
  match xs:
    case Nil{}: acc
    case Con{_, rest}: len_names_go(rest, U32.add(acc, 1))

def finish_def_wb(rb: WBodyRes, fid: U32, tid: U32, +ll: U32, end_cnt: U32) -> Maybe<&2, WGlobal>:
  match rb:
    case WBErr{_}: None{}
    case WBOk{c_rev, +nloc, g2}:
      c1 = emit_multi_loop_ends(U32.to_nat(end_cnt), c_rev)
      extra = pick_u32(U32.is_ge(nloc, ll), U32.sub(nloc, ll), 0)
      fbody = W.encode_func_body(make_extra_locals(extra), W.op_unreach(c1), Nil{})
      Some{wg_set_func(g2, fid, tid, fbody)}

def emit_def_with_lp(lp: List<&2, List<&2, U32>>, +bk: C.CBook, k: List<&2, U32>, fid: U32, tid: U32, +ll: U32, body: C.CTerm, dT: C.CTerm, dx: U32, g1: WGlobal) -> Maybe<&2, WGlobal>:
  match lp:
    case Nil{}:
      ps = iota_u32_go(U32.to_nat(ll), 0, Nil{})
      rb = w_loop(10000000n, WMRun{WFuncSt{body, Some{dT}, ps, C.ITEmp{}, C.ITEmp{}, Nil{}, dx}, Nil{}, Nil{}, ll, 0, 0, g1})
      finish_def_wb(rb, fid, tid, ll, 0)
    case Con{a, Nil{}}:
      ps = iota_u32_go(U32.to_nat(ll), 0, Nil{})
      c0 = W.op_loop(W.VT_VOID(), Nil{})
      rb = w_loop(10000000n, WMRun{WFuncSt{body, Some{dT}, ps, C.ITEmp{}, C.ITEmp{}, Con{a, Nil{}}, dx}, Nil{}, c0, ll, 0, 0, g1})
      finish_def_wb(rb, fid, tid, ll, 1)
    case Con{a, Con{b, rest}}:
      +full_lp : List<&2, List<&2, U32>> = Con{a, Con{b, rest}}
      +max_n = EJS.max_loop_arity(bk, full_lp, ll)
      +pc_loc = max_n
      at = opt_u32_0(EJS.name_list_index(full_lp, k))
      n_cases = len_names_go(full_lp, 0)
      c0 = W.op_loop(W.VT_VOID(), W.op_local_set(pc_loc, W.op_i64_const_u32(at, Nil{})))
      rb = emit_multi_cases_loop(10000n, bk, full_lp, pc_loc, MLCCont{full_lp, 0, c0, U32.add(max_n, 1), 0, g1})
      finish_def_wb(rb, fid, tid, ll, n_cases)

def emit_def_fun(mf: Maybe<&2, EJS.FunInfo>, +bk: C.CBook, +k: List<&2, U32>, fid: U32, g: WGlobal) -> Maybe<&2, WGlobal>:
  match mf:
    case Some{EJS.FunInfo{_, _, +ll, _, False{}, Some{body}, dT, dx}}:
      +_tg = wg_type_for_arity(g, ll)
      emit_def_with_lp(EJS.loop_of(bk, k), bk, k, fid, u32g_v(_tg), ll, body, dT, dx, u32g_g(_tg))
    case _:
      None{}

def emit_def_wasm(+bk: C.CBook, +k: List<&2, U32>, fid: U32, g: WGlobal) -> Maybe<&2, WGlobal>:
  emit_def_fun(EJS.fun_of(bk, k), bk, k, fid, g)

type WWLRes is Data:
  WWLOk{g: WGlobal}
  WWLErr{msg: String}

type WWLStep is Data:
  WWLCont{g: WGlobal}
  WWLDone{res: WWLRes}

def wwl_after(mg: Maybe<&2, WGlobal>, k: List<&2, U32>) -> WWLStep:
  match mg:
    case None{}: WWLDone{WWLErr{C.flatten_rev_chunks(Con{C.bytes_to_str(k), Con{"wasm emit error: failed to compile def ", Nil{}}}, SNil{})}}
    case Some{g2}: WWLCont{g2}

def wwl_step_g(bk: C.CBook, g: WGlobal) -> WWLStep:
  match g:
    case WGlobal{gbk, gnf, +gdf, wk, gfns, gcf, gnci, gcids, gncid, gdr, gdl, gfr, gea, gnt}:
      match wk:
        case Nil{}:
          WWLDone{WWLOk{WGlobal{gbk, gnf, gdf, Nil{}, gfns, gcf, gnci, gcids, gncid, gdr, gdl, gfr, gea, gnt}}}
        case Con{+k, wrest}:
          fid = opt_u32_0(C.nm_get(U32, gdf, k))
          g1 : WGlobal = WGlobal{gbk, gnf, gdf, wrest, gfns, gcf, gnci, gcids, gncid, gdr, gdl, gfr, gea, gnt}
          wwl_after(emit_def_wasm(bk, k, fid, g1), k)

def worklist_wasm_go(fuel: Nat, +bk: C.CBook, st: WWLStep) -> WWLRes:
  match fuel st:
    case 0n _: WWLErr{"wasm emit error: worklist out of fuel"}
    case 1n+f WWLDone{res}: res
    case 1n+f WWLCont{g}: worklist_wasm_go(f, bk, wwl_step_g(bk, g))

def worklist_wasm_loop(fuel: Nat, bk: C.CBook, g: WGlobal) -> WWLRes:
  worklist_wasm_go(fuel, bk, WWLCont{g})

# ---- Pure Main Show Function Generator (Direct Streaming to env.out_cp) ----

def emit_print_ascii(bs: List<&2, U32>, c: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}: c
    case Con{b, rest}: emit_print_ascii(rest, W.op_call(RT.IMP_OUT_CP(), W.op_i32_const(b, c)))

def emit_print_str_const(s: String, c: List<&2, U32>) -> List<&2, U32>:
  emit_print_ascii(C.str_to_bytes(s), c)

type WShowState is Data:
  WShowState{seen: C.NameMap<U32>, g: WGlobal}

type WShowWork is Data:
  WSWExpr{T: C.CTerm, x_loc: U32, o_mode: U32, use_o_param: Bool}
  WSWCtrs{cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, fid: U32, first: Bool, code: List<&2, U32>}
  WSWFields{ck: List<&2, U32>, doms: List<&2, EJS.CDom>, idx: U32, code: List<&2, U32>, nloc: U32}
  WSWRet{code: List<&2, U32>, nloc: U32}

type WShowK is Data:
  WSKArray{x_loc: U32, idx_loc: U32, len_loc: U32, elem_loc: U32, saved_code: List<&2, U32>}
  WSKFieldItem{ck: List<&2, U32>, rest: List<&2, EJS.CDom>, idx: U32, saved_nloc: U32}
  WSKCtrBody{ck: List<&2, U32>, cid: U32, rest_cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, fid: U32, first: Bool, outer_code: List<&2, U32>, outer_nloc: U32}
  WSKFinishDef{fid: U32, x_loc: U32, o_mode: U32, use_o_param: Bool, saved_code: List<&2, U32>, saved_nloc: U32}

type WShowMach is Data:
  WSMRun{st: WShowWork, ks: List<&2, WShowK>, code: List<&2, U32>, nloc: U32, ss: WShowState}
  WSMDone{code: List<&2, U32>, nloc: U32, ss: WShowState}
  WSMErr{msg: String}

def emit_o_val(use_o_param: Bool, o_mode: U32, c: List<&2, U32>) -> List<&2, U32>:
  match use_o_param:
    case True{}: W.op_local_get(1, c)
    case False{}: W.op_i32_const(o_mode, c)

def emit_show_ctr_open_if(is_tup: Bool, is_nil: Bool, is_con: Bool, ck: List<&2, U32>, c: List<&2, U32>) -> List<&2, U32>:
  match is_tup is_nil is_con:
    case True{} _ _:
      c1 = W.op_if(W.VT_VOID(), W.op_i32_ne(W.op_i32_const(1, W.op_local_get(1, c))))
      W.op_end(emit_print_str_const("(", c1))
    case False{} True{} _:
      c1 = W.op_if(W.VT_VOID(), W.op_i32_ne(W.op_i32_const(2, W.op_local_get(1, c))))
      W.op_end(emit_print_str_const("[", c1))
    case False{} False{} True{}:
      c1 = W.op_if(W.VT_VOID(), W.op_i32_eq(W.op_i32_const(2, W.op_local_get(1, c))))
      c2 = W.op_else(emit_print_str_const(", ", c1))
      W.op_end(emit_print_str_const("[", c2))
    case False{} False{} False{}:
      emit_print_ascii(app_u32s(EJS.name_key(ck), Con{123, Nil{}}), c)

def emit_show_ctr_open(+ck: List<&2, U32>, c: List<&2, U32>) -> List<&2, U32>:
  emit_show_ctr_open_if(EJS.bs_eq_str(ck, "Tuple"), EJS.bs_eq_str(ck, "Nil"), EJS.bs_eq_str(ck, "Con"), ck, c)

def emit_show_ctr_close_if(is_tup: Bool, is_list: Bool, c: List<&2, U32>) -> List<&2, U32>:
  match is_tup is_list:
    case True{} _:
      c1 = W.op_if(W.VT_VOID(), W.op_i32_ne(W.op_i32_const(1, W.op_local_get(1, c))))
      W.op_end(emit_print_str_const(")", c1))
    case False{} True{}:
      c1 = W.op_if(W.VT_VOID(), W.op_i32_ne(W.op_i32_const(2, W.op_local_get(1, c))))
      W.op_end(emit_print_str_const("]", c1))
    case False{} False{}:
      emit_print_str_const("}", c)

def emit_show_ctr_close(+ck: List<&2, U32>, c: List<&2, U32>) -> List<&2, U32>:
  emit_show_ctr_close_if(EJS.bs_eq_str(ck, "Tuple"), Bool.or(EJS.bs_eq_str(ck, "Nil"), EJS.bs_eq_str(ck, "Con")), c)

def show_field_o_if(is1: Bool, is_tup: Bool, is_con: Bool) -> U32:
  match is1 is_tup is_con:
    case True{} True{} _: 1
    case True{} False{} True{}: 2
    case _ _ _: 0

def show_field_o_num(+ck: List<&2, U32>, idx: U32) -> U32:
  show_field_o_if(U32.is_eq(idx, 1), EJS.bs_eq_str(ck, "Tuple"), EJS.bs_eq_str(ck, "Con"))

def show_adt_w_tld(mt: Maybe<&2, C.CTLD>, adt_xs: List<&2, C.CTerm>, tkey: List<&2, U32>, x_loc: U32, o_mode: U32, use_o_param: Bool, ks: List<&2, WShowK>, code: List<&2, U32>, nloc: U32, seen: C.NameMap<U32>, g: WGlobal) -> WShowMach:
  match mt:
    case Some{C.CADTDecl{_, _, _, cs, _}}:
      +_fg = wg_alloc_fid(g)
      +fid = u32g_v(_fg)
      ss2 : WShowState = WShowState{C.nm_set(U32, seen, tkey, fid), u32g_g(_fg)}
      WSMRun{WSWCtrs{cs, adt_xs, fid, True{}, Nil{}}, Con{WSKFinishDef{fid, x_loc, o_mode, use_o_param, code, nloc}, ks}, Nil{}, 2, ss2}
    case _:
      WSMErr{"main's type cannot be printed"}

def show_adt_w_seen(ms: Maybe<&2, U32>, bk: C.CBook, adt_k: List<&2, U32>, adt_xs: List<&2, C.CTerm>, tkey: List<&2, U32>, x_loc: U32, o_mode: U32, use_o_param: Bool, ks: List<&2, WShowK>, code: List<&2, U32>, +nloc: U32, seen: C.NameMap<U32>, g: WGlobal) -> WShowMach:
  match ms:
    case Some{fn_fid}:
      +c1 = W.op_call(fn_fid, emit_o_val(use_o_param, o_mode, W.op_local_get(x_loc, code)))
      WSMRun{WSWRet{c1, nloc}, ks, c1, nloc, WShowState{seen, g}}
    case None{}:
      show_adt_w_tld(C.nm_get(C.CTLD, EJS.bk_tlds(bk), adt_k), adt_xs, tkey, x_loc, o_mode, use_o_param, ks, code, nloc, seen, g)

def show_adt_w_2(is_str: Bool, is_bool: Bool, is_arr: Bool, is_ioop: Bool, bk: C.CBook, adt_k: List<&2, U32>, adt_xs: List<&2, C.CTerm>, w: C.CTerm, +x_loc: U32, o_mode: U32, use_o_param: Bool, ks: List<&2, WShowK>, code: List<&2, U32>, +nloc: U32, ss: WShowState) -> WShowMach:
  match is_str is_bool is_arr is_ioop:
    case True{} _ _ _:
      +c1 = W.op_call(RT.FN_PRINT_STR(), W.op_local_get(x_loc, code))
      WSMRun{WSWRet{c1, nloc}, ks, c1, nloc, ss}
    case False{} True{} _ _:
      c1 = W.op_if(W.VT_VOID(), W.op_i32_wrap_i64(W.op_local_get(x_loc, code)))
      c2 = W.op_else(emit_print_str_const("True{}", c1))
      +c3 = W.op_end(emit_print_str_const("False{}", c2))
      WSMRun{WSWRet{c3, nloc}, ks, c3, nloc, ss}
    case False{} False{} True{} _:
      match adt_xs:
        case Con{elem_ty, _}:
          +idx_loc = nloc
          +len_loc = U32.add(nloc, 1)
          +elem_loc = U32.add(nloc, 2)
          c1 = emit_print_str_const("[", code)
          c2 = W.op_local_set(len_loc, W.op_i64_load(0, W.op_i32_wrap_i64(W.op_local_get(x_loc, c1))))
          c3 = W.op_local_set(idx_loc, W.op_i64_const_u32(0, c2))
          c4 = W.op_loop(W.VT_VOID(), W.op_block(W.VT_VOID(), c3))
          c5 = W.op_br_if(1, W.op_i64_ge_u(W.op_local_get(len_loc, W.op_local_get(idx_loc, c4))))
          c6 = W.op_if(W.VT_VOID(), W.op_i64_gt_u(W.op_i64_const_u32(0, W.op_local_get(idx_loc, c5))))
          c7 = W.op_end(emit_print_str_const(", ", c6))
          +c8 = W.op_local_set(elem_loc, W.op_i64_load(8, W.op_i32_add(W.op_i32_shl(W.op_i32_const(3, W.op_i32_wrap_i64(W.op_local_get(idx_loc, W.op_i32_wrap_i64(W.op_local_get(x_loc, c7)))))))))
          WSMRun{WSWExpr{elem_ty, elem_loc, 0, False{}}, Con{WSKArray{x_loc, idx_loc, len_loc, elem_loc, c8}, ks}, c8, U32.add(nloc, 3), ss}
        case Nil{}:
          WSMErr{"main's type cannot be printed (malformed Array)"}
    case False{} False{} False{} True{}:
      WSMErr{"main's type cannot be printed (IO.OP)"}
    case False{} False{} False{} False{}:
      WShowState{+seen, g} = ss
      +tkey = EJS.term_key_bs(w)
      show_adt_w_seen(C.nm_get(U32, seen, tkey), bk, adt_k, adt_xs, tkey, x_loc, o_mode, use_o_param, ks, code, nloc, seen, g)

def show_adt_w_1(is_u32: Bool, is_f32: Bool, is_nat: Bool, is_chr: Bool, bk: C.CBook, +adt_k: List<&2, U32>, adt_xs: List<&2, C.CTerm>, w: C.CTerm, x_loc: U32, o_mode: U32, use_o_param: Bool, ks: List<&2, WShowK>, code: List<&2, U32>, +nloc: U32, ss: WShowState) -> WShowMach:
  match is_u32 is_f32 is_nat is_chr:
    case True{} _ _ _:
      +c1 = W.op_call(RT.FN_PRINT_U64(), W.op_local_get(x_loc, code))
      WSMRun{WSWRet{c1, nloc}, ks, c1, nloc, ss}
    case False{} True{} _ _:
      +c1 = W.op_call(RT.IMP_OUT_F32(), W.op_i32_wrap_i64(W.op_local_get(x_loc, code)))
      WSMRun{WSWRet{c1, nloc}, ks, c1, nloc, ss}
    case False{} False{} True{} _:
      +c1 = emit_print_str_const("n", W.op_call(RT.FN_PRINT_U64(), W.op_local_get(x_loc, code)))
      WSMRun{WSWRet{c1, nloc}, ks, c1, nloc, ss}
    case False{} False{} False{} True{}:
      +c1 = W.op_call(RT.FN_PRINT_CHAR(), W.op_local_get(x_loc, code))
      WSMRun{WSWRet{c1, nloc}, ks, c1, nloc, ss}
    case False{} False{} False{} False{}:
      show_adt_w_2(EJS.bs_eq_str(adt_k, "String"), EJS.bs_eq_str(adt_k, "Bool"), EJS.bs_eq_str(adt_k, "Array"), EJS.bs_eq_str(adt_k, "IO.OP"), bk, adt_k, adt_xs, w, x_loc, o_mode, use_o_param, ks, code, nloc, ss)

def show_field_sep_if(no_sep: Bool, fc: List<&2, U32>) -> List<&2, U32>:
  match no_sep:
    case True{}: fc
    case False{}: emit_print_str_const(", ", fc)

def show_field_live_w(live: Bool, +ck: List<&2, U32>, tyA: C.CTerm, frest: List<&2, EJS.CDom>, +idx: U32, fc: List<&2, U32>, +fnloc: U32, ks: List<&2, WShowK>, ss: WShowState) -> WShowMach:
  match live:
    case False{}: WSMErr{"main's type cannot be printed (an erased field)"}
    case True{}:
      c0 = show_field_sep_if(Bool.or(U32.is_eq(idx, 0), EJS.bs_eq_str(ck, "Con")), fc)
      c1 = W.op_local_set(fnloc, W.op_i64_load(U32.mul(idx, 8), W.op_i32_wrap_i64(W.op_local_get(0, c0))))
      fo = show_field_o_num(ck, idx)
      WSMRun{WSWExpr{tyA, fnloc, fo, False{}}, Con{WSKFieldItem{ck, frest, idx, fnloc}, ks}, c1, U32.add(fnloc, 1), ss}

def wshow_expr_wnf(w: C.CTerm, bk: C.CBook, x_loc: U32, o_mode: U32, use_o_param: Bool, ks: List<&2, WShowK>, code: List<&2, U32>, +nloc: U32, ss: WShowState) -> WShowMach:
  match w:
    case C.CEql{_, _, _}:
      +c1 = emit_print_str_const("{==}", code)
      WSMRun{WSWRet{c1, nloc}, ks, c1, nloc, ss}
    case C.CADT{+adt_k, +adt_xs, r}:
      show_adt_w_1(EJS.bs_eq_str(adt_k, "U32"), EJS.bs_eq_str(adt_k, "F32"), EJS.bs_eq_str(adt_k, "Nat"), EJS.bs_eq_str(adt_k, "Char"), bk, adt_k, adt_xs, C.CADT{adt_k, adt_xs, r}, x_loc, o_mode, use_o_param, ks, code, nloc, ss)
    case _:
      WSMErr{"main's type cannot be printed"}

def wshow_step(+bk: C.CBook, st: WShowWork, ks: List<&2, WShowK>, code: List<&2, U32>, +nloc: U32, ss: WShowState) -> WShowMach:
  match st:
    case WSWRet{+c_out, +nl_out}:
      match ks:
        case Nil{}:
          WSMDone{c_out, nl_out, ss}
        case Con{WSKArray{_, +idx_loc, _, _, _}, rest}:
          c1 = W.op_local_set(idx_loc, W.op_i64_add(W.op_i64_const_u32(1, W.op_local_get(idx_loc, c_out))))
          +c2 = emit_print_str_const("]", W.op_end(W.op_end(W.op_br(0, c1))))
          WSMRun{WSWRet{c2, nl_out}, rest, c2, nl_out, ss}
        case Con{WSKFieldItem{ck, frest, +idx, _}, rest}:
          WSMRun{WSWFields{ck, frest, U32.add(idx, 1), c_out, nl_out}, rest, c_out, nl_out, ss}
        case Con{WSKCtrBody{_, cid, rest_cs, adt_xs, fid, _, outer_code, outer_nloc}, rest}:
          tag_eq = W.op_i32_eq(W.op_i32_const(cid, W.op_i32_wrap_i64(W.op_i64_shr_u(W.op_i64_const_u32(32, W.op_local_get(0, outer_code))))))
          +c1 = W.op_end(W.op_return(W.push_rev_bytes(c_out, W.op_if(W.VT_VOID(), tag_eq))))
          nl_max = EJS.u32_max(outer_nloc, nl_out)
          WSMRun{WSWCtrs{rest_cs, adt_xs, fid, False{}, c1}, rest, c1, nl_max, ss}
        case Con{WSKFinishDef{+fid, x_loc, o_mode, use_o_param, saved_code, +saved_nloc}, rest}:
          WShowState{seen, g} = ss
          extra = pick_u32(U32.is_ge(nl_out, 2), U32.sub(nl_out, 2), 0)
          fbody = W.encode_func_body(make_extra_locals(extra), c_out, Nil{})
          g1 = wg_set_func(g, fid, RT.T_I64_I32_V(), fbody)
          +c_call = W.op_call(fid, emit_o_val(use_o_param, o_mode, W.op_local_get(x_loc, saved_code)))
          WSMRun{WSWRet{c_call, saved_nloc}, rest, c_call, saved_nloc, WShowState{seen, g1}}
    case WSWFields{+ck, doms, idx, fc, +fnloc}:
      match doms:
        case Nil{}:
          +c1 = emit_show_ctr_close(ck, fc)
          WSMRun{WSWRet{c1, fnloc}, ks, c1, fnloc, ss}
        case Con{EJS.CDom{q, _, _, tyA}, frest}:
          show_field_live_w(EJS.quan_is_live(q), ck, tyA, frest, idx, fc, fnloc, ks, ss)
    case WSWCtrs{cs, +adt_xs, fid, first, +acc_code}:
      match cs:
        case Nil{}:
          WSMRun{WSWRet{acc_code, nloc}, ks, acc_code, nloc, ss}
        case Con{C.CCtrInfo{+ck, cn, cT, fam}, rest_cs}:
          WShowState{seen, g} = ss
          +_cg = wg_get_cid(g, ck)
          doms = EJS.ctr_tail(bk, C.CCtrInfo{ck, cn, cT, fam}, Some{adt_xs})
          +c_open = emit_show_ctr_open(ck, Nil{})
          WSMRun{WSWFields{ck, doms, 0, c_open, 2}, Con{WSKCtrBody{ck, u32g_v(_cg), rest_cs, adt_xs, fid, first, acc_code, nloc}, ks}, c_open, 2, WShowState{seen, u32g_g(_cg)}}
    case WSWExpr{T, x_loc, o_mode, use_o_param}:
      wshow_expr_wnf(EJS.ty_wnf(bk, T), bk, x_loc, o_mode, use_o_param, ks, code, nloc, ss)

type WShowGenRes is Data:
  WSGOk{code: List<&2, U32>, nloc: U32, g: WGlobal}
  WSGErr{msg: String}

def wshow_loop(fuel: Nat, +bk: C.CBook, m: WShowMach) -> WShowGenRes:
  match fuel:
    case 0n: WSGErr{"wasm emit error: show generator out of fuel"}
    case 1n+f:
      match m:
        case WSMDone{c, nl, WShowState{_, g}}: WSGOk{c, nl, g}
        case WSMErr{msg}: WSGErr{msg}
        case WSMRun{st, ks, c, nl, ss}:
          wshow_loop(f, bk, wshow_step(bk, st, ks, c, nl, ss))

# ---- Exported main() -> i32 Wrapper Builders ----

# IO main wrapper: calls main, checks Emit/Exit/Halt, flushes stdout, returns exit code i32
# locals: 0=op:i64, 1=k_ptr:i32, 2=tag:i32, 3=code:i32
def emit_io_main_call(is0: Bool, main_fid: U32, c: List<&2, U32>) -> List<&2, U32>:
  match is0:
    case True{}:
      c1 = W.op_call(RT.FN_RUN_LOOP(), W.op_call(main_fid, c))
      c2 = W.op_i64_extend_i32_u(W.op_local_get(1, c1))
      W.op_call(RT.FN_APPLY(), c2)
    case False{}:
      c1 = W.op_i64_extend_i32_u(W.op_local_get(1, c))
      W.op_call(RT.FN_RUN_LOOP(), W.op_call(main_fid, c1))

def build_io_main_wrapper(main_fid: U32, main_arity: U32) -> List<&2, U32>:
  c = W.op_i32_const(8, Nil{})
  c = W.op_call(RT.FN_ALLOC(), c)
  c = W.op_local_tee(1, c)
  c = W.op_i32_const(0, c)
  c = W.op_i32_store(0, c)
  c = emit_io_main_call(U32.is_eq(main_arity, 0), main_fid, c)
  c = W.op_local_tee(0, c)
  c = W.op_i64_const_u32(32, c)
  c = W.op_i64_shr_u(c)
  c = W.op_i32_wrap_i64(c)
  c = W.op_local_set(2, c)
  c = W.op_call(RT.IMP_OUT_FLUSH(), c)
  # Emit -> return 0
  c = W.op_local_get(2, c)
  c = W.op_i32_const(RT.CID_EMIT(), c)
  c = W.op_i32_eq(c)
  c = W.op_if(W.VT_VOID(), c)
  c = W.op_i32_const(0, c)
  c = W.op_return(c)
  c = W.op_end(c)
  # Halt -> print msg to stderr + '\n', return code <= 255 ? code : 1
  c = W.op_local_get(2, c)
  c = W.op_i32_const(RT.CID_HALT(), c)
  c = W.op_i32_eq(c)
  c = W.op_if(W.VT_VOID(), c)
  c = W.op_local_get(0, c)
  c = W.op_i32_wrap_i64(c)
  c = W.op_i64_load(8, c)
  c = W.op_call(RT.FN_STR_ERR(), c)
  c = W.op_i32_const(10, c)
  c = W.op_call(RT.IMP_ERR_CP(), c)
  c = W.op_local_get(0, c)
  c = W.op_i32_wrap_i64(c)
  c = W.op_i64_load(0, c)
  c = W.op_i32_wrap_i64(c)
  c = W.op_local_tee(3, c)
  c = W.op_i32_const(255, c)
  c = W.op_i32_gt_u(c)
  c = W.op_if(W.VT_VOID(), c)
  c = W.op_i32_const(1, c)
  c = W.op_return(c)
  c = W.op_end(c)
  c = W.op_local_get(3, c)
  c = W.op_return(c)
  c = W.op_end(c)
  # Exit -> return code <= 255 ? code : 1
  c = W.op_local_get(2, c)
  c = W.op_i32_const(RT.CID_EXIT(), c)
  c = W.op_i32_eq(c)
  c = W.op_if(W.VT_VOID(), c)
  c = W.op_local_get(0, c)
  c = W.op_i32_wrap_i64(c)
  c = W.op_i64_load(0, c)
  c = W.op_i32_wrap_i64(c)
  c = W.op_local_tee(3, c)
  c = W.op_i32_const(255, c)
  c = W.op_i32_gt_u(c)
  c = W.op_if(W.VT_VOID(), c)
  c = W.op_i32_const(1, c)
  c = W.op_return(c)
  c = W.op_end(c)
  c = W.op_local_get(3, c)
  c = W.op_return(c)
  c = W.op_end(c)
  c = W.op_i32_const(0, c)
  W.encode_func_body([W.LocalGroup{1, W.VT_I64()}, W.LocalGroup{3, W.VT_I32()}], c, Nil{})

# ---- Binary Module Assembler ----

def emit_extra_types_go(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}: acc
    case Con{ar, rest}: emit_extra_types_go(rest, W.encode_i64_n_type(ar, acc))

def emit_u32_vec_items(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: emit_u32_vec_items(rest, W.push_uleb(x, acc))

def wf_type_or_void(mf: Maybe<&2, WFunc>) -> U32:
  match mf:
    case Some{WFunc{t, _}}: t
    case None{}: RT.T_V_V()

def wf_body_or_unreach(mf: Maybe<&2, WFunc>) -> List<&2, U32>:
  match mf:
    case Some{WFunc{_, br}}: br
    case None{}: W.encode_func_body(Nil{}, W.op_unreach(Nil{}), Nil{})

def emit_user_fn_types(fuel: Nat, fid: U32, +fns: C.IntTrie<WFunc>, acc: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n: acc
    case 1n+f:
      +i = fid
      tid = wf_type_or_void(C.it_get(WFunc, fns, i))
      emit_user_fn_types(f, U32.add(i, 1), fns, W.push_uleb(tid, acc))

def emit_user_fn_bodies(fuel: Nat, fid: U32, +fns: C.IntTrie<WFunc>, acc: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n: acc
    case 1n+f:
      +i = fid
      b = wf_body_or_unreach(C.it_get(WFunc, fns, i))
      emit_user_fn_bodies(f, U32.add(i, 1), fns, W.push_rev_bytes(b, acc))

def push_data_sec_if(has_data: Bool, data_rev: List<&2, U32>, data_len: U32, out: List<&2, U32>) -> List<&2, U32>:
  match has_data:
    case False{}: out
    case True{}:
      db = W.push_vec_header(1, Nil{})
      db = W.op_end(W.op_i32_const(1024, W.b1(0, db)))
      db = W.push_rev_bytes(data_rev, W.push_uleb(data_len, db))
      W.push_section(11, db, out)

def assemble_wasm(g: WGlobal, entry_fid: U32) -> List<&2, U32>:
  WGlobal{_, +next_fid, _, _, +fns, clo_fids_rev, +next_clo_idx, _, _, data_rev, +data_len, _, extra_arities_rev, +next_type_idx} = g
  +n_user = U32.sub(next_fid, RT.FN_FIRST_USER())
  +rt_types = RT.rt_func_type_indices()
  +n_funcs = U32.add(C.len_u32(rt_types), n_user)

  # 0. Magic header
  out = W.push_magic_header(Nil{})

  # 1. Type Section (id = 1)
  t_body = W.push_vec_header(next_type_idx, Nil{})
  t_body = RT.emit_fixed_types(t_body)
  t_body = emit_extra_types_go(rev_u32s(extra_arities_rev), t_body)
  out = W.push_section(1, t_body, out)

  # 2. Import Section (id = 2)
  out = W.push_section(2, RT.emit_imports_body(), out)

  # 3. Function Section (id = 3)
  f_body = W.push_vec_header(n_funcs, Nil{})
  f_body = emit_u32_vec_items(rt_types, f_body)
  f_body = emit_user_fn_types(U32.to_nat(n_user), RT.FN_FIRST_USER(), fns, f_body)
  out = W.push_section(3, f_body, out)

  # 4. Table Section (id = 4): 1 funcref table, min = next_clo_idx
  tb = W.push_vec_header(1, Nil{})
  tb = W.push_uleb(next_clo_idx, W.b2(112, 0, tb))
  out = W.push_section(4, tb, out)

  # 5. Memory Section (id = 5): 1 memory, min = 256 pages (16 MiB)
  mb = W.push_vec_header(1, Nil{})
  mb = W.push_uleb(256, W.b1(0, mb))
  out = W.push_section(5, mb, out)

  # 6. Global Section (id = 6): 4 mutable globals ($hp, $jmp_flag, $jmp_f, $jmp_x)
  hp_init = U32.and(U32.add(U32.add(1024, data_len), 7), 4294967288)
  gb = W.push_vec_header(4, Nil{})
  gb = W.op_end(W.op_i32_const(hp_init, W.b2(W.VT_I32(), 1, gb)))
  gb = W.op_end(W.op_i32_const(0, W.b2(W.VT_I32(), 1, gb)))
  gb = W.op_end(W.op_i64_const_u32(0, W.b2(W.VT_I64(), 1, gb)))
  gb = W.op_end(W.op_i64_const_u32(0, W.b2(W.VT_I64(), 1, gb)))
  out = W.push_section(6, gb, out)

  # 7. Export Section (id = 7): memory (kind 2, idx 0), main (kind 0, idx entry_fid)
  eb = W.push_vec_header(2, Nil{})
  eb = W.encode_export("memory", 2, 0, eb)
  eb = W.encode_export("main", 0, entry_fid, eb)
  out = W.push_section(7, eb, out)

  # 9. Element Section (id = 9): 1 active segment at table 0 offset 0: [FN_K_EMIT, clo_fids...]
  +all_clos : List<&2, U32> = Con{RT.FN_K_EMIT(), rev_u32s(clo_fids_rev)}
  el = W.push_vec_header(1, Nil{})
  el = W.op_end(W.op_i32_const(0, W.b1(0, el)))
  el = emit_u32_vec_items(all_clos, W.push_vec_header(next_clo_idx, el))
  out = W.push_section(9, el, out)

  # 10. Code Section (id = 10)
  cb = W.push_vec_header(n_funcs, Nil{})
  cb = RT.emit_rt_bodies(cb)
  cb = emit_user_fn_bodies(U32.to_nat(n_user), RT.FN_FIRST_USER(), fns, cb)
  out = W.push_section(10, cb, out)

  out = push_data_sec_if(U32.is_gt(data_len, 0), data_rev, data_len, out)

  rev_u32s(out)

# ---- Top-Level Driver ----

type CompileWasmRes is Data:
  CWOk{bytes: List<&2, U32>}
  CWErr{msg: String}

def compile_wasm_pure_res(sr: WShowGenRes) -> CompileWasmRes:
  match sr:
    case WSGErr{msg}: CWErr{msg}
    case WSGOk{c1, nloc, g1}:
      c2 = W.op_i32_const(0, W.op_call(RT.IMP_OUT_FLUSH(), W.op_call(RT.IMP_OUT_CP(), W.op_i32_const(10, c1))))
      ebody = W.encode_func_body(make_extra_locals(nloc), c2, Nil{})
      +_eg = wg_alloc_fid(g1)
      +entry_fid = u32g_v(_eg)
      g3 = wg_set_func(u32g_g(_eg), entry_fid, RT.T_V_I32(), ebody)
      CWOk{assemble_wasm(g3, entry_fid)}

def compile_wasm_finish(is_io: Bool, bk: C.CBook, main_T: C.CTerm, main_fid: U32, main_arity: U32, g: WGlobal) -> CompileWasmRes:
  match is_io:
    case True{}:
      +_eg = wg_alloc_fid(g)
      +entry_fid = u32g_v(_eg)
      ebody = build_io_main_wrapper(main_fid, main_arity)
      g2 = wg_set_func(u32g_g(_eg), entry_fid, RT.T_V_I32(), ebody)
      CWOk{assemble_wasm(g2, entry_fid)}
    case False{}:
      c0 = W.op_local_set(0, W.op_call(RT.FN_RUN_LOOP(), W.op_call(main_fid, Nil{})))
      compile_wasm_pure_res(wshow_loop(100000n, bk, WSMRun{WSWExpr{main_T, 0, 0, False{}}, Nil{}, c0, 1, WShowState{C.nm_emp(U32), g}}))

def compile_wasm_after_wl(wr: WWLRes, is_io: Bool, bk: C.CBook, main_T: C.CTerm, main_fid: U32, main_arity: U32) -> CompileWasmRes:
  match wr:
    case WWLErr{msg}: CWErr{msg}
    case WWLOk{g1}: compile_wasm_finish(is_io, bk, main_T, main_fid, main_arity, g1)

def compile_wasm_with_main(mt: Maybe<&2, C.CTLD>, +bk: C.CBook, +main_k: List<&2, U32>) -> CompileWasmRes:
  match mt:
    case Some{C.CDefDecl{_, _, +main_T, Some{_}, _, _, None{}, _, _}}:
      is_io = EJS.is_some_term(EJS.io_base(bk, main_T))
      main_arity = EJS.fun_live_len(EJS.fun_of(bk, main_k))
      +_mg = wg_get_def_fid(wg_init(bk), main_k)
      compile_wasm_after_wl(worklist_wasm_loop(100000n, bk, u32g_g(_mg)), is_io, bk, main_T, u32g_v(_mg), main_arity)
    case _:
      CWErr{"no main to run"}

def compile_wasm_with_io(mio: Maybe<&2, C.CTLD>, +bk: C.CBook) -> CompileWasmRes:
  match mio:
    case None{}: CWErr{"a build needs import Base"}
    case Some{_}:
      +main_k = C.str_to_bytes("main")
      compile_wasm_with_main(C.nm_get(C.CTLD, EJS.bk_tlds(bk), main_k), bk, main_k)

def compile_book_wasm(+bk: C.CBook) -> CompileWasmRes:
  compile_wasm_with_io(C.nm_get(C.CTLD, EJS.bk_tlds(bk), C.str_to_bytes("IO")), bk)
