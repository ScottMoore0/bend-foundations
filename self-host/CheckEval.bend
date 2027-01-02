import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./Flatten.bend as F

def quan_eq(a: A.Quan, b: A.Quan) -> Bool:
  match a b:
    case A.QNone{} A.QNone{}:
      True{}
    case A.QLone{} A.QLone{}:
      True{}
    case A.QMany{} A.QMany{}:
      True{}
    case _ _:
      False{}

def quan_is_none(q: A.Quan) -> Bool:
  match q:
    case A.QNone{}:
      True{}
    case _:
      False{}

def quan_is_lone(q: A.Quan) -> Bool:
  match q:
    case A.QLone{}:
      True{}
    case _:
      False{}

def quan_is_many(q: A.Quan) -> Bool:
  match q:
    case A.QMany{}:
      True{}
    case _:
      False{}

def u32_max_if(gt: Bool, a: U32, b: U32) -> U32:
  match gt:
    case True{}:
      a
    case False{}:
      b

def u32_max(+a: U32, +b: U32) -> U32:
  u32_max_if(U32.is_gt(a, b), a, b)

def names_has_step(rest: List<&2, List<&2, U32>>, eq: Bool, +k: List<&2, U32>) -> Bool:
  match rest eq:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{x, more} False{}:
      names_has_step(more, C.u32_list_eq(x, k), k)

def names_has(xs: List<&2, List<&2, U32>>, +k: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      names_has_step(rest, C.u32_list_eq(x, k), k)

def names_subset_go(sub: List<&2, List<&2, U32>>, +sup: List<&2, List<&2, U32>>, ok: Bool) -> Bool:
  match sub ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{x, rest} True{}:
      names_subset_go(rest, sup, names_has(sup, x))

def names_subset(sub: List<&2, List<&2, U32>>, sup: List<&2, List<&2, U32>>) -> Bool:
  names_subset_go(sub, sup, True{})

def names_len_go(xs: List<&2, List<&2, U32>>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      names_len_go(rest, U32.add(acc, 1))

def names_len(xs: List<&2, List<&2, U32>>) -> U32:
  names_len_go(xs, 0)

def bytes_eq_str(bs: List<&2, U32>, s: String) -> Bool:
  C.u32_list_eq(bs, C.str_to_bytes(s))

type DescCmp is Data:
  CmpLT{}
  CmpEQ{}
  CmpGT{}

type CmpMode is Data:
  MEQ{}
  MLE{}

type Val is Data:
  VVar{k: List<&2, U32>, lvl: U32}
  VLetVar{k: List<&2, U32>, lvl: U32, val: Val}
  VPlusVar{k: List<&2, U32>}
  VCell{id: U32}
  VRef{k: List<&2, U32>, off: Bool}
  VLet{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, Val>, f: C.CTerm, env: C.IntTrie<Val>}
  VTyp{g: Val}
  VQnt{}
  VQua{q: A.Quan}
  VMin{a: Val, b: Val}
  VAll{q: A.Quan, k: List<&2, U32>, bi: U32, tyA: Val, tyB: Clos}
  VLam{k: List<&2, U32>, bi: U32, q: A.Quan, f: Clos}
  VApp{f: Val, x: Val}
  VADT{k: List<&2, U32>, xs: List<&2, Val>, r: List<&2, List<&2, U32>>}
  VCtr{k: List<&2, U32>, xs: List<&2, Val>}
  VLitNat{v: U32}
  VLitU32{v: U32}
  VLitF32{bits: U32}
  VLitStr{cs: List<&2, U32>}
  VMat{k: List<&2, U32>, h: Val, m: Val}
  VEfq{}
  VEql{a: Val, b: Val, T: Val}
  VRfl{}
  VRwt{e: Val, p: Val, f: Val}
  VHol{k: List<&2, U32>}
  VAnn{x: Val, T: Val}

type Clos is Data:
  CTermClos{bi: U32, body: C.CTerm, env: C.IntTrie<Val>}
  CMatGoal{cur_clos: Clos, n: U32, t_all_q: A.Quan, t_all_B: Clos, ctr_k: List<&2, U32>, acc: List<&2, Val>}
  CRwtOuter{e_a: Val, e_T: Val}
  CRwtInner{}
  CLhsExt{lhs_t: Val, ctr_k: List<&2, U32>, n: U32, acc: List<&2, Val>}
  CConst{v: Val}

type EvalCtr is Data:
  EvalCtr{k: List<&2, U32>, n: U32, T: Val, f: List<&2, U32>}

type EvalTLD is Data:
  EADT{n: U32, g: U32, T: Val, ctrs: List<&2, EvalCtr>, is_base: Bool}
  EDef{n: U32, x: U32, T: Val, v: Maybe<&2, Val>, is_base: Bool, is_unsafe: Bool, has_foreign: Bool, is_law: Bool}

type TmplMap is Data:
  TmplMap{insts: C.NameMap<List<&2, U32>>, size: U32}

type EBook is Data:
  EBook{tlds: C.NameMap<EvalTLD>, ctrs: C.NameMap<C.CCtrInfo>, tmps: C.NameMap<TmplMap>}

def ebook_nil() -> EBook:
  EBook{C.nm_emp(EvalTLD), C.nm_emp(C.CCtrInfo), C.nm_emp(TmplMap)}

type CellSlot is Data:
  CSRaw{v: Val}
  CSDone{v: Val}

type Store is Data:
  Store{cells: C.IntTrie<CellSlot>, uf: C.IntTrie<U32>, next_id: U32}

def store_nil() -> Store:
  Store{C.ITEmp{}, C.ITEmp{}, 0}

type CellOut is Data:
  CellOut{v: Val, st: Store}

def cell_alloc_new(st: Store, v: Val) -> CellOut:
  match st:
    case Store{cells, uf, +nid}:
      CellOut{VCell{nid}, Store{C.it_set(CellSlot, cells, nid, CSRaw{v}), uf, U32.add(nid, 1)}}

def cell_alloc(st: Store, v: Val) -> CellOut:
  match v:
    case VCell{id}:
      CellOut{VCell{id}, st}
    case other:
      o2 : Val = other
      cell_alloc_new(st, o2)

def cell_set(st: Store, id: U32, slot: CellSlot) -> Store:
  match st:
    case Store{cells, uf, nid}:
      Store{C.it_set(CellSlot, cells, id, slot), uf, nid}

def cell_get(st: Store, id: U32) -> Maybe<&2, CellSlot>:
  match st:
    case Store{cells, _, _}:
      C.it_get(CellSlot, cells, id)

type UFSt is Data:
  UFGo{id: U32}
  UFDone{id: U32}

def uf_step_eq(eq: Bool, p: U32) -> UFSt:
  match eq:
    case True{}:
      UFDone{p}
    case False{}:
      UFGo{p}

def uf_step(mp: Maybe<&2, U32>, id: U32) -> UFSt:
  match mp:
    case None{}:
      UFDone{id}
    case Some{+p}:
      uf_step_eq(U32.is_eq(p, id), p)

def cell_class_loop(fuel: Nat, +uf: C.IntTrie<U32>, st: UFSt) -> U32:
  match fuel:
    case 0n:
      match st:
        case UFGo{id}:
          id
        case UFDone{id}:
          id
    case 1n+f:
      match st:
        case UFDone{id}:
          id
        case UFGo{+id}:
          cell_class_loop(f, uf, uf_step(C.it_get(U32, uf, id), id))

def cell_class(st: Store, id: U32) -> U32:
  match st:
    case Store{_, uf, _}:
      cell_class_loop(100000n, uf, UFGo{id})

def cell_union_if(eq: Bool, cells: C.IntTrie<CellSlot>, uf: C.IntTrie<U32>, nid: U32, ra: U32, rb: U32) -> Store:
  match eq:
    case True{}:
      Store{cells, uf, nid}
    case False{}:
      Store{cells, C.it_set(U32, uf, rb, ra), nid}

def cell_union(st: Store, a: U32, b: U32) -> Store:
  match st:
    case Store{cells, +uf, nid}:
      +ra = cell_class_loop(100000n, uf, UFGo{a})
      +rb = cell_class_loop(100000n, uf, UFGo{b})
      cell_union_if(U32.is_eq(ra, rb), cells, uf, nid, ra, rb)

def rev_vals(xs: List<&2, Val>, acc: List<&2, Val>) -> List<&2, Val>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_vals(rest, Con{x, acc})

def len_vals_go(xs: List<&2, Val>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_vals_go(rest, U32.add(acc, 1))

def len_vals(xs: List<&2, Val>) -> U32:
  len_vals_go(xs, 0)

def app_vals(xs: List<&2, Val>, ys: List<&2, Val>) -> List<&2, Val>:
  rev_vals(rev_vals(xs, Nil{}), ys)

type DropValSt is Data:
  DVCont{xs: List<&2, Val>, n: U32}
  DVDone{xs: List<&2, Val>}

def drop_vals_step(is_z: Bool, xs: List<&2, Val>, n: U32) -> DropValSt:
  match is_z:
    case True{}:
      DVDone{xs}
    case False{}:
      match xs:
        case Nil{}:
          DVDone{Nil{}}
        case Con{_, rest}:
          DVCont{rest, U32.sub(n, 1)}

def drop_vals_loop(fuel: Nat, st: DropValSt) -> List<&2, Val>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match st:
        case DVDone{xs}:
          xs
        case DVCont{xs, +n}:
          drop_vals_loop(f, drop_vals_step(U32.is_eq(n, 0), xs, n))

def drop_vals(xs: List<&2, Val>, n: U32) -> List<&2, Val>:
  drop_vals_loop(100000n, DVCont{xs, n})

type TakeValSt is Data:
  TVCont{xs: List<&2, Val>, n: U32, acc: List<&2, Val>}
  TVDone{xs: List<&2, Val>}

def take_vals_step(is_z: Bool, xs: List<&2, Val>, n: U32, acc: List<&2, Val>) -> TakeValSt:
  match is_z:
    case True{}:
      TVDone{rev_vals(acc, Nil{})}
    case False{}:
      match xs:
        case Nil{}:
          TVDone{rev_vals(acc, Nil{})}
        case Con{x, rest}:
          TVCont{rest, U32.sub(n, 1), Con{x, acc}}

def take_vals_loop(fuel: Nat, st: TakeValSt) -> List<&2, Val>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match st:
        case TVDone{xs}:
          xs
        case TVCont{xs, +n, acc}:
          take_vals_loop(f, take_vals_step(U32.is_eq(n, 0), xs, n, acc))

def take_vals(xs: List<&2, Val>, n: U32) -> List<&2, Val>:
  take_vals_loop(100000n, TVCont{xs, n, Nil{}})

def rev_ectrs(xs: List<&2, EvalCtr>, acc: List<&2, EvalCtr>) -> List<&2, EvalCtr>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_ectrs(rest, Con{x, acc})

def len_ectrs_go(xs: List<&2, EvalCtr>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_ectrs_go(rest, U32.add(acc, 1))

def len_ectrs(xs: List<&2, EvalCtr>) -> U32:
  len_ectrs_go(xs, 0)

def find_ectr_step(rest: List<&2, EvalCtr>, eq: Bool, c: EvalCtr, +k: List<&2, U32>) -> Maybe<&2, EvalCtr>:
  match rest eq:
    case _ True{}:
      Some{c}
    case Nil{} False{}:
      None{}
    case Con{EvalCtr{+ck, cn, cT, cf}, more} False{}:
      find_ectr_step(more, C.u32_list_eq(ck, k), EvalCtr{ck, cn, cT, cf}, k)

def find_ectr(cs: List<&2, EvalCtr>, +k: List<&2, U32>) -> Maybe<&2, EvalCtr>:
  match cs:
    case Nil{}:
      None{}
    case Con{EvalCtr{+ck, cn, cT, cf}, rest}:
      find_ectr_step(rest, C.u32_list_eq(ck, k), EvalCtr{ck, cn, cT, cf}, k)

def filter_ectrs_push(rm: Bool, c: EvalCtr, acc: List<&2, EvalCtr>) -> List<&2, EvalCtr>:
  match rm:
    case True{}:
      acc
    case False{}:
      Con{c, acc}

def filter_ectrs_go(cs: List<&2, EvalCtr>, +r: List<&2, List<&2, U32>>, acc: List<&2, EvalCtr>) -> List<&2, EvalCtr>:
  match cs:
    case Nil{}:
      rev_ectrs(acc, Nil{})
    case Con{EvalCtr{+ck, cn, cT, cf}, rest}:
      filter_ectrs_go(rest, r, filter_ectrs_push(names_has(r, ck), EvalCtr{ck, cn, cT, cf}, acc))

def filter_ectrs(cs: List<&2, EvalCtr>, r: List<&2, List<&2, U32>>) -> List<&2, EvalCtr>:
  match r:
    case Nil{}:
      cs
    case non_empty:
      filter_ectrs_go(cs, non_empty, Nil{})

def uses_nil() -> C.IntTrie<A.Quan>:
  C.ITEmp{}

def uses_set(us: C.IntTrie<A.Quan>, i: U32, q: A.Quan) -> C.IntTrie<A.Quan>:
  C.it_set(A.Quan, us, i, q)

def uses_get(us: C.IntTrie<A.Quan>, i: U32) -> Maybe<&2, A.Quan>:
  C.it_get(A.Quan, us, i)

def uses_merge_one(is_add: Bool, cur: Maybe<&2, A.Quan>, v: A.Quan) -> A.Quan:
  match is_add cur:
    case _ None{}:
      v
    case True{} Some{old}:
      C.quant_add(old, v)
    case False{} Some{old}:
      C.quant_join(old, v)

def uses_fold_loop(fuel: Nat, +is_add: Bool, stk: List<&2, C.IntTrie<A.Quan>>, acc: C.IntTrie<A.Quan>) -> C.IntTrie<A.Quan>:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      match stk:
        case Nil{}:
          acc
        case Con{t, rest}:
          match t:
            case C.ITEmp{}:
              uses_fold_loop(f, is_add, rest, acc)
            case C.ITLeaf{+k, v}:
              +acc2 = acc
              nv = uses_merge_one(is_add, C.it_get(A.Quan, acc2, k), v)
              uses_fold_loop(f, is_add, rest, C.it_set(A.Quan, acc2, k, nv))
            case C.ITNode{lo, hi}:
              uses_fold_loop(f, is_add, Con{lo, Con{hi, rest}}, acc)

def uses_add(a: C.IntTrie<A.Quan>, b: C.IntTrie<A.Quan>) -> C.IntTrie<A.Quan>:
  match a b:
    case C.ITEmp{} _:
      b
    case _ C.ITEmp{}:
      a
    case a2 b2:
      uses_fold_loop(1000000n, True{}, Con{b2, Nil{}}, a2)

def uses_join(a: C.IntTrie<A.Quan>, b: C.IntTrie<A.Quan>) -> C.IntTrie<A.Quan>:
  match a b:
    case C.ITEmp{} _:
      b
    case _ C.ITEmp{}:
      a
    case a2 b2:
      uses_fold_loop(1000000n, False{}, Con{b2, Nil{}}, a2)

type CtxEntry is Data:
  CtxEntry{q: A.Quan, k: List<&2, U32>, T: Val}

def ctx_nil() -> C.IntTrie<CtxEntry>:
  C.ITEmp{}

def ctx_bind(ctx: C.IntTrie<CtxEntry>, i: U32, q: A.Quan, k: List<&2, U32>, T: Val) -> C.IntTrie<CtxEntry>:
  C.it_set(CtxEntry, ctx, i, CtxEntry{q, k, T})

def ctx_get(ctx: C.IntTrie<CtxEntry>, i: U32) -> Maybe<&2, CtxEntry>:
  C.it_get(CtxEntry, ctx, i)

def ctx_collect_loop(fuel: Nat, stk: List<&2, C.IntTrie<CtxEntry>>, acc: List<&2, CtxEntry>) -> List<&2, CtxEntry>:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      match stk:
        case Nil{}:
          acc
        case Con{t, rest}:
          match t:
            case C.ITEmp{}:
              ctx_collect_loop(f, rest, acc)
            case C.ITLeaf{_, v}:
              ctx_collect_loop(f, rest, Con{v, acc})
            case C.ITNode{lo, hi}:
              ctx_collect_loop(f, Con{lo, Con{hi, rest}}, acc)

def ctx_entries(ctx: C.IntTrie<CtxEntry>) -> List<&2, CtxEntry>:
  ctx_collect_loop(1000000n, Con{ctx, Nil{}}, Nil{})

def bool_ctr_val(b: Bool) -> Val:
  match b:
    case True{}:
      VCtr{C.str_to_bytes("True"), Nil{}}
    case False{}:
      VCtr{C.str_to_bytes("False"), Nil{}}

def word_to_val_go(d: Nat, +n: U32, +i: U32, acc: Val) -> Val:
  match d:
    case 0n:
      acc
    case 1n+d2:
      bit = U32.is_ne(U32.and(U32.shrn(n, U32.to_nat(i)), 1), 0)
      bc = bool_ctr_val(bit)
      next : Val = VCtr{C.str_to_bytes("WCon"), Con{bc, Con{acc, Nil{}}}}
      word_to_val_go(d2, n, U32.sub(i, 1), next)

def word_to_val(n: U32) -> Val:
  word_to_val_go(32n, n, 31, VCtr{C.str_to_bytes("WNil"), Nil{}})

def lit_nat_val_step(is_z: Bool, v: U32) -> Val:
  match is_z:
    case True{}:
      VCtr{C.str_to_bytes("Zero"), Nil{}}
    case False{}:
      VCtr{C.str_to_bytes("Succ"), Con{VLitNat{U32.sub(v, 1)}, Nil{}}}

def lit_step_val(v: Val) -> Maybe<&2, Val>:
  match v:
    case VLitStr{cs}:
      match cs:
        case Nil{}:
          Some{VCtr{C.str_to_bytes("SNil"), Nil{}}}
        case Con{c, rest}:
          ch : Val = VCtr{C.str_to_bytes("Chr"), Con{VLitU32{c}, Nil{}}}
          Some{VCtr{C.str_to_bytes("SCon"), Con{ch, Con{VLitStr{rest}, Nil{}}}}}
    case VLitU32{n}:
      Some{VCtr{C.str_to_bytes("U32"), Con{word_to_val(n), Nil{}}}}
    case VLitF32{bits}:
      Some{VCtr{C.str_to_bytes("F32"), Con{word_to_val(bits), Nil{}}}}
    case VLitNat{+n}:
      Some{lit_nat_val_step(U32.is_eq(n, 0), n)}
    case _:
      None{}

def force_cell_slot(ms: Maybe<&2, CellSlot>) -> Maybe<&2, Val>:
  match ms:
    case None{}:
      None{}
    case Some{CSRaw{v}}:
      Some{v}
    case Some{CSDone{v}}:
      Some{v}

def force_step(v: Val, st: Store) -> Maybe<&2, Val>:
  match v:
    case VCell{id}:
      force_cell_slot(cell_get(st, id))
    case VLetVar{_, _, val}:
      Some{val}
    case _:
      None{}

type ForceSt is Data:
  FCont{v: Val}
  FDone{v: Val}

def force_next(mv: Maybe<&2, Val>, orig: Val) -> ForceSt:
  match mv:
    case None{}:
      FDone{orig}
    case Some{v2}:
      FCont{v2}

def term_force_loop(fuel: Nat, +st: Store, fs: ForceSt) -> Val:
  match fuel:
    case 0n:
      match fs:
        case FCont{v}:
          v
        case FDone{v}:
          v
    case 1n+f:
      match fs:
        case FDone{v}:
          v
        case FCont{+v}:
          term_force_loop(f, st, force_next(force_step(v, st), v))

def term_force(st: Store, v: Val) -> Val:
  term_force_loop(100000n, st, FCont{v})

def strip_next(v: Val) -> ForceSt:
  match v:
    case VAnn{x, _}:
      FCont{x}
    case other:
      o2 : Val = other
      FDone{o2}

def term_strip_loop(fuel: Nat, +st: Store, fs: ForceSt) -> Val:
  match fuel:
    case 0n:
      match fs:
        case FCont{v}:
          v
        case FDone{v}:
          v
    case 1n+f:
      match fs:
        case FDone{v}:
          v
        case FCont{v}:
          term_strip_loop(f, st, strip_next(term_force(st, v)))

def term_strip(st: Store, v: Val) -> Val:
  term_strip_loop(100000n, st, FCont{v})

type HState is Data:
  HSEval{t: C.CTerm, env: C.IntTrie<Val>}
  HSEvalList{ts: List<&2, C.CTerm>, env: C.IntTrie<Val>, acc: List<&2, Val>}
  HSApply{fn: Val, arg: Val}
  HSApplyClos{clos: Clos, arg: Val}
  HSRet{v: Val}

type HK is Data:
  HKList{more: List<&2, C.CTerm>, env: C.IntTrie<Val>, acc: List<&2, Val>}
  HKLet{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, f: C.CTerm, env: C.IntTrie<Val>}
  HKTyp{}
  HKMinA{b: C.CTerm, env: C.IntTrie<Val>}
  HKMinB{va: Val}
  HKAll{q: A.Quan, k: List<&2, U32>, bi: U32, tyB: C.CTerm, env: C.IntTrie<Val>}
  HKAppF{x: C.CTerm, env: C.IntTrie<Val>}
  HKAppX{vf: Val}
  HKADT{k: List<&2, U32>, r: List<&2, List<&2, U32>>}
  HKCtr{k: List<&2, U32>}
  HKMatH{k: List<&2, U32>, m: C.CTerm, env: C.IntTrie<Val>}
  HKMatM{k: List<&2, U32>, vh: Val}
  HKEqlA{b: C.CTerm, T: C.CTerm, env: C.IntTrie<Val>}
  HKEqlB{va: Val, T: C.CTerm, env: C.IntTrie<Val>}
  HKEqlT{va: Val, vb: Val}
  HKRwtE{p: C.CTerm, f: C.CTerm, env: C.IntTrie<Val>}
  HKRwtP{ve: Val, f: C.CTerm, env: C.IntTrie<Val>}
  HKRwtF{ve: Val, vp: Val}
  HKAnnX{T: C.CTerm, env: C.IntTrie<Val>}
  HKAnnT{vx: Val}

type HMach is Data:
  HRun{st: HState, ks: List<&2, HK>}
  HDone{v: Val}

def h_var_lookup(mv: Maybe<&2, Val>, k: List<&2, U32>, ks: List<&2, HK>) -> HMach:
  match mv:
    case Some{v}:
      HRun{HSRet{v}, ks}
    case None{}:
      HRun{HSRet{VRef{k, False{}}}, ks}

def h_lhs_ext_step(is_z: Bool, lhs_t: Val, ctr_k: List<&2, U32>, n: U32, acc: List<&2, Val>, ks: List<&2, HK>) -> HMach:
  match is_z:
    case True{}:
      HRun{HSApply{lhs_t, VCtr{ctr_k, rev_vals(acc, Nil{})}}, ks}
    case False{}:
      HRun{HSRet{VLam{C.str_to_bytes("_"), 0, A.QLone{}, CLhsExt{lhs_t, ctr_k, U32.sub(n, 1), acc}}}, ks}

def h_eval_step(t: C.CTerm, +env: C.IntTrie<Val>, ks: List<&2, HK>) -> HMach:
  match t:
    case C.CVar{k, _, True{}, _}:
      HRun{HSRet{VPlusVar{k}}, ks}
    case C.CVar{k, i, False{}, _}:
      h_var_lookup(C.it_get(Val, env, i), k, ks)
    case C.CRef{k, off}:
      HRun{HSRet{VRef{k, off}}, ks}
    case C.CSub{_, _, f}:
      HRun{HSEval{f, env}, ks}
    case C.CLet{lks, lids, lqs, vs, f}:
      HRun{HSEvalList{vs, env, Nil{}}, Con{HKLet{lks, lids, lqs, f, env}, ks}}
    case C.CTyp{g}:
      HRun{HSEval{g, env}, Con{HKTyp{}, ks}}
    case C.CQnt{}:
      HRun{HSRet{VQnt{}}, ks}
    case C.CQua{q}:
      HRun{HSRet{VQua{q}}, ks}
    case C.CMin{a, b}:
      HRun{HSEval{a, env}, Con{HKMinA{b, env}, ks}}
    case C.CAll{q, k, bi, tyA, tyB}:
      HRun{HSEval{tyA, env}, Con{HKAll{q, k, bi, tyB, env}, ks}}
    case C.CLam{k, +bi, q, f}:
      HRun{HSRet{VLam{k, bi, q, CTermClos{bi, f, env}}}, ks}
    case C.CApp{f, x}:
      HRun{HSEval{f, env}, Con{HKAppF{x, env}, ks}}
    case C.CADT{k, xs, r}:
      HRun{HSEvalList{xs, env, Nil{}}, Con{HKADT{k, r}, ks}}
    case C.CCtr{k, xs}:
      HRun{HSEvalList{xs, env, Nil{}}, Con{HKCtr{k}, ks}}
    case C.CLitNat{v}:
      HRun{HSRet{VLitNat{v}}, ks}
    case C.CLitU32{v}:
      HRun{HSRet{VLitU32{v}}, ks}
    case C.CLitF32{bits}:
      HRun{HSRet{VLitF32{bits}}, ks}
    case C.CLitStr{cs}:
      HRun{HSRet{VLitStr{cs}}, ks}
    case C.CMat{k, h, m}:
      HRun{HSEval{h, env}, Con{HKMatH{k, m, env}, ks}}
    case C.CEfq{}:
      HRun{HSRet{VEfq{}}, ks}
    case C.CEql{a, b, T}:
      HRun{HSEval{a, env}, Con{HKEqlA{b, T, env}, ks}}
    case C.CRfl{}:
      HRun{HSRet{VRfl{}}, ks}
    case C.CRwt{e, p, f}:
      HRun{HSEval{e, env}, Con{HKRwtE{p, f, env}, ks}}
    case C.CHol{k}:
      HRun{HSRet{VHol{k}}, ks}
    case C.CAnn{x, T}:
      HRun{HSEval{x, env}, Con{HKAnnX{T, env}, ks}}

def h_eval_list_done(ks: List<&2, HK>, vs: List<&2, Val>) -> HMach:
  match ks:
    case Con{HKLet{lks, lids, lqs, f, lenv}, rest}:
      HRun{HSRet{VLet{lks, lids, lqs, vs, f, lenv}}, rest}
    case Con{HKADT{k, r}, rest}:
      HRun{HSRet{VADT{k, vs, r}}, rest}
    case Con{HKCtr{k}, rest}:
      HRun{HSRet{VCtr{k, vs}}, rest}
    case _:
      HDone{VEfq{}}

def h_ret_step(v: Val, ks: List<&2, HK>) -> HMach:
  match ks:
    case Nil{}:
      HDone{v}
    case Con{k, rest}:
      match k:
        case HKList{more, env, acc}:
          HRun{HSEvalList{more, env, Con{v, acc}}, rest}
        case HKTyp{}:
          HRun{HSRet{VTyp{v}}, rest}
        case HKMinA{b, env}:
          HRun{HSEval{b, env}, Con{HKMinB{v}, rest}}
        case HKMinB{va}:
          HRun{HSRet{VMin{va, v}}, rest}
        case HKAll{q, nm, +bi, tyB, env}:
          HRun{HSRet{VAll{q, nm, bi, v, CTermClos{bi, tyB, env}}}, rest}
        case HKAppF{x, env}:
          HRun{HSEval{x, env}, Con{HKAppX{v}, rest}}
        case HKAppX{vf}:
          match vf:
            case VLam{_, _, _, clos}:
              HRun{HSApplyClos{clos, v}, rest}
            case other:
              o2 : Val = other
              HRun{HSRet{VApp{o2, v}}, rest}
        case HKMatH{nm, m, env}:
          HRun{HSEval{m, env}, Con{HKMatM{nm, v}, rest}}
        case HKMatM{nm, vh}:
          HRun{HSRet{VMat{nm, vh, v}}, rest}
        case HKEqlA{b, T, +env}:
          HRun{HSEval{b, env}, Con{HKEqlB{v, T, env}, rest}}
        case HKEqlB{va, T, env}:
          HRun{HSEval{T, env}, Con{HKEqlT{va, v}, rest}}
        case HKEqlT{va, vb}:
          HRun{HSRet{VEql{va, vb, v}}, rest}
        case HKRwtE{p, f, +env}:
          HRun{HSEval{p, env}, Con{HKRwtP{v, f, env}, rest}}
        case HKRwtP{ve, f, env}:
          HRun{HSEval{f, env}, Con{HKRwtF{ve, v}, rest}}
        case HKRwtF{ve, vp}:
          HRun{HSRet{VRwt{ve, vp, v}}, rest}
        case HKAnnX{T, env}:
          HRun{HSEval{T, env}, Con{HKAnnT{v}, rest}}
        case HKAnnT{vx}:
          HRun{HSRet{VAnn{vx, v}}, rest}
        case _:
          HDone{v}

def h_apply_stripped(fn: Val, arg: Val, ks: List<&2, HK>) -> HMach:
  match fn:
    case VLam{_, _, _, clos}:
      HRun{HSApplyClos{clos, arg}, ks}
    case other:
      o2 : Val = other
      HRun{HSRet{VApp{o2, arg}}, ks}

def h_apply_clos_step(clos: Clos, arg: Val, ks: List<&2, HK>) -> HMach:
  match clos:
    case CTermClos{bi, body, env}:
      HRun{HSEval{body, C.it_set(Val, env, bi, arg)}, ks}
    case CLhsExt{lhs_t, ctr_k, +n, acc}:
      h_lhs_ext_step(U32.is_eq(n, 0), lhs_t, ctr_k, n, Con{arg, acc}, ks)
    case CRwtOuter{e_a, +e_T}:
      HRun{HSRet{VAll{A.QLone{}, C.str_to_bytes("e"), 0, VEql{e_a, arg, e_T}, CRwtInner{}}}, ks}
    case CRwtInner{}:
      HRun{HSRet{VTyp{VQua{A.QLone{}}}}, ks}
    case CConst{cv}:
      HRun{HSRet{cv}, ks}
    case CMatGoal{_, _, _, _, _, _}:
      HDone{VEfq{}}

def h_step(st_store: Store, hst: HState, ks: List<&2, HK>) -> HMach:
  match hst:
    case HSEval{t, env}:
      h_eval_step(t, env, ks)
    case HSEvalList{ts, +env, acc}:
      match ts:
        case Nil{}:
          h_eval_list_done(ks, rev_vals(acc, Nil{}))
        case Con{t, more}:
          HRun{HSEval{t, env}, Con{HKList{more, env, acc}, ks}}
    case HSApply{fn, arg}:
      h_apply_stripped(term_strip(st_store, fn), arg, ks)
    case HSApplyClos{clos, arg}:
      h_apply_clos_step(clos, arg, ks)
    case HSRet{v}:
      h_ret_step(v, ks)

def h_loop(fuel: Nat, +st_store: Store, m: HMach) -> Val:
  match fuel:
    case 0n:
      VEfq{}
    case 1n+f:
      match m:
        case HDone{v}:
          v
        case HRun{hst, ks}:
          h_loop(f, st_store, h_step(st_store, hst, ks))

def higher(st_store: Store, t: C.CTerm, env: C.IntTrie<Val>) -> Val:
  h_loop(20000000n, st_store, HRun{HSEval{t, env}, Nil{}})

def higher_closed(t: C.CTerm) -> Val:
  h_loop(20000000n, store_nil(), HRun{HSEval{t, C.ITEmp{}}, Nil{}})

def term_apply(st_store: Store, fn: Val, arg: Val) -> Val:
  h_loop(20000000n, st_store, HRun{HSApply{fn, arg}, Nil{}})

def apply_lam_clos(st_store: Store, clos: Clos, arg: Val) -> Val:
  h_loop(20000000n, st_store, HRun{HSApplyClos{clos, arg}, Nil{}})

def lhs_ext_if(is_z: Bool, st_store: Store, lhs_t: Val, ctr_k: List<&2, U32>, n: U32) -> Val:
  match is_z:
    case True{}:
      term_apply(st_store, lhs_t, VCtr{ctr_k, Nil{}})
    case False{}:
      VLam{C.str_to_bytes("_"), 0, A.QLone{}, CLhsExt{lhs_t, ctr_k, U32.sub(n, 1), Nil{}}}

def lhs_ext_val(st_store: Store, lhs_t: Val, ctr_k: List<&2, U32>, +n: U32) -> Val:
  lhs_ext_if(U32.is_eq(n, 0), st_store, lhs_t, ctr_k, n)

type LhsOp is Data:
  LOApp{arg: Val}
  LOExt{ctr_k: List<&2, U32>, n: U32}

type LhsThunk is Data:
  LhsThunk{k: List<&2, U32>, off: Bool, ops: List<&2, LhsOp>}

def rev_lhs_ops(xs: List<&2, LhsOp>, acc: List<&2, LhsOp>) -> List<&2, LhsOp>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_lhs_ops(rest, Con{x, acc})

def apply_lhs_ops(+st: Store, ops: List<&2, LhsOp>, acc: Val) -> Val:
  match ops:
    case Nil{}:
      acc
    case Con{LOApp{arg}, rest}:
      apply_lhs_ops(st, rest, term_apply(st, acc, arg))
    case Con{LOExt{ck, cn}, rest}:
      apply_lhs_ops(st, rest, lhs_ext_val(st, acc, ck, cn))

def materialize_lhs(st: Store, lt: LhsThunk) -> Val:
  match lt:
    case LhsThunk{k, off, ops}:
      apply_lhs_ops(st, rev_lhs_ops(ops, Nil{}), VRef{k, off})

type WLhs is Data:
  WLhs{lt: LhsThunk, n: U32}

type WFrame is Data:
  WFRVar{id: U32, ann_T: Maybe<&2, Val>}
  WFRApp{x: Val}
  WFRMna{b: Val}
  WFRMnb{a: Val}
  WFRMat{t: Val, e: Val, lhs: Maybe<&2, WLhs>}

type WRwtSave is Data:
  WRwtSave{orig_e: Val, p: Val, f: Val, frs: List<&2, WFrame>, lhs: Maybe<&2, WLhs>}

type WPhase is Data:
  WPFocus{}
  WPBack{}

type WMach is Data:
  WRun{ph: WPhase, tm: Val, frs: List<&2, WFrame>, lhs: Maybe<&2, WLhs>, rwts: List<&2, WRwtSave>, st: Store}
  WDone{v: Val, st: Store}

type WnfOut is Data:
  WnfOut{v: Val, st: Store}

def extract_ann_T(v: Val) -> Maybe<&2, Val>:
  match v:
    case VAnn{_, T}:
      Some{T}
    case _:
      None{}

type CellListOut is Data:
  CellListOut{vs: List<&2, Val>, st: Store}

type CellListSt is Data:
  CLCont{xs: List<&2, Val>, st: Store, acc: List<&2, Val>}
  CLDone{vs: List<&2, Val>, st: Store}

def cell_list_push(co: CellOut, rest: List<&2, Val>, acc: List<&2, Val>) -> CellListSt:
  match co:
    case CellOut{cx, st2}:
      CLCont{rest, st2, Con{cx, acc}}

def cell_list_loop(fuel: Nat, st: CellListSt) -> CellListOut:
  match fuel:
    case 0n:
      match st:
        case CLDone{vs, s}:
          CellListOut{vs, s}
        case CLCont{_, s, acc}:
          CellListOut{rev_vals(acc, Nil{}), s}
    case 1n+f:
      match st:
        case CLDone{vs, s}:
          CellListOut{vs, s}
        case CLCont{xs, s, acc}:
          match xs:
            case Nil{}:
              CellListOut{rev_vals(acc, Nil{}), s}
            case Con{x, rest}:
              cell_list_loop(f, cell_list_push(cell_alloc(s, x), rest, acc))

def cell_alloc_list(st: Store, xs: List<&2, Val>) -> CellListOut:
  cell_list_loop(100000n, CLCont{xs, st, Nil{}})

def wrap_ctr_out(clo: CellListOut, k: List<&2, U32>) -> CellOut:
  match clo:
    case CellListOut{cxs, st2}:
      CellOut{VCtr{k, cxs}, st2}

def wrap_adt_out(clo: CellListOut, k: List<&2, U32>, r: List<&2, List<&2, U32>>) -> CellOut:
  match clo:
    case CellListOut{cxs, st2}:
      CellOut{VADT{k, cxs, r}, st2}

def wrap_all_out(co: CellOut, q: A.Quan, k: List<&2, U32>, bi: U32, tyB: Clos) -> CellOut:
  match co:
    case CellOut{cA, st2}:
      CellOut{VAll{q, k, bi, cA, tyB}, st2}

def wrap_mat_out2(co: CellOut, k: List<&2, U32>, ch: Val) -> CellOut:
  match co:
    case CellOut{cm, st2}:
      CellOut{VMat{k, ch, cm}, st2}

def wrap_mat_out1(co: CellOut, k: List<&2, U32>, m: Val) -> CellOut:
  match co:
    case CellOut{ch, st1}:
      wrap_mat_out2(cell_alloc(st1, m), k, ch)

def wrap_eql_out3(co: CellOut, ca: Val, cb: Val) -> CellOut:
  match co:
    case CellOut{cT, st3}:
      CellOut{VEql{ca, cb, cT}, st3}

def wrap_eql_out2(co: CellOut, ca: Val, T: Val) -> CellOut:
  match co:
    case CellOut{cb, st2}:
      wrap_eql_out3(cell_alloc(st2, T), ca, cb)

def wrap_eql_out1(co: CellOut, b: Val, T: Val) -> CellOut:
  match co:
    case CellOut{ca, st1}:
      wrap_eql_out2(cell_alloc(st1, b), ca, T)

def wrap_min_out2(co: CellOut, ca: Val) -> CellOut:
  match co:
    case CellOut{cb, st2}:
      CellOut{VMin{ca, cb}, st2}

def wrap_min_out1(co: CellOut, b: Val) -> CellOut:
  match co:
    case CellOut{ca, st1}:
      wrap_min_out2(cell_alloc(st1, b), ca)

def wrap_typ_out(co: CellOut) -> CellOut:
  match co:
    case CellOut{cg, st2}:
      CellOut{VTyp{cg}, st2}

def wrap_var_children(st: Store, tm: Val) -> CellOut:
  match tm:
    case VCtr{k, xs}:
      wrap_ctr_out(cell_alloc_list(st, xs), k)
    case VADT{k, xs, r}:
      wrap_adt_out(cell_alloc_list(st, xs), k, r)
    case VAll{q, k, bi, tyA, tyB}:
      wrap_all_out(cell_alloc(st, tyA), q, k, bi, tyB)
    case VMat{k, h, m}:
      wrap_mat_out1(cell_alloc(st, h), k, m)
    case VEql{a, b, T}:
      wrap_eql_out1(cell_alloc(st, a), b, T)
    case VMin{a, b}:
      wrap_min_out1(cell_alloc(st, a), b)
    case VTyp{g}:
      wrap_typ_out(cell_alloc(st, g))
    case other:
      o2 : Val = other
      CellOut{o2, st}

def store_var_done_ann(co: CellOut, id: U32, tm: Val) -> Store:
  match co:
    case CellOut{caT, st2}:
      cell_set(st2, id, CSDone{VAnn{tm, caT}})

def store_var_done(st: Store, id: U32, tm: Val, ann_T: Maybe<&2, Val>) -> Store:
  match ann_T:
    case None{}:
      cell_set(st, id, CSDone{tm})
    case Some{aT}:
      store_var_done_ann(cell_alloc(st, aT), id, tm)

type LetBindOut is Data:
  LetBindOut{env: C.IntTrie<Val>, st: Store}

type LetBindSt is Data:
  LBCont{ids: List<&2, U32>, vs: List<&2, Val>, env: C.IntTrie<Val>, st: Store}
  LBDone{env: C.IntTrie<Val>, st: Store}

def let_bind_push(co: CellOut, bi: U32, ir: List<&2, U32>, vr: List<&2, Val>, env: C.IntTrie<Val>) -> LetBindSt:
  match co:
    case CellOut{cv, st2}:
      LBCont{ir, vr, C.it_set(Val, env, bi, cv), st2}

def let_bind_loop(fuel: Nat, st: LetBindSt) -> LetBindOut:
  match fuel:
    case 0n:
      match st:
        case LBDone{e, s}:
          LetBindOut{e, s}
        case LBCont{_, _, e, s}:
          LetBindOut{e, s}
    case 1n+f:
      match st:
        case LBDone{e, s}:
          LetBindOut{e, s}
        case LBCont{ids, vs, env, s}:
          match ids vs:
            case Con{bi, ir} Con{v, vr}:
              let_bind_loop(f, let_bind_push(cell_alloc(s, v), bi, ir, vr, env))
            case _ _:
              LetBindOut{env, s}

def bind_let_cells(ids: List<&2, U32>, vs: List<&2, Val>, env: C.IntTrie<Val>, st: Store) -> LetBindOut:
  let_bind_loop(100000n, LBCont{ids, vs, env, st})

def count_app_frames_step(frs: List<&2, WFrame>, done: Bool, +need: U32, +run: U32) -> U32:
  match frs done:
    case _ True{}:
      run
    case Con{WFRApp{_}, rest} False{}:
      +run2 = U32.add(run, 1)
      count_app_frames_step(rest, U32.is_ge(run2, need), need, run2)
    case _ False{}:
      run

def count_app_frames(frs: List<&2, WFrame>, +need: U32) -> U32:
  count_app_frames_step(frs, U32.is_eq(need, 0), need, 0)

def wnf_lam_step_if(is_z: Bool, lk: List<&2, U32>, loff: Bool, lops: List<&2, LhsOp>, ln: U32, cx: Val) -> Maybe<&2, WLhs>:
  match is_z:
    case True{}:
      None{}
    case False{}:
      Some{WLhs{LhsThunk{lk, loff, Con{LOApp{cx}, lops}}, U32.sub(ln, 1)}}

def wnf_lam_step_lhs(mlhs: Maybe<&2, WLhs>, cx: Val) -> Maybe<&2, WLhs>:
  match mlhs:
    case None{}:
      None{}
    case Some{WLhs{LhsThunk{lk, loff, lops}, +ln}}:
      wnf_lam_step_if(U32.is_eq(ln, 0), lk, loff, lops, ln, cx)

def wnf_efq_if(pos: Bool, lt: LhsThunk, st: Store) -> Val:
  match pos:
    case True{}:
      materialize_lhs(st, lt)
    case False{}:
      VEfq{}

def wnf_efq_check_lhs(mlhs: Maybe<&2, WLhs>, frs: List<&2, WFrame>, st: Store) -> Val:
  match mlhs frs:
    case Some{WLhs{lt, ln}} Con{WFRApp{_}, _}:
      wnf_efq_if(U32.is_gt(ln, 0), lt, st)
    case _ _:
      VEfq{}

def wnf_ref_adt(is_z: Bool, k: List<&2, U32>, off: Bool, frs: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match is_z:
    case True{}:
      WRun{WPBack{}, VADT{k, Nil{}, Nil{}}, frs, None{}, rwts, st}
    case False{}:
      WRun{WPBack{}, VRef{k, off}, frs, None{}, rwts, st}

def wnf_ref_def(enough: Bool, k: List<&2, U32>, off: Bool, n: U32, mv: Maybe<&2, Val>, frs: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match enough mv:
    case True{} Some{vbody}:
      WRun{WPFocus{}, vbody, frs, Some{WLhs{LhsThunk{k, off, Nil{}}, n}}, rwts, st}
    case _ _:
      WRun{WPBack{}, VRef{k, off}, frs, None{}, rwts, st}

def wnf_ref_step(mtld: Maybe<&2, EvalTLD>, k: List<&2, U32>, off: Bool, +frs: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match mtld:
    case None{}:
      WRun{WPBack{}, VRef{k, off}, frs, None{}, rwts, st}
    case Some{EADT{n, _, _, _, _}}:
      wnf_ref_adt(U32.is_eq(n, 0), k, off, frs, rwts, st)
    case Some{EDef{+n, _, _, mv, _, _, _, _}}:
      run = count_app_frames(frs, n)
      wnf_ref_def(U32.is_ge(run, n), k, off, n, mv, frs, rwts, st)

def wnf_ref_lookup(book: EBook, +k: List<&2, U32>, off: Bool, frs: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match book:
    case EBook{tlds, _, _}:
      wnf_ref_step(C.nm_get(EvalTLD, tlds, k), k, off, frs, rwts, st)

def wnf_cell_slot(ms: Maybe<&2, CellSlot>, id: U32, frs: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match ms:
    case None{}:
      WRun{WPBack{}, VCell{id}, frs, None{}, rwts, st}
    case Some{CSRaw{+v}}:
      WRun{WPFocus{}, v, Con{WFRVar{id, extract_ann_T(v)}, frs}, None{}, rwts, st}
    case Some{CSDone{v}}:
      WRun{WPFocus{}, v, frs, None{}, rwts, st}

def wnf_let_after(lbo: LetBindOut, f: C.CTerm, frs: List<&2, WFrame>, lhs: Maybe<&2, WLhs>, rwts: List<&2, WRwtSave>) -> WMach:
  match lbo:
    case LetBindOut{env2, +st2}:
      WRun{WPFocus{}, higher(st2, f, env2), frs, lhs, rwts, st2}

def wnf_app_after(co: CellOut, f: Val, frs: List<&2, WFrame>, rwts: List<&2, WRwtSave>) -> WMach:
  match co:
    case CellOut{cx, st2}:
      WRun{WPFocus{}, f, Con{WFRApp{cx}, frs}, None{}, rwts, st2}

def wnf_lam_focus(frs: List<&2, WFrame>, k: List<&2, U32>, bi: U32, q: A.Quan, clos: Clos, lhs: Maybe<&2, WLhs>, rwts: List<&2, WRwtSave>, +st: Store) -> WMach:
  match frs:
    case Con{WFRApp{+cx}, rest}:
      WRun{WPFocus{}, apply_lam_clos(st, clos, cx), rest, wnf_lam_step_lhs(lhs, cx), rwts, st}
    case other_frs:
      WRun{WPBack{}, VLam{k, bi, q, clos}, other_frs, None{}, rwts, st}

def wnf_mat_focus(frs: List<&2, WFrame>, k: List<&2, U32>, h: Val, m: Val, lhs: Maybe<&2, WLhs>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match frs:
    case Con{WFRApp{+cx}, rest}:
      WRun{WPFocus{}, cx, Con{WFRMat{VMat{k, h, m}, cx, lhs}, rest}, None{}, rwts, st}
    case other_frs:
      WRun{WPBack{}, VMat{k, h, m}, other_frs, None{}, rwts, st}

def wnf_focus(book: EBook, tm: Val, frs: List<&2, WFrame>, lhs: Maybe<&2, WLhs>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match tm:
    case VCell{+id}:
      +st2 = st
      wnf_cell_slot(cell_get(st2, id), id, frs, rwts, st2)
    case VLetVar{_, _, val}:
      WRun{WPFocus{}, val, frs, None{}, rwts, st}
    case VAnn{x, _}:
      WRun{WPFocus{}, x, frs, lhs, rwts, st}
    case VMin{a, b}:
      WRun{WPFocus{}, a, Con{WFRMna{b}, frs}, lhs, rwts, st}
    case VLet{_, ids, _, vs, f, env}:
      wnf_let_after(bind_let_cells(ids, vs, env, st), f, frs, lhs, rwts)
    case VApp{f, x}:
      wnf_app_after(cell_alloc(st, x), f, frs, rwts)
    case VLam{k, bi, q, clos}:
      wnf_lam_focus(frs, k, bi, q, clos, lhs, rwts, st)
    case VMat{k, h, m}:
      wnf_mat_focus(frs, k, h, m, lhs, rwts, st)
    case VEfq{}:
      +frs2 = frs
      +st2 = st
      WRun{WPBack{}, wnf_efq_check_lhs(lhs, frs2, st2), frs2, None{}, rwts, st2}
    case VRwt{+e, p, f}:
      WRun{WPFocus{}, e, Nil{}, None{}, Con{WRwtSave{e, p, f, frs, lhs}, rwts}, st}
    case VRef{k, off}:
      wnf_ref_lookup(book, k, off, frs, rwts, st)
    case other:
      o2 : Val = other
      WRun{WPBack{}, o2, frs, None{}, rwts, st}

type MatPushOut is Data:
  MatPushOut{frs: List<&2, WFrame>, st: Store}

type MatPushSt is Data:
  MPCont{rxs: List<&2, Val>, frs: List<&2, WFrame>, st: Store}
  MPDone{frs: List<&2, WFrame>, st: Store}

def mat_push_next(co: CellOut, rest: List<&2, Val>, frs: List<&2, WFrame>) -> MatPushSt:
  match co:
    case CellOut{cx, st2}:
      MPCont{rest, Con{WFRApp{cx}, frs}, st2}

def mat_push_loop(fuel: Nat, st: MatPushSt) -> MatPushOut:
  match fuel:
    case 0n:
      match st:
        case MPDone{frs, s}:
          MatPushOut{frs, s}
        case MPCont{_, frs, s}:
          MatPushOut{frs, s}
    case 1n+f:
      match st:
        case MPDone{frs, s}:
          MatPushOut{frs, s}
        case MPCont{rxs, frs, s}:
          match rxs:
            case Nil{}:
              MatPushOut{frs, s}
            case Con{x, rest}:
              mat_push_loop(f, mat_push_next(cell_alloc(s, x), rest, frs))

def push_ctr_field_cells(rev_xs: List<&2, Val>, frs: List<&2, WFrame>, st: Store) -> MatPushOut:
  mat_push_loop(100000n, MPCont{rev_xs, frs, st})

def mat_ext_lhs(mlhs: Maybe<&2, WLhs>, ck: List<&2, U32>, +nx: U32) -> Maybe<&2, WLhs>:
  match mlhs:
    case None{}:
      None{}
    case Some{WLhs{LhsThunk{lk, loff, lops}, ln}}:
      Some{WLhs{LhsThunk{lk, loff, Con{LOExt{ck, nx}, lops}}, U32.add(U32.sub(ln, 1), nx)}}

type MatWalkRes is Data:
  MWFound{h: Val}
  MWDefault{t: Val}
  MWStuck{}

type MatWalkSt is Data:
  MWNext{t: Val}
  MWStop{res: MatWalkRes}

def mat_walk_if(eq: Bool, h: Val, m: Val) -> MatWalkSt:
  match eq:
    case True{}:
      MWStop{MWFound{h}}
    case False{}:
      MWNext{m}

def mat_walk_step(t: Val, ck: List<&2, U32>) -> MatWalkSt:
  match t:
    case VAnn{x, _}:
      MWNext{x}
    case VMat{mk, h, m}:
      mat_walk_if(C.u32_list_eq(mk, ck), h, m)
    case VEfq{}:
      MWStop{MWStuck{}}
    case other:
      o2 : Val = other
      MWStop{MWDefault{o2}}

def mat_walk_loop(fuel: Nat, st: MatWalkSt, +ck: List<&2, U32>) -> MatWalkRes:
  match fuel:
    case 0n:
      MWStuck{}
    case 1n+f:
      match st:
        case MWStop{res}:
          res
        case MWNext{t}:
          mat_walk_loop(f, mat_walk_step(t, ck), ck)

def wnf_mat_stuck(t_mat: Val, e: Val, mlhs: Maybe<&2, WLhs>, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>, +st: Store) -> WMach:
  match mlhs:
    case None{}:
      WRun{WPBack{}, term_apply(st, t_mat, e), rest, None{}, rwts, st}
    case Some{WLhs{lt, _}}:
      WRun{WPBack{}, term_apply(st, materialize_lhs(st, lt), e), rest, None{}, rwts, st}

def wnf_mat_found_finish(mpo: MatPushOut, h: Val, lhs2: Maybe<&2, WLhs>, rwts: List<&2, WRwtSave>) -> WMach:
  match mpo:
    case MatPushOut{frs2, st2}:
      WRun{WPFocus{}, h, frs2, lhs2, rwts, st2}

def wnf_mat_ctr_dispatch(res: MatWalkRes, ck: List<&2, U32>, cxs: List<&2, Val>, t_mat: Val, e: Val, mlhs: Maybe<&2, WLhs>, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match res:
    case MWFound{h}:
      +cxs2 = cxs
      nx = len_vals(cxs2)
      lhs2 = mat_ext_lhs(mlhs, ck, nx)
      wnf_mat_found_finish(push_ctr_field_cells(rev_vals(cxs2, Nil{}), rest, st), h, lhs2, rwts)
    case MWDefault{def_t}:
      WRun{WPFocus{}, def_t, Con{WFRApp{VCtr{ck, cxs}}, rest}, mlhs, rwts, st}
    case MWStuck{}:
      wnf_mat_stuck(t_mat, e, mlhs, rest, rwts, st)

def wnf_mat_after_lit(tm: Val, t_mat: Val, e: Val, mlhs: Maybe<&2, WLhs>, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match tm:
    case VCtr{+ck, cxs}:
      +t_mat2 = t_mat
      wnf_mat_ctr_dispatch(mat_walk_loop(100000n, MWNext{t_mat2}, ck), ck, cxs, t_mat2, e, mlhs, rest, rwts, st)
    case _:
      wnf_mat_stuck(t_mat, e, mlhs, rest, rwts, st)

def wnf_mat_back_lit(ms: Maybe<&2, Val>, orig: Val, t_mat: Val, e: Val, mlhs: Maybe<&2, WLhs>, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match ms:
    case Some{sv}:
      wnf_mat_after_lit(sv, t_mat, e, mlhs, rest, rwts, st)
    case None{}:
      wnf_mat_after_lit(orig, t_mat, e, mlhs, rest, rwts, st)

def wnf_mat_back(+tm: Val, t_mat: Val, e: Val, mlhs: Maybe<&2, WLhs>, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  wnf_mat_back_lit(lit_step_val(tm), tm, t_mat, e, mlhs, rest, rwts, st)

def wnf_mnb_lone(a: Val, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match a:
    case VQua{_}:
      WRun{WPBack{}, VQua{A.QLone{}}, rest, None{}, rwts, st}
    case other_a:
      oa2 : Val = other_a
      WRun{WPBack{}, VMin{oa2, VQua{A.QLone{}}}, rest, None{}, rwts, st}

def wnf_mnb_back(a: Val, tm: Val, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match tm:
    case VQua{A.QMany{}}:
      WRun{WPBack{}, a, rest, None{}, rwts, st}
    case VQua{A.QNone{}}:
      WRun{WPBack{}, VQua{A.QNone{}}, rest, None{}, rwts, st}
    case VQua{A.QLone{}}:
      wnf_mnb_lone(a, rest, rwts, st)
    case other_tm:
      ot2 : Val = other_tm
      WRun{WPBack{}, VMin{a, ot2}, rest, None{}, rwts, st}

def wnf_mna_back(tm: Val, b: Val, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match tm:
    case VQua{A.QMany{}}:
      WRun{WPFocus{}, b, rest, None{}, rwts, st}
    case VQua{A.QNone{}}:
      WRun{WPBack{}, VQua{A.QNone{}}, rest, None{}, rwts, st}
    case other:
      o2 : Val = other
      WRun{WPFocus{}, b, Con{WFRMnb{o2}, rest}, None{}, rwts, st}

def wnf_var_back_done(co: CellOut, id: U32, ann_T: Maybe<&2, Val>, rest: List<&2, WFrame>, rwts: List<&2, WRwtSave>) -> WMach:
  match co:
    case CellOut{+tm2, st2}:
      st3 = store_var_done(st2, id, tm2, ann_T)
      WRun{WPFocus{}, tm2, rest, None{}, rwts, st3}

def wnf_back_rwt(tm: Val, orig_e: Val, p: Val, f: Val, sfrs: List<&2, WFrame>, slhs: Maybe<&2, WLhs>, rest_r: List<&2, WRwtSave>, st: Store) -> WMach:
  match tm:
    case VRfl{}:
      WRun{WPFocus{}, f, sfrs, slhs, rest_r, st}
    case _:
      WRun{WPBack{}, VRwt{orig_e, p, f}, sfrs, None{}, rest_r, st}

def wnf_back(tm: Val, frs: List<&2, WFrame>, rwts: List<&2, WRwtSave>, st: Store) -> WMach:
  match frs:
    case Nil{}:
      match rwts:
        case Nil{}:
          WDone{tm, st}
        case Con{WRwtSave{orig_e, p, f, sfrs, slhs}, rest_r}:
          wnf_back_rwt(tm, orig_e, p, f, sfrs, slhs, rest_r, st)
    case Con{fr, rest}:
      match fr:
        case WFRVar{id, ann_T}:
          wnf_var_back_done(wrap_var_children(st, tm), id, ann_T, rest, rwts)
        case WFRApp{x}:
          +st2 = st
          WRun{WPBack{}, term_apply(st2, tm, x), rest, None{}, rwts, st2}
        case WFRMna{b}:
          wnf_mna_back(tm, b, rest, rwts, st)
        case WFRMnb{a}:
          wnf_mnb_back(a, tm, rest, rwts, st)
        case WFRMat{t_mat, e, mlhs}:
          wnf_mat_back(tm, t_mat, e, mlhs, rest, rwts, st)

def wnf_loop(fuel: Nat, +book: EBook, m: WMach) -> WnfOut:
  match fuel:
    case 0n:
      match m:
        case WDone{v, st}:
          WnfOut{v, st}
        case WRun{_, tm, _, _, _, st}:
          WnfOut{tm, st}
    case 1n+f:
      match m:
        case WDone{v, st}:
          WnfOut{v, st}
        case WRun{WPFocus{}, tm, frs, lhs, rwts, st}:
          wnf_loop(f, book, wnf_focus(book, tm, frs, lhs, rwts, st))
        case WRun{WPBack{}, tm, frs, _, rwts, st}:
          wnf_loop(f, book, wnf_back(tm, frs, rwts, st))

def term_wnf(book: EBook, st: Store, tm: Val) -> WnfOut:
  wnf_loop(50000000n, book, WRun{WPFocus{}, tm, Nil{}, None{}, Nil{}, st})

type ClosRes is Data:
  ClosOk{v: Val, st: Store}
  ClosErr{msg: String}

type MatGoalK is Data:
  MGKStep{n: U32, t_all_q: A.Quan, t_all_B: Clos, ctr_k: List<&2, U32>, acc: List<&2, Val>}

type ClosMach is Data:
  CLMApply{clos: Clos, arg: Val, ks: List<&2, MatGoalK>, st: Store}
  CLMRet{v: Val, ks: List<&2, MatGoalK>, st: Store}
  CLMDone{res: ClosRes}

def mat_field_dem(cq: A.Quan, tq: A.Quan) -> A.Quan:
  match cq:
    case A.QNone{}:
      A.QNone{}
    case A.QLone{}:
      tq
    case A.QMany{}:
      +tq2 = tq
      C.quant_add(tq2, tq2)

def cm_apply_mat(is_z: Bool, cur_clos: Clos, n: U32, t_all_q: A.Quan, t_all_B: Clos, ctr_k: List<&2, U32>, acc: List<&2, Val>, +arg: Val, ks: List<&2, MatGoalK>, st: Store) -> ClosMach:
  match is_z:
    case True{}:
      CLMApply{t_all_B, VCtr{ctr_k, rev_vals(Con{arg, acc}, Nil{})}, ks, st}
    case False{}:
      CLMApply{cur_clos, arg, Con{MGKStep{n, t_all_q, t_all_B, ctr_k, Con{arg, acc}}, ks}, st}

def cm_ret_wnf(wo: WnfOut, n: U32, +t_all_q: A.Quan, t_all_B: Clos, ctr_k: List<&2, U32>, acc: List<&2, Val>, rest: List<&2, MatGoalK>) -> ClosMach:
  match wo:
    case WnfOut{VAll{cq, ck, ci, cA, cB}, st2}:
      cdem = mat_field_dem(cq, t_all_q)
      out_v : Val = VAll{cdem, ck, ci, cA, CMatGoal{cB, U32.sub(n, 1), t_all_q, t_all_B, ctr_k, acc}}
      CLMRet{out_v, rest, st2}
    case WnfOut{_, _}:
      CLMDone{ClosErr{"unreachable (a telescope binds its parameters and fields)"}}

def cm_ret_step(ks: List<&2, MatGoalK>, book: EBook, v: Val, st: Store) -> ClosMach:
  match ks:
    case Nil{}:
      CLMDone{ClosOk{v, st}}
    case Con{MGKStep{n, t_all_q, t_all_B, ctr_k, acc}, rest}:
      cm_ret_wnf(term_wnf(book, st, v), n, t_all_q, t_all_B, ctr_k, acc, rest)

def cm_step(book: EBook, m: ClosMach) -> ClosMach:
  match m:
    case CLMDone{res}:
      CLMDone{res}
    case CLMApply{clos, arg, ks, st}:
      match clos:
        case CMatGoal{cur_clos, +n, t_all_q, t_all_B, ctr_k, acc}:
          cm_apply_mat(U32.is_eq(n, 0), cur_clos, n, t_all_q, t_all_B, ctr_k, acc, arg, ks, st)
        case other_clos:
          +st2 = st
          CLMRet{apply_lam_clos(st2, other_clos, arg), ks, st2}
    case CLMRet{v, ks, st}:
      cm_ret_step(ks, book, v, st)

def cm_loop(fuel: Nat, +book: EBook, m: ClosMach) -> ClosRes:
  match fuel:
    case 0n:
      ClosErr{"apply_clos out of fuel"}
    case 1n+f:
      match m:
        case CLMDone{res}:
          res
        case other:
          cm_loop(f, book, cm_step(book, other))

def apply_all_clos(book: EBook, st: Store, clos: Clos, arg: Val) -> ClosRes:
  cm_loop(1000000n, book, CLMApply{clos, arg, Nil{}, st})

def make_mat_goal_wnf(wo: WnfOut, n: U32, +t_all_q: A.Quan, t_all_B: Clos, ctr_k: List<&2, U32>) -> ClosRes:
  match wo:
    case WnfOut{VAll{cq, ck, ci, cA, cB}, st2}:
      cdem = mat_field_dem(cq, t_all_q)
      ClosOk{VAll{cdem, ck, ci, cA, CMatGoal{cB, U32.sub(n, 1), t_all_q, t_all_B, ctr_k, Nil{}}}, st2}
    case WnfOut{_, _}:
      ClosErr{"unreachable (a telescope binds its parameters and fields)"}

def make_mat_goal_if(is_z: Bool, book: EBook, st: Store, cur: Val, n: U32, t_all_q: A.Quan, t_all_B: Clos, ctr_k: List<&2, U32>) -> ClosRes:
  match is_z:
    case True{}:
      apply_all_clos(book, st, t_all_B, VCtr{ctr_k, Nil{}})
    case False{}:
      make_mat_goal_wnf(term_wnf(book, st, cur), n, t_all_q, t_all_B, ctr_k)

def make_mat_goal(book: EBook, st: Store, cur: Val, +n: U32, t_all_q: A.Quan, t_all_B: Clos, ctr_k: List<&2, U32>) -> ClosRes:
  make_mat_goal_if(U32.is_eq(n, 0), book, st, cur, n, t_all_q, t_all_B, ctr_k)

type TeleHeadRes is Data:
  THOk{q: A.Quan, k: List<&2, U32>, bi: U32, tyA: Val, tyB: Clos, st: Store}
  THErr{msg: String}

def tele_head_wnf(wo: WnfOut) -> TeleHeadRes:
  match wo:
    case WnfOut{VAll{q, k, bi, tyA, tyB}, st2}:
      THOk{q, k, bi, tyA, tyB, st2}
    case WnfOut{_, _}:
      THErr{"unreachable (a telescope binds its parameters and fields)"}

def tele_head(book: EBook, st: Store, tel: Val) -> TeleHeadRes:
  tele_head_wnf(term_wnf(book, st, tel))

type TeleFillSt is Data:
  TFCont{tel: Val, xs: List<&2, Val>, st: Store}
  TFDone{res: ClosRes}

def tele_fill_after_apply(cr: ClosRes, rest: List<&2, Val>) -> TeleFillSt:
  match cr:
    case ClosErr{msg}:
      TFDone{ClosErr{msg}}
    case ClosOk{tel2, st3}:
      TFCont{tel2, rest, st3}

def tele_fill_after_head(th: TeleHeadRes, book: EBook, x: Val, rest: List<&2, Val>) -> TeleFillSt:
  match th:
    case THErr{msg}:
      TFDone{ClosErr{msg}}
    case THOk{_, _, _, _, tyB, st2}:
      tele_fill_after_apply(apply_all_clos(book, st2, tyB, x), rest)

def tele_fill_loop(fuel: Nat, +book: EBook, st: TeleFillSt) -> ClosRes:
  match fuel:
    case 0n:
      ClosErr{"tele_fill out of fuel"}
    case 1n+f:
      match st:
        case TFDone{res}:
          res
        case TFCont{tel, xs, store}:
          match xs:
            case Nil{}:
              ClosOk{tel, store}
            case Con{x, rest}:
              tele_fill_loop(f, book, tele_fill_after_head(tele_head(book, store, tel), book, x, rest))

def tele_fill(book: EBook, st: Store, tel: Val, xs: List<&2, Val>) -> ClosRes:
  tele_fill_loop(100000n, book, TFCont{tel, xs, st})

type DomEntry is Data:
  DomEntry{q: A.Quan, k: List<&2, U32>, A: Val}

def rev_doms(xs: List<&2, DomEntry>, acc: List<&2, DomEntry>) -> List<&2, DomEntry>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_doms(rest, Con{x, acc})

type UnbindOut is Data:
  UnbindOk{doms: List<&2, DomEntry>, ret: Val, st: Store}
  UnbindErr{msg: String}

type UnbindSt is Data:
  UBCont{tel: Val, d: U32, acc: List<&2, DomEntry>, st: Store}
  UBDone{res: UnbindOut}

def unbind_after_apply(cr: ClosRes, d: U32, q: A.Quan, k: List<&2, U32>, tyA: Val, acc: List<&2, DomEntry>) -> UnbindSt:
  match cr:
    case ClosErr{msg}:
      UBDone{UnbindErr{msg}}
    case ClosOk{tel2, st3}:
      UBCont{tel2, U32.add(d, 1), Con{DomEntry{q, k, tyA}, acc}, st3}

def unbind_after_wnf(wo: WnfOut, book: EBook, +d: U32, acc: List<&2, DomEntry>) -> UnbindSt:
  match wo:
    case WnfOut{VAll{q, +k, _, tyA, tyB}, st2}:
      unbind_after_apply(apply_all_clos(book, st2, tyB, VVar{k, d}), d, q, k, tyA, acc)
    case WnfOut{ret, st2}:
      UBDone{UnbindOk{rev_doms(acc, Nil{}), ret, st2}}

def tele_unbind_loop(fuel: Nat, +book: EBook, st: UnbindSt) -> UnbindOut:
  match fuel:
    case 0n:
      UnbindErr{"tele_unbind out of fuel"}
    case 1n+f:
      match st:
        case UBDone{res}:
          res
        case UBCont{tel, d, acc, store}:
          tele_unbind_loop(f, book, unbind_after_wnf(term_wnf(book, store, tel), book, d, acc))

def tele_unbind(book: EBook, st: Store, T: Val) -> UnbindOut:
  tele_unbind_loop(100000n, book, UBCont{T, 0, Nil{}, st})

type CmpOut is Data:
  CmpOut{ok: Bool, st: Store}

type CmpK is Data:
  CKCellUnion{id1: U32, id2: U32}
  CKAnd{mode: CmpMode, a2: Val, b2: Val, dep: U32}
  CKOr{mode: CmpMode, a2: Val, b2: Val, dep: U32}
  CKList{xs: List<&2, Val>, ys: List<&2, Val>, dep: U32}
  CKAllCod{mode: CmpMode, aB: Clos, bB: Clos, ak: List<&2, U32>, dep: U32}

type CmpMach is Data:
  CMGo{mode: CmpMode, lhs: Val, rhs: Val, dep: U32, ks: List<&2, CmpK>, st: Store}
  CMRet{ok: Bool, ks: List<&2, CmpK>, st: Store}
  CMFin{ok: Bool, st: Store}

def cmp_tld_arity_m(mt: Maybe<&2, EvalTLD>) -> U32:
  match mt:
    case Some{EADT{n, _, _, _, _}}:
      n
    case Some{EDef{n, _, _, _, _, _, _, _}}:
      n
    case None{}:
      0

def cmp_tld_arity(book: EBook, k: List<&2, U32>) -> U32:
  match book:
    case EBook{tlds, _, _}:
      cmp_tld_arity_m(C.nm_get(EvalTLD, tlds, k))

type RefEtaOut is Data:
  RefEtaOut{f: Val, g: Val}

type RefEtaSt is Data:
  RECont{f: Val, g: Val, dep: U32, rem: U32}
  REDone{f: Val, g: Val}

def ref_eta_step(is_z: Bool, f: Val, g: Val, +dep: U32, rem: U32) -> RefEtaSt:
  match is_z:
    case True{}:
      REDone{f, g}
    case False{}:
      +v : Val = VVar{C.str_to_bytes("_"), dep}
      RECont{VApp{f, v}, VApp{g, v}, U32.add(dep, 1), U32.sub(rem, 1)}

def build_ref_eta_loop(fuel: Nat, st: RefEtaSt) -> RefEtaOut:
  match fuel:
    case 0n:
      match st:
        case RECont{f, g, _, _}:
          RefEtaOut{f, g}
        case REDone{f, g}:
          RefEtaOut{f, g}
    case 1n+fl:
      match st:
        case REDone{f, g}:
          RefEtaOut{f, g}
        case RECont{f, g, dep, +rem}:
          build_ref_eta_loop(fl, ref_eta_step(U32.is_eq(rem, 0), f, g, dep, rem))

def cmp_ref_eta_finish(reo: RefEtaOut, mode: CmpMode, dep_n: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match reo:
    case RefEtaOut{f2, g2}:
      CMGo{mode, f2, g2, dep_n, ks, st}

def cmp_ref_eta(pos: Bool, mode: CmpMode, ak: List<&2, U32>, aoff: Bool, bk: List<&2, U32>, boff: Bool, +dep: U32, +n: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match pos:
    case False{}:
      CMRet{False{}, ks, st}
    case True{}:
      cmp_ref_eta_finish(build_ref_eta_loop(10000n, RECont{VRef{ak, aoff}, VRef{bk, boff}, dep, n}), mode, U32.add(dep, n), ks, st)

def cmp_ref_eq(eq: Bool, +book: EBook, mode: CmpMode, +ak: List<&2, U32>, aoff: Bool, +bk: List<&2, U32>, boff: Bool, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match eq:
    case True{}:
      CMRet{True{}, ks, st}
    case False{}:
      +n = u32_max(cmp_tld_arity(book, ak), cmp_tld_arity(book, bk))
      cmp_ref_eta(U32.is_gt(n, 0), mode, ak, aoff, bk, boff, dep, n, ks, st)

def cmp_ref_pair(book: EBook, mode: CmpMode, +ak: List<&2, U32>, aoff: Bool, +bk: List<&2, U32>, boff: Bool, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  cmp_ref_eq(C.u32_list_eq(ak, bk), book, mode, ak, aoff, bk, boff, dep, ks, st)

def cmp_typ_le_hmin(oh: Val, og: Val, a: Val, +dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match oh:
    case VMin{ha, hb}:
      +a2 = a
      CMGo{MLE{}, a2, VTyp{ha}, dep, Con{CKOr{MLE{}, a2, VTyp{hb}, dep}, ks}, st}
    case oh2:
      oh3 : Val = oh2
      CMGo{MLE{}, og, oh3, dep, ks, st}

def cmp_typ_le_gmin(og: Val, oh: Val, a: Val, b: Val, +dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match og:
    case VMin{ga, gb}:
      +b2 = b
      CMGo{MLE{}, VTyp{ga}, b2, dep, Con{CKAnd{MLE{}, VTyp{gb}, b2, dep}, ks}, st}
    case og2:
      og3 : Val = og2
      cmp_typ_le_hmin(oh, og3, a, dep, ks, st)

def cmp_typ_le_hqua(h: Val, og: Val, a: Val, b: Val, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match h:
    case VQua{A.QNone{}}:
      CMRet{True{}, ks, st}
    case VQua{A.QLone{}}:
      CMRet{True{}, ks, st}
    case other_h:
      oh : Val = other_h
      cmp_typ_le_gmin(og, oh, a, b, dep, ks, st)

def cmp_typ_le_inner(g: Val, h: Val, a: Val, b: Val, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match g:
    case VQua{A.QMany{}}:
      CMRet{True{}, ks, st}
    case other_g:
      og : Val = other_g
      cmp_typ_le_hqua(h, og, a, b, dep, ks, st)

def cmp_typ_le_w2(wo2: WnfOut, g: Val, a: Val, b: Val, dep: U32, ks: List<&2, CmpK>) -> CmpMach:
  match wo2:
    case WnfOut{h, st2}:
      cmp_typ_le_inner(g, h, a, b, dep, ks, st2)

def cmp_typ_le_w1(wo1: WnfOut, book: EBook, a: Val, b: Val, bg: Val, dep: U32, ks: List<&2, CmpK>) -> CmpMach:
  match wo1:
    case WnfOut{g, st1}:
      cmp_typ_le_w2(term_wnf(book, st1, bg), g, a, b, dep, ks)

def cmp_typ_le(+book: EBook, st: Store, a: Val, b: Val, ag: Val, bg: Val, dep: U32, ks: List<&2, CmpK>) -> CmpMach:
  cmp_typ_le_w1(term_wnf(book, st, ag), book, a, b, bg, dep, ks)

def cmp_list_start(axs: List<&2, Val>, bxs: List<&2, Val>, +dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match axs bxs:
    case Nil{} Nil{}:
      CMRet{True{}, ks, st}
    case Con{ax, ar} Con{bx, br}:
      CMGo{MEQ{}, ax, bx, dep, Con{CKList{ar, br, dep}, ks}, st}
    case _ _:
      CMRet{False{}, ks, st}

def cmp_adt_r_eq_len(eq_len: Bool, ar: List<&2, List<&2, U32>>, br: List<&2, List<&2, U32>>) -> Bool:
  match eq_len:
    case True{}:
      names_subset(br, ar)
    case False{}:
      False{}

def cmp_adt_r_ok(mode: CmpMode, +ar: List<&2, List<&2, U32>>, +br: List<&2, List<&2, U32>>) -> Bool:
  match mode:
    case MEQ{}:
      cmp_adt_r_eq_len(U32.is_eq(names_len(ar), names_len(br)), ar, br)
    case MLE{}:
      names_subset(br, ar)

def cmp_adt_step2(ok: Bool, axs: List<&2, Val>, bxs: List<&2, Val>, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match ok:
    case False{}:
      CMRet{False{}, ks, st}
    case True{}:
      cmp_list_start(axs, bxs, dep, ks, st)

def cmp_adt_step1(eq_k: Bool, mode: CmpMode, axs: List<&2, Val>, ar: List<&2, List<&2, U32>>, bxs: List<&2, Val>, br: List<&2, List<&2, U32>>, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match eq_k:
    case False{}:
      CMRet{False{}, ks, st}
    case True{}:
      cmp_adt_step2(cmp_adt_r_ok(mode, ar, br), axs, bxs, dep, ks, st)

def cmp_adt_pair(mode: CmpMode, ak: List<&2, U32>, axs: List<&2, Val>, ar: List<&2, List<&2, U32>>, bk: List<&2, U32>, bxs: List<&2, Val>, br: List<&2, List<&2, U32>>, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  cmp_adt_step1(C.u32_list_eq(ak, bk), mode, axs, ar, bxs, br, dep, ks, st)

def cmp_ctr_if(eq_k: Bool, axs: List<&2, Val>, bxs: List<&2, Val>, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match eq_k:
    case False{}:
      CMRet{False{}, ks, st}
    case True{}:
      cmp_list_start(axs, bxs, dep, ks, st)

def cmp_ctr_pair(ak: List<&2, U32>, axs: List<&2, Val>, bk: List<&2, U32>, bxs: List<&2, Val>, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  cmp_ctr_if(C.u32_list_eq(ak, bk), axs, bxs, dep, ks, st)

def cmp_app_ref_if(eq: Bool, ax: Val, bx: Val, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match eq:
    case True{}:
      CMGo{MEQ{}, ax, bx, dep, ks, st}
    case False{}:
      CMRet{False{}, ks, st}

def cmp_app_pair(af: Val, ax: Val, bf: Val, bx: Val, +dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match af bf:
    case VRef{afk, _} VRef{bfk, _}:
      cmp_app_ref_if(C.u32_list_eq(afk, bfk), ax, bx, dep, ks, st)
    case af2 bf2:
      CMGo{MEQ{}, af2, bf2, dep, Con{CKAnd{MEQ{}, ax, bx, dep}, ks}, st}

def cmp_all_if(q_eq: Bool, +mode: CmpMode, ak: List<&2, U32>, aA: Val, aB: Clos, bA: Val, bB: Clos, +dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match q_eq:
    case False{}:
      CMRet{False{}, ks, st}
    case True{}:
      CMGo{mode, bA, aA, dep, Con{CKAllCod{mode, aB, bB, ak, dep}, ks}, st}

def cmp_mat_if(k_eq: Bool, ah: Val, am: Val, bh: Val, bm: Val, +dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match k_eq:
    case False{}:
      CMRet{False{}, ks, st}
    case True{}:
      CMGo{MEQ{}, ah, bh, dep, Con{CKAnd{MEQ{}, am, bm, dep}, ks}, st}

def pick_stepped_val(mv: Maybe<&2, Val>, orig: Val) -> Val:
  match mv:
    case Some{sv}:
      sv
    case None{}:
      orig

def step_lit_if_ctr(v: Val, other: Val) -> Val:
  match other:
    case VCtr{_, _}:
      +v2 = v
      pick_stepped_val(lit_step_val(v2), v2)
    case _:
      v

def cmp_typ_pair(mode: CmpMode, book: EBook, st: Store, +ag: Val, +bg: Val, dep: U32, ks: List<&2, CmpK>) -> CmpMach:
  match mode:
    case MEQ{}:
      CMGo{MEQ{}, ag, bg, dep, ks, st}
    case MLE{}:
      cmp_typ_le(book, st, VTyp{ag}, VTyp{bg}, ag, bg, dep, ks)

def cmp_struct_pair(book: EBook, mode: CmpMode, a2: Val, b2: Val, +dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match a2:
    case VVar{_, ai}:
      match b2:
        case VVar{_, bi}:
          CMRet{U32.is_eq(ai, bi), ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VPlusVar{_}:
      match b2:
        case VPlusVar{_}:
          CMRet{True{}, ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VRef{ak, aoff}:
      match b2:
        case VRef{bk, boff}:
          cmp_ref_pair(book, mode, ak, aoff, bk, boff, dep, ks, st)
        case _:
          CMRet{False{}, ks, st}
    case VTyp{ag}:
      match b2:
        case VTyp{bg}:
          cmp_typ_pair(mode, book, st, ag, bg, dep, ks)
        case _:
          CMRet{False{}, ks, st}
    case VQnt{}:
      match b2:
        case VQnt{}:
          CMRet{True{}, ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VEfq{}:
      match b2:
        case VEfq{}:
          CMRet{True{}, ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VRfl{}:
      match b2:
        case VRfl{}:
          CMRet{True{}, ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VQua{aq}:
      match b2:
        case VQua{bq}:
          CMRet{quan_eq(aq, bq), ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VMin{aa, ab}:
      match b2:
        case VMin{ba, bb}:
          CMGo{MEQ{}, aa, ba, dep, Con{CKAnd{MEQ{}, ab, bb, dep}, ks}, st}
        case _:
          CMRet{False{}, ks, st}
    case VAll{aq, ak, _, aA, aB}:
      match b2:
        case VAll{bq, _, _, bA, bB}:
          cmp_all_if(quan_eq(aq, bq), mode, ak, aA, aB, bA, bB, dep, ks, st)
        case _:
          CMRet{False{}, ks, st}
    case VApp{af, ax}:
      match b2:
        case VApp{bf, bx}:
          cmp_app_pair(af, ax, bf, bx, dep, ks, st)
        case _:
          CMRet{False{}, ks, st}
    case VADT{ak, axs, ar}:
      match b2:
        case VADT{bk, bxs, br}:
          cmp_adt_pair(mode, ak, axs, ar, bk, bxs, br, dep, ks, st)
        case _:
          CMRet{False{}, ks, st}
    case VCtr{ak, axs}:
      match b2:
        case VCtr{bk, bxs}:
          cmp_ctr_pair(ak, axs, bk, bxs, dep, ks, st)
        case _:
          CMRet{False{}, ks, st}
    case VLitNat{av}:
      match b2:
        case VLitNat{bv}:
          CMRet{U32.is_eq(av, bv), ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VLitU32{av}:
      match b2:
        case VLitU32{bv}:
          CMRet{U32.is_eq(av, bv), ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VLitF32{av}:
      match b2:
        case VLitF32{bv}:
          CMRet{U32.is_eq(av, bv), ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VLitStr{acs}:
      match b2:
        case VLitStr{bcs}:
          CMRet{C.u32_list_eq(acs, bcs), ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VMat{ak, ah, am}:
      match b2:
        case VMat{bk, bh, bm}:
          cmp_mat_if(C.u32_list_eq(ak, bk), ah, am, bh, bm, dep, ks, st)
        case _:
          CMRet{False{}, ks, st}
    case VEql{aa, ab, aT}:
      match b2:
        case VEql{ba, bb, bT}:
          CMGo{MEQ{}, aa, ba, dep, Con{CKAnd{MEQ{}, ab, bb, dep}, Con{CKAnd{MEQ{}, aT, bT, dep}, ks}}, st}
        case _:
          CMRet{False{}, ks, st}
    case VHol{ak}:
      match b2:
        case VHol{bk}:
          CMRet{C.u32_list_eq(ak, bk), ks, st}
        case _:
          CMRet{False{}, ks, st}
    case VRwt{ae, ap, af}:
      match b2:
        case VRwt{be, bp, bf}:
          CMGo{MEQ{}, ae, be, dep, Con{CKAnd{MEQ{}, ap, bp, dep}, Con{CKAnd{MEQ{}, af, bf, dep}, ks}}, st}
        case _:
          CMRet{False{}, ks, st}
    case _:
      CMRet{False{}, ks, st}

def cmp_wnf_pair_b(b: Val, oa: Val, book: EBook, mode: CmpMode, +dep: U32, ks: List<&2, CmpK>, +st: Store) -> CmpMach:
  match b:
    case VLam{_, _, _, c2}:
      +x : Val = VVar{C.str_to_bytes("_"), dep}
      CMGo{mode, term_apply(st, oa, x), apply_lam_clos(st, c2, x), U32.add(dep, 1), ks, st}
    case other_b:
      +ob : Val = other_b
      +a2 = step_lit_if_ctr(oa, ob)
      b2 = step_lit_if_ctr(ob, a2)
      cmp_struct_pair(book, mode, a2, b2, dep, ks, st)

def cmp_wnf_pair(book: EBook, mode: CmpMode, a: Val, b: Val, +dep: U32, ks: List<&2, CmpK>, +st: Store) -> CmpMach:
  match a:
    case VLam{_, _, _, c1}:
      +x : Val = VVar{C.str_to_bytes("_"), dep}
      CMGo{mode, apply_lam_clos(st, c1, x), term_apply(st, b, x), U32.add(dep, 1), ks, st}
    case other_a:
      oa : Val = other_a
      cmp_wnf_pair_b(b, oa, book, mode, dep, ks, st)

def cmp_go_after_wnf(book: EBook, mode: CmpMode, lhs: Val, rhs: Val, a: Val, b: Val, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match mode lhs rhs:
    case MEQ{} VCell{i1} VCell{i2}:
      cmp_wnf_pair(book, MEQ{}, a, b, dep, Con{CKCellUnion{i1, i2}, ks}, st)
    case _ _ _:
      cmp_wnf_pair(book, mode, a, b, dep, ks, st)

def cmp_go_wnf2(wo2: WnfOut, book: EBook, mode: CmpMode, lhs: Val, rhs: Val, a: Val, dep: U32, ks: List<&2, CmpK>) -> CmpMach:
  match wo2:
    case WnfOut{b, st2}:
      cmp_go_after_wnf(book, mode, lhs, rhs, a, b, dep, ks, st2)

def cmp_go_wnf1(wo1: WnfOut, +book: EBook, mode: CmpMode, lhs: Val, +rhs: Val, dep: U32, ks: List<&2, CmpK>) -> CmpMach:
  match wo1:
    case WnfOut{a, st1}:
      cmp_go_wnf2(term_wnf(book, st1, rhs), book, mode, lhs, rhs, a, dep, ks)

def cmp_go_wnf(+book: EBook, mode: CmpMode, +lhs: Val, rhs: Val, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  cmp_go_wnf1(term_wnf(book, st, lhs), book, mode, lhs, rhs, dep, ks)

def cmp_cells_same_if(same: Bool, book: EBook, mode: CmpMode, lhs: Val, rhs: Val, dep: U32, ks: List<&2, CmpK>, st: Store) -> CmpMach:
  match same:
    case True{}:
      CMRet{True{}, ks, st}
    case False{}:
      cmp_go_wnf(book, mode, lhs, rhs, dep, ks, st)

def cells_equiv(eq_id: Bool, +st: Store, i1: U32, i2: U32) -> Bool:
  match eq_id:
    case True{}:
      True{}
    case False{}:
      U32.is_eq(cell_class(st, i1), cell_class(st, i2))

def cmp_go_step(book: EBook, mode: CmpMode, lhs: Val, rhs: Val, dep: U32, ks: List<&2, CmpK>, +st: Store) -> CmpMach:
  match lhs rhs:
    case VCell{+i1} VCell{+i2}:
      cmp_cells_same_if(cells_equiv(U32.is_eq(i1, i2), st, i1, i2), book, mode, VCell{i1}, VCell{i2}, dep, ks, st)
    case VRef{+k1, o1} VRef{+k2, o2}:
      cmp_cells_same_if(C.u32_list_eq(k1, k2), book, mode, VRef{k1, o1}, VRef{k2, o2}, dep, ks, st)
    case VVar{k1, +i1} VVar{k2, +i2}:
      cmp_cells_same_if(U32.is_eq(i1, i2), book, mode, VVar{k1, i1}, VVar{k2, i2}, dep, ks, st)
    case l2 r2:
      cmp_go_wnf(book, mode, l2, r2, dep, ks, st)

def cmp_allcod_b(cr2: ClosRes, mode: CmpMode, va: Val, dep1: U32, rest: List<&2, CmpK>, fallback_st: Store) -> CmpMach:
  match cr2:
    case ClosErr{_}:
      CMRet{False{}, rest, fallback_st}
    case ClosOk{vb, st2}:
      CMGo{mode, va, vb, dep1, rest, st2}

def cmp_allcod_a(cr1: ClosRes, book: EBook, mode: CmpMode, bB: Clos, x: Val, dep1: U32, rest: List<&2, CmpK>, fallback_st: Store) -> CmpMach:
  match cr1:
    case ClosErr{_}:
      CMRet{False{}, rest, fallback_st}
    case ClosOk{va, +st1}:
      cmp_allcod_b(apply_all_clos(book, st1, bB, x), mode, va, dep1, rest, st1)

def cmp_ret_allcod(ok: Bool, +book: EBook, m: CmpMode, aB: Clos, bB: Clos, ak: List<&2, U32>, +dep: U32, rest: List<&2, CmpK>, +st: Store) -> CmpMach:
  match ok:
    case False{}:
      CMRet{False{}, rest, st}
    case True{}:
      +x : Val = VVar{ak, dep}
      cmp_allcod_a(apply_all_clos(book, st, aB, x), book, m, bB, x, U32.add(dep, 1), rest, st)

def cmp_ret_step(book: EBook, ks: List<&2, CmpK>, ok: Bool, st: Store) -> CmpMach:
  match ks:
    case Nil{}:
      CMFin{ok, st}
    case Con{k, rest}:
      match k:
        case CKCellUnion{i1, i2}:
          match ok:
            case True{}:
              CMRet{True{}, rest, cell_union(st, i1, i2)}
            case False{}:
              CMRet{False{}, rest, st}
        case CKAnd{m, a2, b2, dep}:
          match ok:
            case True{}:
              CMGo{m, a2, b2, dep, rest, st}
            case False{}:
              CMRet{False{}, rest, st}
        case CKOr{m, a2, b2, dep}:
          match ok:
            case True{}:
              CMRet{True{}, rest, st}
            case False{}:
              CMGo{m, a2, b2, dep, rest, st}
        case CKList{xs, ys, dep}:
          match ok:
            case True{}:
              cmp_list_start(xs, ys, dep, rest, st)
            case False{}:
              CMRet{False{}, rest, st}
        case CKAllCod{m, aB, bB, ak, dep}:
          cmp_ret_allcod(ok, book, m, aB, bB, ak, dep, rest, st)

def cmp_loop(fuel: Nat, +book: EBook, m: CmpMach) -> CmpOut:
  match fuel:
    case 0n:
      match m:
        case CMFin{ok, st}:
          CmpOut{ok, st}
        case CMGo{_, _, _, _, _, st}:
          CmpOut{False{}, st}
        case CMRet{_, _, st}:
          CmpOut{False{}, st}
    case 1n+f:
      match m:
        case CMFin{ok, st}:
          CmpOut{ok, st}
        case CMGo{mode, lhs, rhs, dep, ks, st}:
          cmp_loop(f, book, cmp_go_step(book, mode, lhs, rhs, dep, ks, st))
        case CMRet{ok, ks, st}:
          cmp_loop(f, book, cmp_ret_step(book, ks, ok, st))

def compare_go(mode: CmpMode, book: EBook, st: Store, lhs: Val, rhs: Val, dep: U32) -> CmpOut:
  cmp_loop(50000000n, book, CMGo{mode, lhs, rhs, dep, Nil{}, st})

def term_compare_after_rigid(ro: CmpOut, mode: CmpMode, book: EBook, st: Store, lhs: Val, rhs: Val, dep: U32) -> CmpOut:
  match ro:
    case CmpOut{True{}, _}:
      CmpOut{True{}, st}
    case CmpOut{False{}, _}:
      compare_go(mode, book, st, lhs, rhs, dep)

def term_compare(+mode: CmpMode, book: EBook, +st: Store, +lhs: Val, +rhs: Val, +dep: U32) -> CmpOut:
  term_compare_after_rigid(compare_go(mode, ebook_nil(), st, lhs, rhs, dep), mode, book, st, lhs, rhs, dep)

type DescK is Data:
  DKFields{a_rest: List<&2, Val>, p_rest: List<&2, Val>, idx: U32, ord: DescCmp, full_a: Val, full_pxs: List<&2, Val>}
  DKSub{a: Val, p_rest: List<&2, Val>, idx: U32, bad: Maybe<&2, U32>}

type DescMach is Data:
  DMGo{q: A.Quan, arg: Val, col: Val, ks: List<&2, DescK>}
  DMSubNext{a: Val, pxs: List<&2, Val>, idx: U32, bad: Maybe<&2, U32>, ks: List<&2, DescK>}
  DMRet{c: DescCmp, ks: List<&2, DescK>}
  DMFin{c: DescCmp}

def desc_sub_skip_if(skip: Bool, +a: Val, px: Val, more: List<&2, Val>, +idx: U32, bad: Maybe<&2, U32>, ks: List<&2, DescK>) -> DescMach:
  match skip:
    case True{}:
      DMSubNext{a, more, U32.add(idx, 1), bad, ks}
    case False{}:
      DMGo{A.QLone{}, a, px, Con{DKSub{a, more, U32.add(idx, 1), bad}, ks}}

def desc_sub_next(a: Val, pxs: List<&2, Val>, +idx: U32, bad: Maybe<&2, U32>, ks: List<&2, DescK>) -> DescMach:
  match pxs:
    case Nil{}:
      DMRet{CmpGT{}, ks}
    case Con{px, more}:
      match bad:
        case Some{+bi}:
          desc_sub_skip_if(U32.is_eq(bi, idx), a, px, more, idx, Some{bi}, ks)
        case None{}:
          desc_sub_skip_if(False{}, a, px, more, idx, None{}, ks)

def desc_fields_next(a_xs: List<&2, Val>, p_xs: List<&2, Val>, idx: U32, ord: DescCmp, full_a: Val, full_pxs: List<&2, Val>, ks: List<&2, DescK>) -> DescMach:
  match a_xs p_xs:
    case Nil{} Nil{}:
      DMRet{ord, ks}
    case Con{ax, ar} Con{px, pr}:
      DMGo{A.QLone{}, ax, px, Con{DKFields{ar, pr, idx, ord, full_a, full_pxs}, ks}}
    case _ _:
      DMSubNext{full_a, full_pxs, 0, None{}, ks}

def desc_var_eq(eq: Bool, ks: List<&2, DescK>) -> DescMach:
  match eq:
    case True{}:
      DMRet{CmpEQ{}, ks}
    case False{}:
      DMRet{CmpGT{}, ks}

def desc_ctr_same(same: Bool, axs: List<&2, Val>, +pxs: List<&2, Val>, full_a: Val, ks: List<&2, DescK>) -> DescMach:
  match same:
    case True{}:
      desc_fields_next(axs, pxs, 0, CmpEQ{}, full_a, pxs, ks)
    case False{}:
      DMSubNext{full_a, pxs, 0, None{}, ks}

def desc_ctr_match(ak: List<&2, U32>, +axs: List<&2, Val>, pk: List<&2, U32>, +pxs: List<&2, Val>, full_a: Val, ks: List<&2, DescK>) -> DescMach:
  same = Bool.and(C.u32_list_eq(ak, pk), U32.is_eq(len_vals(axs), len_vals(pxs)))
  desc_ctr_same(same, axs, pxs, full_a, ks)

def desc_go_body(p: Val, a: Val, ks: List<&2, DescK>) -> DescMach:
  match p:
    case VVar{_, pi}:
      match a:
        case VVar{_, ai}:
          desc_var_eq(U32.is_eq(ai, pi), ks)
        case _:
          DMRet{CmpGT{}, ks}
    case VCtr{pk, +pxs}:
      match a:
        case VCtr{+ak, +axs}:
          desc_ctr_match(ak, axs, pk, pxs, VCtr{ak, axs}, ks)
        case other_a:
          oa : Val = other_a
          DMSubNext{oa, pxs, 0, None{}, ks}
    case _:
      DMRet{CmpGT{}, ks}

def desc_ret_step(ks: List<&2, DescK>, c: DescCmp) -> DescMach:
  match ks:
    case Nil{}:
      DMFin{c}
    case Con{k, rest}:
      match k:
        case DKFields{ar, pr, +idx, ord, full_a, full_pxs}:
          match c:
            case CmpGT{}:
              DMSubNext{full_a, full_pxs, 0, Some{idx}, rest}
            case CmpEQ{}:
              desc_fields_next(ar, pr, U32.add(idx, 1), ord, full_a, full_pxs, rest)
            case CmpLT{}:
              desc_fields_next(ar, pr, U32.add(idx, 1), CmpLT{}, full_a, full_pxs, rest)
        case DKSub{a, p_rest, idx, bad}:
          match c:
            case CmpGT{}:
              DMSubNext{a, p_rest, idx, bad, rest}
            case _:
              DMRet{CmpLT{}, rest}

def desc_step(+st: Store, m: DescMach) -> DescMach:
  match m:
    case DMFin{c}:
      DMFin{c}
    case DMSubNext{a, pxs, idx, bad, ks}:
      desc_sub_next(a, pxs, idx, bad, ks)
    case DMGo{q, arg, col, ks}:
      match q:
        case A.QNone{}:
          DMRet{CmpEQ{}, ks}
        case _:
          s = term_strip(st, arg)
          +p = term_strip(st, col)
          a = step_lit_if_ctr(s, p)
          desc_go_body(p, a, ks)
    case DMRet{c, ks}:
      desc_ret_step(ks, c)

def desc_loop(fuel: Nat, +st: Store, m: DescMach) -> DescCmp:
  match fuel:
    case 0n:
      CmpGT{}
    case 1n+f:
      match m:
        case DMFin{c}:
          c
        case other:
          desc_loop(f, st, desc_step(st, other))

def term_descend(st: Store, q: A.Quan, arg: Val, col: Val) -> DescCmp:
  desc_loop(1000000n, st, DMGo{q, arg, col, Nil{}})

type UnappOut is Data:
  UnappOut{head: Val, args: List<&2, Val>}

def unapply_loop(fuel: Nat, v: Val, acc: List<&2, Val>) -> UnappOut:
  match fuel:
    case 0n:
      UnappOut{v, acc}
    case 1n+f:
      match v:
        case VApp{fn, x}:
          unapply_loop(f, fn, Con{x, acc})
        case other:
          o2 : Val = other
          UnappOut{o2, acc}

def term_unapply(v: Val) -> UnappOut:
  unapply_loop(100000n, v, Nil{})

def ctx_dead_adt_m(mt: Maybe<&2, EvalTLD>, ar: List<&2, List<&2, U32>>) -> Bool:
  match mt:
    case Some{EADT{_, _, _, ctrs, _}}:
      U32.is_eq(len_ectrs(filter_ectrs(ctrs, ar)), 0)
    case _:
      False{}

def ctx_dead_adt_check(book: EBook, ak: List<&2, U32>, ar: List<&2, List<&2, U32>>) -> Bool:
  match book:
    case EBook{tlds, _, _}:
      ctx_dead_adt_m(C.nm_get(EvalTLD, tlds, ak), ar)

type CtxDeadSt is Data:
  CDCont{es: List<&2, CtxEntry>, st: Store}
  CDDone{ok: Bool, st: Store}

def ctx_dead_step_if(is_dead: Bool, rest: List<&2, CtxEntry>, st: Store) -> CtxDeadSt:
  match is_dead:
    case True{}:
      CDDone{True{}, st}
    case False{}:
      CDCont{rest, st}

def ctx_dead_after_wnf(wo: WnfOut, book: EBook, rest: List<&2, CtxEntry>) -> CtxDeadSt:
  match wo:
    case WnfOut{VADT{ak, _, ar}, st2}:
      ctx_dead_step_if(ctx_dead_adt_check(book, ak, ar), rest, st2)
    case WnfOut{_, st2}:
      CDCont{rest, st2}

def ctx_dead_step(+book: EBook, es: List<&2, CtxEntry>, st: Store) -> CtxDeadSt:
  match es:
    case Nil{}:
      CDDone{False{}, st}
    case Con{CtxEntry{q, _, T}, rest}:
      match q:
        case A.QNone{}:
          CDCont{rest, st}
        case _:
          ctx_dead_after_wnf(term_wnf(book, st, T), book, rest)

def ctx_dead_loop(fuel: Nat, +book: EBook, st: CtxDeadSt) -> CmpOut:
  match fuel:
    case 0n:
      match st:
        case CDDone{ok, store}:
          CmpOut{ok, store}
        case CDCont{_, store}:
          CmpOut{False{}, store}
    case 1n+f:
      match st:
        case CDDone{ok, store}:
          CmpOut{ok, store}
        case CDCont{es, store}:
          ctx_dead_loop(f, book, ctx_dead_step(book, es, store))

def ctx_dead(book: EBook, st: Store, ctx: C.IntTrie<CtxEntry>) -> CmpOut:
  ctx_dead_loop(100000n, book, CDCont{ctx_entries(ctx), st})

type LetLowerEnv is Data:
  LetLowerEnv{env: C.IntTrie<Val>, new_ids: List<&2, U32>, next_d: U32}

def extend_lower_let_env(ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, d: U32, env: C.IntTrie<Val>, acc_ids: List<&2, U32>) -> LetLowerEnv:
  match ks ids:
    case Con{k, kr} Con{bi, ir}:
      +d2 = d
      extend_lower_let_env(kr, ir, U32.add(d2, 1), C.it_set(Val, env, bi, VVar{k, d2}), Con{d2, acc_ids})
    case _ _:
      LetLowerEnv{env, C.rev_u32(acc_ids, Nil{}), d}

type LState is Data:
  LSLower{v: Val, d: U32}
  LSLowerList{vs: List<&2, Val>, d: U32, acc: List<&2, C.CTerm>}
  LSRet{t: C.CTerm}

type LK is Data:
  LKList{more: List<&2, Val>, d: U32, acc: List<&2, C.CTerm>}
  LKLetVs{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, f: C.CTerm, env: C.IntTrie<Val>, d: U32}
  LKLetF{ks: List<&2, List<&2, U32>>, new_ids: List<&2, U32>, qs: List<&2, A.Quan>, ts: List<&2, C.CTerm>}
  LKTyp{}
  LKMinA{b: Val, d: U32}
  LKMinB{ta: C.CTerm}
  LKAllA{q: A.Quan, k: List<&2, U32>, tyB: Clos, d: U32}
  LKAllB{q: A.Quan, k: List<&2, U32>, d: U32, ta: C.CTerm}
  LKLam{k: List<&2, U32>, d: U32, q: A.Quan}
  LKAppF{x: Val, d: U32}
  LKAppX{tf: C.CTerm}
  LKADT{k: List<&2, U32>, r: List<&2, List<&2, U32>>}
  LKCtr{k: List<&2, U32>}
  LKMatH{k: List<&2, U32>, m: Val, d: U32}
  LKMatM{k: List<&2, U32>, th: C.CTerm}
  LKEqlA{b: Val, T: Val, d: U32}
  LKEqlB{ta: C.CTerm, T: Val, d: U32}
  LKEqlT{ta: C.CTerm, tb: C.CTerm}
  LKRwtE{p: Val, f: Val, d: U32}
  LKRwtP{te: C.CTerm, f: Val, d: U32}
  LKRwtF{te: C.CTerm, tp: C.CTerm}
  LKAnnX{T: Val, d: U32}
  LKAnnT{tx: C.CTerm}

type LMach is Data:
  LRun{st: LState, ks: List<&2, LK>, store: Store}
  LDone{t: C.CTerm}

def l_lower_forced(fv: Val, +d: U32, ks: List<&2, LK>, +store: Store) -> LMach:
  match fv:
    case VVar{k, lvl}:
      LRun{LSRet{C.CVar{k, lvl, False{}, None{}}}, ks, store}
    case VPlusVar{k}:
      LRun{LSRet{C.CVar{k, 0, True{}, None{}}}, ks, store}
    case VRef{k, off}:
      LRun{LSRet{C.CRef{k, off}}, ks, store}
    case VLet{lks, lids, lqs, vs, f, env}:
      LRun{LSLowerList{vs, d, Nil{}}, Con{LKLetVs{lks, lids, lqs, f, env, d}, ks}, store}
    case VTyp{g}:
      LRun{LSLower{g, d}, Con{LKTyp{}, ks}, store}
    case VQnt{}:
      LRun{LSRet{C.CQnt{}}, ks, store}
    case VQua{q}:
      LRun{LSRet{C.CQua{q}}, ks, store}
    case VMin{a, b}:
      LRun{LSLower{a, d}, Con{LKMinA{b, d}, ks}, store}
    case VAll{q, k, _, tyA, tyB}:
      LRun{LSLower{tyA, d}, Con{LKAllA{q, k, tyB, d}, ks}, store}
    case VLam{+k, _, q, clos}:
      vbody = apply_lam_clos(store, clos, VVar{k, d})
      LRun{LSLower{vbody, U32.add(d, 1)}, Con{LKLam{k, d, q}, ks}, store}
    case VApp{f, x}:
      LRun{LSLower{f, d}, Con{LKAppF{x, d}, ks}, store}
    case VADT{k, xs, r}:
      LRun{LSLowerList{xs, d, Nil{}}, Con{LKADT{k, r}, ks}, store}
    case VCtr{k, xs}:
      LRun{LSLowerList{xs, d, Nil{}}, Con{LKCtr{k}, ks}, store}
    case VLitNat{n}:
      LRun{LSRet{C.CLitNat{n}}, ks, store}
    case VLitU32{n}:
      LRun{LSRet{C.CLitU32{n}}, ks, store}
    case VLitF32{bits}:
      LRun{LSRet{C.CLitF32{bits}}, ks, store}
    case VLitStr{cs}:
      LRun{LSRet{C.CLitStr{cs}}, ks, store}
    case VMat{k, h, m}:
      LRun{LSLower{h, d}, Con{LKMatH{k, m, d}, ks}, store}
    case VEfq{}:
      LRun{LSRet{C.CEfq{}}, ks, store}
    case VEql{a, b, T}:
      LRun{LSLower{a, d}, Con{LKEqlA{b, T, d}, ks}, store}
    case VRfl{}:
      LRun{LSRet{C.CRfl{}}, ks, store}
    case VRwt{e, p, f}:
      LRun{LSLower{e, d}, Con{LKRwtE{p, f, d}, ks}, store}
    case VHol{k}:
      LRun{LSRet{C.CHol{k}}, ks, store}
    case VAnn{x, T}:
      LRun{LSLower{x, d}, Con{LKAnnX{T, d}, ks}, store}
    case _:
      LRun{LSRet{C.CEfq{}}, ks, store}

def l_lower_let_after(lle: LetLowerEnv, lks: List<&2, List<&2, U32>>, lqs: List<&2, A.Quan>, f: C.CTerm, ts: List<&2, C.CTerm>, rest: List<&2, LK>, +store: Store) -> LMach:
  match lle:
    case LetLowerEnv{env2, new_ids, d2}:
      LRun{LSLower{higher(store, f, env2), d2}, Con{LKLetF{lks, new_ids, lqs, ts}, rest}, store}

def l_lower_list_done(ks: List<&2, LK>, ts: List<&2, C.CTerm>, store: Store) -> LMach:
  match ks:
    case Con{LKLetVs{+lks, lids, lqs, f, lenv, ld}, rest}:
      l_lower_let_after(extend_lower_let_env(lks, lids, ld, lenv, Nil{}), lks, lqs, f, ts, rest, store)
    case Con{LKADT{k, r}, rest}:
      LRun{LSRet{C.CADT{k, ts, r}}, rest, store}
    case Con{LKCtr{k}, rest}:
      LRun{LSRet{C.CCtr{k, ts}}, rest, store}
    case _:
      LDone{C.CEfq{}}

def l_lower_list_step(vs: List<&2, Val>, +d: U32, acc: List<&2, C.CTerm>, ks: List<&2, LK>, store: Store) -> LMach:
  match vs:
    case Nil{}:
      l_lower_list_done(ks, C.rev_cterms(acc, Nil{}), store)
    case Con{v, more}:
      LRun{LSLower{v, d}, Con{LKList{more, d, acc}, ks}, store}

def l_ret_all_after(cr: ClosRes, q: A.Quan, nm: List<&2, U32>, +d: U32, t: C.CTerm, rest: List<&2, LK>) -> LMach:
  match cr:
    case ClosOk{vb, store2}:
      LRun{LSLower{vb, U32.add(d, 1)}, Con{LKAllB{q, nm, d, t}, rest}, store2}
    case ClosErr{_}:
      LDone{C.CEfq{}}

def l_ret_step(ks: List<&2, LK>, book: EBook, t: C.CTerm, store: Store) -> LMach:
  match ks:
    case Nil{}:
      LDone{t}
    case Con{k, rest}:
      match k:
        case LKList{more, d, acc}:
          LRun{LSLowerList{more, d, Con{t, acc}}, rest, store}
        case LKLetF{lks, new_ids, lqs, ts}:
          LRun{LSRet{C.CLet{lks, new_ids, lqs, ts, t}}, rest, store}
        case LKTyp{}:
          LRun{LSRet{C.CTyp{t}}, rest, store}
        case LKMinA{b, d}:
          LRun{LSLower{b, d}, Con{LKMinB{t}, rest}, store}
        case LKMinB{ta}:
          LRun{LSRet{C.CMin{ta, t}}, rest, store}
        case LKAllA{q, +nm, tyB, +d}:
          l_ret_all_after(apply_all_clos(book, store, tyB, VVar{nm, d}), q, nm, d, t, rest)
        case LKAllB{q, nm, d, ta}:
          LRun{LSRet{C.CAll{q, nm, d, ta, t}}, rest, store}
        case LKLam{nm, d, q}:
          LRun{LSRet{C.CLam{nm, d, q, t}}, rest, store}
        case LKAppF{x, d}:
          LRun{LSLower{x, d}, Con{LKAppX{t}, rest}, store}
        case LKAppX{tf}:
          LRun{LSRet{C.CApp{tf, t}}, rest, store}
        case LKMatH{nm, m, d}:
          LRun{LSLower{m, d}, Con{LKMatM{nm, t}, rest}, store}
        case LKMatM{nm, th}:
          LRun{LSRet{C.CMat{nm, th, t}}, rest, store}
        case LKEqlA{b, T, +d}:
          LRun{LSLower{b, d}, Con{LKEqlB{t, T, d}, rest}, store}
        case LKEqlB{ta, T, d}:
          LRun{LSLower{T, d}, Con{LKEqlT{ta, t}, rest}, store}
        case LKEqlT{ta, tb}:
          LRun{LSRet{C.CEql{ta, tb, t}}, rest, store}
        case LKRwtE{p, f, +d}:
          LRun{LSLower{p, d}, Con{LKRwtP{t, f, d}, rest}, store}
        case LKRwtP{te, f, d}:
          LRun{LSLower{f, d}, Con{LKRwtF{te, t}, rest}, store}
        case LKRwtF{te, tp}:
          LRun{LSRet{C.CRwt{te, tp, t}}, rest, store}
        case LKAnnX{T, d}:
          LRun{LSLower{T, d}, Con{LKAnnT{t}, rest}, store}
        case LKAnnT{tx}:
          LRun{LSRet{C.CAnn{tx, t}}, rest, store}
        case _:
          LDone{t}

def l_step(book: EBook, st: LState, ks: List<&2, LK>, +store: Store) -> LMach:
  match st:
    case LSLower{v, d}:
      l_lower_forced(term_force(store, v), d, ks, store)
    case LSLowerList{vs, d, acc}:
      l_lower_list_step(vs, d, acc, ks, store)
    case LSRet{t}:
      l_ret_step(ks, book, t, store)

def l_loop(fuel: Nat, +book: EBook, m: LMach) -> C.CTerm:
  match fuel:
    case 0n:
      C.CEfq{}
    case 1n+f:
      match m:
        case LDone{t}:
          t
        case LRun{st, ks, store}:
          l_loop(f, book, l_step(book, st, ks, store))

def val_lower(book: EBook, st: Store, v: Val, d: U32) -> C.CTerm:
  l_loop(20000000n, book, LRun{LSLower{v, d}, Nil{}, st})
