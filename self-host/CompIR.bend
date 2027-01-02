import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./Flatten.bend as FL
import ./Loader.bend as LD

# ---- Basic Utilities ----

def pick_u32(b: Bool, x: U32, y: U32) -> U32:
  match b:
    case True{}:
      x
    case False{}:
      y

def u32_min(+a: U32, +b: U32) -> U32:
  pick_u32(U32.is_lt(a, b), a, b)

def u32_max(+a: U32, +b: U32) -> U32:
  pick_u32(U32.is_gt(a, b), a, b)

def cls_fit_if(gt1: Bool, words: U32) -> U32:
  match gt1:
    case True{}:
      U32.add(U32.from_nat(U32.log2(U32.sub(words, 1))), 1)
    case False{}:
      0

def cls_fit(+words: U32) -> U32:
  cls_fit_if(U32.is_gt(words, 1), words)

def str_app(a: String, b: String) -> String:
  C.flatten_rev_chunks(Con{b, Con{a, Nil{}}}, SNil{})

def is_ident_byte(+b: U32) -> Bool:
  is_us = U32.is_eq(b, 95)
  is_dg = Bool.and(U32.is_ge(b, 48), U32.is_le(b, 57))
  is_up = Bool.and(U32.is_ge(b, 65), U32.is_le(b, 90))
  is_lo = Bool.and(U32.is_ge(b, 97), U32.is_le(b, 122))
  Bool.or(Bool.or(is_us, is_dg), Bool.or(is_up, is_lo))

def clean_byte(+b: U32) -> U32:
  pick_u32(is_ident_byte(b), b, 95)

def name_clean_go(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{b, rest}:
      name_clean_go(rest, Con{clean_byte(b), acc})

def name_clean(xs: List<&2, U32>) -> List<&2, U32>:
  name_clean_go(xs, Nil{})

def strip_lead_us_step(rest: List<&2, U32>, is_us: Bool, b: U32) -> List<&2, U32>:
  match rest is_us:
    case Nil{} True{}:
      Nil{}
    case Con{+b2, r2} True{}:
      strip_lead_us_step(r2, U32.is_eq(b2, 95), b2)
    case _ False{}:
      Con{b, rest}

def strip_lead_us(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      strip_lead_us_step(rest, U32.is_eq(b, 95), b)

def name_key_step(rev_xs: List<&2, U32>, is_col: Bool, b: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match rev_xs is_col:
    case _ True{}:
      acc
    case Nil{} False{}:
      Con{b, acc}
    case Con{+b2, r2} False{}:
      name_key_step(r2, U32.is_eq(b2, 58), b2, Con{b, acc})

def name_key_go(r: List<&2, U32>) -> List<&2, U32>:
  match r:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      name_key_step(rest, U32.is_eq(b, 58), b, Nil{})

def name_key(k: List<&2, U32>) -> List<&2, U32>:
  name_key_go(C.rev_u32(k, Nil{}))

def dom_live_q(q: A.Quan) -> Bool:
  match q:
    case A.QNone{}:
      False{}
    case _:
      True{}

# ---- Id Generator ----

type IdGen is Data:
  IdGen{ids: C.NameMap<String>, taken: C.NameMap<Unit>}

type IdOut is Data:
  IdOut{id: String, gen: IdGen}

def id_str(o: IdOut) -> String:
  match o:
    case IdOut{s, _}:
      s

def id_gen(o: IdOut) -> IdGen:
  match o:
    case IdOut{_, g}:
      g

type IdPickSt is Data:
  IPCont{n: U32, base: List<&2, U32>, cand: List<&2, U32>}
  IPDone{res: List<&2, U32>}

def id_pick_step(has: Bool, +n: U32, +base: List<&2, U32>, cand: List<&2, U32>) -> IdPickSt:
  match has:
    case False{}:
      IPDone{cand}
    case True{}:
      next_cand = C.rev_u32_app(base, Con{95, C.str_to_bytes(C.u32_show(n))})
      IPCont{U32.add(n, 1), base, next_cand}

def id_pick_loop(fuel: Nat, st: IdPickSt, +taken: C.NameMap<Unit>) -> List<&2, U32>:
  match fuel:
    case 0n:
      match st:
        case IPDone{r}:
          r
        case IPCont{_, _, c}:
          c
    case 1n+f:
      match st:
        case IPDone{r}:
          r
        case IPCont{n, base, +cand}:
          id_pick_loop(f, id_pick_step(C.nm_has(Unit, taken, cand), n, base, cand), taken)

def name_id_get(got: Maybe<&2, String>, ig: IdGen, +pre: List<&2, U32>, +k: List<&2, U32>, +key: List<&2, U32>) -> IdOut:
  match got:
    case Some{id}:
      IdOut{id, ig}
    case None{}:
      IdGen{ids, +taken} = ig
      +base = C.rev_u32_app(pre, name_clean(k))
      +id_bs = id_pick_loop(10000n, IPCont{1, base, base}, taken)
      +id_s = C.bytes_to_str(id_bs)
      IdOut{id_s, IdGen{C.nm_set(String, ids, key, id_s), C.nm_set(Unit, taken, id_bs, Unit{})}}

def name_id(+ig: IdGen, +pre: List<&2, U32>, +k: List<&2, U32>) -> IdOut:
  IdGen{ids, _} = ig
  +key = C.rev_u32_app(pre, k)
  name_id_get(C.nm_get(String, ids, key), ig, pre, k, key)

def cid_mac(ig: IdGen, k: List<&2, U32>) -> IdOut:
  name_id(ig, C.str_to_bytes("CID_"), k)

def seg_fid(ig: IdGen, k: List<&2, U32>) -> IdOut:
  name_id(ig, C.str_to_bytes("FID_"), k)

def idgen_add_taken(xs: List<&2, String>, ig: IdGen) -> IdGen:
  match xs ig:
    case Nil{} _:
      ig
    case Con{s, rest} IdGen{ids, taken}:
      idgen_add_taken(rest, IdGen{ids, C.nm_set(Unit, taken, C.str_to_bytes(s), Unit{})})

def idgen_seed_cids(xs: List<&2, String>, ig: IdGen) -> IdGen:
  match xs:
    case Nil{}:
      ig
    case Con{s, rest}:
      ig2 = id_gen(cid_mac(ig, C.str_to_bytes(s)))
      idgen_seed_cids(rest, ig2)

def idgen_seed_fids(xs: List<&2, String>, ig: IdGen) -> IdGen:
  match xs:
    case Nil{}:
      ig
    case Con{s, rest}:
      ig2 = id_gen(seg_fid(ig, C.str_to_bytes(s)))
      idgen_seed_fids(rest, ig2)

def idgen_init() -> IdGen:
  ig0 : IdGen = IdGen{C.nm_emp(String), C.nm_emp(Unit)}
  res : List<&2, String> = Con{"FID_EXIT", Con{"FID_ENTER", Con{"FID_T", Con{"CID_T", Con{"$pc", Nil{}}}}}}
  ig1 = idgen_add_taken(res, ig0)
  rt_cids : List<&2, String> = Con{"Con", Con{"Done", Con{"Emit", Con{"Exit", Con{"Fail", Con{"Halt", Con{"Nil", Con{"None", Con{"Ready", Con{"SCon", Con{"SNil", Con{"Some", Con{"Tuple", Con{"WCon", Con{"Wait", Nil{}}}}}}}}}}}}}}}}
  ig2 = idgen_seed_cids(rt_cids, ig1)
  idgen_seed_fids(Con{"Clo~apply", Con{"IO~emit", Nil{}}}, ig2)

# ---- Core Compiler IR Types ----

type WKind is Data:
  KW32{}
  KW64{}
  KBox{}

type ArmLay is Data:
  ArmLay{k: List<&2, U32>, lays: List<&2, Lay>}

type Lay is Data:
  LWord{k: WKind}
  LPack{ks: List<&2, WKind>, arms: List<&2, ArmLay>}

def lay_w32() -> Lay:
  LWord{KW32{}}

def lay_w64() -> Lay:
  LWord{KW64{}}

def lay_box() -> Lay:
  LWord{KBox{}}

def lay_ks(l: Lay) -> List<&2, WKind>:
  match l:
    case LWord{k}:
      Con{k, Nil{}}
    case LPack{ks, _}:
      ks

def lay_is_box(l: Lay) -> Bool:
  match l:
    case LWord{KBox{}}:
      True{}
    case _:
      False{}

def lay_has_arms(l: Lay) -> Bool:
  match l:
    case LPack{_, _}:
      True{}
    case LWord{_}:
      False{}

def kind_c(k: WKind) -> String:
  match k:
    case KW32{}:
      "u32"
    case _:
      "Term"

def kind_eq(a: WKind, b: WKind) -> Bool:
  match a b:
    case KW32{} KW32{}:
      True{}
    case KW64{} KW64{}:
      True{}
    case KBox{} KBox{}:
      True{}
    case _ _:
      False{}

def kinds_eq_step(ra: List<&2, WKind>, rb: List<&2, WKind>, eq: Bool) -> Bool:
  match ra rb eq:
    case Nil{} Nil{} True{}:
      True{}
    case Con{a, ta} Con{b, tb} True{}:
      kinds_eq_step(ta, tb, kind_eq(a, b))
    case _ _ _:
      False{}

def kinds_eq(xs: List<&2, WKind>, ys: List<&2, WKind>) -> Bool:
  kinds_eq_step(xs, ys, True{})

def rev_kinds(xs: List<&2, WKind>, acc: List<&2, WKind>) -> List<&2, WKind>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_kinds(rest, Con{x, acc})

def app_kinds(xs: List<&2, WKind>, ys: List<&2, WKind>) -> List<&2, WKind>:
  rev_kinds(rev_kinds(xs, Nil{}), ys)

def len_kinds_go(xs: List<&2, WKind>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_kinds_go(rest, U32.add(acc, 1))

def len_kinds(xs: List<&2, WKind>) -> U32:
  len_kinds_go(xs, 0)

def kinds_has_box(xs: List<&2, WKind>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{KBox{}, _}:
      True{}
    case Con{_, rest}:
      kinds_has_box(rest)

def kinds_has_non_w32(xs: List<&2, WKind>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{KW32{}, rest}:
      kinds_has_non_w32(rest)
    case Con{_, _}:
      True{}

def ks_is_packed(ks: List<&2, WKind>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{KW32{}, Nil{}}:
      True{}
    case _:
      False{}

def lay_packed(l: Lay) -> Bool:
  ks_is_packed(lay_ks(l))

def ks_is_single_w32(ks: List<&2, WKind>) -> Bool:
  match ks:
    case Con{KW32{}, Nil{}}:
      True{}
    case _:
      False{}

def lay_is_single_w32(l: Lay) -> Bool:
  ks_is_single_w32(lay_ks(l))

def lay_has_box(l: Lay) -> Bool:
  kinds_has_box(lay_ks(l))

def rev_lays(xs: List<&2, Lay>, acc: List<&2, Lay>) -> List<&2, Lay>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_lays(rest, Con{x, acc})

def rev_arms(xs: List<&2, ArmLay>, acc: List<&2, ArmLay>) -> List<&2, ArmLay>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_arms(rest, Con{x, acc})

def len_arms_go(xs: List<&2, ArmLay>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_arms_go(rest, U32.add(acc, 1))

def len_arms(xs: List<&2, ArmLay>) -> U32:
  len_arms_go(xs, 0)

def len_lays_go(xs: List<&2, Lay>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_lays_go(rest, U32.add(acc, 1))

def len_lays(xs: List<&2, Lay>) -> U32:
  len_lays_go(xs, 0)

def flatten_lays_ks(ls: List<&2, Lay>, acc: List<&2, WKind>) -> List<&2, WKind>:
  match ls:
    case Nil{}:
      rev_kinds(acc, Nil{})
    case Con{l, rest}:
      flatten_lays_ks(rest, rev_kinds(lay_ks(l), acc))

def kind_merge(old: WKind, nw: WKind) -> WKind:
  match old nw:
    case KBox{} _:
      KBox{}
    case _ KBox{}:
      KBox{}
    case _ KW32{}:
      old
    case _ _:
      nw

def merge_ks_at(ks: List<&2, WKind>, add: List<&2, WKind>, acc: List<&2, WKind>) -> List<&2, WKind>:
  match ks add:
    case _ Nil{}:
      rev_kinds(acc, ks)
    case Nil{} Con{k, r2}:
      merge_ks_at(Nil{}, r2, Con{k, acc})
    case Con{o, r1} Con{k, r2}:
      merge_ks_at(r1, r2, Con{kind_merge(o, k), acc})

def lay_pack_go(arms: List<&2, ArmLay>, acc: List<&2, WKind>) -> List<&2, WKind>:
  match arms:
    case Nil{}:
      acc
    case Con{ArmLay{_, ls}, rest}:
      lay_pack_go(rest, merge_ks_at(acc, flatten_lays_ks(ls, Nil{}), Nil{}))

def lay_pack_tag(has_tag: Bool, body_ks: List<&2, WKind>, arms: List<&2, ArmLay>) -> Lay:
  match has_tag:
    case True{}:
      LPack{Con{KW32{}, body_ks}, arms}
    case False{}:
      LPack{body_ks, arms}

def lay_pack(+arms: List<&2, ArmLay>) -> Lay:
  lay_pack_tag(U32.is_gt(len_arms(arms), 1), lay_pack_go(arms, Nil{}), arms)

type LayEqItem is Data:
  LELay{a: Lay, b: Lay}
  LEList{a: List<&2, Lay>, b: List<&2, Lay>}
  LEArms{a: List<&2, ArmLay>, b: List<&2, ArmLay>}

def le_if(ok: Bool, next: List<&2, LayEqItem>) -> Maybe<&2, List<&2, LayEqItem>>:
  match ok:
    case True{}:
      Some{next}
    case False{}:
      None{}

def lay_eq_step(stk: List<&2, LayEqItem>) -> Maybe<&2, List<&2, LayEqItem>>:
  match stk:
    case Nil{}:
      Some{Nil{}}
    case Con{LELay{a, b}, rest}:
      match a b:
        case LWord{ka} LWord{kb}:
          le_if(kind_eq(ka, kb), rest)
        case LPack{ksa, aa} LPack{ksb, ab}:
          le_if(kinds_eq(ksa, ksb), Con{LEArms{aa, ab}, rest})
        case _ _:
          None{}
    case Con{LEList{la, lb}, rest}:
      match la lb:
        case Nil{} Nil{}:
          Some{rest}
        case Con{xa, ra} Con{xb, rb}:
          Some{Con{LELay{xa, xb}, Con{LEList{ra, rb}, rest}}}
        case _ _:
          None{}
    case Con{LEArms{aa, ab}, rest}:
      match aa ab:
        case Nil{} Nil{}:
          Some{rest}
        case Con{ArmLay{ka, la}, ra} Con{ArmLay{kb, lb}, rb}:
          le_if(C.u32_list_eq(ka, kb), Con{LEList{la, lb}, Con{LEArms{ra, rb}, rest}})
        case _ _:
          None{}

def lay_eq_next(fuel: Nat, mstk: Maybe<&2, List<&2, LayEqItem>>) -> Bool:
  match fuel mstk:
    case _ None{}:
      False{}
    case _ Some{Nil{}}:
      True{}
    case 0n _:
      False{}
    case 1n+f Some{stk}:
      lay_eq_next(f, lay_eq_step(stk))

def lay_eq(a: Lay, b: Lay) -> Bool:
  lay_eq_next(100000n, Some{Con{LELay{a, b}, Nil{}}})

# ---- Intrinsics Table ----

type IntrC is Data:
  ICOne{tpl: String}
  ICTwo{t0: String, t1: String}
  ICArr{}

def intr_map_init() -> C.NameMap<IntrC>:
  m = C.nm_emp(IntrC)
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.add"), ICOne{"U32_BIN($0, +, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.sub"), ICOne{"U32_BIN($0, -, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.mul"), ICOne{"U32_BIN($0, *, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.and"), ICOne{"U32_BIN($0, &, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.or"), ICOne{"U32_BIN($0, |, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.xor"), ICOne{"U32_BIN($0, ^, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.is_eq"), ICOne{"U32_BIN($0, ==, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.is_ne"), ICOne{"U32_BIN($0, !=, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.is_lt"), ICOne{"U32_BIN($0, <, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.is_le"), ICOne{"U32_BIN($0, <=, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.is_gt"), ICOne{"U32_BIN($0, >, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.is_ge"), ICOne{"U32_BIN($0, >=, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.pow"), ICOne{"u32_pow($0, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.log2"), ICOne{"(31 - clz((u32)$0 | 1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.popcount"), ICOne{"popcount((u32)$0)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Map.msb.u"), ICOne{"map_msb_u($0, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Map.bit"), ICTwo{"$0", "map_bit(e, $0, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.div"), ICOne{"((u32)($1) == 0 ? 0 : (u64)U32_QUO((u32)($0), (u32)($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.mod"), ICOne{"((u32)($1) == 0 ? $0 : U32_BIN($0, -, U32_QUO((u32)($0), (u32)($1)) * $1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.inc"), ICOne{"U32_BIN($0, +, 1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.shl"), ICOne{"U32_BIN($0, <<, 1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.shr"), ICOne{"U32_BIN($0, >>, 1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.shln"), ICOne{"($1 >= 32 ? 0 : U32_BIN($0, <<, $1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.shrn"), ICOne{"($1 >= 32 ? 0 : U32_BIN($0, >>, $1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.not"), ICOne{"((u64)~(u32)($0))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.is_zero"), ICOne{"U32_BIN($0, ==, 0)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.cmp"), ICOne{"(U32_BIN($0, >, $1) + U32_BIN($0, >=, $1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.to_f32"), ICOne{"f32_rewrap((f32)(u32)($0))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.from_nat"), ICOne{"f32_rewrap((f32)($0))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.to_nat"), ICOne{"((u64)($0))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("U32.from_nat"), ICOne{"((u64)(u32)($0))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.add"), ICOne{"f32_rewrap(f32_unbox($0) + f32_unbox($1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.sub"), ICOne{"f32_rewrap(f32_unbox($0) - f32_unbox($1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.mul"), ICOne{"f32_rewrap(f32_unbox($0) * f32_unbox($1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.div"), ICOne{"f32_rewrap(f32_unbox($0) / f32_unbox($1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.neg"), ICOne{"f32_rewrap(-f32_unbox($0))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.is_eq"), ICOne{"((u64)(f32_unbox($0) == f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.is_ne"), ICOne{"((u64)(f32_unbox($0) != f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.is_lt"), ICOne{"((u64)(f32_unbox($0) < f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.is_le"), ICOne{"((u64)(f32_unbox($0) <= f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.is_gt"), ICOne{"((u64)(f32_unbox($0) > f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.is_ge"), ICOne{"((u64)(f32_unbox($0) >= f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.sqrt"), ICOne{"f32_rewrap((f32)sqrt(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.exp"), ICOne{"f32_rewrap((f32)exp(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.log"), ICOne{"f32_rewrap((f32)log(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.log2"), ICOne{"f32_rewrap((f32)log2(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.log10"), ICOne{"f32_rewrap((f32)log10(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.sin"), ICOne{"f32_rewrap((f32)sin(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.cos"), ICOne{"f32_rewrap((f32)cos(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.tan"), ICOne{"f32_rewrap((f32)tan(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.asin"), ICOne{"f32_rewrap((f32)asin(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.acos"), ICOne{"f32_rewrap((f32)acos(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.atan"), ICOne{"f32_rewrap((f32)atan(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.sinh"), ICOne{"f32_rewrap((f32)sinh(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.cosh"), ICOne{"f32_rewrap((f32)cosh(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.tanh"), ICOne{"f32_rewrap((f32)tanh(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.floor"), ICOne{"f32_rewrap((f32)floor(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.ceil"), ICOne{"f32_rewrap((f32)ceil(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.trunc"), ICOne{"f32_rewrap((f32)trunc(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.abs"), ICOne{"f32_rewrap((f32)fabs(f32_unbox($0)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.atan2"), ICOne{"f32_rewrap((f32)atan2(f32_unbox($0), f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.pow"), ICOne{"f32_rewrap((f32)pow(f32_unbox($0), f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.mod"), ICOne{"f32_rewrap((f32)fmod(f32_unbox($0), f32_unbox($1)))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.to_u32"), ICOne{"f32_to_u32($0)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.bits"), ICOne{"$0"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.show"), ICOne{"f32_show(e, $0)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("F32.read"), ICOne{"f32_read(e, $0)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.add"), ICOne{"nat_chk(e, $0 + $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.double"), ICOne{"nat_chk(e, $0 + $0)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.mul"), ICOne{"nat_mul(e, $0, $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.cmp"), ICOne{"(($0 > $1) + ($0 >= $1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.sub"), ICOne{"($0 < $1 ? 0 : $0 - $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.is_lt"), ICOne{"($0 < $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.min"), ICOne{"($0 < $1 ? $0 : $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.max"), ICOne{"($0 > $1 ? $0 : $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Nat.divmod"), ICTwo{"($1 == 0 ? 0 : $0 / $1)", "($1 == 0 ? $0 : $0 % $1)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Bool.or"), ICOne{"(($0) | ($1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Bool.xor"), ICOne{"(($0) ^ ($1))"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.new"), ICArr{})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.set"), ICArr{})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.get"), ICArr{})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.get_unchecked"), ICArr{})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.swap"), ICArr{})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.size"), ICArr{})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.clone"), ICTwo{"$0", "blk_copy(e, $0)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.add"), ICTwo{"$0", "a32_add(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.min"), ICTwo{"$0", "a32_min(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.max"), ICTwo{"$0", "a32_max(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.and"), ICTwo{"$0", "a32_and(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.or"), ICTwo{"$0", "a32_or(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.xor"), ICTwo{"$0", "a32_xor(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.exch"), ICTwo{"$0", "a32_exch(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"})
  m = C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.cas"), ICTwo{"$0", "a32_cmpx(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2, (u32)$3)"})
  C.nm_set(IntrC, m, C.str_to_bytes("Array.atomic.fadd"), ICTwo{"$0", "a32_fadd(blk_ptr(e.mem, blk_loc(e.mem, $0), blk_at($0, $1, 0)), (u32)$2)"})

def intr_of_tld(mt: Maybe<&2, C.CTLD>, intrs: C.NameMap<IntrC>, k: List<&2, U32>) -> Maybe<&2, IntrC>:
  match mt:
    case Some{C.CDefDecl{_, _, _, _, True{}, _, None{}, _, _}}:
      C.nm_get(IntrC, intrs, k)
    case _:
      None{}

def intr_of(bk: C.CBook, intrs: C.NameMap<IntrC>, +k: List<&2, U32>) -> Maybe<&2, IntrC>:
  C.CBook{tlds, _, _, _} = bk
  intr_of_tld(C.nm_get(C.CTLD, tlds, k), intrs, k)

def def_is_foreign(tld: C.CTLD) -> Bool:
  match tld:
    case C.CDefDecl{_, _, _, _, _, _, Some{_}, _, _}:
      True{}
    case _:
      False{}

def def_is_done(tld: C.CTLD) -> Bool:
  match tld:
    case C.CDefDecl{_, _, _, Some{_}, _, _, _, _, _}:
      True{}
    case _:
      False{}

def def_runs(tld: C.CTLD) -> Bool:
  match tld:
    case C.CDefDecl{_, _, _, Some{_}, _, _, _, _, _}:
      True{}
    case C.CDefDecl{_, _, _, _, _, _, Some{_}, _, _}:
      True{}
    case _:
      False{}

# ---- CEK Term Utilities: Strip, Peel, Const, Word, Nat ----

def term_strip_loop(fuel: Nat, t: C.CTerm) -> C.CTerm:
  match fuel:
    case 0n:
      t
    case 1n+f:
      match t:
        case C.CAnn{x, _}:
          term_strip_loop(f, x)
        case C.CVar{_, _, _, Some{rv}}:
          term_strip_loop(f, rv)
        case other:
          other

def term_strip(t: C.CTerm) -> C.CTerm:
  term_strip_loop(256n, t)

def ty_ann(t: C.CTerm) -> Maybe<&2, C.CTerm>:
  match t:
    case C.CAnn{_, T}:
      Some{T}
    case _:
      None{}

type PeelOut is Data:
  PeelOut{tm: C.CTerm, ty: Maybe<&2, C.CTerm>}

def ty_peel_loop(fuel: Nat, t: C.CTerm, ty: Maybe<&2, C.CTerm>) -> PeelOut:
  match fuel:
    case 0n:
      PeelOut{t, ty}
    case 1n+f:
      match t:
        case C.CAnn{x, T}:
          ty_peel_loop(f, x, Some{T})
        case C.CRwt{_, _, g}:
          ty_peel_loop(f, g, ty)
        case C.CVar{_, _, _, Some{rv}}:
          ty_peel_loop(f, rv, ty)
        case other:
          PeelOut{other, ty}

def ty_peel(t: C.CTerm, ty0: Maybe<&2, C.CTerm>) -> PeelOut:
  ty_peel_loop(256n, t, ty0)

def term_const_step(t: C.CTerm, rest: List<&2, C.CTerm>) -> Maybe<&2, List<&2, C.CTerm>>:
  match t:
    case C.CLitNat{_}:
      Some{rest}
    case C.CLitU32{_}:
      Some{rest}
    case C.CLitF32{_}:
      Some{rest}
    case C.CLitStr{_}:
      Some{rest}
    case C.CCtr{_, xs}:
      Some{C.app_cterms(xs, rest)}
    case _:
      None{}

def term_const_loop(fuel: Nat, mstk: Maybe<&2, List<&2, C.CTerm>>) -> Bool:
  match fuel mstk:
    case _ None{}:
      False{}
    case _ Some{Nil{}}:
      True{}
    case 0n _:
      False{}
    case 1n+f Some{Con{t, rest}}:
      term_const_loop(f, term_const_step(term_strip(t), rest))

def term_const(t: C.CTerm) -> Bool:
  term_const_loop(100000n, Some{Con{t, Nil{}}})

type WordSt is Data:
  WCont{t: C.CTerm, bit: U32, acc: U32}
  WDone{v: U32}
  WFail{}

def word_bit_step(is_t: Bool, is_f: Bool, tl: C.CTerm, +bit: U32, +acc: U32) -> WordSt:
  match is_t is_f:
    case True{} _:
      WCont{tl, U32.add(bit, 1), U32.or(acc, U32.shln(1, U32.to_nat(bit)))}
    case False{} True{}:
      WCont{tl, U32.add(bit, 1), acc}
    case False{} False{}:
      WFail{}

def word_hd_step(hd: C.CTerm, tl: C.CTerm, bit: U32, acc: U32) -> WordSt:
  match hd:
    case C.CCtr{+bk, Nil{}}:
      word_bit_step(C.u32_list_eq(bk, C.str_to_bytes("True")), C.u32_list_eq(bk, C.str_to_bytes("False")), tl, bit, acc)
    case _:
      WFail{}

def word_ctr_step(is_nil: Bool, is_con: Bool, xs: List<&2, C.CTerm>, bit: U32, acc: U32) -> WordSt:
  match is_nil is_con:
    case True{} _:
      WDone{acc}
    case False{} True{}:
      match xs:
        case Con{hd, Con{tl, Nil{}}}:
          word_hd_step(term_strip(hd), tl, bit, acc)
        case _:
          WFail{}
    case False{} False{}:
      WFail{}

def word_one_step(t: C.CTerm, bit: U32, acc: U32) -> WordSt:
  match t:
    case C.CCtr{+k, xs}:
      word_ctr_step(C.u32_list_eq(k, C.str_to_bytes("WNil")), C.u32_list_eq(k, C.str_to_bytes("WCon")), xs, bit, acc)
    case _:
      WFail{}

def word_u32_loop(fuel: Nat, st: WordSt) -> Maybe<&2, U32>:
  match fuel st:
    case _ WDone{v}:
      Some{v}
    case _ WFail{}:
      None{}
    case 0n _:
      None{}
    case 1n+f WCont{t, bit, acc}:
      word_u32_loop(f, word_one_step(term_strip(t), bit, acc))

def u32_from_if(ok: Bool, v: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{v}
    case False{}:
      None{}

def u32_from_ctr_if(ok: Bool, w: C.CTerm) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      word_u32_loop(34n, WCont{w, 0, 0})
    case False{}:
      None{}

def u32_from_stripped(t: C.CTerm, +adt_k: List<&2, U32>) -> Maybe<&2, U32>:
  match t:
    case C.CLitU32{v}:
      u32_from_if(C.u32_list_eq(adt_k, C.str_to_bytes("U32")), v)
    case C.CLitF32{v}:
      u32_from_if(C.u32_list_eq(adt_k, C.str_to_bytes("F32")), v)
    case C.CCtr{ck, Con{w, Nil{}}}:
      u32_from_ctr_if(C.u32_list_eq(ck, adt_k), w)
    case _:
      None{}

def u32_from_term(t: C.CTerm, adt_k: List<&2, U32>) -> Maybe<&2, U32>:
  u32_from_stripped(term_strip(t), adt_k)

type NatPeel is Data:
  NatPeel{base: Maybe<&2, C.CTerm>, n: U32}

type NatPeelSt is Data:
  NPCont{t: C.CTerm, n: U32}
  NPDone{r: NatPeel}

def np_ctr_step(is_z: Bool, is_s: Bool, ck: List<&2, U32>, xs: List<&2, C.CTerm>, n: U32) -> NatPeelSt:
  match is_z is_s:
    case True{} _:
      NPDone{NatPeel{None{}, n}}
    case False{} True{}:
      match xs:
        case Con{p, Nil{}}:
          NPCont{p, U32.add(n, 1)}
        case _:
          NPDone{NatPeel{Some{C.CCtr{ck, xs}}, n}}
    case False{} False{}:
      NPDone{NatPeel{Some{C.CCtr{ck, xs}}, n}}

def np_step(t: C.CTerm, n: U32) -> NatPeelSt:
  match t:
    case C.CLitNat{v}:
      NPDone{NatPeel{None{}, U32.add(n, v)}}
    case C.CCtr{+ck, xs}:
      np_ctr_step(C.u32_list_eq(ck, C.str_to_bytes("Zero")), C.u32_list_eq(ck, C.str_to_bytes("Succ")), ck, xs, n)
    case other:
      NPDone{NatPeel{Some{other}, n}}

def nat_peel_loop(fuel: Nat, st: NatPeelSt) -> NatPeel:
  match fuel st:
    case _ NPDone{r}:
      r
    case 0n NPCont{t, n}:
      NatPeel{Some{t}, n}
    case 1n+f NPCont{t, n}:
      nat_peel_loop(f, np_step(term_strip(t), n))

def nat_peel(t: C.CTerm) -> NatPeel:
  nat_peel_loop(10000n, NPCont{t, 0})

def term_key(t: C.CTerm) -> List<&2, U32>:
  C.str_to_bytes(C.flatten_rev_chunks(C.emit_term_chunks(t, Nil{}), SNil{}))

# ---- Capture-Avoiding CEK Substitution ----

type SubSt is Data:
  SubTerm{t: C.CTerm, env: C.IntTrie<C.CTerm>}
  SubList{xs: List<&2, C.CTerm>, env: C.IntTrie<C.CTerm>, acc: List<&2, C.CTerm>}
  SubRet{t: C.CTerm}
  SubRetL{xs: List<&2, C.CTerm>}

type SubK is Data:
  SKTyp{}
  SKMinL{b: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKMinR{a: C.CTerm}
  SKAllA{q: A.Quan, k: List<&2, U32>, old_i: U32, tyB: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKAllB{q: A.Quan, k: List<&2, U32>, new_i: U32, tyA: C.CTerm}
  SKLam{k: List<&2, U32>, new_i: U32, q: A.Quan}
  SKAppF{x: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKAppX{f: C.CTerm}
  SKADT{k: List<&2, U32>, r: List<&2, List<&2, U32>>}
  SKCtr{k: List<&2, U32>}
  SKMatH{k: List<&2, U32>, m: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKMatM{k: List<&2, U32>, h: C.CTerm}
  SKEqlA{b: C.CTerm, T: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKEqlB{a: C.CTerm, T: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKEqlT{a: C.CTerm, b: C.CTerm}
  SKRwtE{p: C.CTerm, f: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKRwtP{e: C.CTerm, f: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKRwtF{e: C.CTerm, p: C.CTerm}
  SKAnnX{T: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKAnnT{x: C.CTerm}
  SKLetV{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, f: C.CTerm, env: C.IntTrie<C.CTerm>}
  SKLetF{ks: List<&2, List<&2, U32>>, new_ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, C.CTerm>}
  SKList{rest: List<&2, C.CTerm>, env: C.IntTrie<C.CTerm>, acc: List<&2, C.CTerm>}

type SubMach is Data:
  SMRun{st: SubSt, ks: List<&2, SubK>, frs: U32}
  SMDone{t: C.CTerm, frs: U32}

type RenIdsOut is Data:
  RenIdsOut{new_ids: List<&2, U32>, env: C.IntTrie<C.CTerm>, frs: U32}

def ren_ids(o: RenIdsOut) -> List<&2, U32>:
  match o:
    case RenIdsOut{x, _, _}:
      x

def ren_env(o: RenIdsOut) -> C.IntTrie<C.CTerm>:
  match o:
    case RenIdsOut{_, x, _}:
      x

def ren_frs(o: RenIdsOut) -> U32:
  match o:
    case RenIdsOut{_, _, x}:
      x

def ren_let_ids_go(ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, env: C.IntTrie<C.CTerm>, +frs: U32, acc: List<&2, U32>) -> RenIdsOut:
  match ks ids:
    case Con{+k, kr} Con{oi, ir}:
      nv : C.CTerm = C.CVar{k, frs, False{}, None{}}
      ren_let_ids_go(kr, ir, C.it_set(C.CTerm, env, oi, nv), U32.add(frs, 1), Con{frs, acc})
    case _ _:
      RenIdsOut{C.rev_u32(acc, Nil{}), env, frs}

def sub_var_lookup(got: Maybe<&2, C.CTerm>, k: List<&2, U32>, i: U32, rv: Maybe<&2, C.CTerm>, ks: List<&2, SubK>, frs: U32) -> SubMach:
  match got:
    case Some{v}:
      SMRun{SubRet{v}, ks, frs}
    case None{}:
      SMRun{SubRet{C.CVar{k, i, False{}, rv}}, ks, frs}

def sub_step(st: SubSt, ks: List<&2, SubK>, +frs: U32) -> SubMach:
  match st:
    case SubTerm{t, +env}:
      match t:
        case C.CVar{k, +i, is_p, rv}:
          match is_p:
            case True{}:
              SMRun{SubRet{C.CVar{k, i, True{}, rv}}, ks, frs}
            case False{}:
              sub_var_lookup(C.it_get(C.CTerm, env, i), k, i, rv, ks, frs)
        case C.CRef{k, off}:
          SMRun{SubRet{C.CRef{k, off}}, ks, frs}
        case C.CLitNat{v}:
          SMRun{SubRet{C.CLitNat{v}}, ks, frs}
        case C.CLitU32{v}:
          SMRun{SubRet{C.CLitU32{v}}, ks, frs}
        case C.CLitF32{v}:
          SMRun{SubRet{C.CLitF32{v}}, ks, frs}
        case C.CLitStr{cs}:
          SMRun{SubRet{C.CLitStr{cs}}, ks, frs}
        case C.CQnt{}:
          SMRun{SubRet{C.CQnt{}}, ks, frs}
        case C.CQua{q}:
          SMRun{SubRet{C.CQua{q}}, ks, frs}
        case C.CEfq{}:
          SMRun{SubRet{C.CEfq{}}, ks, frs}
        case C.CRfl{}:
          SMRun{SubRet{C.CRfl{}}, ks, frs}
        case C.CHol{k}:
          SMRun{SubRet{C.CHol{k}}, ks, frs}
        case C.CTyp{g}:
          SMRun{SubTerm{g, env}, Con{SKTyp{}, ks}, frs}
        case C.CMin{a, b}:
          SMRun{SubTerm{a, env}, Con{SKMinL{b, env}, ks}, frs}
        case C.CAll{q, k, i, tyA, tyB}:
          SMRun{SubTerm{tyA, env}, Con{SKAllA{q, k, i, tyB, env}, ks}, frs}
        case C.CLam{+k, i, q, f}:
          nv : C.CTerm = C.CVar{k, frs, False{}, None{}}
          env2 = C.it_set(C.CTerm, env, i, nv)
          SMRun{SubTerm{f, env2}, Con{SKLam{k, frs, q}, ks}, U32.add(frs, 1)}
        case C.CApp{f, x}:
          SMRun{SubTerm{f, env}, Con{SKAppF{x, env}, ks}, frs}
        case C.CADT{k, xs, r}:
          SMRun{SubList{xs, env, Nil{}}, Con{SKADT{k, r}, ks}, frs}
        case C.CCtr{k, xs}:
          SMRun{SubList{xs, env, Nil{}}, Con{SKCtr{k}, ks}, frs}
        case C.CMat{k, h, m}:
          SMRun{SubTerm{h, env}, Con{SKMatH{k, m, env}, ks}, frs}
        case C.CEql{a, b, T}:
          SMRun{SubTerm{a, env}, Con{SKEqlA{b, T, env}, ks}, frs}
        case C.CRwt{e, p, f}:
          SMRun{SubTerm{e, env}, Con{SKRwtE{p, f, env}, ks}, frs}
        case C.CAnn{x, T}:
          SMRun{SubTerm{x, env}, Con{SKAnnX{T, env}, ks}, frs}
        case C.CLet{lks, ids, qs, vs, f}:
          SMRun{SubList{vs, env, Nil{}}, Con{SKLetV{lks, ids, qs, f, env}, ks}, frs}
        case C.CSub{i, v, f}:
          SMRun{SubRet{C.CSub{i, v, f}}, ks, frs}
    case SubList{xs, env, acc}:
      match xs:
        case Nil{}:
          SMRun{SubRetL{C.rev_cterms(acc, Nil{})}, ks, frs}
        case Con{x, rest}:
          +env2 = env
          SMRun{SubTerm{x, env2}, Con{SKList{rest, env2, acc}, ks}, frs}
    case SubRet{v}:
      match ks:
        case Nil{}:
          SMDone{v, frs}
        case Con{k, kr}:
          match k:
            case SKTyp{}:
              SMRun{SubRet{C.CTyp{v}}, kr, frs}
            case SKMinL{b, env}:
              SMRun{SubTerm{b, env}, Con{SKMinR{v}, kr}, frs}
            case SKMinR{a}:
              SMRun{SubRet{C.CMin{a, v}}, kr, frs}
            case SKAllA{q, +nm, oi, tyB, env}:
              nv : C.CTerm = C.CVar{nm, frs, False{}, None{}}
              env2 = C.it_set(C.CTerm, env, oi, nv)
              SMRun{SubTerm{tyB, env2}, Con{SKAllB{q, nm, frs, v}, kr}, U32.add(frs, 1)}
            case SKAllB{q, nm, ni, tyA}:
              SMRun{SubRet{C.CAll{q, nm, ni, tyA, v}}, kr, frs}
            case SKLam{nm, ni, q}:
              SMRun{SubRet{C.CLam{nm, ni, q, v}}, kr, frs}
            case SKAppF{x, env}:
              SMRun{SubTerm{x, env}, Con{SKAppX{v}, kr}, frs}
            case SKAppX{f}:
              SMRun{SubRet{C.CApp{f, v}}, kr, frs}
            case SKMatH{nm, m, env}:
              SMRun{SubTerm{m, env}, Con{SKMatM{nm, v}, kr}, frs}
            case SKMatM{nm, h}:
              SMRun{SubRet{C.CMat{nm, h, v}}, kr, frs}
            case SKEqlA{b, T, env}:
              +env2 = env
              SMRun{SubTerm{b, env2}, Con{SKEqlB{v, T, env2}, kr}, frs}
            case SKEqlB{a, T, env}:
              SMRun{SubTerm{T, env}, Con{SKEqlT{a, v}, kr}, frs}
            case SKEqlT{a, b}:
              SMRun{SubRet{C.CEql{a, b, v}}, kr, frs}
            case SKRwtE{p, f, env}:
              +env2 = env
              SMRun{SubTerm{p, env2}, Con{SKRwtP{v, f, env2}, kr}, frs}
            case SKRwtP{e, f, env}:
              SMRun{SubTerm{f, env}, Con{SKRwtF{e, v}, kr}, frs}
            case SKRwtF{e, p}:
              SMRun{SubRet{C.CRwt{e, p, v}}, kr, frs}
            case SKAnnX{T, env}:
              SMRun{SubTerm{T, env}, Con{SKAnnT{v}, kr}, frs}
            case SKAnnT{x}:
              SMRun{SubRet{C.CAnn{x, v}}, kr, frs}
            case SKLetF{lks, nids, qs, vs}:
              SMRun{SubRet{C.CLet{lks, nids, qs, vs, v}}, kr, frs}
            case SKList{rest, env, acc}:
              SMRun{SubList{rest, env, Con{v, acc}}, kr, frs}
            case _:
              SMDone{v, frs}
    case SubRetL{vs}:
      match ks:
        case Con{SKADT{nm, r}, kr}:
          SMRun{SubRet{C.CADT{nm, vs, r}}, kr, frs}
        case Con{SKCtr{nm}, kr}:
          SMRun{SubRet{C.CCtr{nm, vs}}, kr, frs}
        case Con{SKLetV{+lks, ids, qs, f, env}, kr}:
          +_tmp0 = ren_let_ids_go(lks, ids, env, frs, Nil{})
          nids = ren_ids(_tmp0)
          env2 = ren_env(_tmp0)
          frs2 = ren_frs(_tmp0)
          SMRun{SubTerm{f, env2}, Con{SKLetF{lks, nids, qs, vs}, kr}, frs2}
        case _:
          SMDone{C.CEfq{}, frs}

type SubOut is Data:
  SubOut{tm: C.CTerm, frs: U32}

def sub_tm(o: SubOut) -> C.CTerm:
  match o:
    case SubOut{t, _}:
      t

def sub_frs(o: SubOut) -> U32:
  match o:
    case SubOut{_, frs}:
      frs

def sub_loop(fuel: Nat, mach: SubMach) -> SubOut:
  match fuel:
    case 0n:
      match mach:
        case SMDone{t, frs}:
          SubOut{t, frs}
        case SMRun{_, _, frs}:
          SubOut{C.CEfq{}, frs}
    case 1n+f:
      match mach:
        case SMDone{t, frs}:
          SubOut{t, frs}
        case SMRun{st, ks, frs}:
          sub_loop(f, sub_step(st, ks, frs))

def term_subst(t: C.CTerm, env: C.IntTrie<C.CTerm>, frs: U32) -> SubOut:
  sub_loop(500000n, SMRun{SubTerm{t, env}, Nil{}, frs})

def term_subst_one(t: C.CTerm, i: U32, v: C.CTerm, frs: U32) -> SubOut:
  term_subst(t, C.it_set(C.CTerm, C.ITEmp{}, i, v), frs)

# ---- CEK Weak-Head Normal Form (for Types & Telescopes) ----

type WnfK is Data:
  WKApp{arg: C.CTerm}
  WKMat{ck: List<&2, U32>, h: C.CTerm, m: C.CTerm}

type WnfMach is Data:
  WMRun{t: C.CTerm, stk: List<&2, WnfK>, frs: U32}
  WMDone{t: C.CTerm, frs: U32}

def wnf_rebuild(stk: List<&2, WnfK>, t: C.CTerm) -> C.CTerm:
  match stk:
    case Nil{}:
      t
    case Con{WKApp{a}, rest}:
      wnf_rebuild(rest, C.CApp{t, a})
    case Con{WKMat{ck, h, m}, rest}:
      wnf_rebuild(rest, C.CApp{C.CMat{ck, h, m}, t})

def push_apps(xs: List<&2, C.CTerm>, stk: List<&2, WnfK>) -> List<&2, WnfK>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      Con{WKApp{x}, push_apps(rest, stk)}

def bind_let_env(ids: List<&2, U32>, vs: List<&2, C.CTerm>, env: C.IntTrie<C.CTerm>) -> C.IntTrie<C.CTerm>:
  match ids vs:
    case Con{i, ir} Con{v, vr}:
      bind_let_env(ir, vr, C.it_set(C.CTerm, env, i, v))
    case _ _:
      env

def wnf_ctr_if(eq: Bool, h: C.CTerm, m: C.CTerm, k2: List<&2, U32>, flds: List<&2, C.CTerm>, rest: List<&2, WnfK>, frs: U32) -> WnfMach:
  match eq:
    case True{}:
      WMRun{h, push_apps(flds, rest), frs}
    case False{}:
      WMRun{m, Con{WKApp{C.CCtr{k2, flds}}, rest}, frs}

def wnf_lit_mat(ms: Maybe<&2, C.CTerm>, orig: C.CTerm, ck: List<&2, U32>, h: C.CTerm, m: C.CTerm, rest: List<&2, WnfK>, frs: U32) -> WnfMach:
  match ms:
    case Some{C.CCtr{+k2, flds}}:
      wnf_ctr_if(C.u32_list_eq(ck, k2), h, m, k2, flds, rest, frs)
    case _:
      WMDone{wnf_rebuild(rest, C.CApp{C.CMat{ck, h, m}, orig}), frs}

def wnf_mat_val(t: C.CTerm, ck: List<&2, U32>, h: C.CTerm, m: C.CTerm, rest: List<&2, WnfK>, frs: U32) -> WnfMach:
  match t:
    case C.CCtr{+k2, flds}:
      wnf_ctr_if(C.u32_list_eq(ck, k2), h, m, k2, flds, rest, frs)
    case C.CLitNat{+v}:
      wnf_lit_mat(FL.lit_step(C.CLitNat{v}), C.CLitNat{v}, ck, h, m, rest, frs)
    case C.CLitU32{+v}:
      wnf_lit_mat(FL.lit_step(C.CLitU32{v}), C.CLitU32{v}, ck, h, m, rest, frs)
    case C.CLitF32{+v}:
      wnf_lit_mat(FL.lit_step(C.CLitF32{v}), C.CLitF32{v}, ck, h, m, rest, frs)
    case C.CLitStr{+cs}:
      wnf_lit_mat(FL.lit_step(C.CLitStr{cs}), C.CLitStr{cs}, ck, h, m, rest, frs)
    case other:
      WMDone{wnf_rebuild(rest, C.CApp{C.CMat{ck, h, m}, other}), frs}

def wnf_lead_apps(stk: List<&2, WnfK>, acc: U32) -> U32:
  match stk:
    case Con{WKApp{_}, rest}:
      wnf_lead_apps(rest, U32.add(acc, 1))
    case _:
      acc

type WnfPopApps is Data:
  WPApps{args: List<&2, C.CTerm>, rem: List<&2, WnfK>}

def wnf_pop_apps_go(fuel: Nat, stk: List<&2, WnfK>, acc: List<&2, C.CTerm>) -> WnfPopApps:
  match fuel stk:
    case 0n _:
      WPApps{C.rev_cterms(acc, Nil{}), stk}
    case 1n+f Con{WKApp{a}, rest}:
      wnf_pop_apps_go(f, rest, Con{a, acc})
    case _ _:
      WPApps{C.rev_cterms(acc, Nil{}), stk}

def wnf_adt_finish(wpa: WnfPopApps, k: List<&2, U32>, frs: U32) -> WnfMach:
  match wpa:
    case WPApps{args, rem}:
      WMDone{wnf_rebuild(rem, C.CADT{k, args, Nil{}}), frs}

def wnf_adt_if(enough: Bool, an: U32, k: List<&2, U32>, off: Bool, stk: List<&2, WnfK>, frs: U32) -> WnfMach:
  match enough:
    case True{}:
      wnf_adt_finish(wnf_pop_apps_go(U32.to_nat(an), stk, Nil{}), k, frs)
    case False{}:
      WMDone{wnf_rebuild(stk, C.CRef{k, off}), frs}

def wnf_def_if(enough: Bool, body: C.CTerm, k: List<&2, U32>, off: Bool, stk: List<&2, WnfK>, frs: U32) -> WnfMach:
  match enough:
    case True{}:
      WMRun{body, stk, frs}
    case False{}:
      WMDone{wnf_rebuild(stk, C.CRef{k, off}), frs}

def wnf_ref_tld(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, off: Bool, +stk: List<&2, WnfK>, frs: U32) -> WnfMach:
  match mt:
    case Some{C.CADTDecl{+an, _, _, _, _}}:
      wnf_adt_if(U32.is_ge(wnf_lead_apps(stk, 0), an), an, k, off, stk, frs)
    case Some{C.CDefDecl{dn, _, _, Some{body}, _, _, None{}, _, _}}:
      wnf_def_if(U32.is_ge(wnf_lead_apps(stk, 0), dn), body, k, off, stk, frs)
    case _:
      WMDone{wnf_rebuild(stk, C.CRef{k, off}), frs}

def wnf_ref_io(is_io: Bool, tlds: C.NameMap<C.CTLD>, +k: List<&2, U32>, off: Bool, stk: List<&2, WnfK>, frs: U32) -> WnfMach:
  match is_io:
    case True{}:
      WMDone{wnf_rebuild(stk, C.CRef{k, off}), frs}
    case False{}:
      wnf_ref_tld(C.nm_get(C.CTLD, tlds, k), k, off, stk, frs)

def wnf_step(tlds: C.NameMap<C.CTLD>, io_opaque: Bool, t: C.CTerm, stk: List<&2, WnfK>, frs: U32) -> WnfMach:
  match t:
    case C.CAnn{x, _}:
      WMRun{x, stk, frs}
    case C.CRwt{_, _, g}:
      WMRun{g, stk, frs}
    case C.CVar{_, _, _, Some{rv}}:
      WMRun{rv, stk, frs}
    case C.CApp{f, x}:
      WMRun{f, Con{WKApp{x}, stk}, frs}
    case C.CRef{+k, off}:
      wnf_ref_io(Bool.and(io_opaque, C.u32_list_eq(k, C.str_to_bytes("IO"))), tlds, k, off, stk, frs)
    case C.CLet{_, ids, _, vs, f}:
      +_tmp1 = term_subst(f, bind_let_env(ids, vs, C.ITEmp{}), frs)
      f2 = sub_tm(_tmp1)
      frs2 = sub_frs(_tmp1)
      WMRun{f2, stk, frs2}
    case C.CLam{k, i, q, f}:
      match stk:
        case Con{WKApp{arg}, rest}:
          +_tmp2 = term_subst_one(f, i, arg, frs)
          f2 = sub_tm(_tmp2)
          frs2 = sub_frs(_tmp2)
          WMRun{f2, rest, frs2}
        case _:
          WMDone{wnf_rebuild(stk, C.CLam{k, i, q, f}), frs}
    case C.CMat{ck, h, m}:
      match stk:
        case Con{WKApp{scrut}, rest}:
          WMRun{scrut, Con{WKMat{ck, h, m}, rest}, frs}
        case _:
          WMDone{wnf_rebuild(stk, C.CMat{ck, h, m}), frs}
    case other:
      match stk:
        case Con{WKMat{ck, h, m}, rest}:
          wnf_mat_val(other, ck, h, m, rest, frs)
        case _:
          WMDone{wnf_rebuild(stk, other), frs}

def wnf_loop(fuel: Nat, +tlds: C.NameMap<C.CTLD>, +io_opaque: Bool, mach: WnfMach) -> SubOut:
  match fuel:
    case 0n:
      match mach:
        case WMDone{t, frs}:
          SubOut{t, frs}
        case WMRun{t, stk, frs}:
          SubOut{wnf_rebuild(stk, t), frs}
    case 1n+f:
      match mach:
        case WMDone{t, frs}:
          SubOut{t, frs}
        case WMRun{t, stk, frs}:
          wnf_loop(f, tlds, io_opaque, wnf_step(tlds, io_opaque, t, stk, frs))

def term_wnf(bk: C.CBook, t: C.CTerm, io_opaque: Bool, frs: U32) -> SubOut:
  C.CBook{tlds, _, _, _} = bk
  wnf_loop(200000n, tlds, io_opaque, WMRun{t, Nil{}, frs})

# ---- Telescopes & Constructor Field Helpers ----

type Dom is Data:
  Dom{q: A.Quan, k: List<&2, U32>, i: U32, ty: C.CTerm}

def rev_doms(xs: List<&2, Dom>, acc: List<&2, Dom>) -> List<&2, Dom>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_doms(rest, Con{x, acc})

def len_doms_go(xs: List<&2, Dom>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_doms_go(rest, U32.add(acc, 1))

def len_doms(xs: List<&2, Dom>) -> U32:
  len_doms_go(xs, 0)

def push_dom_if(live: Bool, d: Dom, acc: List<&2, Dom>) -> List<&2, Dom>:
  match live:
    case True{}:
      Con{d, acc}
    case False{}:
      acc

def filter_live_doms(xs: List<&2, Dom>, acc: List<&2, Dom>) -> List<&2, Dom>:
  match xs:
    case Nil{}:
      rev_doms(acc, Nil{})
    case Con{Dom{+q, k, i, ty}, rest}:
      filter_live_doms(rest, push_dom_if(dom_live_q(q), Dom{q, k, i, ty}, acc))

type TakeDomSt is Data:
  TDCont{xs: List<&2, Dom>, n: U32, acc: List<&2, Dom>}
  TDDone{res: List<&2, Dom>}

def td_step(is_z: Bool, xs: List<&2, Dom>, n: U32, acc: List<&2, Dom>) -> TakeDomSt:
  match is_z xs:
    case True{} _:
      TDDone{rev_doms(acc, Nil{})}
    case False{} Nil{}:
      TDDone{rev_doms(acc, Nil{})}
    case False{} Con{d, rest}:
      TDCont{rest, U32.sub(n, 1), Con{d, acc}}

def take_doms_loop(fuel: Nat, st: TakeDomSt) -> List<&2, Dom>:
  match fuel st:
    case _ TDDone{r}:
      r
    case 0n TDCont{_, _, acc}:
      rev_doms(acc, Nil{})
    case 1n+f TDCont{xs, +n, acc}:
      take_doms_loop(f, td_step(U32.is_eq(n, 0), xs, n, acc))

def take_doms(xs: List<&2, Dom>, n: U32) -> List<&2, Dom>:
  take_doms_loop(10000n, TDCont{xs, n, Nil{}})

type DropDomSt is Data:
  DDCont{xs: List<&2, Dom>, n: U32}
  DDDone{res: List<&2, Dom>}

def dd_step(is_z: Bool, xs: List<&2, Dom>, n: U32) -> DropDomSt:
  match is_z xs:
    case True{} _:
      DDDone{xs}
    case False{} Nil{}:
      DDDone{Nil{}}
    case False{} Con{_, rest}:
      DDCont{rest, U32.sub(n, 1)}

def drop_doms_loop(fuel: Nat, st: DropDomSt) -> List<&2, Dom>:
  match fuel st:
    case _ DDDone{r}:
      r
    case 0n DDCont{xs, _}:
      xs
    case 1n+f DDCont{xs, +n}:
      drop_doms_loop(f, dd_step(U32.is_eq(n, 0), xs, n))

def drop_doms(xs: List<&2, Dom>, n: U32) -> List<&2, Dom>:
  drop_doms_loop(10000n, DDCont{xs, n})

type TeleOut is Data:
  TeleOut{doms: List<&2, Dom>, ret: C.CTerm, frs: U32}

def tele_doms(o: TeleOut) -> List<&2, Dom>:
  match o:
    case TeleOut{d, _, _}:
      d

def tele_ret(o: TeleOut) -> C.CTerm:
  match o:
    case TeleOut{_, r, _}:
      r

type TeleSt is Data:
  TUCont{T: C.CTerm, acc: List<&2, Dom>, frs: U32}
  TUDone{out: TeleOut}

def tu_step(w: C.CTerm, acc: List<&2, Dom>, frs: U32) -> TeleSt:
  match w:
    case C.CAll{q, k, i, tyA, tyB}:
      TUCont{tyB, Con{Dom{q, k, i, tyA}, acc}, frs}
    case other:
      TUDone{TeleOut{rev_doms(acc, Nil{}), other, frs}}

def tele_unbind_loop(fuel: Nat, +bk: C.CBook, st: TeleSt) -> TeleOut:
  match fuel st:
    case _ TUDone{out}:
      out
    case 0n TUCont{T, acc, frs}:
      TeleOut{rev_doms(acc, Nil{}), T, frs}
    case 1n+f TUCont{T, acc, frs}:
      +_tmp3 = term_wnf(bk, T, False{}, frs)
      w = sub_tm(_tmp3)
      frs1 = sub_frs(_tmp3)
      tele_unbind_loop(f, bk, tu_step(w, acc, frs1))

def tele_unbind(bk: C.CBook, T: C.CTerm, frs: U32) -> TeleOut:
  tele_unbind_loop(1024n, bk, TUCont{T, Nil{}, frs})

def tele_fill_step(w: C.CTerm, x: C.CTerm, frs: U32) -> Maybe<&2, SubOut>:
  match w:
    case C.CAll{_, _, i, _, tyB}:
      Some{term_subst_one(tyB, i, x, frs)}
    case _:
      None{}

def tele_fill_next(rest: List<&2, C.CTerm>, +bk: C.CBook, ms: Maybe<&2, SubOut>, orig: C.CTerm, frs: U32) -> SubOut:
  match rest ms:
    case _ None{}:
      SubOut{orig, frs}
    case Nil{} Some{SubOut{T2, frs2}}:
      SubOut{T2, frs2}
    case Con{x2, r2} Some{SubOut{T2, frs2}}:
      +_tmp4 = term_wnf(bk, T2, False{}, frs2)
      +w2 = sub_tm(_tmp4)
      +frs3 = sub_frs(_tmp4)
      tele_fill_next(r2, bk, tele_fill_step(w2, x2, frs3), w2, frs3)

def tele_fill(+bk: C.CBook, T: C.CTerm, xs: List<&2, C.CTerm>, frs: U32) -> SubOut:
  match xs:
    case Nil{}:
      SubOut{T, frs}
    case Con{x, rest}:
      +_tmp5 = term_wnf(bk, T, False{}, frs)
      +w = sub_tm(_tmp5)
      +frs1 = sub_frs(_tmp5)
      tele_fill_next(rest, bk, tele_fill_step(w, x, frs1), w, frs1)

def dummy_term() -> C.CTerm:
  C.CVar{C.str_to_bytes("~"), 0, False{}, None{}}

def mk_dummies_go(fuel: Nat, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      mk_dummies_go(f, Con{dummy_term(), acc})

def mk_dummies(n: U32) -> List<&2, C.CTerm>:
  mk_dummies_go(U32.to_nat(n), Nil{})

def ctr_fill_t(bk: C.CBook, cT: C.CTerm, mxs: Maybe<&2, List<&2, C.CTerm>>, frs: U32) -> C.CTerm:
  match mxs:
    case None{}:
      cT
    case Some{xs}:
      t2 = sub_tm(tele_fill(bk, cT, xs, frs))
      t2

def drop_doms_if(gt: Bool, doms: List<&2, Dom>, total: U32, cn: U32) -> List<&2, Dom>:
  match gt:
    case True{}:
      drop_doms(doms, U32.sub(total, cn))
    case False{}:
      doms

def ctr_tail(+bk: C.CBook, ctr: C.CCtrInfo, mxs: Maybe<&2, List<&2, C.CTerm>>, +frs: U32) -> List<&2, Dom>:
  C.CCtrInfo{_, +cn, cT, _} = ctr
  T1 = ctr_fill_t(bk, cT, mxs, frs)
  +doms = tele_doms(tele_unbind(bk, T1, frs))
  +total = len_doms(doms)
  drop_doms_if(U32.is_gt(total, cn), doms, total, cn)

def doms_types(ds: List<&2, Dom>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match ds:
    case Nil{}:
      C.rev_cterms(acc, Nil{})
    case Con{Dom{_, _, _, ty}, rest}:
      doms_types(rest, Con{ty, acc})

def ctr_doms(bk: C.CBook, ctr: C.CCtrInfo, mxs: Maybe<&2, List<&2, C.CTerm>>, frs: U32) -> List<&2, C.CTerm>:
  doms_types(filter_live_doms(ctr_tail(bk, ctr, mxs, frs), Nil{}), Nil{})

def push_cterm_if(live: Bool, x: C.CTerm, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match live:
    case True{}:
      Con{x, acc}
    case False{}:
      acc

def filter_ctr_flds(xs: List<&2, C.CTerm>, ds: List<&2, Dom>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match xs ds:
    case Nil{} _:
      C.rev_cterms(acc, Nil{})
    case Con{x, xr} Nil{}:
      filter_ctr_flds(xr, Nil{}, Con{x, acc})
    case Con{x, xr} Con{Dom{q, _, _, _}, dr}:
      filter_ctr_flds(xr, dr, push_cterm_if(dom_live_q(q), x, acc))

def ctr_flds_got(bk: C.CBook, mc: Maybe<&2, C.CCtrInfo>, xs: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match mc:
    case None{}:
      xs
    case Some{c}:
      filter_ctr_flds(xs, ctr_tail(bk, c, None{}, 900000), Nil{})

def ctr_flds(+bk: C.CBook, k: List<&2, U32>, xs: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  C.CBook{_, ctrs, _, _} = bk
  ctr_flds_got(bk, C.nm_get(C.CCtrInfo, ctrs, k), xs)

# ---- Layout Analysis (ty_holds, lay_of, lay_el, lay_node, fun_of) ----

def is_word_adt_3(is_u: Bool, is_f: Bool, is_n: Bool) -> Maybe<&2, Lay>:
  match is_u is_f is_n:
    case True{} _ _:
      Some{lay_w32()}
    case False{} True{} _:
      Some{lay_w32()}
    case False{} False{} True{}:
      Some{lay_w64()}
    case False{} False{} False{}:
      None{}

def is_word_adt(+k: List<&2, U32>) -> Maybe<&2, Lay>:
  is_word_adt_3(C.u32_list_eq(k, C.str_to_bytes("U32")), C.u32_list_eq(k, C.str_to_bytes("F32")), C.u32_list_eq(k, C.str_to_bytes("Nat")))

def is_box_special(+k: List<&2, U32>) -> Bool:
  Bool.or(C.u32_list_eq(k, C.str_to_bytes("Array")), C.u32_list_eq(k, C.str_to_bytes("IO.OP")))

def collect_ctrs_fields(+bk: C.CBook, cs: List<&2, C.CCtrInfo>, +xs: List<&2, C.CTerm>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match cs:
    case Nil{}:
      acc
    case Con{c, rest}:
      fs = ctr_doms(bk, c, Some{xs}, 950000)
      collect_ctrs_fields(bk, rest, xs, C.app_cterms(fs, acc))

type HoldSt is Data:
  HCont{stk: List<&2, C.CTerm>, seen: C.NameMap<Unit>, cnts: C.NameMap<U32>}
  HDone{res: Bool}

def hf_tld(bk: C.CBook, mt: Maybe<&2, C.CTLD>, +xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, seen: C.NameMap<Unit>, cnts: C.NameMap<U32>) -> HoldSt:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      fs = collect_ctrs_fields(bk, ctrs, xs, Nil{})
      HCont{C.app_cterms(xs, C.app_cterms(fs, rest)), seen, cnts}
    case _:
      HCont{C.app_cterms(xs, rest), seen, cnts}

def hf_seen_widen(widen: Bool, +bk: C.CBook, +k: List<&2, U32>, +xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, seen: C.NameMap<Unit>, cnts: C.NameMap<U32>, skey: List<&2, U32>, cnt: U32) -> HoldSt:
  match widen bk:
    case True{} C.CBook{tlds, _, _, _}:
      wkey = C.rev_u32_app(k, C.str_to_bytes("!*"))
      hf_tld(bk, C.nm_get(C.CTLD, tlds, k), mk_dummies(C.len_cterms(xs)), rest, C.nm_set(Unit, seen, wkey, Unit{}), cnts)
    case False{} C.CBook{tlds, _, _, _}:
      hf_tld(bk, C.nm_get(C.CTLD, tlds, k), xs, rest, C.nm_set(Unit, seen, skey, Unit{}), C.nm_set(U32, cnts, k, U32.add(cnt, 1)))

def hf_cnt_0(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{n}:
      n
    case None{}:
      0

def hf_seen(has: Bool, +bk: C.CBook, +k: List<&2, U32>, xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, seen: C.NameMap<Unit>, +cnts: C.NameMap<U32>, skey: List<&2, U32>) -> HoldSt:
  match has:
    case True{}:
      HCont{C.app_cterms(xs, rest), seen, cnts}
    case False{}:
      +cnt = hf_cnt_0(C.nm_get(U32, cnts, k))
      hf_seen_widen(U32.is_ge(cnt, 4), bk, k, xs, rest, seen, cnts, skey, cnt)

def hf_word(mw: Maybe<&2, Lay>, bk: C.CBook, +k: List<&2, U32>, +xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, +seen: C.NameMap<Unit>, cnts: C.NameMap<U32>) -> HoldSt:
  match mw:
    case Some{_}:
      HCont{rest, seen, cnts}
    case None{}:
      +skey = term_key(C.CADT{k, xs, Nil{}})
      wkey = C.rev_u32_app(k, C.str_to_bytes("!*"))
      has = Bool.or(C.nm_has(Unit, seen, skey), C.nm_has(Unit, seen, wkey))
      hf_seen(has, bk, k, xs, rest, seen, cnts, skey)

def hf_eq(eq: Bool, bk: C.CBook, +k: List<&2, U32>, xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, seen: C.NameMap<Unit>, cnts: C.NameMap<U32>) -> HoldSt:
  match eq:
    case True{}:
      HDone{True{}}
    case False{}:
      hf_word(is_word_adt(k), bk, k, xs, rest, seen, cnts)

def hf_wnf(w: C.CTerm, bk: C.CBook, fam: List<&2, U32>, rest: List<&2, C.CTerm>, seen: C.NameMap<Unit>, cnts: C.NameMap<U32>) -> HoldSt:
  match w:
    case C.CLam{_, i, _, body}:
      b2 = sub_tm(term_subst_one(body, i, dummy_term(), 930000))
      HCont{Con{b2, rest}, seen, cnts}
    case C.CADT{+k, xs, _}:
      hf_eq(C.u32_list_eq(k, fam), bk, k, xs, rest, seen, cnts)
    case _:
      HCont{rest, seen, cnts}

def ty_holds_fam_loop(fuel: Nat, +bk: C.CBook, +fam: List<&2, U32>, st: HoldSt) -> Bool:
  match fuel st:
    case _ HDone{r}:
      r
    case 0n _:
      True{}
    case 1n+f HCont{Nil{}, _, _}:
      False{}
    case 1n+f HCont{Con{ty, rest}, seen, cnts}:
      w = sub_tm(term_wnf(bk, ty, False{}, 920000))
      ty_holds_fam_loop(f, bk, fam, hf_wnf(w, bk, fam, rest, seen, cnts))

def ty_holds_fam(bk: C.CBook, A: C.CTerm, fam: List<&2, U32>) -> Bool:
  ty_holds_fam_loop(500n, bk, fam, HCont{Con{A, Nil{}}, C.nm_emp(Unit), C.nm_emp(U32)})

def ho_wnf(w: C.CTerm, bk: C.CBook, rest: List<&2, C.CTerm>, seen: C.NameMap<Unit>, cnts: C.NameMap<U32>) -> HoldSt:
  match w:
    case C.CVar{_, _, _, _}:
      HDone{True{}}
    case C.CApp{_, _}:
      HDone{True{}}
    case C.CLam{_, i, _, body}:
      b2 = sub_tm(term_subst_one(body, i, dummy_term(), 930000))
      HCont{Con{b2, rest}, seen, cnts}
    case C.CADT{+k, xs, _}:
      hf_word(is_word_adt(k), bk, k, xs, rest, seen, cnts)
    case _:
      HCont{rest, seen, cnts}

def ty_holds_open_loop(fuel: Nat, +bk: C.CBook, st: HoldSt) -> Bool:
  match fuel st:
    case _ HDone{r}:
      r
    case 0n _:
      False{}
    case 1n+f HCont{Nil{}, _, _}:
      False{}
    case 1n+f HCont{Con{ty, rest}, seen, cnts}:
      w = sub_tm(term_wnf(bk, ty, False{}, 920000))
      ty_holds_open_loop(f, bk, ho_wnf(w, bk, rest, seen, cnts))

def ty_holds_open(bk: C.CBook, A: C.CTerm) -> Bool:
  ty_holds_open_loop(500n, bk, HCont{Con{A, Nil{}}, C.nm_emp(Unit), C.nm_emp(U32)})

def adt_rec_if(rest: List<&2, C.CCtrInfo>, hit: Bool, bk: C.CBook, fam: List<&2, U32>) -> Bool:
  match rest hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{c, r2} False{}:
      +bk2 = bk
      +fam2 = fam
      fs = ctr_doms(bk2, c, None{}, 940000)
      adt_rec_if(r2, ty_holds_fam_loop(500n, bk2, fam2, HCont{fs, C.nm_emp(Unit), C.nm_emp(U32)}), bk2, fam2)

def adt_is_rec(bk: C.CBook, fam: List<&2, U32>, cs: List<&2, C.CCtrInfo>) -> Bool:
  adt_rec_if(cs, False{}, bk, fam)

type LayK is Data:
  LKField{ck: List<&2, U32>, rem_fs: List<&2, C.CTerm>, acc_ls: List<&2, Lay>, rem_cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, acc_arms: List<&2, ArmLay>, seen: C.NameMap<Unit>}

type LaySt is Data:
  LSOf{ty: C.CTerm, seen: C.NameMap<Unit>}
  LSRet{l: Lay}
  LSCtrs{cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, acc_arms: List<&2, ArmLay>, seen: C.NameMap<Unit>}
  LSFlds{ck: List<&2, U32>, fs: List<&2, C.CTerm>, acc_ls: List<&2, Lay>, rem_cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, acc_arms: List<&2, ArmLay>, seen: C.NameMap<Unit>}

type LayMach is Data:
  LMRun{st: LaySt, ks: List<&2, LayK>}
  LMDone{l: Lay}

def lay_cap_if(wide: Bool, l: Lay) -> Lay:
  match wide:
    case True{}:
      lay_box()
    case False{}:
      l

def lay_cap_wide(+l: Lay) -> Lay:
  lay_cap_if(U32.is_gt(len_kinds(lay_ks(l)), 32), l)

def lay_adt_rec(is_rec: Bool, skey: List<&2, U32>, ctrs: List<&2, C.CCtrInfo>, xs: List<&2, C.CTerm>, seen: C.NameMap<Unit>, ks: List<&2, LayK>) -> LayMach:
  match is_rec:
    case True{}:
      LMRun{LSRet{lay_box()}, ks}
    case False{}:
      LMRun{LSCtrs{ctrs, xs, Nil{}, C.nm_set(Unit, seen, skey, Unit{})}, ks}

def lay_adt_tld(mt: Maybe<&2, C.CTLD>, bk: C.CBook, k: List<&2, U32>, skey: List<&2, U32>, xs: List<&2, C.CTerm>, seen: C.NameMap<Unit>, ks: List<&2, LayK>) -> LayMach:
  match mt:
    case Some{C.CADTDecl{_, _, _, +ctrs, _}}:
      lay_adt_rec(adt_is_rec(bk, k, ctrs), skey, ctrs, xs, seen, ks)
    case _:
      LMRun{LSRet{lay_box()}, ks}

def lay_adt_seen(has: Bool, +bk: C.CBook, +k: List<&2, U32>, skey: List<&2, U32>, xs: List<&2, C.CTerm>, seen: C.NameMap<Unit>, ks: List<&2, LayK>) -> LayMach:
  match has:
    case True{}:
      LMRun{LSRet{lay_box()}, ks}
    case False{}:
      C.CBook{tlds, _, _, _} = bk
      lay_adt_tld(C.nm_get(C.CTLD, tlds, k), bk, k, skey, xs, seen, ks)

def lay_adt_spec(is_sp: Bool, bk: C.CBook, +k: List<&2, U32>, +xs: List<&2, C.CTerm>, +seen: C.NameMap<Unit>, ks: List<&2, LayK>) -> LayMach:
  match is_sp:
    case True{}:
      LMRun{LSRet{lay_box()}, ks}
    case False{}:
      +skey = term_key(C.CADT{k, xs, Nil{}})
      lay_adt_seen(C.nm_has(Unit, seen, skey), bk, k, skey, xs, seen, ks)

def lay_adt_word(mw: Maybe<&2, Lay>, bk: C.CBook, +k: List<&2, U32>, xs: List<&2, C.CTerm>, seen: C.NameMap<Unit>, ks: List<&2, LayK>) -> LayMach:
  match mw:
    case Some{wl}:
      LMRun{LSRet{wl}, ks}
    case None{}:
      lay_adt_spec(is_box_special(k), bk, k, xs, seen, ks)

def lay_wnf(w: C.CTerm, bk: C.CBook, seen: C.NameMap<Unit>, ks: List<&2, LayK>) -> LayMach:
  match w:
    case C.CADT{+k, xs, _}:
      lay_adt_word(is_word_adt(k), bk, k, xs, seen, ks)
    case _:
      LMRun{LSRet{lay_box()}, ks}

def lay_step(+bk: C.CBook, st: LaySt, ks: List<&2, LayK>) -> LayMach:
  match st:
    case LSOf{ty, seen}:
      w = sub_tm(term_wnf(bk, ty, False{}, 910000))
      lay_wnf(w, bk, seen, ks)
    case LSCtrs{cs, +adt_xs, acc_arms, seen}:
      match cs:
        case Nil{}:
          LMRun{LSRet{lay_cap_wide(lay_pack(rev_arms(acc_arms, Nil{})))}, ks}
        case Con{c, rest}:
          C.CCtrInfo{+ck, cn, cT, cf} = c
          fs = ctr_doms(bk, C.CCtrInfo{ck, cn, cT, cf}, Some{adt_xs}, 915000)
          LMRun{LSFlds{ck, fs, Nil{}, rest, adt_xs, acc_arms, seen}, ks}
    case LSFlds{ck, fs, acc_ls, rem_cs, adt_xs, acc_arms, +seen}:
      match fs:
        case Nil{}:
          arm : ArmLay = ArmLay{ck, rev_lays(acc_ls, Nil{})}
          LMRun{LSCtrs{rem_cs, adt_xs, Con{arm, acc_arms}, seen}, ks}
        case Con{f, fr}:
          LMRun{LSOf{f, seen}, Con{LKField{ck, fr, acc_ls, rem_cs, adt_xs, acc_arms, seen}, ks}}
    case LSRet{l}:
      match ks:
        case Nil{}:
          LMDone{l}
        case Con{LKField{ck, fr, acc_ls, rem_cs, adt_xs, acc_arms, seen}, kr}:
          LMRun{LSFlds{ck, fr, Con{l, acc_ls}, rem_cs, adt_xs, acc_arms, seen}, kr}

def lay_loop(fuel: Nat, +bk: C.CBook, mach: LayMach) -> Lay:
  match fuel mach:
    case _ LMDone{l}:
      l
    case 0n _:
      lay_box()
    case 1n+f LMRun{st, ks}:
      lay_loop(f, bk, lay_step(bk, st, ks))

def lay_of(bk: C.CBook, A: C.CTerm) -> Lay:
  lay_loop(50000n, bk, LMRun{LSOf{A, C.nm_emp(Unit)}, Nil{}})

def lay_el_tld(+bk: C.CBook, mt: Maybe<&2, C.CTLD>, fallback: C.CTerm) -> Lay:
  match mt:
    case Some{C.CADTDecl{_, _, _, Con{C.CCtrInfo{_, _, cT, _}, _}, _}}:
      ret = tele_ret(tele_unbind(bk, cT, 912000))
      lay_of(bk, ret)
    case _:
      lay_of(bk, fallback)

def lay_el_wnf(+bk: C.CBook, w: C.CTerm) -> Lay:
  C.CBook{tlds, _, _, _} = bk
  match w:
    case C.CADT{+k, xs, r}:
      lay_el_tld(bk, C.nm_get(C.CTLD, tlds, k), C.CADT{k, xs, r})
    case _:
      lay_box()

def lay_el(+bk: C.CBook, A: C.CTerm) -> Lay:
  w = sub_tm(term_wnf(bk, A, False{}, 910000))
  lay_el_wnf(bk, w)

def lay_list_of(+bk: C.CBook, ts: List<&2, C.CTerm>, acc: List<&2, Lay>) -> List<&2, Lay>:
  match ts:
    case Nil{}:
      rev_lays(acc, Nil{})
    case Con{t, rest}:
      lay_list_of(bk, rest, Con{lay_of(bk, t), acc})

type PadKsSt is Data:
  PKCont{ks: List<&2, WKind>}
  PKDone{ks: List<&2, WKind>}

def pad_ks_step(need: Bool, ks: List<&2, WKind>) -> PadKsSt:
  match need:
    case True{}:
      PKCont{app_kinds(ks, Con{KW32{}, Nil{}})}
    case False{}:
      PKDone{ks}

def pad_pow2_ks(fuel: Nat, st: PadKsSt) -> List<&2, WKind>:
  match fuel st:
    case _ PKDone{ks}:
      ks
    case 0n PKCont{ks}:
      ks
    case 1n+f PKCont{+ks}:
      +n = len_kinds(ks)
      need = Bool.and(U32.is_gt(n, 247), U32.is_ne(U32.and(n, U32.sub(n, 1)), 0))
      pad_pow2_ks(f, pad_ks_step(need, ks))

def lay_node_fs(bk: C.CBook, mc: Maybe<&2, C.CCtrInfo>) -> List<&2, C.CTerm>:
  match mc:
    case None{}:
      Nil{}
    case Some{c}:
      ctr_doms(bk, c, None{}, 910000)

def lay_node_pad(l: Lay) -> Lay:
  match l:
    case LPack{ks, arms}:
      LPack{pad_pow2_ks(512n, PKCont{ks}), arms}
    case other:
      other

def lay_node(+bk: C.CBook, +k: List<&2, U32>) -> Lay:
  C.CBook{_, ctrs, _, _} = bk
  fs = lay_node_fs(bk, C.nm_get(C.CCtrInfo, ctrs, k))
  flays = lay_list_of(bk, fs, Nil{})
  lay_node_pad(lay_pack(Con{ArmLay{k, flays}, Nil{}}))

def lay_holds_box_last_go(ks: List<&2, WKind>, +idx: U32, last: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match ks:
    case Nil{}:
      last
    case Con{KBox{}, rest}:
      lay_holds_box_last_go(rest, U32.add(idx, 1), Some{idx})
    case Con{_, rest}:
      lay_holds_box_last_go(rest, U32.add(idx, 1), last)

def lay_field_holds_if(hit: Bool, l: Lay, idx: U32, last: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      lay_holds_box_last_go(lay_ks(l), idx, last)
    case False{}:
      last

def lay_field_holds_check(has_b: Bool, bk: C.CBook, t: C.CTerm, fam: List<&2, U32>, l: Lay, idx: U32, last: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match has_b:
    case True{}:
      lay_field_holds_if(ty_holds_fam(bk, t, fam), l, idx, last)
    case False{}:
      last

def lay_field_holds(+bk: C.CBook, +fam: List<&2, U32>, ts: List<&2, C.CTerm>, ls: List<&2, Lay>, +idx: U32, last: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match ts ls:
    case Con{t, tr} Con{+l, lr}:
      +w = len_kinds(lay_ks(l))
      lay_field_holds(bk, fam, tr, lr, U32.add(idx, w), lay_field_holds_check(lay_has_box(l), bk, t, fam, l, idx, last))
    case _ _:
      last

def lay_spine_res(m: Maybe<&2, U32>, n: U32) -> U32:
  match m:
    case None{}:
      0
    case Some{at}:
      U32.sub(U32.sub(n, 1), at)

def lay_spine(+bk: C.CBook, c: C.CCtrInfo, fam: List<&2, U32>, node: Lay) -> U32:
  match node:
    case LPack{ks, Con{ArmLay{_, flays}, Nil{}}}:
      n = len_kinds(ks)
      fs = ctr_doms(bk, c, None{}, 910000)
      lay_spine_res(lay_field_holds(bk, fam, fs, flays, 0, None{}), n)
    case _:
      0

# ---- FunInfo & Arity Raising ----

type FunInfo is Data:
  FunInfo{n: U32, h: Maybe<&2, C.CTerm>, live: List<&2, Dom>, lays: List<&2, Lay>, ret: Lay}

def ctr_arity_got(mc: Maybe<&2, C.CCtrInfo>) -> U32:
  match mc:
    case Some{C.CCtrInfo{_, n, _, _}}:
      n
    case None{}:
      0

def ctr_arity_of(ctrs: C.NameMap<C.CCtrInfo>, k: List<&2, U32>) -> U32:
  ctr_arity_got(C.nm_get(C.CCtrInfo, ctrs, k))

def def_raise_go(fuel: Nat, +bk: C.CBook, t: C.CTerm, +left: U32) -> U32:
  match fuel bk t:
    case 0n _ _:
      0
    case 1n+f _ C.CAnn{x, _}:
      def_raise_go(f, bk, x, left)
    case 1n+f _ C.CVar{_, _, _, Some{rv}}:
      def_raise_go(f, bk, rv, left)
    case 1n+f _ C.CLam{_, _, _, body}:
      next_l = pick_u32(U32.is_gt(left, 0), U32.sub(left, 1), 0)
      add_one = pick_u32(U32.is_gt(left, 0), 0, 1)
      U32.add(add_one, def_raise_go(f, bk, body, next_l))
    case Succ{+f} C.CBook{_, ctrs, _, _} C.CMat{ck, h, m}:
      +cn = ctr_arity_of(ctrs, ck)
      lh = pick_u32(U32.is_gt(left, 0), U32.add(U32.sub(left, 1), cn), cn)
      u32_min(def_raise_go(f, bk, h, lh), def_raise_go(f, bk, m, left))
    case 1n+f _ C.CEfq{}:
      100000
    case 1n+f _ _:
      0

def mk_boxes_go(fuel: Nat, acc: List<&2, Lay>) -> List<&2, Lay>:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      mk_boxes_go(f, Con{lay_box(), acc})

def mk_boxes(n: U32) -> List<&2, Lay>:
  mk_boxes_go(U32.to_nat(n), Nil{})

def box_if_gt1(gt1: Bool, l: Lay) -> Lay:
  match gt1:
    case True{}:
      lay_box()
    case False{}:
      l

def box_wide_lays(ls: List<&2, Lay>, acc: List<&2, Lay>) -> List<&2, Lay>:
  match ls:
    case Nil{}:
      rev_lays(acc, Nil{})
    case Con{+l, rest}:
      box_wide_lays(rest, Con{box_if_gt1(U32.is_gt(len_kinds(lay_ks(l)), 1), l), acc})

def pick_wide_lays(wide: Bool, ls: List<&2, Lay>) -> List<&2, Lay>:
  match wide:
    case True{}:
      box_wide_lays(ls, Nil{})
    case False{}:
      ls

def fix_empty_ret(ks: List<&2, WKind>, ret0: Lay) -> Lay:
  match ks:
    case Nil{}:
      lay_box()
    case _:
      ret0

def fun_extra(bk: C.CBook, mv: Maybe<&2, C.CTerm>, +dn: U32, +dl: U32) -> U32:
  match mv:
    case None{}:
      0
    case Some{h}:
      rem = pick_u32(U32.is_gt(dl, dn), U32.sub(dl, dn), 0)
      u32_min(def_raise_go(256n, bk, h, dn), rem)

def fun_of_def_mf(mf: Maybe<&2, List<&2, List<&2, U32>>>, +bk: C.CBook, +n: U32, +T: C.CTerm, mv: Maybe<&2, C.CTerm>, +live: List<&2, Dom>) -> FunInfo:
  match mf:
    case Some{_}:
      FunInfo{n, mv, live, mk_boxes(U32.add(len_doms(live), 1)), lay_box()}
    case None{}:
      +lays0 = lay_list_of(bk, doms_types(live, Nil{}), Nil{})
      wide = U32.is_gt(len_kinds(flatten_lays_ks(lays0, Nil{})), 247)
      lays = pick_wide_lays(wide, lays0)
      rt = sub_tm(tele_fill(bk, T, mk_dummies(n), 905000))
      +ret0 = lay_of(bk, rt)
      FunInfo{n, mv, live, lays, fix_empty_ret(lay_ks(ret0), ret0)}

def fun_of_def(+bk: C.CBook, +dn: U32, +T: C.CTerm, +mv: Maybe<&2, C.CTerm>, mf: Maybe<&2, List<&2, List<&2, U32>>>) -> FunInfo:
  +doms = tele_doms(tele_unbind(bk, T, 900000))
  +dl = len_doms(doms)
  extra = fun_extra(bk, mv, dn, dl)
  +n = U32.add(dn, extra)
  live = filter_live_doms(take_doms(doms, n), Nil{})
  fun_of_def_mf(mf, bk, n, T, mv, live)

def fun_of_tld(bk: C.CBook, mt: Maybe<&2, C.CTLD>) -> FunInfo:
  match mt:
    case Some{C.CDefDecl{dn, _, T, mv, _, _, mf, _, _}}:
      fun_of_def(bk, dn, T, mv, mf)
    case _:
      FunInfo{0, None{}, Nil{}, Con{lay_box(), Con{lay_box(), Nil{}}}, lay_box()}

def fun_of(+bk: C.CBook, k: List<&2, U32>) -> FunInfo:
  C.CBook{tlds, _, _, _} = bk
  fun_of_tld(bk, C.nm_get(C.CTLD, tlds, k))

# ---- Pure main -> IO(Unit) Show Synthesis ----

def io_check_if(eq: Bool, res: C.CTerm) -> Maybe<&2, C.CTerm>:
  match eq:
    case True{}:
      Some{res}
    case False{}:
      None{}

def io_check_res(w: C.CTerm) -> Maybe<&2, C.CTerm>:
  match w:
    case C.CApp{C.CRef{k, _}, res}:
      io_check_if(C.u32_list_eq(k, C.str_to_bytes("IO")), res)
    case _:
      None{}

def io_check_main(bk: C.CBook, mt: Maybe<&2, C.CTLD>) -> Maybe<&2, C.CTerm>:
  match mt:
    case Some{C.CDefDecl{_, _, T, _, _, _, _, _, _}}:
      w = sub_tm(term_wnf(bk, T, True{}, 900000))
      io_check_res(w)
    case _:
      None{}

def io_check_io(+bk: C.CBook, mio: Maybe<&2, C.CTLD>) -> Maybe<&2, C.CTerm>:
  C.CBook{tlds, _, _, _} = bk
  match mio:
    case Some{C.CDefDecl{_, _, _, _, True{}, _, _, _, _}}:
      io_check_main(bk, C.nm_get(C.CTLD, tlds, C.str_to_bytes("main")))
    case _:
      None{}

def io_type(+bk: C.CBook) -> Maybe<&2, C.CTerm>:
  C.CBook{tlds, _, _, _} = bk
  io_check_io(bk, C.nm_get(C.CTLD, tlds, C.str_to_bytes("IO")))

def is_qmany(w: C.CTerm) -> Bool:
  match w:
    case C.CQua{A.QMany{}}:
      True{}
    case _:
      False{}

def is_data_kind(bk: C.CBook, w: C.CTerm) -> Bool:
  match w:
    case C.CTyp{g}:
      gw = sub_tm(term_wnf(bk, g, False{}, 907000))
      is_qmany(gw)
    case _:
      False{}

def is_data_adt(+bk: C.CBook, mt: Maybe<&2, C.CTLD>, xs: List<&2, C.CTerm>) -> Bool:
  match mt:
    case Some{C.CADTDecl{_, _, T, _, _}}:
      kind = sub_tm(tele_fill(bk, T, xs, 905000))
      kw = sub_tm(term_wnf(bk, kind, False{}, 906000))
      is_data_kind(bk, kw)
    case _:
      False{}

def is_data_wnf(+bk: C.CBook, w: C.CTerm) -> Bool:
  C.CBook{tlds, _, _, _} = bk
  match w:
    case C.CEql{_, _, _}:
      True{}
    case C.CQnt{}:
      True{}
    case C.CRef{k, _}:
      C.u32_list_eq(k, C.str_to_bytes("Chan"))
    case C.CApp{C.CRef{k, _}, _}:
      C.u32_list_eq(k, C.str_to_bytes("Chan"))
    case C.CADT{k, xs, _}:
      is_data_adt(bk, C.nm_get(C.CTLD, tlds, k), xs)
    case _:
      False{}

def is_data_type(+bk: C.CBook, ty: C.CTerm) -> Bool:
  w = sub_tm(term_wnf(bk, ty, False{}, 900000))
  is_data_wnf(bk, w)

type ShowRes is Data:
  ShowOk{bk: C.CBook}
  ShowErr{msg: String}

def mk_app1(f: C.CTerm, x: C.CTerm) -> C.CTerm:
  C.CApp{f, x}

def mk_app2(f: C.CTerm, x: C.CTerm, y: C.CTerm) -> C.CTerm:
  C.CApp{C.CApp{f, x}, y}

def mk_app3(f: C.CTerm, x: C.CTerm, y: C.CTerm, z: C.CTerm) -> C.CTerm:
  C.CApp{C.CApp{C.CApp{f, x}, y}, z}

def mk_app4(f: C.CTerm, a: C.CTerm, b: C.CTerm, c: C.CTerm, d: C.CTerm) -> C.CTerm:
  C.CApp{C.CApp{C.CApp{C.CApp{f, a}, b}, c}, d}

def mk_ref(s: String) -> C.CTerm:
  C.CRef{C.str_to_bytes(s), False{}}

def mk_unit_ty() -> C.CTerm:
  C.CADT{C.str_to_bytes("Unit"), Nil{}, Nil{}}

def mk_str_ty() -> C.CTerm:
  C.CADT{C.str_to_bytes("String"), Nil{}, Nil{}}

def mk_io_unit() -> C.CTerm:
  mk_app1(mk_ref("IO"), mk_unit_ty())

def mk_io_write(s: C.CTerm) -> C.CTerm:
  mk_app1(mk_ref("IO.write"), s)

def mk_str_app(a: C.CTerm, b: C.CTerm) -> C.CTerm:
  mk_app2(mk_ref("String.append"), a, b)

def mk_io_seq(a: C.CTerm, b: C.CTerm, frs: U32) -> C.CTerm:
  lam : C.CTerm = C.CLam{C.str_to_bytes("_"), frs, A.QLone{}, b}
  mk_app4(mk_ref("IO.bind"), mk_unit_ty(), mk_unit_ty(), a, lam)

def mk_io_seq_list(acts: List<&2, C.CTerm>, +frs: U32) -> C.CTerm:
  match acts:
    case Nil{}:
      mk_io_write(C.CLitStr{Nil{}})
    case Con{a, Nil{}}:
      a
    case Con{a, rest}:
      mk_io_seq(a, mk_io_seq_list(rest, U32.add(frs, 1)), frs)

type ShowEnv is Data:
  ShowEnv{bk: C.CBook, defs: C.NameMap<List<&2, U32>>, count: U32, frs: U32, pre: List<&2, U32>}

def bk_tlds(bk: C.CBook) -> C.NameMap<C.CTLD>:
  match bk:
    case C.CBook{tlds, _, _, _}:
      tlds

def bk_ctrs(bk: C.CBook) -> C.NameMap<C.CCtrInfo>:
  match bk:
    case C.CBook{_, ctrs, _, _}:
      ctrs

def se_bk(e: ShowEnv) -> C.CBook:
  match e:
    case ShowEnv{bk, _, _, _, _}:
      bk

def se_defs(e: ShowEnv) -> C.NameMap<List<&2, U32>>:
  match e:
    case ShowEnv{_, d, _, _, _}:
      d

def se_frs(e: ShowEnv) -> U32:
  match e:
    case ShowEnv{_, _, _, frs, _}:
      frs

def word_show_adt(is_u: Bool, is_f: Bool, is_n: Bool, is_c: Bool, is_s: Bool, x: C.CTerm) -> Maybe<&2, C.CTerm>:
  match is_u is_f is_n is_c is_s:
    case True{} _ _ _ _:
      Some{mk_app1(mk_ref("U32.show"), x)}
    case False{} True{} _ _ _:
      Some{mk_app1(mk_ref("F32.show.dot"), mk_app1(mk_ref("F32.show"), x))}
    case False{} False{} True{} _ _:
      Some{mk_str_app(mk_app1(mk_ref("Nat.show"), x), C.CLitStr{C.str_to_bytes("n")})}
    case False{} False{} False{} True{} _:
      q = mk_app2(mk_ref("Char.quote"), C.CLitU32{39}, x)
      Some{mk_str_app(C.CLitStr{Con{39, Nil{}}}, mk_str_app(q, C.CLitStr{Con{39, Nil{}}}))}
    case False{} False{} False{} False{} True{}:
      Some{mk_app1(mk_ref("String.quote"), x)}
    case _ _ _ _ _:
      None{}

def word_show_wnf(w: C.CTerm, x: C.CTerm) -> Maybe<&2, C.CTerm>:
  match w:
    case C.CEql{_, _, _}:
      Some{C.CLitStr{C.str_to_bytes("{==}")}}
    case C.CADT{+k, _, _}:
      word_show_adt(
        C.u32_list_eq(k, C.str_to_bytes("U32")),
        C.u32_list_eq(k, C.str_to_bytes("F32")),
        C.u32_list_eq(k, C.str_to_bytes("Nat")),
        C.u32_list_eq(k, C.str_to_bytes("Char")),
        C.u32_list_eq(k, C.str_to_bytes("String")),
        x
      )
    case _:
      None{}

def word_show_expr(bk: C.CBook, ty: C.CTerm, x: C.CTerm) -> Maybe<&2, C.CTerm>:
  w = sub_tm(term_wnf(bk, ty, False{}, 900000))
  word_show_wnf(w, x)

def show_add_def(bk: C.CBook, +nm: List<&2, U32>, n: U32, T: C.CTerm, v: C.CTerm) -> C.CBook:
  C.CBook{tlds, ctrs, order, olen} = bk
  decl : C.CTLD = C.CDefDecl{n, 0, T, Some{v}, False{}, False{}, None{}, Nil{}, False{}}
  C.CBook{C.nm_set(C.CTLD, tlds, nm, decl), ctrs, Con{nm, order}, U32.add(olen, 1)}

type ShowTask is Data:
  STDef{ty: C.CTerm, open_b: U32}
  STPiece{ty: C.CTerm, open_b: U32, x: C.CTerm}
  STArm{ck: List<&2, U32>, flds: List<&2, Dom>, b: U32, open_b: U32}
  STArmFlds{flds: List<&2, Dom>, idx: U32, b: U32, open_b: U32, acc: List<&2, C.CTerm>}
  STMat{ctrs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, open_b: U32}

type ShowK is Data:
  SKPieceCall{x: C.CTerm}
  SKArmField{rest: List<&2, Dom>, idx: U32, b: U32, open_b: U32, acc: List<&2, C.CTerm>}
  SKArmClose{fids: List<&2, U32>, close_s: List<&2, U32>}
  SKMatArm{ck: List<&2, U32>, rest: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, open_b: U32}
  SKMatCons{ck: List<&2, U32>, h: C.CTerm}
  SKDefBody{nm: List<&2, U32>, fn_T: C.CTerm}
  SKArrElem{nm: List<&2, U32>, fn_T: C.CTerm, E: C.CTerm, elem_nm: List<&2, U32>, s_id: U32, y_id: U32}
  SKArrList{nm: List<&2, U32>, fn_T: C.CTerm, E: C.CTerm}
  SKTopMain{main_ref: C.CTerm}

type ShowMach is Data:
  SHRun{st: ShowTask, ks: List<&2, ShowK>, env: ShowEnv}
  SHRet{t: C.CTerm, ks: List<&2, ShowK>, env: ShowEnv}
  SHRetNm{nm: List<&2, U32>, ks: List<&2, ShowK>, env: ShowEnv}
  SHDone{res: ShowRes}

def ctr_bracket(+ck: List<&2, U32>) -> U32:
  is_tup = C.u32_list_eq(ck, C.str_to_bytes("Tuple"))
  is_lst = Bool.or(C.u32_list_eq(ck, C.str_to_bytes("Con")), C.u32_list_eq(ck, C.str_to_bytes("Nil")))
  pick_u32(is_tup, 40, pick_u32(is_lst, 91, 123))

def close_bracket(+b: U32) -> U32:
  pick_u32(U32.is_eq(b, 40), 41, pick_u32(U32.is_eq(b, 91), 93, 125))

def wrap_flds_lams(fids: List<&2, U32>, body: C.CTerm) -> C.CTerm:
  match fids:
    case Nil{}:
      body
    case Con{i, rest}:
      C.CLam{C.str_to_bytes("v"), i, A.QLone{}, wrap_flds_lams(rest, body)}

def dom_ids(ds: List<&2, Dom>, acc: List<&2, U32>) -> List<&2, U32>:
  match ds:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{Dom{_, _, i, _}, rest}:
      dom_ids(rest, Con{i, acc})

def all_doms_live_go(ds: List<&2, Dom>, ok: Bool) -> Bool:
  match ds ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{Dom{q, _, _, _}, rest} True{}:
      all_doms_live_go(rest, dom_live_q(q))

def all_doms_live(ds: List<&2, Dom>) -> Bool:
  all_doms_live_go(ds, True{})

def rename_doms_fresh(ds: List<&2, Dom>, +frs: U32, +env: C.IntTrie<C.CTerm>, acc: List<&2, Dom>) -> List<&2, Dom>:
  match ds:
    case Nil{}:
      rev_doms(acc, Nil{})
    case Con{Dom{q, +k, oi, ty}, rest}:
      +_tmp6 = term_subst(ty, env, frs)
      ty2 = sub_tm(_tmp6)
      +ni = sub_frs(_tmp6)
      env2 = C.it_set(C.CTerm, env, oi, C.CVar{k, ni, False{}, None{}})
      rename_doms_fresh(rest, U32.add(ni, 1), env2, Con{Dom{q, k, ni, ty2}, acc})

def sh_piece_got(mw: Maybe<&2, C.CTerm>, ty: C.CTerm, open_b: U32, x: C.CTerm, ks: List<&2, ShowK>, env: ShowEnv) -> ShowMach:
  match mw:
    case Some{s_expr}:
      SHRet{mk_io_write(s_expr), ks, env}
    case None{}:
      SHRun{STDef{ty, open_b}, Con{SKPieceCall{x}, ks}, env}

def sh_arr_data(is_d: Bool, +nm: List<&2, U32>, fn_T: C.CTerm, +E: C.CTerm, +frs: U32, ks: List<&2, ShowK>, env2: ShowEnv) -> ShowMach:
  match is_d:
    case True{}:
      elem_nm = C.rev_u32_app(nm, C.str_to_bytes("e"))
      s_id = U32.add(frs, 1)
      +y_id = U32.add(frs, 2)
      SHRun{STPiece{E, 0, C.CVar{C.str_to_bytes("y"), y_id, False{}, None{}}}, Con{SKArrElem{nm, fn_T, E, elem_nm, s_id, y_id}, ks}, env2}
    case False{}:
      list_ty : C.CTerm = C.CADT{C.str_to_bytes("List"), Con{C.CQua{A.QLone{}}, Con{E, Nil{}}}, Nil{}}
      SHRun{STDef{list_ty, 0}, Con{SKArrList{nm, fn_T, E}, ks}, env2}

def sh_adt_tld(mt: Maybe<&2, C.CTLD>, axs: List<&2, C.CTerm>, open_b: U32, nm: List<&2, U32>, fn_T: C.CTerm, ks: List<&2, ShowK>, env2: ShowEnv) -> ShowMach:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      SHRun{STMat{ctrs, axs, open_b}, Con{SKDefBody{nm, fn_T}, ks}, env2}
    case _:
      SHDone{ShowErr{"main's type cannot be printed"}}

def sh_adt_kind(is_arr: Bool, is_ioop: Bool, +bk: C.CBook, ak: List<&2, U32>, axs: List<&2, C.CTerm>, open_b: U32, nm: List<&2, U32>, fn_T: C.CTerm, frs: U32, ks: List<&2, ShowK>, env2: ShowEnv) -> ShowMach:
  match is_arr is_ioop bk axs:
    case True{} _ _ Con{+E, Nil{}}:
      sh_arr_data(is_data_type(bk, E), nm, fn_T, E, frs, ks, env2)
    case True{} _ _ _:
      SHDone{ShowErr{"main's Array type missing element"}}
    case False{} True{} _ _:
      SHDone{ShowErr{"main's type IO.OP cannot be printed"}}
    case False{} False{} C.CBook{tlds, _, _, _} _:
      sh_adt_tld(C.nm_get(C.CTLD, tlds, ak), axs, open_b, nm, fn_T, ks, env2)

def sh_def_wnf(w: C.CTerm, bk: C.CBook, open_b: U32, nm: List<&2, U32>, fn_T: C.CTerm, frs: U32, ks: List<&2, ShowK>, env2: ShowEnv) -> ShowMach:
  match w:
    case C.CADT{+ak, axs, _}:
      sh_adt_kind(C.u32_list_eq(ak, C.str_to_bytes("Array")), C.u32_list_eq(ak, C.str_to_bytes("IO.OP")), bk, ak, axs, open_b, nm, fn_T, frs, ks, env2)
    case _:
      SHDone{ShowErr{"main's type cannot be printed"}}

def sh_def_got(got: Maybe<&2, List<&2, U32>>, +ty: C.CTerm, +open_b: U32, key: List<&2, U32>, ks: List<&2, ShowK>, +env: ShowEnv) -> ShowMach:
  match got:
    case Some{nm}:
      SHRetNm{nm, ks, env}
    case None{}:
      ShowEnv{+bk, defs, +cnt, +frs, +pre} = env
      +nm = C.rev_u32_app(pre, C.str_to_bytes(C.u32_show(cnt)))
      +fn_T : C.CTerm = C.CAll{A.QLone{}, C.str_to_bytes("x"), 0, ty, mk_io_unit()}
      defs2 = C.nm_set(List<&2, U32>, defs, key, nm)
      bk2 = show_add_def(bk, nm, 1, fn_T, C.CEfq{})
      env2 : ShowEnv = ShowEnv{bk2, defs2, U32.add(cnt, 1), U32.add(frs, 4), pre}
      w = sub_tm(term_wnf(bk, ty, False{}, frs))
      sh_def_wnf(w, bk, open_b, nm, fn_T, frs, ks, env2)

def sh_mat_live(ok: Bool, +ck: List<&2, U32>, flds0: List<&2, Dom>, rest: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, +open_b: U32, ks: List<&2, ShowK>, env: ShowEnv) -> ShowMach:
  match ok:
    case False{}:
      SHDone{ShowErr{"main's type cannot be printed (erased field)"}}
    case True{}:
      ShowEnv{bk, defs, cnt, +frs, pre} = env
      flds = rename_doms_fresh(flds0, U32.add(frs, 1), C.ITEmp{}, Nil{})
      b = ctr_bracket(ck)
      env2 : ShowEnv = ShowEnv{bk, defs, cnt, U32.add(frs, 64), pre}
      SHRun{STArm{ck, flds, b, open_b}, Con{SKMatArm{ck, rest, adt_xs, open_b}, ks}, env2}

def sh_open_acts(is_brace: Bool, same_b: Bool, ck: List<&2, U32>, +b: U32) -> List<&2, C.CTerm>:
  match is_brace same_b:
    case True{} _:
      Con{mk_io_write(C.CLitStr{C.rev_u32_app(name_key(ck), Con{123, Nil{}})}), Nil{}}
    case False{} True{}:
      Nil{}
    case False{} False{}:
      Con{mk_io_write(C.CLitStr{Con{b, Nil{}}}), Nil{}}

def sh_close_s(need: Bool, b: U32) -> List<&2, U32>:
  match need:
    case True{}:
      Con{close_bracket(b), Nil{}}
    case False{}:
      Nil{}

def sh_sep_push(need: Bool, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match need:
    case True{}:
      Con{mk_io_write(C.CLitStr{C.str_to_bytes(", ")}), acc}
    case False{}:
      acc

def sh_close_seq(close_s: List<&2, U32>, t: C.CTerm, frs: U32) -> C.CTerm:
  match close_s:
    case Nil{}:
      t
    case _:
      mk_io_seq(t, mk_io_write(C.CLitStr{close_s}), frs)

def show_step(mach: ShowMach) -> ShowMach:
  match mach:
    case SHDone{r}:
      SHDone{r}
    case SHRun{st, ks, env}:
      match st:
        case STPiece{+ty, open_b, +x}:
          +env2 = env
          sh_piece_got(word_show_expr(se_bk(env2), ty, x), ty, open_b, x, ks, env2)
        case STDef{+ty, +open_b}:
          +env2 = env
          +key : List<&2, U32> = Con{open_b, term_key(ty)}
          sh_def_got(C.nm_get(List<&2, U32>, se_defs(env2), key), ty, open_b, key, ks, env2)
        case STMat{ctrs, +adt_xs, open_b}:
          match ctrs:
            case Nil{}:
              SHRet{C.CEfq{}, ks, env}
            case Con{c, rest}:
              C.CCtrInfo{+ck, cn, cT, cf} = c
              +env2 = env
              +flds0 = ctr_tail(se_bk(env2), C.CCtrInfo{ck, cn, cT, cf}, Some{adt_xs}, se_frs(env2))
              sh_mat_live(all_doms_live(flds0), ck, flds0, rest, adt_xs, open_b, ks, env2)
        case STArm{ck, +flds, +b, +open_b}:
          fids = dom_ids(flds, Nil{})
          open_acts = sh_open_acts(U32.is_eq(b, 123), U32.is_eq(open_b, b), ck, b)
          close_s = sh_close_s(Bool.or(U32.is_eq(b, 123), U32.is_ne(open_b, b)), b)
          SHRun{STArmFlds{flds, 0, b, open_b, open_acts}, Con{SKArmClose{fids, close_s}, ks}, env}
        case STArmFlds{flds, +idx, +b, +open_b, acc}:
          match flds:
            case Nil{}:
              ShowEnv{bk, defs, cnt, +frs, pre} = env
              SHRet{mk_io_seq_list(C.rev_cterms(acc, Nil{}), frs), ks, ShowEnv{bk, defs, cnt, U32.add(frs, 32), pre}}
            case Con{Dom{_, k, i, ty}, rest}:
              +is_l = U32.is_eq(b, 91)
              need_sep = Bool.or(Bool.and(is_l, Bool.and(U32.is_eq(idx, 0), U32.is_eq(open_b, 91))), Bool.and(Bool.not(is_l), U32.is_gt(idx, 0)))
              acc2 = sh_sep_push(need_sep, acc)
              child_open = pick_u32(Bool.and(U32.is_eq(idx, 1), U32.is_ne(b, 123)), b, 0)
              SHRun{STPiece{ty, child_open, C.CVar{k, i, False{}, None{}}}, Con{SKArmField{rest, U32.add(idx, 1), b, open_b, acc2}, ks}, env}
    case SHRetNm{nm, ks, env}:
      match ks:
        case Con{SKPieceCall{x}, kr}:
          SHRet{mk_app1(C.CRef{nm, False{}}, x), kr, env}
        case Con{SKArrList{+fn_nm, fn_T, E}, kr}:
          ShowEnv{bk, defs, cnt, +frs, pre} = env
          +x_id = U32.add(frs, 1)
          arr_to_l = mk_app2(mk_ref("Array.to_list"), E, C.CVar{C.str_to_bytes("x"), x_id, False{}, None{}})
          body : C.CTerm = C.CLam{C.str_to_bytes("x"), x_id, A.QLone{}, mk_app1(C.CRef{nm, False{}}, arr_to_l)}
          bk2 = show_add_def(bk, fn_nm, 1, fn_T, body)
          SHRetNm{fn_nm, kr, ShowEnv{bk2, defs, cnt, U32.add(frs, 4), pre}}
        case _:
          SHDone{ShowErr{"internal show error"}}
    case SHRet{t, ks, env}:
      match ks:
        case Nil{}:
          ShowEnv{bk, _, _, _, _} = env
          SHDone{ShowOk{bk}}
        case Con{SKArmField{rest, idx, b, open_b, acc}, kr}:
          SHRun{STArmFlds{rest, idx, b, open_b, Con{t, acc}}, kr, env}
        case Con{SKArmClose{fids, close_s}, kr}:
          ShowEnv{bk, defs, cnt, +frs, pre} = env
          SHRet{wrap_flds_lams(fids, sh_close_seq(close_s, t, frs)), kr, ShowEnv{bk, defs, cnt, U32.add(frs, 2), pre}}
        case Con{SKMatArm{ck, rest, adt_xs, open_b}, kr}:
          SHRun{STMat{rest, adt_xs, open_b}, Con{SKMatCons{ck, t}, kr}, env}
        case Con{SKMatCons{ck, h}, kr}:
          SHRet{C.CMat{ck, h, t}, kr, env}
        case Con{SKDefBody{+nm, fn_T}, kr}:
          ShowEnv{bk, defs, cnt, frs, pre} = env
          bk2 = show_add_def(bk, nm, 1, fn_T, t)
          SHRetNm{nm, kr, ShowEnv{bk2, defs, cnt, frs, pre}}
        case Con{SKArrElem{+nm, fn_T, +E, +elem_nm, +s_id, +y_id}, kr}:
          ShowEnv{bk, defs, cnt, +frs, pre} = env
          elem_T : C.CTerm = C.CAll{A.QLone{}, C.str_to_bytes("s"), 0, mk_str_ty(), C.CAll{A.QLone{}, C.str_to_bytes("y"), 1, E, mk_io_unit()}}
          elem_b : C.CTerm = C.CLam{C.str_to_bytes("s"), s_id, A.QLone{}, C.CLam{C.str_to_bytes("y"), y_id, A.QLone{}, mk_io_seq(mk_io_write(C.CVar{C.str_to_bytes("s"), s_id, False{}, None{}}), t, frs)}}
          bk2 = show_add_def(bk, elem_nm, 2, elem_T, elem_b)
          +x_id = U32.add(frs, 2)
          fn_b : C.CTerm = C.CLam{C.str_to_bytes("x"), x_id, A.QLone{}, mk_app3(mk_ref("Array.write"), E, C.CRef{elem_nm, False{}}, C.CVar{C.str_to_bytes("x"), x_id, False{}, None{}})}
          bk3 = show_add_def(bk2, nm, 1, fn_T, fn_b)
          SHRetNm{nm, kr, ShowEnv{bk3, defs, cnt, U32.add(frs, 5), pre}}
        case Con{SKTopMain{_}, _}:
          ShowEnv{bk, _, _, frs, _} = env
          main_b = mk_io_seq(t, mk_io_write(C.CLitStr{Con{10, Nil{}}}), frs)
          bk2 = show_add_def(bk, C.str_to_bytes("main"), 0, mk_io_unit(), main_b)
          SHDone{ShowOk{bk2}}
        case _:
          SHDone{ShowErr{"internal show ret error"}}

def show_loop(fuel: Nat, mach: ShowMach) -> ShowRes:
  match fuel mach:
    case _ SHDone{r}:
      r
    case 0n _:
      ShowErr{"show synthesis out of fuel"}
    case 1n+f m:
      show_loop(f, show_step(m))

type PreSt is Data:
  PreCont{pre: List<&2, U32>}
  PreDone{pre: List<&2, U32>}

def pre_step(has: Bool, pre: List<&2, U32>) -> PreSt:
  match has:
    case True{}:
      PreCont{C.rev_u32_app(pre, Con{95, Nil{}})}
    case False{}:
      PreDone{pre}

def fresh_show_pre_loop(fuel: Nat, +tlds: C.NameMap<C.CTLD>, st: PreSt) -> List<&2, U32>:
  match fuel st:
    case _ PreDone{p}:
      p
    case 0n PreCont{p}:
      p
    case 1n+f PreCont{+p}:
      fresh_show_pre_loop(f, tlds, pre_step(C.nm_has(C.CTLD, tlds, C.rev_u32_app(p, C.str_to_bytes("main"))), p))

def mp_check_io(mio: Maybe<&2, C.CTerm>, +bk: C.CBook, main_tld: C.CTLD) -> ShowRes:
  match mio bk main_tld:
    case Some{_} _ _:
      ShowOk{bk}
    case None{} C.CBook{+tlds, ctrs, order, olen} C.CDefDecl{dn, dx, +main_T, mv, ib, iu, mf, ns, il}:
      +pre = fresh_show_pre_loop(64n, tlds, PreCont{C.str_to_bytes("main.show")})
      +old_main = C.rev_u32_app(pre, C.str_to_bytes("main"))
      tlds2 = C.nm_set(C.CTLD, tlds, old_main, C.CDefDecl{dn, dx, main_T, mv, ib, iu, mf, ns, il})
      bk2 : C.CBook = C.CBook{tlds2, ctrs, Con{old_main, order}, U32.add(olen, 1)}
      env : ShowEnv = ShowEnv{bk2, C.nm_emp(List<&2, U32>), 0, 1000, pre}
      +mref : C.CTerm = C.CRef{old_main, False{}}
      show_loop(50000n, SHRun{STPiece{main_T, 0, mref}, Con{SKTopMain{mref}, Nil{}}, env})
    case None{} _ _:
      ShowErr{"no main to run"}

def mp_check_runs(runs: Bool, +bk: C.CBook, main_tld: C.CTLD) -> ShowRes:
  match runs:
    case False{}:
      ShowErr{"no main to run"}
    case True{}:
      mp_check_io(io_type(bk), bk, main_tld)

def mp_check_main(mm: Maybe<&2, C.CTLD>, bk: C.CBook) -> ShowRes:
  match mm:
    case None{}:
      ShowErr{"no main to run"}
    case Some{+main_tld}:
      mp_check_runs(def_runs(main_tld), bk, main_tld)

def mp_check_base(mio: Maybe<&2, C.CTLD>, +bk: C.CBook) -> ShowRes:
  match mio:
    case None{}:
      ShowErr{"a build needs import Base"}
    case Some{_}:
      C.CBook{tlds, _, _, _} = bk
      mp_check_main(C.nm_get(C.CTLD, tlds, C.str_to_bytes("main")), bk)

def main_pure(+bk: C.CBook) -> ShowRes:
  C.CBook{tlds, _, _, _} = bk
  mp_check_base(C.nm_get(C.CTLD, tlds, C.str_to_bytes("IO")), bk)

# ---- Elaborator, Template Instantiator, & Reachability Collector ----

type EffReq is Data:
  EffReq{path: List<&2, U32>, ns: List<&2, U32>}

type ElabBook is Data:
  ElabBook{
    bk: C.CBook,
    srcs: List<&2, List<&2, U32>>,
    srcs_set: C.NameMap<Unit>,
    bangs: C.NameMap<Unit>,
    bang_cnt: U32,
    sites: C.NameMap<U32>,
    effs: List<&2, EffReq>,
    eff_seen: C.NameMap<Unit>,
    tmps: C.NameMap<C.NameMap<List<&2, U32>>>,
    tmp_cnts: C.NameMap<U32>,
    fids: List<&2, List<&2, U32>>,
    frs: U32
  }

def eb_bk(e: ElabBook) -> C.CBook:
  match e:
    case ElabBook{bk, _, _, _, _, _, _, _, _, _, _, _}:
      bk

def eb_frs(e: ElabBook) -> U32:
  match e:
    case ElabBook{_, _, _, _, _, _, _, _, _, _, _, frs}:
      frs

def eb_tlds(e: ElabBook) -> C.NameMap<C.CTLD>:
  bk_tlds(eb_bk(e))

def eb_effs(e: ElabBook) -> List<&2, EffReq>:
  match e:
    case ElabBook{_, _, _, _, _, _, ef, _, _, _, _, _}:
      ef

def bk_set_tld(bk: C.CBook, k: List<&2, U32>, d: C.CTLD) -> C.CBook:
  match bk:
    case C.CBook{tlds, ctrs, order, olen}:
      C.CBook{C.nm_set(C.CTLD, tlds, k, d), ctrs, order, olen}

type AddSrcOut is Data:
  AddSrcOut{eb: ElabBook, q: List<&2, List<&2, U32>>}

def as_eb(o: AddSrcOut) -> ElabBook:
  match o:
    case AddSrcOut{e, _}:
      e

def as_q(o: AddSrcOut) -> List<&2, List<&2, U32>>:
  match o:
    case AddSrcOut{_, q}:
      q

def eb_push_src_if(has: Bool, eb: ElabBook, +k: List<&2, U32>, q: List<&2, List<&2, U32>>) -> AddSrcOut:
  match has:
    case True{}:
      AddSrcOut{eb, q}
    case False{}:
      ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs} = eb
      AddSrcOut{ElabBook{bk, Con{k, srcs}, C.nm_set(Unit, ss, k, Unit{}), bangs, bc, sites, effs, es, tmps, tc, fids, frs}, Con{k, q}}

def eb_push_src(+eb: ElabBook, +k: List<&2, U32>, q: List<&2, List<&2, U32>>) -> AddSrcOut:
  ElabBook{_, _, ss, _, _, _, _, _, _, _, _, _} = eb
  eb_push_src_if(C.nm_has(Unit, ss, k), eb, k, q)

def eb_add_bang_if(has: Bool, eb: ElabBook, k: List<&2, U32>) -> ElabBook:
  match has:
    case True{}:
      eb
    case False{}:
      ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs} = eb
      ElabBook{bk, srcs, ss, C.nm_set(Unit, bangs, k, Unit{}), U32.add(bc, 1), sites, effs, es, tmps, tc, fids, frs}

def eb_add_bang(+eb: ElabBook, +k: List<&2, U32>) -> ElabBook:
  ElabBook{_, _, _, bangs, _, _, _, _, _, _, _, _} = eb
  eb_add_bang_if(C.nm_has(Unit, bangs, k), eb, k)

def eb_add_bang_when(off: Bool, eb: ElabBook, k: List<&2, U32>) -> ElabBook:
  match off:
    case True{}:
      eb_add_bang(eb, k)
    case False{}:
      eb

def site_inc(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{c}:
      U32.add(c, 1)
    case None{}:
      1

def eb_bump_site(eb: ElabBook, +k: List<&2, U32>) -> ElabBook:
  ElabBook{bk, srcs, ss, bangs, bc, +sites, effs, es, tmps, tc, fids, frs} = eb
  n = site_inc(C.nm_get(U32, sites, k))
  ElabBook{bk, srcs, ss, bangs, bc, C.nm_set(U32, sites, k, n), effs, es, tmps, tc, fids, frs}

def is_c_ext_rev(rp: List<&2, U32>) -> Bool:
  match rp:
    case Con{99, Con{46, _}}:
      True{}
    case _:
      False{}

def find_c_path_if(rest: List<&2, List<&2, U32>>, ok: Bool, p: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match rest ok:
    case _ True{}:
      Some{LD.path_normalize(p)}
    case Nil{} False{}:
      None{}
    case Con{+p2, r2} False{}:
      find_c_path_if(r2, is_c_ext_rev(C.rev_u32(p2, Nil{})), p2)

def find_c_path(ps: List<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match ps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      find_c_path_if(rest, is_c_ext_rev(C.rev_u32(p, Nil{})), p)

def eb_add_eff_if(has: Bool, eb: ElabBook, +path: List<&2, U32>, ns: List<&2, U32>) -> ElabBook:
  match has:
    case True{}:
      eb
    case False{}:
      ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs} = eb
      ElabBook{bk, srcs, ss, bangs, bc, sites, Con{EffReq{path, ns}, effs}, C.nm_set(Unit, es, path, Unit{}), tmps, tc, fids, frs}

def eb_add_eff(+eb: ElabBook, +path: List<&2, U32>, ns: List<&2, U32>) -> ElabBook:
  ElabBook{_, _, _, _, _, _, _, es, _, _, _, _} = eb
  eb_add_eff_if(C.nm_has(Unit, es, path), eb, path, ns)

def eb_maybe_eff_path(mp: Maybe<&2, List<&2, U32>>, eb: ElabBook, ns: List<&2, U32>) -> ElabBook:
  match mp:
    case Some{cp}:
      eb_add_eff(eb, cp, ns)
    case None{}:
      eb

def eb_maybe_eff(mf: Maybe<&2, List<&2, List<&2, U32>>>, eb: ElabBook, ns: List<&2, U32>) -> ElabBook:
  match mf:
    case Some{fps}:
      eb_maybe_eff_path(find_c_path(fps), eb, ns)
    case None{}:
      eb

def not_word_or_arr(mw: Maybe<&2, Lay>, k: List<&2, U32>) -> Bool:
  match mw:
    case Some{_}:
      False{}
    case None{}:
      Bool.not(C.u32_list_eq(k, C.str_to_bytes("Array")))

type TySrcSt is Data:
  TSRun{stk: List<&2, C.CTerm>, eb: ElabBook, q: List<&2, List<&2, U32>>}
  TSDone{out: AddSrcOut}

def ts_push_if(add: Bool, k: List<&2, U32>, xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, eb: ElabBook, q: List<&2, List<&2, U32>>) -> TySrcSt:
  match add:
    case True{}:
      +_tmp7 = eb_push_src(eb, k, q)
      eb2 = as_eb(_tmp7)
      q2 = as_q(_tmp7)
      TSRun{C.app_cterms(xs, rest), eb2, q2}
    case False{}:
      TSRun{C.app_cterms(xs, rest), eb, q}

def ts_wnf(w: C.CTerm, rest: List<&2, C.CTerm>, eb: ElabBook, q: List<&2, List<&2, U32>>, frs: U32) -> TySrcSt:
  match w:
    case C.CADT{+k, xs, _}:
      ts_push_if(not_word_or_arr(is_word_adt(k), k), k, xs, rest, eb, q)
    case C.CAll{_, _, i, tyA, tyB}:
      b2 = sub_tm(term_subst_one(tyB, i, dummy_term(), frs))
      TSRun{Con{tyA, Con{b2, rest}}, eb, q}
    case C.CLam{_, i, _, body}:
      b2 = sub_tm(term_subst_one(body, i, dummy_term(), frs))
      TSRun{Con{b2, rest}, eb, q}
    case _:
      TSRun{rest, eb, q}

def ty_srcs_loop(fuel: Nat, st: TySrcSt) -> AddSrcOut:
  match fuel st:
    case _ TSDone{out}:
      out
    case 0n TSRun{_, eb, q}:
      AddSrcOut{eb, q}
    case 1n+f TSRun{Nil{}, eb, q}:
      AddSrcOut{eb, q}
    case 1n+f TSRun{Con{ty, rest}, +eb, q}:
      ElabBook{bk, _, _, _, _, _, _, _, _, _, _, +frs} = eb
      w = sub_tm(term_wnf(bk, ty, False{}, frs))
      ty_srcs_loop(f, ts_wnf(w, rest, eb, q, frs))

def take_cterms_go(fuel: Nat, xs: List<&2, C.CTerm>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match fuel xs:
    case 0n _:
      C.rev_cterms(acc, Nil{})
    case _ Nil{}:
      C.rev_cterms(acc, Nil{})
    case 1n+f Con{x, rest}:
      take_cterms_go(f, rest, Con{x, acc})

def take_cterms(xs: List<&2, C.CTerm>, n: U32) -> List<&2, C.CTerm>:
  take_cterms_go(U32.to_nat(n), xs, Nil{})

def drop_cterms_go(fuel: Nat, xs: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match fuel xs:
    case 0n _:
      xs
    case _ Nil{}:
      Nil{}
    case 1n+f Con{_, rest}:
      drop_cterms_go(f, rest)

def drop_cterms(xs: List<&2, C.CTerm>, n: U32) -> List<&2, C.CTerm>:
  drop_cterms_go(U32.to_nat(n), xs)

def key_cterms(xs: List<&2, C.CTerm>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      key_cterms(rest, C.rev_u32_app(acc, Con{10, term_key(x)}))

def apply_cterms(xs: List<&2, C.CTerm>, f: C.CTerm) -> C.CTerm:
  match xs:
    case Nil{}:
      f
    case Con{x, rest}:
      apply_cterms(rest, C.CApp{f, x})

def subst_lams_step(s: C.CTerm, x: C.CTerm, rest: List<&2, C.CTerm>, frs: U32) -> Maybe<&2, SubOut>:
  match s:
    case C.CLam{_, i, _, body}:
      Some{term_subst_one(body, i, x, frs)}
    case _:
      None{}

def subst_lams_next(rest: List<&2, C.CTerm>, ms: Maybe<&2, SubOut>, s: C.CTerm, x: C.CTerm, frs: U32) -> SubOut:
  match rest ms:
    case _ None{}:
      SubOut{apply_cterms(Con{x, rest}, s), frs}
    case Nil{} Some{SubOut{b2, frs2}}:
      SubOut{b2, frs2}
    case Con{+x2, +r2} Some{SubOut{b2, +frs2}}:
      +s2 = term_strip(b2)
      subst_lams_next(r2, subst_lams_step(s2, x2, r2, frs2), s2, x2, frs2)

def subst_lams_go(t: C.CTerm, xs: List<&2, C.CTerm>, +frs: U32) -> SubOut:
  match xs:
    case Nil{}:
      SubOut{t, frs}
    case Con{+x, +rest}:
      +s = term_strip(t)
      subst_lams_next(rest, subst_lams_step(s, x, rest, frs), s, x, frs)

type InstOut is Data:
  InstOut{inst_k: List<&2, U32>, eb: ElabBook, q: List<&2, List<&2, U32>>}

def inst_k_of(o: InstOut) -> List<&2, U32>:
  match o:
    case InstOut{k, _, _}:
      k

def inst_eb_of(o: InstOut) -> ElabBook:
  match o:
    case InstOut{_, e, _}:
      e

def inst_q_of(o: InstOut) -> List<&2, List<&2, U32>>:
  match o:
    case InstOut{_, _, q}:
      q

def get_imap(m: Maybe<&2, C.NameMap<List<&2, U32>>>) -> C.NameMap<List<&2, U32>>:
  match m:
    case Some{im}:
      im
    case None{}:
      C.nm_emp(List<&2, U32>)

def get_u32_0(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{n}:
      n
    case None{}:
      0

def inst_found(got: Maybe<&2, List<&2, U32>>, eb: ElabBook, q: List<&2, List<&2, U32>>, +k: List<&2, U32>, +dn: U32, +dx: U32, dT: C.CTerm, dv: C.CTerm, is_b: Bool, is_u: Bool, ns: List<&2, U32>, +targs: List<&2, C.CTerm>, tkey: List<&2, U32>, imap: C.NameMap<List<&2, U32>>) -> InstOut:
  match got:
    case Some{+ok_k}:
      +_tmp8 = eb_push_src(eb, ok_k, q)
      eb2 = as_eb(_tmp8)
      q2 = as_q(_tmp8)
      InstOut{ok_k, eb2, q2}
    case None{}:
      ElabBook{+bk, srcs, ss, bangs, bc, sites, effs, es, tmps, +tc, fids, frs} = eb
      +idx = get_u32_0(C.nm_get(U32, tc, k))
      +inst_k = C.rev_u32_app(k, Con{126, C.str_to_bytes(C.u32_show(idx))})
      +_tmp9 = tele_fill(bk, dT, targs, frs)
      T2 = sub_tm(_tmp9)
      frs1 = sub_frs(_tmp9)
      +_tmp10 = subst_lams_go(dv, targs, frs1)
      v2 = sub_tm(_tmp10)
      frs2 = sub_frs(_tmp10)
      n2 = pick_u32(U32.is_ge(dn, dx), U32.sub(dn, dx), 0)
      decl : C.CTLD = C.CDefDecl{n2, 0, T2, Some{v2}, is_b, is_u, None{}, ns, False{}}
      bk2 = bk_set_tld(bk, inst_k, decl)
      imap2 = C.nm_set(List<&2, U32>, imap, tkey, inst_k)
      tmps2 = C.nm_set(C.NameMap<List<&2, U32>>, tmps, k, imap2)
      tc2 = C.nm_set(U32, tc, k, U32.add(idx, 1))
      eb1 : ElabBook = ElabBook{bk2, srcs, ss, bangs, bc, sites, effs, es, tmps2, tc2, fids, frs2}
      +_tmp11 = eb_push_src(eb1, inst_k, q)
      eb2 = as_eb(_tmp11)
      q2 = as_q(_tmp11)
      InstOut{inst_k, eb2, q2}

def inst_template(+eb: ElabBook, q: List<&2, List<&2, U32>>, +k: List<&2, U32>, dn: U32, dx: U32, dT: C.CTerm, dv: C.CTerm, is_b: Bool, is_u: Bool, ns: List<&2, U32>, +targs: List<&2, C.CTerm>) -> InstOut:
  ElabBook{_, _, _, _, _, _, _, _, tmps, _, _, _} = eb
  +tkey = key_cterms(targs, Nil{})
  +imap = get_imap(C.nm_get(C.NameMap<List<&2, U32>>, tmps, k))
  inst_found(C.nm_get(List<&2, U32>, imap, tkey), eb, q, k, dn, dx, dT, dv, is_b, is_u, ns, targs, tkey, imap)

# ---- Bidirectional Type Propagator & Alpha-Renamer (CEK) ----

type SpineRaw is Data:
  SpineRaw{hd: C.CTerm, args: List<&2, C.CTerm>}

def peel_app_raw(t: C.CTerm, acc: List<&2, C.CTerm>) -> SpineRaw:
  match t:
    case C.CAnn{x, _}:
      peel_app_raw(x, acc)
    case C.CApp{f, x}:
      peel_app_raw(f, Con{x, acc})
    case C.CVar{_, _, _, Some{rv}}:
      peel_app_raw(rv, acc)
    case other:
      SpineRaw{other, acc}

type ElSt is Data:
  ElCheck{t: C.CTerm, exp: Maybe<&2, C.CTerm>, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>}
  ElArgs{hd_tm: C.CTerm, hd_ty: C.CTerm, args: List<&2, C.CTerm>, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>}
  ElCtrArgs{ck: List<&2, U32>, xs: List<&2, C.CTerm>, ds: List<&2, Dom>, exp_ty: C.CTerm, acc: List<&2, C.CTerm>, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>}
  ElLetVs{all_ks: List<&2, List<&2, U32>>, ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, C.CTerm>, body: C.CTerm, exp: Maybe<&2, C.CTerm>, acc_vs: List<&2, C.CTerm>, acc_nids: List<&2, U32>, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>, vmap_b: C.IntTrie<C.CTerm>, tmap_b: C.IntTrie<C.CTerm>}
  ElRet{tm: C.CTerm, ty: C.CTerm}

type ElK is Data:
  EKLam{k: List<&2, U32>, ni: U32, q: A.Quan, ty_all: C.CTerm}
  EKArg{hd_tm: C.CTerm, hd_ty_b: C.CTerm, dom_i: U32, rest: List<&2, C.CTerm>, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>}
  EKHead{args: List<&2, C.CTerm>, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>}
  EKCtr{ck: List<&2, U32>, rest_xs: List<&2, C.CTerm>, rest_ds: List<&2, Dom>, exp_ty: C.CTerm, acc: List<&2, C.CTerm>, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>}
  EKMatH{ck: List<&2, U32>, m: C.CTerm, mat_ty: C.CTerm, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>}
  EKMatM{ck: List<&2, U32>, h: C.CTerm, mat_ty: C.CTerm}
  EKLetV{k: List<&2, U32>, oi: U32, rem_ks: List<&2, List<&2, U32>>, rem_ids: List<&2, U32>, qs: List<&2, A.Quan>, rem_vs: List<&2, C.CTerm>, body: C.CTerm, exp: Maybe<&2, C.CTerm>, acc_vs: List<&2, C.CTerm>, acc_nids: List<&2, U32>, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>, vmap_b: C.IntTrie<C.CTerm>, tmap_b: C.IntTrie<C.CTerm>, all_ks: List<&2, List<&2, U32>>}
  EKLetB{ks: List<&2, List<&2, U32>>, nids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, C.CTerm>}
  EKRwt{e: C.CTerm, p: C.CTerm}

type ElMach is Data:
  EMRun{st: ElSt, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>}
  EMDone{tm: C.CTerm, eb: ElabBook, q: List<&2, List<&2, U32>>}

def build_mat_arm_ty(flds: List<&2, Dom>, ret_ty: C.CTerm) -> C.CTerm:
  match flds:
    case Nil{}:
      ret_ty
    case Con{Dom{q, k, i, tyA}, rest}:
      C.CAll{q, k, i, tyA, build_mat_arm_ty(rest, ret_ty)}

def el_exp_or_unit(exp: Maybe<&2, C.CTerm>) -> C.CTerm:
  match exp:
    case Some{et}:
      et
    case None{}:
      mk_unit_ty()

def el_var_or(mv: Maybe<&2, C.CTerm>, fb: C.CTerm) -> C.CTerm:
  match mv:
    case Some{v}:
      v
    case None{}:
      fb

def el_tld_ty(mt: Maybe<&2, C.CTLD>) -> C.CTerm:
  match mt:
    case Some{C.CDefDecl{_, _, dT, _, _, _, _, _, _}}:
      dT
    case Some{C.CADTDecl{_, _, aT, _, _}}:
      aT
    case None{}:
      mk_unit_ty()

def el_ctr_fam(mc: Maybe<&2, C.CCtrInfo>) -> C.CTerm:
  match mc:
    case Some{C.CCtrInfo{_, _, _, fam}}:
      C.CADT{fam, Nil{}, Nil{}}
    case None{}:
      mk_unit_ty()

def el_ctr_push_fam_if(add: Bool, fam: List<&2, U32>, eb: ElabBook, q: List<&2, List<&2, U32>>) -> AddSrcOut:
  match add:
    case True{}:
      eb_push_src(eb, fam, q)
    case False{}:
      AddSrcOut{eb, q}

def el_ctr_push_fam(mc: Maybe<&2, C.CCtrInfo>, eb: ElabBook, q: List<&2, List<&2, U32>>) -> AddSrcOut:
  match mc:
    case Some{C.CCtrInfo{_, _, _, +fam}}:
      el_ctr_push_fam_if(not_word_or_arr(is_word_adt(fam), fam), fam, eb, q)
    case None{}:
      AddSrcOut{eb, q}

def el_ctr_adt_ty(bk: C.CBook, ck: List<&2, U32>, exp: Maybe<&2, C.CTerm>) -> C.CTerm:
  C.CBook{_, ctrs, _, _} = bk
  match exp:
    case Some{et}:
      et
    case None{}:
      el_ctr_fam(C.nm_get(C.CCtrInfo, ctrs, ck))

def el_ctr_ds_c(bk: C.CBook, mc: Maybe<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, frs: U32) -> List<&2, Dom>:
  match mc:
    case Some{c}:
      ctr_tail(bk, c, Some{adt_xs}, frs)
    case None{}:
      Nil{}

def el_ctr_ds_wnf(+bk: C.CBook, w: C.CTerm, ck: List<&2, U32>, +frs: U32) -> List<&2, Dom>:
  C.CBook{_, ctrs, _, _} = bk
  match w:
    case C.CADT{_, adt_xs, _}:
      el_ctr_ds_c(bk, C.nm_get(C.CCtrInfo, ctrs, ck), adt_xs, frs)
    case _:
      Nil{}

def el_lam_wnf(w: C.CTerm, frs1: U32, k: List<&2, U32>, i: U32, ni: U32, q_lam: A.Quan, body: C.CTerm, nv: C.CTerm, vmap2: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match w eb:
    case C.CAll{aq, ak, +ai, +tyA, +tyB} ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, _}:
      +_tmp12 = term_subst_one(tyB, ai, nv, frs1)
      tyB2 = sub_tm(_tmp12)
      frs2 = sub_frs(_tmp12)
      tmap2 = C.it_set(C.CTerm, tmap, i, tyA)
      eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs2}
      all_t : C.CTerm = C.CAll{aq, ak, ai, tyA, tyB}
      EMRun{ElCheck{body, Some{tyB2}, vmap2, tmap2}, Con{EKLam{k, ni, q_lam, all_t}, ks}, eb2, q, intrs}
    case other ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, _}:
      tmap2 = C.it_set(C.CTerm, tmap, i, mk_unit_ty())
      eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs1}
      EMRun{ElCheck{body, None{}, vmap2, tmap2}, Con{EKLam{k, ni, q_lam, other}, ks}, eb2, q, intrs}

def el_lam_exp(exp: Maybe<&2, C.CTerm>, +k: List<&2, U32>, +i: U32, q_lam: A.Quan, body: C.CTerm, vmap: C.IntTrie<C.CTerm>, tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match exp eb:
    case Some{et} ElabBook{+bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, +frs}:
      +ni = frs
      +nv : C.CTerm = C.CVar{k, ni, False{}, None{}}
      vmap2 = C.it_set(C.CTerm, vmap, i, nv)
      +_tmp13 = term_wnf(bk, et, False{}, U32.add(frs, 1))
      w = sub_tm(_tmp13)
      frs1 = sub_frs(_tmp13)
      el_lam_wnf(w, frs1, k, i, ni, q_lam, body, nv, vmap2, tmap, ks, ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs}, q, intrs)
    case None{} ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, +frs}:
      +ni = frs
      nv : C.CTerm = C.CVar{k, ni, False{}, None{}}
      vmap2 = C.it_set(C.CTerm, vmap, i, nv)
      tmap2 = C.it_set(C.CTerm, tmap, i, mk_unit_ty())
      eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, U32.add(frs, 1)}
      EMRun{ElCheck{body, None{}, vmap2, tmap2}, Con{EKLam{k, ni, q_lam, mk_unit_ty()}, ks}, eb2, q, intrs}

def el_mat_adt(wa: C.CTerm, +frs2: U32, bi: U32, tyB: C.CTerm, +ck: List<&2, U32>, h: C.CTerm, m: C.CTerm, mat_ty: C.CTerm, +vmap: C.IntTrie<C.CTerm>, +tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match wa eb:
    case C.CADT{_, adt_xs, _} ElabBook{+bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, _}:
      flds = el_ctr_ds_c(bk, C.nm_get(C.CCtrInfo, bk_ctrs(bk), ck), adt_xs, frs2)
      +_tmp14 = term_subst_one(tyB, bi, dummy_term(), U32.add(frs2, 1))
      retB = sub_tm(_tmp14)
      frs3 = sub_frs(_tmp14)
      arm_ty = build_mat_arm_ty(flds, retB)
      eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs3}
      EMRun{ElCheck{h, Some{arm_ty}, vmap, tmap}, Con{EKMatH{ck, m, mat_ty, vmap, tmap}, ks}, eb2, q, intrs}
    case _ ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, _}:
      eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs2}
      EMRun{ElCheck{h, None{}, vmap, tmap}, Con{EKMatH{ck, m, mat_ty, vmap, tmap}, ks}, eb2, q, intrs}

def el_mat_wnf(w: C.CTerm, +frs1: U32, ck: List<&2, U32>, h: C.CTerm, m: C.CTerm, mat_ty: C.CTerm, +vmap: C.IntTrie<C.CTerm>, +tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match w eb:
    case C.CAll{_, _, bi, tyA, tyB} ElabBook{+bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, _}:
      +_tmp15 = term_wnf(bk, tyA, False{}, frs1)
      wa = sub_tm(_tmp15)
      frs2 = sub_frs(_tmp15)
      el_mat_adt(wa, frs2, bi, tyB, ck, h, m, mat_ty, vmap, tmap, ks, ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs1}, q, intrs)
    case _ ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, _}:
      eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs1}
      EMRun{ElCheck{h, None{}, vmap, tmap}, Con{EKMatH{ck, m, mat_ty, vmap, tmap}, ks}, eb2, q, intrs}

def el_ref_intr(mi: Maybe<&2, IntrC>, bk: C.CBook, +k: List<&2, U32>, off: Bool, ks: List<&2, ElK>, eb1: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match mi bk:
    case Some{_} C.CBook{tlds, _, _, _}:
      +ty = el_tld_ty(C.nm_get(C.CTLD, tlds, k))
      EMRun{ElRet{C.CAnn{C.CRef{k, off}, ty}, ty}, ks, eb1, q, intrs}
    case None{} C.CBook{tlds, _, _, _}:
      +ty = el_tld_ty(C.nm_get(C.CTLD, tlds, k))
      eb2 = eb_bump_site(eb1, k)
      +_tmp16 = eb_push_src(eb2, k, q)
      eb3 = as_eb(_tmp16)
      q2 = as_q(_tmp16)
      EMRun{ElRet{C.CAnn{C.CRef{k, off}, ty}, ty}, ks, eb3, q2, intrs}

def el_app_tmp_if(do_inst: Bool, dn: U32, +dx: U32, dT: C.CTerm, dv: C.CTerm, is_b: Bool, is_u: Bool, ns: List<&2, U32>, +k: List<&2, U32>, +off: Bool, +args: List<&2, C.CTerm>, +vmap: C.IntTrie<C.CTerm>, +tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match do_inst:
    case True{}:
      targs = take_cterms(args, dx)
      rem_args = drop_cterms(args, dx)
      +_tmp17 = inst_template(eb, q, k, dn, dx, dT, dv, is_b, is_u, ns, targs)
      +inst_k = inst_k_of(_tmp17)
      eb2 = inst_eb_of(_tmp17)
      q2 = inst_q_of(_tmp17)
      eb3 = eb_bump_site(eb2, inst_k)
      +eb4 = eb_add_bang_when(off, eb3, inst_k)
      +inst_T = el_tld_ty(C.nm_get(C.CTLD, eb_tlds(eb4), inst_k))
      hd_ann : C.CTerm = C.CAnn{C.CRef{inst_k, off}, inst_T}
      EMRun{ElArgs{hd_ann, inst_T, rem_args, vmap, tmap}, ks, eb4, q2, intrs}
    case False{}:
      EMRun{ElCheck{C.CRef{k, off}, None{}, vmap, tmap}, Con{EKHead{args, vmap, tmap}, ks}, eb, q, intrs}

def el_app_ref_tld(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, off: Bool, +args: List<&2, C.CTerm>, +vmap: C.IntTrie<C.CTerm>, +tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match mt:
    case Some{C.CDefDecl{dn, +dx, dT, Some{dv}, is_b, is_u, None{}, ns, _}}:
      do_inst = Bool.and(U32.is_gt(dx, 0), U32.is_ge(C.len_cterms(args), dx))
      el_app_tmp_if(do_inst, dn, dx, dT, dv, is_b, is_u, ns, k, off, args, vmap, tmap, ks, eb, q, intrs)
    case _:
      EMRun{ElCheck{C.CRef{k, off}, None{}, vmap, tmap}, Con{EKHead{args, vmap, tmap}, ks}, eb, q, intrs}

def el_app_raw(sr: SpineRaw, +vmap: C.IntTrie<C.CTerm>, +tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, +eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match sr:
    case SpineRaw{C.CRef{+k, off}, args}:
      ElabBook{C.CBook{tlds, _, _, _}, _, _, _, _, _, _, _, _, _, _, _} = eb
      el_app_ref_tld(C.nm_get(C.CTLD, tlds, k), k, off, args, vmap, tmap, ks, eb, q, intrs)
    case SpineRaw{hd, args}:
      EMRun{ElCheck{hd, None{}, vmap, tmap}, Con{EKHead{args, vmap, tmap}, ks}, eb, q, intrs}

def el_args_live(live: Bool, hd_tm: C.CTerm, di: U32, tyA: C.CTerm, tyB: C.CTerm, a: C.CTerm, ar: List<&2, C.CTerm>, +vmap: C.IntTrie<C.CTerm>, +tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb2: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match live:
    case False{}:
      ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs1} = eb2
      +_tmp18 = term_subst(a, vmap, frs1)
      +a_sub = sub_tm(_tmp18)
      frs2 = sub_frs(_tmp18)
      +_tmp19 = term_subst_one(tyB, di, a_sub, frs2)
      tyB2 = sub_tm(_tmp19)
      frs3 = sub_frs(_tmp19)
      eb3 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs3}
      EMRun{ElArgs{C.CApp{hd_tm, a_sub}, tyB2, ar, vmap, tmap}, ks, eb3, q, intrs}
    case True{}:
      EMRun{ElCheck{a, Some{tyA}, vmap, tmap}, Con{EKArg{hd_tm, tyB, di, ar, vmap, tmap}, ks}, eb2, q, intrs}

def el_args_wnf(w: C.CTerm, +frs1: U32, hd_tm: C.CTerm, a: C.CTerm, ar: List<&2, C.CTerm>, +vmap: C.IntTrie<C.CTerm>, +tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match w eb:
    case C.CAll{q_a, _, di, tyA, tyB} ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, _}:
      eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs1}
      el_args_live(dom_live_q(q_a), hd_tm, di, tyA, tyB, a, ar, vmap, tmap, ks, eb2, q, intrs)
    case _ ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, _}:
      eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs1}
      EMRun{ElCheck{a, None{}, vmap, tmap}, Con{EKArg{hd_tm, mk_unit_ty(), 0, ar, vmap, tmap}, ks}, eb2, q, intrs}

def el_ctr_live(live: Bool, ck: List<&2, U32>, x: C.CTerm, xr: List<&2, C.CTerm>, dty: C.CTerm, dr: List<&2, Dom>, exp_ty: C.CTerm, acc: List<&2, C.CTerm>, +vmap: C.IntTrie<C.CTerm>, +tmap: C.IntTrie<C.CTerm>, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElMach:
  match live:
    case False{}:
      EMRun{ElCtrArgs{ck, xr, dr, exp_ty, Con{x, acc}, vmap, tmap}, ks, eb, q, intrs}
    case True{}:
      EMRun{ElCheck{x, Some{dty}, vmap, tmap}, Con{EKCtr{ck, xr, dr, exp_ty, acc, vmap, tmap}, ks}, eb, q, intrs}

def let_hd_nm(lks: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match lks:
    case Con{k0, _}:
      k0
    case Nil{}:
      C.str_to_bytes("x")

def let_tl_nms(lks: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match lks:
    case Con{_, kr}:
      kr
    case Nil{}:
      Nil{}

def el_step(st: ElSt, ks: List<&2, ElK>, eb: ElabBook, q: List<&2, List<&2, U32>>, +intrs: C.NameMap<IntrC>) -> ElMach:
  match st:
    case ElCheck{t, exp, +vmap, +tmap}:
      match t:
        case C.CAnn{x, T}:
          ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs} = eb
          +_tmp20 = term_subst(T, vmap, frs)
          T2 = sub_tm(_tmp20)
          frs2 = sub_frs(_tmp20)
          eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs2}
          EMRun{ElCheck{x, Some{T2}, vmap, tmap}, ks, eb2, q, intrs}
        case C.CRwt{e, p, f}:
          EMRun{ElCheck{f, exp, vmap, tmap}, Con{EKRwt{e, p}, ks}, eb, q, intrs}
        case C.CVar{k, +i, ip, rv}:
          match rv:
            case Some{r}:
              EMRun{ElCheck{r, exp, vmap, tmap}, ks, eb, q, intrs}
            case None{}:
              v2 = el_var_or(C.it_get(C.CTerm, vmap, i), C.CVar{k, i, ip, None{}})
              +ty = el_var_or(C.it_get(C.CTerm, tmap, i), el_exp_or_unit(exp))
              EMRun{ElRet{C.CAnn{v2, ty}, ty}, ks, eb, q, intrs}
        case C.CLitU32{v}:
          +ty : C.CTerm = C.CADT{C.str_to_bytes("U32"), Nil{}, Nil{}}
          EMRun{ElRet{C.CAnn{C.CLitU32{v}, ty}, ty}, ks, eb, q, intrs}
        case C.CLitF32{v}:
          +ty : C.CTerm = C.CADT{C.str_to_bytes("F32"), Nil{}, Nil{}}
          EMRun{ElRet{C.CAnn{C.CLitF32{v}, ty}, ty}, ks, eb, q, intrs}
        case C.CLitNat{v}:
          +ty : C.CTerm = C.CADT{C.str_to_bytes("Nat"), Nil{}, Nil{}}
          EMRun{ElRet{C.CAnn{C.CLitNat{v}, ty}, ty}, ks, eb, q, intrs}
        case C.CLitStr{cs}:
          +ty : C.CTerm = C.CADT{C.str_to_bytes("String"), Nil{}, Nil{}}
          EMRun{ElRet{C.CAnn{C.CLitStr{cs}, ty}, ty}, ks, eb, q, intrs}
        case C.CRfl{}:
          +ty = el_exp_or_unit(exp)
          EMRun{ElRet{C.CAnn{C.CRfl{}, ty}, ty}, ks, eb, q, intrs}
        case C.CEfq{}:
          +ty = el_exp_or_unit(exp)
          EMRun{ElRet{C.CAnn{C.CEfq{}, ty}, ty}, ks, eb, q, intrs}
        case C.CLam{k, i, q_lam, body}:
          el_lam_exp(exp, k, i, q_lam, body, vmap, tmap, ks, eb, q, intrs)
        case C.CMat{ck, h, m}:
          +eb0 = eb
          +mat_ty = el_exp_or_unit(exp)
          +_tmp21 = term_wnf(eb_bk(eb0), mat_ty, False{}, eb_frs(eb0))
          w = sub_tm(_tmp21)
          frs1 = sub_frs(_tmp21)
          el_mat_wnf(w, frs1, ck, h, m, mat_ty, vmap, tmap, ks, eb0, q, intrs)
        case C.CCtr{+ck, xs}:
          +eb0 = eb
          +bk = eb_bk(eb0)
          +frs = eb_frs(eb0)
          +_t_cf = el_ctr_push_fam(C.nm_get(C.CCtrInfo, bk_ctrs(bk), ck), eb0, q)
          eb1 = as_eb(_t_cf)
          q1 = as_q(_t_cf)
          +adt_ty = el_ctr_adt_ty(bk, ck, exp)
          w = sub_tm(term_wnf(bk, adt_ty, False{}, frs))
          ds = el_ctr_ds_wnf(bk, w, ck, frs)
          EMRun{ElCtrArgs{ck, xs, ds, adt_ty, Nil{}, vmap, tmap}, ks, eb1, q1, intrs}
        case C.CLet{+lks, ids, qs, vs, body}:
          EMRun{ElLetVs{lks, lks, ids, qs, vs, body, exp, Nil{}, Nil{}, vmap, tmap, vmap, tmap}, ks, eb, q, intrs}
        case C.CRef{+k, +off}:
          +eb0 = eb
          +bk = eb_bk(eb0)
          eb1 = eb_add_bang_when(off, eb0, k)
          el_ref_intr(intr_of(bk, intrs, k), bk, k, off, ks, eb1, q, intrs)
        case C.CApp{f, x}:
          el_app_raw(peel_app_raw(C.CApp{f, x}, Nil{}), vmap, tmap, ks, eb, q, intrs)
        case other:
          +ty = el_exp_or_unit(exp)
          EMRun{ElRet{C.CAnn{other, ty}, ty}, ks, eb, q, intrs}
    case ElArgs{hd_tm, +hd_ty, args, +vmap, +tmap}:
      match args:
        case Nil{}:
          EMRun{ElRet{C.CAnn{hd_tm, hd_ty}, hd_ty}, ks, eb, q, intrs}
        case Con{a, ar}:
          +eb0 = eb
          +_tmp22 = term_wnf(eb_bk(eb0), hd_ty, False{}, eb_frs(eb0))
          w = sub_tm(_tmp22)
          frs1 = sub_frs(_tmp22)
          el_args_wnf(w, frs1, hd_tm, a, ar, vmap, tmap, ks, eb0, q, intrs)
    case ElCtrArgs{ck, xs, ds, +exp_ty, acc, +vmap, +tmap}:
      match xs:
        case Nil{}:
          EMRun{ElRet{C.CAnn{C.CCtr{ck, C.rev_cterms(acc, Nil{})}, exp_ty}, exp_ty}, ks, eb, q, intrs}
        case Con{x, xr}:
          match ds:
            case Con{Dom{dq, _, _, dty}, dr}:
              el_ctr_live(dom_live_q(dq), ck, x, xr, dty, dr, exp_ty, acc, vmap, tmap, ks, eb, q, intrs)
            case Nil{}:
              EMRun{ElCheck{x, None{}, vmap, tmap}, Con{EKCtr{ck, xr, Nil{}, exp_ty, acc, vmap, tmap}, ks}, eb, q, intrs}
    case ElLetVs{all_ks, +lks, ids, qs, vs, body, exp, acc_vs, acc_nids, +vmap, +tmap, vmap_b, tmap_b}:
      match ids vs:
        case _ Nil{}:
          EMRun{ElCheck{body, exp, vmap_b, tmap_b}, Con{EKLetB{all_ks, C.rev_u32(acc_nids, Nil{}), qs, C.rev_cterms(acc_vs, Nil{})}, ks}, eb, q, intrs}
        case Con{oi, ir} Con{v, vr}:
          nm = let_hd_nm(lks)
          rem_ks = let_tl_nms(lks)
          EMRun{ElCheck{v, None{}, vmap, tmap}, Con{EKLetV{nm, oi, rem_ks, ir, qs, vr, body, exp, acc_vs, acc_nids, vmap, tmap, vmap_b, tmap_b, all_ks}, ks}, eb, q, intrs}
        case _ _:
          EMRun{ElCheck{body, exp, vmap_b, tmap_b}, Con{EKLetB{all_ks, C.rev_u32(acc_nids, Nil{}), qs, C.rev_cterms(acc_vs, Nil{})}, ks}, eb, q, intrs}
    case ElRet{tm, +ty}:
      match ks:
        case Nil{}:
          EMDone{tm, eb, q}
        case Con{k, kr}:
          match k:
            case EKLam{nm, ni, q_lam, +all_t}:
              EMRun{ElRet{C.CAnn{C.CLam{nm, ni, q_lam, tm}, all_t}, all_t}, kr, eb, q, intrs}
            case EKHead{args, vmap, tmap}:
              EMRun{ElArgs{tm, ty, args, vmap, tmap}, kr, eb, q, intrs}
            case EKArg{hd_tm, hd_ty_b, di, ar, vmap, tmap}:
              ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs} = eb
              +tm2 = tm
              +_tmp23 = term_subst_one(hd_ty_b, di, tm2, frs)
              tyB2 = sub_tm(_tmp23)
              frs2 = sub_frs(_tmp23)
              eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs2}
              EMRun{ElArgs{C.CApp{hd_tm, tm2}, tyB2, ar, vmap, tmap}, kr, eb2, q, intrs}
            case EKCtr{ck, xr, dr, exp_ty, acc, vmap, tmap}:
              EMRun{ElCtrArgs{ck, xr, dr, exp_ty, Con{tm, acc}, vmap, tmap}, kr, eb, q, intrs}
            case EKMatH{ck, m, +mat_ty, vmap, tmap}:
              EMRun{ElCheck{m, Some{mat_ty}, vmap, tmap}, Con{EKMatM{ck, tm, mat_ty}, kr}, eb, q, intrs}
            case EKMatM{ck, h, +mat_ty}:
              EMRun{ElRet{C.CAnn{C.CMat{ck, h, tm}, mat_ty}, mat_ty}, kr, eb, q, intrs}
            case EKLetV{+nm, +oi, rem_ks, ir, qs, vr, body, exp, acc_vs, acc_nids, vmap, tmap, vmap_b, tmap_b, all_ks}:
              ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, +frs} = eb
              +ni = frs
              nv : C.CTerm = C.CVar{nm, ni, False{}, None{}}
              vmap_b2 = C.it_set(C.CTerm, vmap_b, oi, nv)
              tmap_b2 = C.it_set(C.CTerm, tmap_b, oi, ty)
              eb2 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, U32.add(frs, 1)}
              EMRun{ElLetVs{all_ks, rem_ks, ir, qs, vr, body, exp, Con{C.CAnn{tm, ty}, acc_vs}, Con{ni, acc_nids}, vmap, tmap, vmap_b2, tmap_b2}, kr, eb2, q, intrs}
            case EKLetB{lks, nids, qs, vs}:
              EMRun{ElRet{C.CAnn{C.CLet{lks, nids, qs, vs, tm}, ty}, ty}, kr, eb, q, intrs}
            case EKRwt{e, p}:
              EMRun{ElRet{C.CAnn{C.CRwt{e, p, tm}, ty}, ty}, kr, eb, q, intrs}

type ElOut is Data:
  ElOut{tm: C.CTerm, eb: ElabBook, q: List<&2, List<&2, U32>>}

def el_tm(o: ElOut) -> C.CTerm:
  match o:
    case ElOut{t, _, _}:
      t

def el_eb(o: ElOut) -> ElabBook:
  match o:
    case ElOut{_, e, _}:
      e

def el_q(o: ElOut) -> List<&2, List<&2, U32>>:
  match o:
    case ElOut{_, _, q}:
      q

def el_loop(fuel: Nat, mach: ElMach) -> ElOut:
  match fuel mach:
    case _ EMDone{tm, eb, q}:
      ElOut{tm, eb, q}
    case 0n EMRun{_, _, eb, q, _}:
      ElOut{C.CEfq{}, eb, q}
    case 1n+f EMRun{st, ks, eb, q, intrs}:
      el_loop(f, el_step(st, ks, eb, q, intrs))

def collect_adt_ctr_tys(cs: List<&2, C.CCtrInfo>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match cs:
    case Nil{}:
      acc
    case Con{C.CCtrInfo{_, _, cT, _}, rest}:
      collect_adt_ctr_tys(rest, Con{cT, acc})

def elab_update_def(eb: ElabBook, k: List<&2, U32>, dn: U32, dx: U32, dT: C.CTerm, v_new: C.CTerm, is_b: Bool, is_u: Bool, mf: Maybe<&2, List<&2, List<&2, U32>>>, ns: List<&2, U32>, is_l: Bool) -> ElabBook:
  ElabBook{C.CBook{tlds, ctrs, order, olen}, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs} = eb
  decl : C.CTLD = C.CDefDecl{dn, dx, dT, Some{v_new}, is_b, is_u, mf, ns, is_l}
  bk2 : C.CBook = C.CBook{C.nm_set(C.CTLD, tlds, k, decl), ctrs, order, olen}
  ElabBook{bk2, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs}

def elab_work_body(mv: Maybe<&2, C.CTerm>, d: List<&2, U32>, dn: U32, dx: U32, +dT: C.CTerm, is_b: Bool, is_u: Bool, mf: Maybe<&2, List<&2, List<&2, U32>>>, ns: List<&2, U32>, is_l: Bool, eb2: ElabBook, q1: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> AddSrcOut:
  match mv:
    case None{}:
      AddSrcOut{eb2, q1}
    case Some{body}:
      +_tmp25 = el_loop(500000n, EMRun{ElCheck{body, Some{dT}, C.ITEmp{}, C.ITEmp{}}, Nil{}, eb2, q1, intrs})
      body2 = el_tm(_tmp25)
      eb3 = el_eb(_tmp25)
      q2 = el_q(_tmp25)
      AddSrcOut{elab_update_def(eb3, d, dn, dx, dT, body2, is_b, is_u, mf, ns, is_l), q2}

def elab_work_tld(mt: Maybe<&2, C.CTLD>, d: List<&2, U32>, rest: List<&2, List<&2, U32>>, eb: ElabBook, intrs: C.NameMap<IntrC>) -> AddSrcOut:
  match mt:
    case None{}:
      AddSrcOut{eb, rest}
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      tys = collect_adt_ctr_tys(ctrs, Nil{})
      ty_srcs_loop(50000n, TSRun{tys, eb, rest})
    case Some{C.CDefDecl{dn, dx, +dT, mv, is_b, is_u, +mf, +ns, is_l}}:
      +_tmp24 = ty_srcs_loop(50000n, TSRun{Con{dT, Nil{}}, eb, rest})
      eb1 = as_eb(_tmp24)
      q1 = as_q(_tmp24)
      eb2 = eb_maybe_eff(mf, eb1, ns)
      elab_work_body(mv, d, dn, dx, dT, is_b, is_u, mf, ns, is_l, eb2, q1, intrs)

def elab_work_loop(fuel: Nat, q: List<&2, List<&2, U32>>, eb: ElabBook, +intrs: C.NameMap<IntrC>) -> ElabBook:
  match fuel q:
    case 0n _:
      eb
    case _ Nil{}:
      eb
    case 1n+f Con{+d, rest}:
      +eb0 = eb
      +_tmp26 = elab_work_tld(C.nm_get(C.CTLD, eb_tlds(eb0), d), d, rest, eb0, intrs)
      eb2 = as_eb(_tmp26)
      q2 = as_q(_tmp26)
      elab_work_loop(f, q2, eb2, intrs)

def push_roots(xs: List<&2, String>, eb: ElabBook, q: List<&2, List<&2, U32>>) -> AddSrcOut:
  match xs:
    case Nil{}:
      AddSrcOut{eb, q}
    case Con{s, rest}:
      +_tmp27 = eb_push_src(eb, C.str_to_bytes(s), q)
      eb2 = as_eb(_tmp27)
      q2 = as_q(_tmp27)
      push_roots(rest, eb2, q2)

def elab_init(bk: C.CBook, intrs: C.NameMap<IntrC>) -> ElabBook:
  eb0 : ElabBook = ElabBook{
    bk,
    Nil{},
    C.nm_emp(Unit),
    C.nm_emp(Unit),
    0,
    C.nm_emp(U32),
    Nil{},
    C.nm_emp(Unit),
    C.nm_emp(C.NameMap<List<&2, U32>>),
    C.nm_emp(U32),
    Nil{},
    65536
  }
  roots : List<&2, String> = Con{"main", Con{"Sigma", Con{"String", Con{"Word.Nil", Con{"Word.Con", Con{"IO.OP", Con{"Result", Con{"Poll", Con{"Maybe", Con{"Bool", Con{"Unit", Nil{}}}}}}}}}}}}
  +_tmp28 = push_roots(roots, eb0, Nil{})
  eb1 = as_eb(_tmp28)
  q1 = as_q(_tmp28)
  elab_work_loop(100000n, q1, eb1, intrs)

def elab_push_names(xs: List<&2, List<&2, U32>>, eb: ElabBook, q: List<&2, List<&2, U32>>) -> AddSrcOut:
  match xs:
    case Nil{}:
      AddSrcOut{eb, q}
    case Con{k, rest}:
      +_tmp29 = eb_push_src(eb, k, q)
      eb2 = as_eb(_tmp29)
      q2 = as_q(_tmp29)
      elab_push_names(rest, eb2, q2)

def elab_add_more(eb: ElabBook, extra_cids: List<&2, List<&2, U32>>, +extra_fids: List<&2, List<&2, U32>>, intrs: C.NameMap<IntrC>) -> ElabBook:
  ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, fids, frs} = eb
  eb0 : ElabBook = ElabBook{bk, srcs, ss, bangs, bc, sites, effs, es, tmps, tc, C.rev_names(extra_fids, fids), frs}
  +_tmp30 = elab_push_names(extra_cids, eb0, Nil{})
  eb1 = as_eb(_tmp30)
  q1 = as_q(_tmp30)
  +_tmp31 = elab_push_names(extra_fids, eb1, q1)
  eb2 = as_eb(_tmp31)
  q2 = as_q(_tmp31)
  elab_work_loop(100000n, q2, eb2, intrs)
