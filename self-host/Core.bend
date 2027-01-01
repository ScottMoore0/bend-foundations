# Pure Bend 2 Core LTerm AST, Fast IntTrie/NameMap, & Tail-Recursive S-Expr Printer (proto/self-host)
# Exact mirror of bend2/bend.ts lines 250-360 (LTerm, Patt, Body, Ctr, ADT, Def, Book).
import Base
import ./Ast.bend as A

# ---- Tail-Recursive String & Byte List Utilities ----

def rev_u32(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_u32(rest, Con{x, acc})

def rev_u32_app(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  rev_u32(rev_u32(xs, Nil{}), ys)

def len_u32_go(xs: List<&2, U32>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_u32_go(rest, U32.add(acc, 1))

def len_u32(xs: List<&2, U32>) -> U32:
  len_u32_go(xs, 0)

def u32_list_eq_step(ra: List<&2, U32>, rb: List<&2, U32>, eq: Bool) -> Bool:
  match ra rb eq:
    case Nil{} Nil{} True{}:
      True{}
    case Con{a, ta} Con{b, tb} True{}:
      u32_list_eq_step(ta, tb, U32.is_eq(a, b))
    case _ _ _:
      False{}

def u32_list_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  u32_list_eq_step(xs, ys, True{})

def u32_has_byte_go(xs: List<&2, U32>, found: Bool, +b: U32) -> Bool:
  match xs found:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{x, rest} False{}:
      u32_has_byte_go(rest, U32.is_eq(x, b), b)

def u32_has_byte(xs: List<&2, U32>, b: U32) -> Bool:
  u32_has_byte_go(xs, False{}, b)

def is_bare_op_if(is_dot: Bool, rest: List<&2, U32>) -> Bool:
  match is_dot:
    case True{}:
      Bool.not(u32_has_byte(rest, 46))
    case False{}:
      False{}

# k.lastIndexOf(".") === 0  <=>  first byte is 46 ('.') and tail contains no 46
def is_bare_op(k: List<&2, U32>) -> Bool:
  match k:
    case Con{b, rest}:
      is_bare_op_if(U32.is_eq(b, 46), rest)
    case Nil{}:
      False{}

type DotSplit is Data:
  DotNone{}
  DotSome{pfx: List<&2, U32>, sfx: List<&2, U32>}

def split_dot_if(rest: List<&2, U32>, is_dot: Bool, b: U32, acc: List<&2, U32>) -> DotSplit:
  match rest is_dot:
    case _ True{}:
      DotSome{rev_u32(acc, Nil{}), rest}
    case Nil{} False{}:
      DotNone{}
    case Con{+b2, r2} False{}:
      split_dot_if(r2, U32.is_eq(b2, 46), b2, Con{b, acc})

def split_first_dot(k: List<&2, U32>) -> DotSplit:
  match k:
    case Nil{}:
      DotNone{}
    case Con{+b, rest}:
      split_dot_if(rest, U32.is_eq(b, 46), b, Nil{})

def str_rev(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      acc
    case SCon{c, rest}:
      str_rev(rest, SCon{c, acc})

def bytes_to_str_go(xs: List<&2, U32>, acc: String) -> String:
  match xs:
    case Nil{}:
      acc
    case Con{b, rest}:
      bytes_to_str_go(rest, SCon{Char.from_u32(b), acc})

def bytes_to_str(xs: List<&2, U32>) -> String:
  bytes_to_str_go(rev_u32(xs, Nil{}), SNil{})

def str_to_bytes_go(s: String, acc: List<&2, U32>) -> List<&2, U32>:
  match s:
    case SNil{}:
      rev_u32(acc, Nil{})
    case SCon{c, rest}:
      str_to_bytes_go(rest, Con{Char.to_u32(c), acc})

def str_to_bytes(s: String) -> List<&2, U32>:
  str_to_bytes_go(s, Nil{})

def flatten_rev_chunks(cs: List<&2, String>, out: String) -> String:
  match cs:
    case Nil{}:
      out
    case Con{s, rest}:
      flatten_rev_chunks(rest, str_rev(str_rev(s, SNil{}), out))

type U32ShowSt is Data:
  U32SCont{n: U32, acc: String}
  U32SDone{acc: String}

def u32_show_step(is_z: Bool, +n: U32, acc: String) -> U32ShowSt:
  match is_z:
    case True{}:
      U32SDone{acc}
    case False{}:
      d = U32.mod(n, 10)
      U32SCont{U32.div(n, 10), SCon{Char.from_u32(U32.add(48, d)), acc}}

def u32_show_loop(fuel: Nat, st: U32ShowSt) -> String:
  match fuel:
    case 0n:
      match st:
        case U32SDone{acc}:
          acc
        case U32SCont{_, acc}:
          acc
    case 1n+f:
      match st:
        case U32SDone{acc}:
          acc
        case U32SCont{+n, acc}:
          u32_show_loop(f, u32_show_step(U32.is_eq(n, 0), n, acc))

def u32_show_if(is_z: Bool, n: U32) -> String:
  match is_z:
    case True{}:
      "0"
    case False{}:
      u32_show_loop(12n, U32SCont{n, SNil{}})

def u32_show(+n: U32) -> String:
  u32_show_if(U32.is_eq(n, 0), n)

# FNV-1a 32-bit hash on byte list
def name_hash_go(xs: List<&2, U32>, h: U32) -> U32:
  match xs:
    case Nil{}:
      h
    case Con{b, rest}:
      name_hash_go(rest, U32.mul(U32.xor(h, b), 16777619))

def name_hash(xs: List<&2, U32>) -> U32:
  name_hash_go(xs, 2166136261)

# ---- Fast O(log N) 32-bit Binary Radix Trie: IntTrie<V> & NameMap<V> ----

type IntTrie<-V: Data> is Data:
  ITEmp{}
  ITLeaf{k: U32, v: V}
  ITNode{lo: IntTrie<V>, hi: IntTrie<V>}

def it_get_leaf(-V: Data, eq: Bool, lv: V) -> Maybe<&2, V>:
  match eq:
    case True{}:
      Some{lv}
    case False{}:
      None{}

def it_pick_branch(-V: Data, is_lo: Bool, lo: IntTrie<V>, hi: IntTrie<V>) -> IntTrie<V>:
  match is_lo:
    case True{}:
      lo
    case False{}:
      hi

def it_get_go(-V: Data, fuel: Nat, t: IntTrie<V>, +k: U32, +s: U32) -> Maybe<&2, V>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match t:
        case ITEmp{}:
          None{}
        case ITLeaf{lk, lv}:
          it_get_leaf(V, U32.is_eq(lk, k), lv)
        case ITNode{lo, hi}:
          it_get_go(V, f, it_pick_branch(V, U32.is_eq(U32.and(s, 1), 0), lo, hi), k, U32.shr(s))

def it_get(-V: Data, t: IntTrie<V>, +k: U32) -> Maybe<&2, V>:
  it_get_go(V, 33n, t, k, k)

type ITZip<-V: Data> is Data:
  IZLo{hi: IntTrie<V>}
  IZHi{lo: IntTrie<V>}

def it_rebuild(-V: Data, z: List<&2, ITZip<V>>, acc: IntTrie<V>) -> IntTrie<V>:
  match z:
    case Nil{}:
      acc
    case Con{IZLo{hi}, rest}:
      it_rebuild(V, rest, ITNode{acc, hi})
    case Con{IZHi{lo}, rest}:
      it_rebuild(V, rest, ITNode{lo, acc})

type ITSplitSt<-V: Data> is Data:
  ISCont{lk: U32, ls: U32, lv: V, k: U32, s: U32, v: V, z: List<&2, ITZip<V>>}
  ISDone{t: IntTrie<V>}

def it_split_step(-V: Data, b0: Bool, b1: Bool, lk: U32, ls: U32, lv: V, k: U32, s: U32, v: V, z: List<&2, ITZip<V>>) -> ITSplitSt<V>:
  match b0 b1:
    case True{} True{}:
      ISCont{lk, U32.shr(ls), lv, k, U32.shr(s), v, Con{IZLo{ITEmp{}}, z}}
    case True{} False{}:
      ISDone{it_rebuild(V, z, ITNode{ITLeaf{lk, lv}, ITLeaf{k, v}})}
    case False{} True{}:
      ISDone{it_rebuild(V, z, ITNode{ITLeaf{k, v}, ITLeaf{lk, lv}})}
    case False{} False{}:
      ISCont{lk, U32.shr(ls), lv, k, U32.shr(s), v, Con{IZHi{ITEmp{}}, z}}

def it_split_loop(-V: Data, d: Nat, st: ITSplitSt<V>) -> IntTrie<V>:
  match d:
    case 0n:
      match st:
        case ISDone{t}:
          t
        case ISCont{_, _, _, k, _, v, z}:
          it_rebuild(V, z, ITLeaf{k, v})
    case 1n+d2:
      match st:
        case ISDone{t}:
          t
        case ISCont{lk, +ls, lv, k, +s, v, z}:
          it_split_loop(V, d2, it_split_step(V, U32.is_eq(U32.and(ls, 1), 0), U32.is_eq(U32.and(s, 1), 0), lk, ls, lv, k, s, v, z))

type ITSetSt<-V: Data> is Data:
  ITSetCont{sh: Nat, t: IntTrie<V>, k: U32, s: U32, v: V, z: List<&2, ITZip<V>>}
  ITSetDone{t: IntTrie<V>}

def it_set_leaf(-V: Data, eq: Bool, d: Nat, sh: Nat, +lk: U32, lv: V, k: U32, s: U32, v: V, z: List<&2, ITZip<V>>) -> ITSetSt<V>:
  match eq:
    case True{}:
      ITSetDone{it_rebuild(V, z, ITLeaf{k, v})}
    case False{}:
      ITSetDone{it_split_loop(V, d, ISCont{lk, U32.shrn(lk, sh), lv, k, s, v, z})}

def it_set_node(-V: Data, is_lo: Bool, sh: Nat, lo: IntTrie<V>, hi: IntTrie<V>, k: U32, s: U32, v: V, z: List<&2, ITZip<V>>) -> ITSetSt<V>:
  match is_lo:
    case True{}:
      ITSetCont{Nat.add(sh, 1n), lo, k, U32.shr(s), v, Con{IZLo{hi}, z}}
    case False{}:
      ITSetCont{Nat.add(sh, 1n), hi, k, U32.shr(s), v, Con{IZHi{lo}, z}}

def it_set_loop(-V: Data, d: Nat, st: ITSetSt<V>) -> IntTrie<V>:
  match d:
    case 0n:
      match st:
        case ITSetDone{t}:
          t
        case ITSetCont{_, _, k, _, v, z}:
          it_rebuild(V, z, ITLeaf{k, v})
    case Succ{+d2}:
      match st:
        case ITSetDone{t}:
          t
        case ITSetCont{sh, t, +k, +s, v, z}:
          match t:
            case ITEmp{}:
              it_rebuild(V, z, ITLeaf{k, v})
            case ITLeaf{+lk, lv}:
              it_set_loop(V, d2, it_set_leaf(V, U32.is_eq(lk, k), Nat.add(1n, d2), sh, lk, lv, k, s, v, z))
            case ITNode{lo, hi}:
              it_set_loop(V, d2, it_set_node(V, U32.is_eq(U32.and(s, 1), 0), sh, lo, hi, k, s, v, z))

def it_set(-V: Data, t: IntTrie<V>, +k: U32, v: V) -> IntTrie<V>:
  it_set_loop(V, 33n, ITSetCont{0n, t, k, k, v, Nil{}})

type NMEntry<-V: Data> is Data:
  NMEntry{key: List<&2, U32>, val: V}

type NameMap<-V: Data> is Data:
  NameMap{trie: IntTrie<List<&2, NMEntry<V>>>}

def nm_emp(-V: Data) -> NameMap<V>:
  NameMap{ITEmp{}}

def nm_bucket_get_if(-V: Data, rest: List<&2, NMEntry<V>>, eq: Bool, val: V, k: List<&2, U32>) -> Maybe<&2, V>:
  match rest eq:
    case _ True{}:
      Some{val}
    case Nil{} False{}:
      None{}
    case Con{NMEntry{ek, ev}, r2} False{}:
      +k2 = k
      nm_bucket_get_if(V, r2, u32_list_eq(ek, k2), ev, k2)

def nm_bucket_get(-V: Data, b: List<&2, NMEntry<V>>, k: List<&2, U32>) -> Maybe<&2, V>:
  match b:
    case Nil{}:
      None{}
    case Con{NMEntry{ek, ev}, rest}:
      +k2 = k
      nm_bucket_get_if(V, rest, u32_list_eq(ek, k2), ev, k2)

def nm_get_bucket(-V: Data, mb: Maybe<&2, List<&2, NMEntry<V>>>, k: List<&2, U32>) -> Maybe<&2, V>:
  match mb:
    case None{}:
      None{}
    case Some{b}:
      nm_bucket_get(V, b, k)

def nm_get(-V: Data, m: NameMap<V>, +k: List<&2, U32>) -> Maybe<&2, V>:
  match m:
    case NameMap{tr}:
      nm_get_bucket(V, it_get(List<&2, NMEntry<V>>, tr, name_hash(k)), k)

def maybe_is_some(-V: Data, m: Maybe<&2, V>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def nm_has(-V: Data, m: NameMap<V>, k: List<&2, U32>) -> Bool:
  maybe_is_some(V, nm_get(V, m, k))

def nm_bucket_push(-V: Data, eq: Bool, ek: List<&2, U32>, ev: V, acc: List<&2, NMEntry<V>>) -> List<&2, NMEntry<V>>:
  match eq:
    case True{}:
      acc
    case False{}:
      Con{NMEntry{ek, ev}, acc}

def nm_bucket_set_go(-V: Data, b: List<&2, NMEntry<V>>, +k: List<&2, U32>, v: V, acc: List<&2, NMEntry<V>>) -> List<&2, NMEntry<V>>:
  match b:
    case Nil{}:
      Con{NMEntry{k, v}, acc}
    case Con{NMEntry{+ek, ev}, rest}:
      nm_bucket_set_go(V, rest, k, v, nm_bucket_push(V, u32_list_eq(ek, k), ek, ev, acc))

def nm_set_bucket(-V: Data, mb: Maybe<&2, List<&2, NMEntry<V>>>, tr: IntTrie<List<&2, NMEntry<V>>>, h: U32, k: List<&2, U32>, v: V) -> NameMap<V>:
  match mb:
    case None{}:
      NameMap{it_set(List<&2, NMEntry<V>>, tr, h, Con{NMEntry{k, v}, Nil{}})}
    case Some{b}:
      NameMap{it_set(List<&2, NMEntry<V>>, tr, h, nm_bucket_set_go(V, b, k, v, Nil{}))}

def nm_set(-V: Data, m: NameMap<V>, +k: List<&2, U32>, v: V) -> NameMap<V>:
  match m:
    case NameMap{+tr}:
      +h = name_hash(k)
      nm_set_bucket(V, it_get(List<&2, NMEntry<V>>, tr, h), tr, h, k, v)

# ---- Quantity Algebra (exact match to bend2/bend.ts lines 611-636) ----

def quant_add(a: A.Quan, b: A.Quan) -> A.Quan:
  match a b:
    case A.QNone{} _:
      b
    case _ A.QNone{}:
      a
    case _ _:
      A.QMany{}

def quant_join(a: A.Quan, b: A.Quan) -> A.Quan:
  match a b:
    case A.QMany{} _:
      A.QMany{}
    case _ A.QMany{}:
      A.QMany{}
    case A.QNone{} _:
      b
    case _ _:
      a

def quant_dem(q: A.Quan, qt: A.Quan) -> A.Quan:
  match q:
    case A.QNone{}:
      A.QNone{}
    case _:
      qt

def quant_str(q: A.Quan) -> String:
  match q:
    case A.QNone{}:
      "-"
    case A.QLone{}:
      "1"
    case A.QMany{}:
      "+"

# ---- Core LTerm, Pattern, Body, Book AST ----

type CPVar is Data:
  CPVar{k: List<&2, U32>, i: U32, q: A.Quan}

type CPatt is Data:
  PV{v: CPVar}
  PC{k: List<&2, U32>, xs: List<&2, CPatt>}

type CTerm is Data:
  CVar{k: List<&2, U32>, i: U32, is_plus: Bool, ref_v: Maybe<&2, CTerm>}
  CRef{k: List<&2, U32>, offload: Bool}
  CSub{i: U32, v: CPatt, f: CTerm}
  CLet{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, CTerm>, f: CTerm}
  CTyp{g: CTerm}
  CQnt{}
  CQua{q: A.Quan}
  CMin{a: CTerm, b: CTerm}
  CAll{q: A.Quan, k: List<&2, U32>, i: U32, tyA: CTerm, tyB: CTerm}
  CLam{k: List<&2, U32>, i: U32, q: A.Quan, f: CTerm}
  CApp{f: CTerm, x: CTerm}
  CADT{k: List<&2, U32>, xs: List<&2, CTerm>, r: List<&2, List<&2, U32>>}
  CCtr{k: List<&2, U32>, xs: List<&2, CTerm>}
  CLitNat{v: U32}
  CLitU32{v: U32}
  CLitF32{bits: U32}
  CLitStr{cs: List<&2, U32>}
  CMat{k: List<&2, U32>, h: CTerm, m: CTerm}
  CEfq{}
  CEql{a: CTerm, b: CTerm, T: CTerm}
  CRfl{}
  CRwt{e: CTerm, p: CTerm, f: CTerm}
  CHol{k: List<&2, U32>}
  CAnn{x: CTerm, T: CTerm}

type CCase is Data:
  CCase{ps: List<&2, CPatt>, f: CBody}

type CBody is Data:
  CBMatch{es: List<&2, CTerm>, rs: List<&2, CCase>}
  CBLocal{ks: List<&2, CPatt>, q: A.Quan, vs: List<&2, CTerm>, f: CBody}
  CBTerm{t: CTerm}

type CCtrInfo is Data:
  CCtrInfo{k: List<&2, U32>, n: U32, T: CTerm, f: List<&2, U32>}

type CTLD is Data:
  CADTDecl{n: U32, g: U32, T: CTerm, ctrs: List<&2, CCtrInfo>, is_base: Bool}
  CDefDecl{n: U32, x: U32, T: CTerm, v: Maybe<&2, CTerm>, is_base: Bool, is_unsafe: Bool, foreign: Maybe<&2, List<&2, List<&2, U32>>>, ns: List<&2, U32>, is_law: Bool}

type CBook is Data:
  CBook{tlds: NameMap<CTLD>, ctrs: NameMap<CCtrInfo>, order: List<&2, List<&2, U32>>, order_len: U32}

def cbook_nil() -> CBook:
  CBook{nm_emp(CTLD), nm_emp(CCtrInfo), Nil{}, 0}

def rev_names(xs: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_names(rest, Con{x, acc})

def rev_cterms(xs: List<&2, CTerm>, acc: List<&2, CTerm>) -> List<&2, CTerm>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_cterms(rest, Con{x, acc})

def rev_cpatts(xs: List<&2, CPatt>, acc: List<&2, CPatt>) -> List<&2, CPatt>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_cpatts(rest, Con{x, acc})

def rev_cpvars(xs: List<&2, CPVar>, acc: List<&2, CPVar>) -> List<&2, CPVar>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_cpvars(rest, Con{x, acc})

def rev_quans(xs: List<&2, A.Quan>, acc: List<&2, A.Quan>) -> List<&2, A.Quan>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_quans(rest, Con{x, acc})

def rev_ccases(xs: List<&2, CCase>, acc: List<&2, CCase>) -> List<&2, CCase>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_ccases(rest, Con{x, acc})

def rev_cctrs(xs: List<&2, CCtrInfo>, acc: List<&2, CCtrInfo>) -> List<&2, CCtrInfo>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_cctrs(rest, Con{x, acc})

def app_cterms(xs: List<&2, CTerm>, ys: List<&2, CTerm>) -> List<&2, CTerm>:
  rev_cterms(rev_cterms(xs, Nil{}), ys)

def app_cpatts(xs: List<&2, CPatt>, ys: List<&2, CPatt>) -> List<&2, CPatt>:
  rev_cpatts(rev_cpatts(xs, Nil{}), ys)

def app_cpvars(xs: List<&2, CPVar>, ys: List<&2, CPVar>) -> List<&2, CPVar>:
  rev_cpvars(rev_cpvars(xs, Nil{}), ys)

def len_cterms_go(xs: List<&2, CTerm>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_cterms_go(rest, U32.add(acc, 1))

def len_cterms(xs: List<&2, CTerm>) -> U32:
  len_cterms_go(xs, 0)

def len_cpatts_go(xs: List<&2, CPatt>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_cpatts_go(rest, U32.add(acc, 1))

def len_cpatts(xs: List<&2, CPatt>) -> U32:
  len_cpatts_go(xs, 0)

# ---- Tail-Recursive CEK Alpha-Normalized S-Expr Printer ----

type EmitItem is Data:
  EIStr{s: String}
  EITerm{t: CTerm}
  EITermList{xs: List<&2, CTerm>, first: Bool}
  EIPatt{p: CPatt}
  EIPattList{xs: List<&2, CPatt>, first: Bool}
  EILetBinds{qs: List<&2, A.Quan>, ids: List<&2, U32>, first: Bool}
  EINameList{xs: List<&2, List<&2, U32>>, first: Bool}
  EICodepoints{cs: List<&2, U32>, first: Bool}

type EmitMach is Data:
  EMRun{stk: List<&2, EmitItem>, out: List<&2, String>}
  EMDone{out: List<&2, String>}

def emit_let_item(first: Bool, s_item: String, qr: List<&2, A.Quan>, ir: List<&2, U32>, rest: List<&2, EmitItem>, out: List<&2, String>) -> EmitMach:
  match first:
    case True{}:
      EMRun{Con{EILetBinds{qr, ir, False{}}, rest}, Con{s_item, out}}
    case False{}:
      EMRun{Con{EILetBinds{qr, ir, False{}}, rest}, Con{s_item, Con{" ", out}}}

def emit_one(item: EmitItem, rest: List<&2, EmitItem>, out: List<&2, String>) -> EmitMach:
  match item:
    case EIStr{s}:
      EMRun{rest, Con{s, out}}
    case EICodepoints{cs, first}:
      match cs first:
        case Nil{} _:
          EMRun{rest, out}
        case Con{c, more} True{}:
          EMRun{Con{EICodepoints{more, False{}}, rest}, Con{u32_show(c), out}}
        case Con{c, more} False{}:
          EMRun{Con{EICodepoints{more, False{}}, rest}, Con{u32_show(c), Con{",", out}}}
    case EINameList{xs, first}:
      match xs first:
        case Nil{} _:
          EMRun{rest, out}
        case Con{nm, more} True{}:
          EMRun{Con{EINameList{more, False{}}, rest}, Con{bytes_to_str(nm), out}}
        case Con{nm, more} False{}:
          EMRun{Con{EINameList{more, False{}}, rest}, Con{bytes_to_str(nm), Con{" ", out}}}
    case EILetBinds{qs, ids, first}:
      match qs ids:
        case Con{q, qr} Con{i, ir}:
          s_item = flatten_rev_chunks(Con{u32_show(i), Con{":", Con{quant_str(q), Nil{}}}}, SNil{})
          emit_let_item(first, s_item, qr, ir, rest, out)
        case _ _:
          EMRun{rest, out}
    case EITermList{xs, first}:
      match xs first:
        case Nil{} _:
          EMRun{rest, out}
        case Con{x, more} True{}:
          EMRun{Con{EITerm{x}, Con{EITermList{more, False{}}, rest}}, out}
        case Con{x, more} False{}:
          EMRun{Con{EITerm{x}, Con{EITermList{more, False{}}, rest}}, Con{" ", out}}
    case EIPattList{xs, first}:
      match xs first:
        case Nil{} _:
          EMRun{rest, out}
        case Con{x, more} True{}:
          EMRun{Con{EIPatt{x}, Con{EIPattList{more, False{}}, rest}}, out}
        case Con{x, more} False{}:
          EMRun{Con{EIPatt{x}, Con{EIPattList{more, False{}}, rest}}, Con{" ", out}}
    case EIPatt{p}:
      match p:
        case PV{CPVar{_, i, q}}:
          EMRun{Con{EIStr{")"}, rest}, Con{u32_show(i), Con{" ", Con{quant_str(q), Con{"(PV ", out}}}}}
        case PC{k, xs}:
          EMRun{Con{EIPattList{xs, True{}}, Con{EIStr{"])"}, rest}}, Con{" [", Con{bytes_to_str(k), Con{"(PC ", out}}}}
    case EITerm{t}:
      match t:
        case CVar{_, i, is_plus, _}:
          match is_plus:
            case True{}:
              EMRun{rest, Con{"(V-1)", out}}
            case False{}:
              EMRun{rest, Con{")", Con{u32_show(i), Con{"(V ", out}}}}
        case CRef{k, off}:
          match off:
            case True{}:
              EMRun{rest, Con{")", Con{bytes_to_str(k), Con{"(R! ", out}}}}
            case False{}:
              EMRun{rest, Con{")", Con{bytes_to_str(k), Con{"(R ", out}}}}
        case CSub{i, v, f}:
          EMRun{Con{EIPatt{v}, Con{EIStr{" "}, Con{EITerm{f}, Con{EIStr{")"}, rest}}}}, Con{" ", Con{u32_show(i), Con{"(Sub ", out}}}}
        case CLet{_, ids, qs, vs, f}:
          EMRun{Con{EILetBinds{qs, ids, True{}}, Con{EIStr{"] ["}, Con{EITermList{vs, True{}}, Con{EIStr{"] "}, Con{EITerm{f}, Con{EIStr{")"}, rest}}}}}}, Con{"(Let [", out}}
        case CTyp{g}:
          EMRun{Con{EITerm{g}, Con{EIStr{")"}, rest}}, Con{"(Typ ", out}}
        case CQnt{}:
          EMRun{rest, Con{"(Qnt)", out}}
        case CQua{q}:
          EMRun{rest, Con{")", Con{quant_str(q), Con{"(Qua ", out}}}}
        case CMin{a, b}:
          EMRun{Con{EITerm{a}, Con{EIStr{" "}, Con{EITerm{b}, Con{EIStr{")"}, rest}}}}, Con{"(Min ", out}}
        case CAll{q, _, i, tyA, tyB}:
          EMRun{Con{EITerm{tyA}, Con{EIStr{" "}, Con{EITerm{tyB}, Con{EIStr{")"}, rest}}}}, Con{" ", Con{u32_show(i), Con{" ", Con{quant_str(q), Con{"(All ", out}}}}}}
        case CLam{_, i, q, f}:
          EMRun{Con{EITerm{f}, Con{EIStr{")"}, rest}}, Con{" ", Con{u32_show(i), Con{" ", Con{quant_str(q), Con{"(Lam ", out}}}}}}
        case CApp{f, x}:
          EMRun{Con{EITerm{f}, Con{EIStr{" "}, Con{EITerm{x}, Con{EIStr{")"}, rest}}}}, Con{"(App ", out}}
        case CADT{k, xs, r}:
          EMRun{Con{EITermList{xs, True{}}, Con{EIStr{"] ["}, Con{EINameList{r, True{}}, Con{EIStr{"])"}, rest}}}}, Con{" [", Con{bytes_to_str(k), Con{"(ADT ", out}}}}
        case CCtr{k, xs}:
          EMRun{Con{EITermList{xs, True{}}, Con{EIStr{"])"}, rest}}, Con{" [", Con{bytes_to_str(k), Con{"(Ctr ", out}}}}
        case CLitNat{v}:
          EMRun{rest, Con{")", Con{u32_show(v), Con{"(Nat ", out}}}}
        case CLitU32{v}:
          EMRun{rest, Con{")", Con{u32_show(v), Con{"(U32 ", out}}}}
        case CLitF32{bits}:
          EMRun{rest, Con{")", Con{u32_show(bits), Con{"(F32 ", out}}}}
        case CLitStr{cs}:
          EMRun{Con{EICodepoints{cs, True{}}, Con{EIStr{")"}, rest}}, Con{"(Str ", out}}
        case CMat{k, h, m}:
          EMRun{Con{EITerm{h}, Con{EIStr{" "}, Con{EITerm{m}, Con{EIStr{")"}, rest}}}}, Con{" ", Con{bytes_to_str(k), Con{"(Mat ", out}}}}
        case CEfq{}:
          EMRun{rest, Con{"(Efq)", out}}
        case CEql{a, b, T}:
          EMRun{Con{EITerm{a}, Con{EIStr{" "}, Con{EITerm{b}, Con{EIStr{" "}, Con{EITerm{T}, Con{EIStr{")"}, rest}}}}}}, Con{"(Eql ", out}}
        case CRfl{}:
          EMRun{rest, Con{"(Rfl)", out}}
        case CRwt{e, p, f}:
          EMRun{Con{EITerm{e}, Con{EIStr{" "}, Con{EITerm{p}, Con{EIStr{" "}, Con{EITerm{f}, Con{EIStr{")"}, rest}}}}}}, Con{"(Rwt ", out}}
        case CHol{k}:
          EMRun{rest, Con{")", Con{bytes_to_str(k), Con{"(Hol ", out}}}}
        case CAnn{x, T}:
          EMRun{Con{EITerm{x}, Con{EIStr{" "}, Con{EITerm{T}, Con{EIStr{")"}, rest}}}}, Con{"(Ann ", out}}

def emit_loop(fuel: Nat, mach: EmitMach) -> List<&2, String>:
  match fuel:
    case 0n:
      Con{"<EMIT_OOF>", Nil{}}
    case 1n+f:
      match mach:
        case EMDone{out}:
          out
        case EMRun{stk, out}:
          match stk:
            case Nil{}:
              out
            case Con{it, rest}:
              emit_loop(f, emit_one(it, rest, out))

def emit_term_chunks(t: CTerm, out: List<&2, String>) -> List<&2, String>:
  emit_loop(20000000n, EMRun{Con{EITerm{t}, Nil{}}, out})

def emit_sep_comma(first: Bool, out: List<&2, String>) -> List<&2, String>:
  match first:
    case True{}:
      out
    case False{}:
      Con{", ", out}

def emit_ctrs_chunks(cs: List<&2, CCtrInfo>, first: Bool, out: List<&2, String>) -> List<&2, String>:
  match cs:
    case Nil{}:
      out
    case Con{CCtrInfo{ck, cn, cT, _}, rest}:
      o1 = emit_sep_comma(first, out)
      o2 : List<&2, String> = Con{" ", Con{u32_show(cn), Con{"/", Con{bytes_to_str(ck), o1}}}}
      o3 = emit_term_chunks(cT, o2)
      emit_ctrs_chunks(rest, False{}, o3)

def emit_foreign_chunks(mf: Maybe<&2, List<&2, List<&2, U32>>>, out: List<&2, String>) -> List<&2, String>:
  match mf:
    case None{}:
      Con{"0", out}
    case Some{ps}:
      o1 : List<&2, String> = Con{"[", out}
      o2 = emit_loop(100000n, EMRun{Con{EINameList{ps, True{}}, Nil{}}, o1})
      Con{"]", o2}

def bool_bit(b: Bool) -> String:
  match b:
    case True{}:
      "1"
    case False{}:
      "0"

def emit_opt_val(mv: Maybe<&2, CTerm>, out: List<&2, String>) -> List<&2, String>:
  match mv:
    case None{}:
      Con{" NONE", out}
    case Some{v}:
      emit_term_chunks(v, Con{" ", out})

def emit_tld_line(k: List<&2, U32>, tld: CTLD) -> String:
  match tld:
    case CADTDecl{n, g, T, ctrs, _}:
      o0 : List<&2, String> = Con{" ", Con{u32_show(g), Con{" ", Con{u32_show(n), Con{" ", Con{bytes_to_str(k), Con{"ADT ", Nil{}}}}}}}}
      o1 = emit_term_chunks(T, o0)
      o2 = emit_ctrs_chunks(ctrs, True{}, Con{" [", o1})
      flatten_rev_chunks(Con{"]", o2}, SNil{})
    case CDefDecl{n, x, T, mv, _, is_un, mf, _, is_law}:
      o0 : List<&2, String> = Con{" ", Con{bool_bit(is_law), Con{" ", Con{bool_bit(is_un), Con{" ", Con{u32_show(x), Con{" ", Con{u32_show(n), Con{" ", Con{bytes_to_str(k), Con{"DEF ", Nil{}}}}}}}}}}}}
      o1 = emit_foreign_chunks(mf, o0)
      o2 = emit_term_chunks(T, Con{" ", o1})
      o3 = emit_opt_val(mv, o2)
      flatten_rev_chunks(o3, SNil{})

type DropSt is Data:
  DropCont{xs: List<&2, List<&2, U32>>, n: U32}
  DropDone{xs: List<&2, List<&2, U32>>}

def drop_step(is_z: Bool, xs: List<&2, List<&2, U32>>, n: U32) -> DropSt:
  match is_z:
    case True{}:
      DropDone{xs}
    case False{}:
      match xs:
        case Nil{}:
          DropDone{Nil{}}
        case Con{_, rest}:
          DropCont{rest, U32.sub(n, 1)}

def drop_names_loop(fuel: Nat, st: DropSt) -> List<&2, List<&2, U32>>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match st:
        case DropDone{xs}:
          xs
        case DropCont{xs, +n}:
          drop_names_loop(f, drop_step(U32.is_eq(n, 0), xs, n))

def drop_names(xs: List<&2, List<&2, U32>>, n: U32) -> List<&2, List<&2, U32>>:
  drop_names_loop(2000000n, DropCont{xs, n})

def rev_strs(xs: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_strs(rest, Con{x, acc})

def emit_order_push(mt: Maybe<&2, CTLD>, k: List<&2, U32>, acc: List<&2, String>) -> List<&2, String>:
  match mt:
    case None{}:
      acc
    case Some{tld}:
      Con{emit_tld_line(k, tld), acc}

def emit_order_go(ks: List<&2, List<&2, U32>>, +tlds: NameMap<CTLD>, acc: List<&2, String>) -> List<&2, String>:
  match ks:
    case Nil{}:
      rev_strs(acc, Nil{})
    case Con{+k, rest}:
      emit_order_go(rest, tlds, emit_order_push(nm_get(CTLD, tlds, k), k, acc))

def emit_book_lines(bk: CBook, n0: U32) -> List<&2, String>:
  match bk:
    case CBook{tlds, _, order, _}:
      ks = drop_names(rev_names(order, Nil{}), n0)
      emit_order_go(ks, tlds, Nil{})
