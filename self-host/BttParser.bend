# Pure Bend 2 Streaming UTF-8 .bendtt Text Parser (Zero TypeScript/Bun Dependency)
# Exact 1-to-1 mirror of foundations/BendCore/Parser.lean using a single tail-recursive
# CEK parser + O(1) 12-bit FNV-1a NameTrie interner (zero String allocs on hot path).
import Base
import ./BttSyntax.bend as S

# ---- O(1) 12-bit FNV-1a Interner ----

type NameItem is Data:
  NameItem{id: U32, bytes: List<&2, U32>}

type NameTrie is Data:
  NTEmpty{}
  NTLeaf{xs: List<&2, NameItem>}
  NTNode{l: NameTrie, r: NameTrie}

type Intern is Data:
  Intern{by_hash: NameTrie, by_id: NameTrie, next_id: U32}

def fnv_go(bs: List<&2, U32>, acc: U32) -> U32:
  match bs:
    case Nil{}:
      acc
    case Con{b, rest}:
      fnv_go(rest, U32.mul(U32.xor(acc, b), 16777619))

def fnv_hash(bs: List<&2, U32>) -> U32:
  fnv_go(bs, 2166136261)

def pick_opt_u32(c: Bool, a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match c:
    case True{}:
      a
    case False{}:
      b

def pick_opt_bs(c: Bool, a: Maybe<&2, List<&2, U32>>, b: Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match c:
    case True{}:
      a
    case False{}:
      b

def ni_find_bytes(xs: List<&2, NameItem>, found: Maybe<&2, U32>, +bs: List<&2, U32>) -> Maybe<&2, U32>:
  match xs:
    case Nil{}:
      found
    case Con{NameItem{id, nbs}, rest}:
      match found:
        case Some{i}:
          Some{i}
        case None{}:
          ni_find_bytes(rest, pick_opt_u32(S.u32_list_eq(nbs, bs), Some{id}, None{}), bs)

def ni_find_id(xs: List<&2, NameItem>, found: Maybe<&2, List<&2, U32>>, +id: U32) -> Maybe<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      found
    case Con{NameItem{nid, nbs}, rest}:
      match found:
        case Some{s}:
          Some{s}
        case None{}:
          ni_find_id(rest, pick_opt_bs(U32.is_eq(nid, id), Some{nbs}, None{}), id)

def nt_pick(z: Bool, l: NameTrie, r: NameTrie) -> NameTrie:
  match z:
    case True{}:
      l
    case False{}:
      r

def nt_get_bytes(depth: Nat, t: NameTrie, +rem: U32, +bs: List<&2, U32>) -> Maybe<&2, U32>:
  match depth:
    case 0n:
      match t:
        case NTLeaf{xs}:
          ni_find_bytes(xs, None{}, bs)
        case _:
          None{}
    case 1n+d:
      match t:
        case NTEmpty{}:
          None{}
        case NTLeaf{xs}:
          ni_find_bytes(xs, None{}, bs)
        case NTNode{l, r}:
          nt_get_bytes(d, nt_pick(U32.is_eq(U32.and(rem, 1), 0), l, r), U32.shr(rem), bs)

def nt_get_id(depth: Nat, t: NameTrie, +rem: U32, +id: U32) -> Maybe<&2, List<&2, U32>>:
  match depth:
    case 0n:
      match t:
        case NTLeaf{xs}:
          ni_find_id(xs, None{}, id)
        case _:
          None{}
    case 1n+d:
      match t:
        case NTEmpty{}:
          None{}
        case NTLeaf{xs}:
          ni_find_id(xs, None{}, id)
        case NTNode{l, r}:
          nt_get_id(d, nt_pick(U32.is_eq(U32.and(rem, 1), 0), l, r), U32.shr(rem), id)

type NTZip is Data:
  NZL{r: NameTrie}
  NZR{l: NameTrie}

def nt_unzip(zs: List<&2, NTZip>, t: NameTrie) -> NameTrie:
  match zs:
    case Nil{}:
      t
    case Con{NZL{r}, rest}:
      nt_unzip(rest, NTNode{t, r})
    case Con{NZR{l}, rest}:
      nt_unzip(rest, NTNode{l, t})

type NTDown is Data:
  NTDown{sub: NameTrie, z: NTZip}

def nt_down(z: Bool, l: NameTrie, r: NameTrie) -> NTDown:
  match z:
    case True{}:
      NTDown{l, NZL{r}}
    case False{}:
      NTDown{r, NZR{l}}

def nt_dsub(d: NTDown) -> NameTrie:
  match d:
    case NTDown{s, _}:
      s

def nt_dz(d: NTDown) -> NTZip:
  match d:
    case NTDown{_, z}:
      z

def nt_ins(depth: Nat, t: NameTrie, +rem: U32, item: NameItem, zs: List<&2, NTZip>) -> NameTrie:
  match depth:
    case 0n:
      match t:
        case NTLeaf{xs}:
          nt_unzip(zs, NTLeaf{Con{item, xs}})
        case _:
          nt_unzip(zs, NTLeaf{Con{item, Nil{}}})
    case 1n+d:
      match t:
        case NTNode{l, r}:
          +dn = nt_down(U32.is_eq(U32.and(rem, 1), 0), l, r)
          nt_ins(d, nt_dsub(dn), U32.shr(rem), item, Con{nt_dz(dn), zs})
        case _:
          +dn = nt_down(U32.is_eq(U32.and(rem, 1), 0), NTEmpty{}, NTEmpty{})
          nt_ins(d, nt_dsub(dn), U32.shr(rem), item, Con{nt_dz(dn), zs})

type InternRes is Data:
  InternRes{id: U32, tbl: Intern}

def intern_hit(m: Maybe<&2, U32>, +h: U32, +bs: List<&2, U32>, tbl: Intern) -> InternRes:
  match m:
    case Some{id}:
      InternRes{id, tbl}
    case None{}:
      match tbl:
        case Intern{bh, bi, +nid}:
          +it : NameItem = NameItem{nid, bs}
          bh2 = nt_ins(12n, bh, h, it, Nil{})
          bi2 = nt_ins(12n, bi, nid, it, Nil{})
          InternRes{nid, Intern{bh2, bi2, U32.add(nid, 1)}}

def intern_id(tbl: Intern, +bs: List<&2, U32>) -> InternRes:
  match tbl:
    case Intern{+bh, bi, nid}:
      +h = fnv_hash(bs)
      intern_hit(nt_get_bytes(12n, bh, h, bs), h, bs, Intern{bh, bi, nid})

def intern_seed(tbl: Intern, +id: U32, +bs: List<&2, U32>) -> Intern:
  match tbl:
    case Intern{bh, bi, nid}:
      +h = fnv_hash(bs)
      +it : NameItem = NameItem{id, bs}
      Intern{nt_ins(12n, bh, h, it, Nil{}), nt_ins(12n, bi, id, it, Nil{}), nid}

def intern_init() -> Intern:
  t0 : Intern = Intern{NTEmpty{}, NTEmpty{}, 4}
  t1 = intern_seed(t0, 0, Con{81, Con{48, Nil{}}})
  t2 = intern_seed(t1, 1, Con{81, Con{49, Nil{}}})
  t3 = intern_seed(t2, 2, Con{81, Con{50, Nil{}}})
  intern_seed(t3, 3, Con{40, Con{41, Nil{}}})

def bytes_to_str(bs: List<&2, U32>) -> String:
  match bs:
    case Nil{}:
      SNil{}
    case Con{b, rest}:
      SCon{Char.from_u32(b), bytes_to_str(rest)}

def opt_bytes_to_str(m: Maybe<&2, List<&2, U32>>) -> String:
  match m:
    case None{}:
      "<unknown>"
    case Some{bs}:
      bytes_to_str(bs)

def intern_name(tbl: Intern, +id: U32) -> String:
  match tbl:
    case Intern{_, bi, _}:
      opt_bytes_to_str(nt_get_id(12n, bi, id, id))

# ---- Lazy O(1)-step Byte Scanner (zero eager list scans) ----

def is_ws(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 32), Bool.or(U32.is_eq(c, 10), Bool.or(U32.is_eq(c, 9), U32.is_eq(c, 13))))

def is_name_char(+c: U32) -> Bool:
  d = Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57))
  u = Bool.and(U32.is_ge(c, 65), U32.is_le(c, 90))
  l = Bool.and(U32.is_ge(c, 97), U32.is_le(c, 122))
  Bool.or(d, Bool.or(u, Bool.or(l, Bool.or(U32.is_eq(c, 95), U32.is_eq(c, 46)))))

type SkipSt is Data:
  SCont{bs: List<&2, U32>, cmt: Bool}
  SDone{bs: List<&2, U32>}

def skip_ws_if(ws: Bool, b: U32, rest: List<&2, U32>) -> SkipSt:
  match ws:
    case True{}:
      SCont{rest, False{}}
    case False{}:
      SDone{Con{b, rest}}

def skip_cmt_if(is_hash: Bool, +b: U32, rest: List<&2, U32>) -> SkipSt:
  match is_hash:
    case True{}:
      SCont{rest, True{}}
    case False{}:
      skip_ws_if(is_ws(b), b, rest)

def skip_step(bs: List<&2, U32>, cmt: Bool) -> SkipSt:
  match bs:
    case Nil{}:
      SDone{Nil{}}
    case Con{+b, rest}:
      match cmt:
        case True{}:
          SCont{rest, Bool.not(U32.is_eq(b, 10))}
        case False{}:
          skip_cmt_if(U32.is_eq(b, 35), b, rest)

def skip_loop(fuel: Nat, st: SkipSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match st:
        case SDone{bs}:
          bs
        case SCont{bs, cmt}:
          skip_loop(f, skip_step(bs, cmt))

def skip_ws(bs: List<&2, U32>) -> List<&2, U32>:
  skip_loop(33554432n, SCont{bs, False{}})

def rev_u32_acc(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_u32_acc(rest, Con{x, acc})

type NameSt is Data:
  NCont{bs: List<&2, U32>, acc: List<&2, U32>}
  NDone{name: List<&2, U32>, rest: List<&2, U32>}

def name_step_if(ok: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>) -> NameSt:
  match ok:
    case True{}:
      NCont{rest, Con{b, acc}}
    case False{}:
      NDone{rev_u32_acc(acc, Nil{}), Con{b, rest}}

def name_step(bs: List<&2, U32>, acc: List<&2, U32>) -> NameSt:
  match bs:
    case Nil{}:
      NDone{rev_u32_acc(acc, Nil{}), Nil{}}
    case Con{+b, rest}:
      name_step_if(is_name_char(b), b, rest, acc)

def name_loop(fuel: Nat, st: NameSt) -> NameSt:
  match fuel:
    case 0n:
      st
    case 1n+f:
      match st:
        case NDone{n, r}:
          NDone{n, r}
        case NCont{bs, acc}:
          name_loop(f, name_step(bs, acc))

type ReadNameRes is Data:
  RNOk{id: U32, tbl: Intern, rest: List<&2, U32>, is_opaque: Bool}
  RNErr{}

def is_opaque_bytes(bs: List<&2, U32>) -> Bool:
  match bs:
    case Con{111, Con{112, Con{97, Con{113, Con{117, Con{101, Nil{}}}}}}}:
      True{}
    case _:
      False{}

def finish_read_name_ir(ir: InternRes, rest: List<&2, U32>, is_opq: Bool) -> ReadNameRes:
  match ir:
    case InternRes{id, tbl2}:
      RNOk{id, tbl2, rest, is_opq}

def finish_read_name(st: NameSt, tbl: Intern) -> ReadNameRes:
  match st:
    case NDone{Nil{}, _}:
      RNErr{}
    case NDone{+name, rest}:
      finish_read_name_ir(intern_id(tbl, name), rest, is_opaque_bytes(name))
    case _:
      RNErr{}

def read_name(bs: List<&2, U32>, tbl: Intern) -> ReadNameRes:
  finish_read_name(name_loop(4096n, NCont{skip_ws(bs), Nil{}}), tbl)

def read_label_after_dot(ok: Bool, rest: List<&2, U32>, tbl: Intern) -> ReadNameRes:
  match ok:
    case True{}:
      read_name(rest, tbl)
    case False{}:
      RNErr{}

def read_label_key_nonunit(bs: List<&2, U32>, tbl: Intern) -> ReadNameRes:
  match bs:
    case Con{b, rest}:
      read_label_after_dot(U32.is_eq(b, 46), rest, tbl)
    case Nil{}:
      RNErr{}

def read_label_unit_if(is_unit: Bool, key: Bool, orig: List<&2, U32>, after2: List<&2, U32>, tbl: Intern) -> ReadNameRes:
  match is_unit:
    case True{}:
      RNOk{3, tbl, after2, False{}}
    case False{}:
      match key:
        case True{}:
          read_label_key_nonunit(orig, tbl)
        case False{}:
          read_name(orig, tbl)

def read_label_go(bs: List<&2, U32>, key: Bool, tbl: Intern) -> ReadNameRes:
  match bs:
    case Con{+b0, Con{+b1, +rest}}:
      read_label_unit_if(Bool.and(U32.is_eq(b0, 40), U32.is_eq(b1, 41)), key, Con{b0, Con{b1, rest}}, rest, tbl)
    case other:
      match key:
        case True{}:
          read_label_key_nonunit(other, tbl)
        case False{}:
          read_name(other, tbl)

def read_label(bs: List<&2, U32>, key: Bool, tbl: Intern) -> ReadNameRes:
  read_label_go(skip_ws(bs), key, tbl)

type QuanRes is Data:
  QuanRes{q: S.Quan, rest: List<&2, U32>}

def read_quan_plus(is_plus: Bool, b: U32, rest: List<&2, U32>) -> QuanRes:
  match is_plus:
    case True{}:
      QuanRes{S.Q2{}, rest}
    case False{}:
      QuanRes{S.Q1{}, Con{b, rest}}

def read_quan_minus(is_minus: Bool, +b: U32, rest: List<&2, U32>) -> QuanRes:
  match is_minus:
    case True{}:
      QuanRes{S.Q0{}, rest}
    case False{}:
      read_quan_plus(U32.is_eq(b, 43), b, rest)

def read_quan_go(bs: List<&2, U32>) -> QuanRes:
  match bs:
    case Nil{}:
      QuanRes{S.Q1{}, Nil{}}
    case Con{+b, rest}:
      read_quan_minus(U32.is_eq(b, 45), b, rest)

def read_quan(bs: List<&2, U32>) -> QuanRes:
  read_quan_go(skip_ws(bs))

def eat1_if(eq: Bool, rest: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match eq:
    case True{}:
      Some{rest}
    case False{}:
      None{}

def eat1_go(bs: List<&2, U32>, ch: U32) -> Maybe<&2, List<&2, U32>>:
  match bs:
    case Con{b, rest}:
      eat1_if(U32.is_eq(b, ch), rest)
    case Nil{}:
      None{}

def eat1(bs: List<&2, U32>, ch: U32) -> Maybe<&2, List<&2, U32>>:
  eat1_go(skip_ws(bs), ch)

def eat2_go(bs: List<&2, U32>, c0: U32, c1: U32) -> Maybe<&2, List<&2, U32>>:
  match bs:
    case Con{b0, Con{b1, rest}}:
      eat1_if(Bool.and(U32.is_eq(b0, c0), U32.is_eq(b1, c1)), rest)
    case _:
      None{}

def eat2(bs: List<&2, U32>, c0: U32, c1: U32) -> Maybe<&2, List<&2, U32>>:
  eat2_go(skip_ws(bs), c0, c1)

def eat3_go(bs: List<&2, U32>, c0: U32, c1: U32, c2: U32) -> Maybe<&2, List<&2, U32>>:
  match bs:
    case Con{b0, Con{b1, Con{b2, rest}}}:
      eat1_if(Bool.and(U32.is_eq(b0, c0), Bool.and(U32.is_eq(b1, c1), U32.is_eq(b2, c2))), rest)
    case _:
      None{}

def eat3(bs: List<&2, U32>, c0: U32, c1: U32, c2: U32) -> Maybe<&2, List<&2, U32>>:
  eat3_go(skip_ws(bs), c0, c1, c2)

def find_var_go(vs: List<&2, U32>, found: Maybe<&2, U32>, +k: U32, +idx: U32) -> Maybe<&2, U32>:
  match vs:
    case Nil{}:
      found
    case Con{v, rest}:
      match found:
        case Some{i}:
          Some{i}
        case None{}:
          find_var_go(rest, pick_opt_u32(U32.is_eq(v, k), Some{idx}, None{}), k, U32.add(idx, 1))

def var_or_ref(m: Maybe<&2, U32>, k: U32) -> S.Term:
  match m:
    case Some{i}:
      S.TVar{i}
    case None{}:
      S.TRef{k}

# ---- Single Tail-Recursive CEK .bendtt Parser ----

type PState is Data:
  PSDef{defs: List<&2, S.Def>}
  PSTerm{vs: List<&2, U32>}
  PSTup{vs: List<&2, U32>, top: Bool}
  PSArgs{vs: List<&2, U32>, f: S.Term}
  PSEnum{ks: List<&2, U32>}
  PSRet{t: S.Term}

type PK is Data:
  PKDefT{defs: List<&2, S.Def>, id: U32, opq: Bool}
  PKDefV{defs: List<&2, S.Def>, id: U32, opq: Bool, T: S.Term}
  PKBraceA{vs: List<&2, U32>}
  PKBraceEqlB{vs: List<&2, U32>, a: S.Term}
  PKBraceEqlT{a: S.Term, b: S.Term}
  PKBraceAnnT{a: S.Term}
  PKTypQ{}
  PKLetV{vs: List<&2, U32>, q: S.Quan, k: U32}
  PKLetF{q: S.Quan, v: S.Term}
  PKBindA{vs: List<&2, U32>, is_all: Bool, q: S.Quan, k: U32}
  PKBindB{is_all: Bool, q: S.Quan, A: S.Term}
  PKLamF{q: S.Quan}
  PKPrjH{}
  PKMatH{vs: List<&2, U32>, k: U32}
  PKMatM{k: U32, h: S.Term}
  PKTupA{vs: List<&2, U32>, top: Bool, q: S.Quan}
  PKTupB{q: S.Quan, a: S.Term}
  PKMinB{a: S.Term}
  PKArgX{vs: List<&2, U32>, f: S.Term, q: S.Quan}
  PKRwtE{vs: List<&2, U32>}
  PKRwtP{vs: List<&2, U32>, e: S.Term}
  PKRwtF{e: S.Term, P: S.Term}

type ParsedBook is Data:
  ParsedBook{defs: List<&2, S.Def>, tbl: Intern}

type PMach is Data:
  PMRun{bs: List<&2, U32>, tbl: Intern, st: PState, ks: List<&2, PK>}
  PMDone{pb: ParsedBook}
  PMErr{msg: String}

def pm_eat1(m: Maybe<&2, List<&2, U32>>, tbl: Intern, st: PState, ks: List<&2, PK>, err: String) -> PMach:
  match m:
    case None{}:
      PMErr{err}
    case Some{r}:
      PMRun{r, tbl, st, ks}

# ---- Top-level def header ----

def p_def_after_name2(rn: ReadNameRes, defs: List<&2, S.Def>, opq: Bool) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected def name"}
    case RNOk{id, tbl2, rest, _}:
      pm_eat1(eat1(rest, 58), tbl2, PSTerm{Nil{}}, Con{PKDefT{defs, id, opq}, Nil{}}, "parse error: expected ':'")

def p_def_check_opq(is_opq_kw: Bool, id: U32, tbl: Intern, rest: List<&2, U32>, defs: List<&2, S.Def>) -> PMach:
  match is_opq_kw:
    case True{}:
      p_def_after_name2(read_name(rest, tbl), defs, True{})
    case False{}:
      pm_eat1(eat1(rest, 58), tbl, PSTerm{Nil{}}, Con{PKDefT{defs, id, False{}}, Nil{}}, "parse error: expected ':'")

def peek_is_colon(bs: List<&2, U32>) -> Bool:
  match bs:
    case Con{b, _}:
      U32.is_eq(b, 58)
    case Nil{}:
      False{}

def p_def_after_name1(rn: ReadNameRes, defs: List<&2, S.Def>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected def name"}
    case RNOk{id, tbl2, rest, is_opq}:
      +r2 = skip_ws(rest)
      p_def_check_opq(Bool.and(is_opq, Bool.not(peek_is_colon(r2))), id, tbl2, r2, defs)

def p_step_def(bs: List<&2, U32>, tbl: Intern, defs: List<&2, S.Def>) -> PMach:
  match bs:
    case Nil{}:
      PMDone{ParsedBook{S.rev_defs_acc(defs, Nil{}), tbl}}
    case non_empty:
      p_def_after_name1(read_name(non_empty, tbl), defs)

# ---- Term dispatch ----

def p_name_term(rn: ReadNameRes, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected term"}
    case RNOk{+id, tbl2, rest, _}:
      PMRun{rest, tbl2, PSRet{var_or_ref(find_var_go(vs, None{}, id, 0), id)}, ks}

def p_brace_after_eq(m: Maybe<&2, List<&2, U32>>, rest_orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      pm_eat1(eat1(r2, 125), tbl, PSRet{S.TRfl{}}, ks, "parse error: expected '}'")
    case None{}:
      +vs2 = vs
      PMRun{rest_orig, tbl, PSTerm{vs2}, Con{PKBraceA{vs2}, ks}}

def p_typ_2(is2: Bool, b: U32, rest: List<&2, U32>, tbl: Intern, ks: List<&2, PK>) -> PMach:
  match is2:
    case True{}:
      PMRun{rest, tbl, PSRet{S.T2()}, ks}
    case False{}:
      pm_eat1(eat1_if(U32.is_eq(b, 49), rest), tbl, PSRet{S.T1()}, ks, "parse error: expected '*1', '*2' or '*(...)'")

def p_typ_lp(is_lp: Bool, +b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_lp:
    case True{}:
      PMRun{rest, tbl, PSTerm{vs}, Con{PKTypQ{}, ks}}
    case False{}:
      p_typ_2(U32.is_eq(b, 50), b, rest, tbl, ks)

def p_typ_go(bs: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match bs:
    case Nil{}:
      PMErr{"parse error: expected after '*'"}
    case Con{+b, rest}:
      p_typ_lp(U32.is_eq(b, 40), b, rest, tbl, vs, ks)

def p_let_name(rn: ReadNameRes, q: S.Quan, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected let var name"}
    case RNOk{k, tbl2, rest, _}:
      +vs2 = vs
      pm_eat1(eat1(rest, 61), tbl2, PSTerm{vs2}, Con{PKLetV{vs2, q, k}, ks}, "parse error: expected '='")

def p_let_q(qr: QuanRes, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match qr:
    case QuanRes{q, rest}:
      p_let_name(read_name(rest, tbl), q, vs, ks)

def p_bind_name(rn: ReadNameRes, is_all: Bool, q: S.Quan, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected binder var name"}
    case RNOk{k, tbl2, rest, _}:
      +vs2 = vs
      pm_eat1(eat1(rest, 58), tbl2, PSTerm{vs2}, Con{PKBindA{vs2, is_all, q, k}, ks}, "parse error: expected ':'")

def p_bind_q(qr: QuanRes, is_all: Bool, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match qr:
    case QuanRes{q, rest}:
      p_bind_name(read_name(rest, tbl), is_all, q, vs, ks)

def p_lam_name(rn: ReadNameRes, q: S.Quan, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected lambda var name"}
    case RNOk{k, tbl2, rest, _}:
      pm_eat1(eat2(rest, 61, 62), tbl2, PSTerm{Con{k, vs}}, Con{PKLamF{q}, ks}, "parse error: expected '=>'")

def p_lam_q(qr: QuanRes, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match qr:
    case QuanRes{q, rest}:
      p_lam_name(read_name(rest, tbl), q, vs, ks)

def p_match_lab(rn: ReadNameRes, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected match label"}
    case RNOk{k, tbl2, rest, _}:
      +vs2 = vs
      pm_eat1(eat1(rest, 58), tbl2, PSTerm{vs2}, Con{PKMatH{vs2, k}, ks}, "parse error: expected ':'")

def p_match_prj(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      pm_eat1(eat1(r2, 58), tbl, PSTerm{vs}, Con{PKPrjH{}, ks}, "parse error: expected ':'")
    case None{}:
      p_match_lab(read_label(orig, True{}, tbl), vs, ks)

def p_match_efq(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      PMRun{r2, tbl, PSRet{S.TEfq{}}, ks}
    case None{}:
      +o2 = orig
      p_match_prj(eat3(o2, 40, 44, 41), o2, tbl, vs, ks)

def p_lam_brace(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{+r2}:
      p_match_efq(eat1(r2, 125), r2, tbl, vs, ks)
    case None{}:
      p_lam_q(read_quan(orig), tbl, vs, ks)

def p_paren_unit(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      PMRun{r2, tbl, PSRet{S.TLab{3}}, ks}
    case None{}:
      PMRun{orig, tbl, PSTup{vs, True{}}, ks}

def p_lab_term(rn: ReadNameRes, ks: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected label"}
    case RNOk{k, tbl2, rest, _}:
      PMRun{rest, tbl2, PSRet{S.TLab{k}}, ks}

def p_utf8_lam(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{+r2}:
      p_lam_brace(eat1(r2, 123), r2, tbl, vs, ks)
    case None{}:
      p_name_term(read_name(orig, tbl), vs, ks)

def p_utf8_sig(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      p_bind_q(read_quan(r2), False{}, tbl, vs, ks)
    case None{}:
      +o2 = orig
      p_utf8_lam(eat2(o2, 206, 187), o2, tbl, vs, ks)

def p_utf8_all(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      p_bind_q(read_quan(r2), True{}, tbl, vs, ks)
    case None{}:
      +o2 = orig
      p_utf8_sig(eat2(o2, 206, 163), o2, tbl, vs, ks)

def p_term_pct(is_pct: Bool, b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_pct:
    case True{}:
      +vs2 = vs
      PMRun{rest, tbl, PSTerm{vs2}, Con{PKRwtE{vs2}, ks}}
    case False{}:
      p_name_term(read_name(Con{b, rest}, tbl), vs, ks)

def p_term_dot(is_dot: Bool, +b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_dot:
    case True{}:
      p_lab_term(read_label(Con{b, rest}, True{}, tbl), ks)
    case False{}:
      p_term_pct(U32.is_eq(b, 37), b, rest, tbl, vs, ks)

def p_term_lt(is_lt: Bool, +b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_lt:
    case True{}:
      PMRun{rest, tbl, PSEnum{Nil{}}, ks}
    case False{}:
      p_term_dot(U32.is_eq(b, 46), b, rest, tbl, vs, ks)

def p_term_lp(is_lp: Bool, +b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_lp:
    case True{}:
      +r2 = rest
      p_paren_unit(eat1(r2, 41), r2, tbl, vs, ks)
    case False{}:
      p_term_lt(U32.is_eq(b, 60), b, rest, tbl, vs, ks)

def p_term_bang(is_bang: Bool, +b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_bang:
    case True{}:
      p_let_q(read_quan(rest), tbl, vs, ks)
    case False{}:
      p_term_lp(U32.is_eq(b, 40), b, rest, tbl, vs, ks)

def p_term_star(is_star: Bool, +b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_star:
    case True{}:
      p_typ_go(skip_ws(rest), tbl, vs, ks)
    case False{}:
      p_term_bang(U32.is_eq(b, 33), b, rest, tbl, vs, ks)

def p_term_lbrace(is_lb: Bool, +b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_lb:
    case True{}:
      +r2 = rest
      p_brace_after_eq(eat2(r2, 61, 61), r2, tbl, vs, ks)
    case False{}:
      p_term_star(U32.is_eq(b, 42), b, rest, tbl, vs, ks)

def p_term_hi(is_hi: Bool, +b: U32, rest: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match is_hi:
    case True{}:
      +orig : List<&2, U32> = Con{b, rest}
      p_utf8_all(eat3(orig, 226, 136, 128), orig, tbl, vs, ks)
    case False{}:
      p_term_lbrace(U32.is_eq(b, 123), b, rest, tbl, vs, ks)

def p_step_term(bs: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, ks: List<&2, PK>) -> PMach:
  match bs:
    case Nil{}:
      PMErr{"parse error: unexpected EOF"}
    case Con{+b, rest}:
      p_term_hi(U32.is_ge(b, 128), b, rest, tbl, vs, ks)

# ---- Tuple / Args / Enum steps ----

def p_tup_q(qr: QuanRes, tbl: Intern, vs: List<&2, U32>, top: Bool, ks: List<&2, PK>) -> PMach:
  match qr:
    case QuanRes{q, rest}:
      +vs2 = vs
      PMRun{rest, tbl, PSTerm{vs2}, Con{PKTupA{vs2, top, q}, ks}}

def p_args_q(qr: QuanRes, tbl: Intern, vs: List<&2, U32>, f: S.Term, ks: List<&2, PK>) -> PMach:
  match qr:
    case QuanRes{q, rest}:
      +vs2 = vs
      PMRun{rest, tbl, PSTerm{vs2}, Con{PKArgX{vs2, f, q}, ks}}

def p_args_close(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, f: S.Term, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      PMRun{r2, tbl, PSRet{f}, ks}
    case None{}:
      p_args_q(read_quan(orig), tbl, vs, f, ks)

def opt_eat_comma(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>) -> List<&2, U32>:
  match m:
    case Some{r}:
      r
    case None{}:
      orig

def p_enum_dup(dup: Bool, k: U32, ks: List<&2, U32>, rest: List<&2, U32>, tbl: Intern, cont: List<&2, PK>) -> PMach:
  match dup:
    case True{}:
      PMErr{"parse error: duplicate enum label"}
    case False{}:
      +r2 = rest
      PMRun{opt_eat_comma(eat1(r2, 44), r2), tbl, PSEnum{Con{k, ks}}, cont}

def p_enum_lab(rn: ReadNameRes, +ks: List<&2, U32>, cont: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected enum label"}
    case RNOk{+k, tbl2, rest, _}:
      p_enum_dup(S.u32_list_has(ks, k), k, ks, rest, tbl2, cont)

def p_enum_close(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, ks: List<&2, U32>, cont: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      PMRun{r2, tbl, PSRet{S.TEnu{rev_u32_acc(ks, Nil{})}}, cont}
    case None{}:
      p_enum_lab(read_label(orig, False{}, tbl), ks, cont)

# ---- Return continuation handlers ----

def p_brace_a_eq(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, a: S.Term, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      +vs2 = vs
      PMRun{r2, tbl, PSTerm{vs2}, Con{PKBraceEqlB{vs2, a}, rest_ks}}
    case None{}:
      pm_eat1(eat1(orig, 58), tbl, PSTerm{vs}, Con{PKBraceAnnT{a}, rest_ks}, "parse error: expected ':' or '=='")

def p_tup_a_min(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, a: S.Term, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      PMRun{r2, tbl, PSTerm{vs}, Con{PKMinB{a}, rest_ks}}
    case None{}:
      PMRun{orig, tbl, PSArgs{vs, a}, rest_ks}

def p_tup_a_noncomma(q: S.Quan, top: Bool, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, a: S.Term, rest_ks: List<&2, PK>) -> PMach:
  match q:
    case S.Q1{}:
      match top:
        case False{}:
          pm_eat1(eat1(orig, 41), tbl, PSRet{a}, rest_ks, "parse error: expected ')'")
        case True{}:
          +o2 = orig
          p_tup_a_min(eat3(o2, 60, 38, 62), o2, tbl, vs, a, rest_ks)
    case _:
      PMErr{"parse error: expected a pair after quantity mark"}

def p_tup_a_comma(m: Maybe<&2, List<&2, U32>>, orig: List<&2, U32>, tbl: Intern, vs: List<&2, U32>, top: Bool, q: S.Quan, a: S.Term, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case Some{r2}:
      PMRun{r2, tbl, PSTup{vs, False{}}, Con{PKTupB{q, a}, rest_ks}}
    case None{}:
      p_tup_a_noncomma(q, top, orig, tbl, vs, a, rest_ks)

def p_rwt_h(rn: ReadNameRes, x: U32, vs: List<&2, U32>, e: S.Term, rest_ks: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected rwt proof var"}
    case RNOk{h, tbl2, rest, _}:
      +vs2 = vs
      pm_eat1(eat2(rest, 61, 62), tbl2, PSTerm{Con{h, Con{x, vs2}}}, Con{PKRwtP{vs2, e}, rest_ks}, "parse error: expected '=>'")

def p_rwt_x_comma(m: Maybe<&2, List<&2, U32>>, tbl: Intern, x: U32, vs: List<&2, U32>, e: S.Term, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case None{}:
      PMErr{"parse error: expected ','"}
    case Some{r2}:
      p_rwt_h(read_name(r2, tbl), x, vs, e, rest_ks)

def p_rwt_x(rn: ReadNameRes, vs: List<&2, U32>, e: S.Term, rest_ks: List<&2, PK>) -> PMach:
  match rn:
    case RNErr{}:
      PMErr{"parse error: expected rwt var"}
    case RNOk{x, tbl2, rest, _}:
      p_rwt_x_comma(eat1(rest, 44), tbl2, x, vs, e, rest_ks)

def p_rwt_colon(m: Maybe<&2, List<&2, U32>>, tbl: Intern, vs: List<&2, U32>, e: S.Term, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case None{}:
      PMErr{"parse error: expected ':'"}
    case Some{r2}:
      p_rwt_x(read_name(r2, tbl), vs, e, rest_ks)

def p_step_ret(ks: List<&2, PK>, bs: List<&2, U32>, tbl: Intern, t: S.Term) -> PMach:
  match ks:
    case Nil{}:
      PMErr{"parse error: internal empty cont"}
    case Con{k, rest}:
      match k:
        case PKDefT{defs, id, opq}:
          pm_eat1(eat1(bs, 61), tbl, PSTerm{Nil{}}, Con{PKDefV{defs, id, opq, t}, rest}, "parse error: expected '='")
        case PKDefV{defs, id, opq, ty}:
          PMRun{bs, tbl, PSDef{Con{S.Def{id, ty, t, opq}, defs}}, rest}
        case PKBraceA{vs}:
          +b2 = bs
          p_brace_a_eq(eat2(b2, 61, 61), b2, tbl, vs, t, rest)
        case PKBraceEqlB{vs, a}:
          pm_eat1(eat1(bs, 58), tbl, PSTerm{vs}, Con{PKBraceEqlT{a, t}, rest}, "parse error: expected ':'")
        case PKBraceEqlT{a, b}:
          pm_eat1(eat1(bs, 125), tbl, PSRet{S.TEql{a, b, t}}, rest, "parse error: expected '}'")
        case PKBraceAnnT{a}:
          pm_eat1(eat1(bs, 125), tbl, PSRet{S.TAnn{a, t}}, rest, "parse error: expected '}'")
        case PKTypQ{}:
          pm_eat1(eat1(bs, 41), tbl, PSRet{S.TTyp{t}}, rest, "parse error: expected ')'")
        case PKLetV{vs, q, name}:
          pm_eat1(eat1(bs, 59), tbl, PSTerm{Con{name, vs}}, Con{PKLetF{q, t}, rest}, "parse error: expected ';'")
        case PKLetF{q, v}:
          PMRun{bs, tbl, PSRet{S.TLet{q, v, t}}, rest}
        case PKBindA{vs, is_all, q, name}:
          pm_eat1(eat2(bs, 45, 62), tbl, PSTerm{Con{name, vs}}, Con{PKBindB{is_all, q, t}, rest}, "parse error: expected '->'")
        case PKBindB{is_all, q, A}:
          match is_all:
            case True{}:
              PMRun{bs, tbl, PSRet{S.TAll{q, A, t}}, rest}
            case False{}:
              PMRun{bs, tbl, PSRet{S.TSig{q, A, t}}, rest}
        case PKLamF{q}:
          PMRun{bs, tbl, PSRet{S.TLam{q, t}}, rest}
        case PKPrjH{}:
          pm_eat1(eat1(bs, 125), tbl, PSRet{S.TPrj{t}}, rest, "parse error: expected '}'")
        case PKMatH{vs, lab}:
          pm_eat1(eat1(bs, 59), tbl, PSTerm{vs}, Con{PKMatM{lab, t}, rest}, "parse error: expected ';'")
        case PKMatM{lab, h}:
          pm_eat1(eat1(bs, 125), tbl, PSRet{S.TMat{lab, h, t}}, rest, "parse error: expected '}'")
        case PKTupA{vs, top, q}:
          +b2 = bs
          p_tup_a_comma(eat1(b2, 44), b2, tbl, vs, top, q, t, rest)
        case PKTupB{q, a}:
          PMRun{bs, tbl, PSRet{S.TTup{q, a, t}}, rest}
        case PKMinB{a}:
          pm_eat1(eat1(bs, 41), tbl, PSRet{S.TMin{a, t}}, rest, "parse error: expected ')'")
        case PKArgX{vs, f, q}:
          PMRun{bs, tbl, PSArgs{vs, S.TApp{q, f, t}}, rest}
        case PKRwtE{vs}:
          p_rwt_colon(eat1(bs, 58), tbl, vs, t, rest)
        case PKRwtP{vs, e}:
          pm_eat1(eat1(bs, 59), tbl, PSTerm{vs}, Con{PKRwtF{e, t}, rest}, "parse error: expected ';'")
        case PKRwtF{e, P}:
          PMRun{bs, tbl, PSRet{S.TRwt{e, P, t}}, rest}

def p_step(bs: List<&2, U32>, tbl: Intern, st: PState, ks: List<&2, PK>) -> PMach:
  match st:
    case PSDef{defs}:
      p_step_def(skip_ws(bs), tbl, defs)
    case PSTerm{vs}:
      p_step_term(skip_ws(bs), tbl, vs, ks)
    case PSTup{vs, top}:
      p_tup_q(read_quan(bs), tbl, vs, top, ks)
    case PSArgs{vs, f}:
      +b2 = bs
      p_args_close(eat1(b2, 41), b2, tbl, vs, f, ks)
    case PSEnum{ks_e}:
      +b2 = bs
      p_enum_close(eat1(b2, 62), b2, tbl, ks_e, ks)
    case PSRet{t}:
      p_step_ret(ks, bs, tbl, t)

type ParseOut is Data:
  ParseOk{pb: ParsedBook}
  ParseErr{msg: String}

def parse_go(fuel: Nat, mach: PMach) -> ParseOut:
  match fuel:
    case 0n:
      ParseErr{"parse error: out of fuel"}
    case 1n+f:
      match mach:
        case PMDone{pb}:
          ParseOk{pb}
        case PMErr{msg}:
          ParseErr{msg}
        case PMRun{bs, tbl, st, ks}:
          parse_go(f, p_step(bs, tbl, st, ks))

def parse_book(bs: List<&2, U32>) -> ParseOut:
  parse_go(50000000n, PMRun{bs, intern_init(), PSDef{Nil{}}, Nil{}})
