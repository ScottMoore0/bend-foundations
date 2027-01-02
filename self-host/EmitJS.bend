import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./Flatten.bend as F
import ./Loader.bend as LD
import ./RuntimeJS.bend as RJS

# ---- Byte, String & JS Escaping Utilities ----

def bs_eq_str(xs: List<&2, U32>, s: String) -> Bool:
  C.u32_list_eq(xs, C.str_to_bytes(s))

def bk_tlds(bk: C.CBook) -> C.NameMap<C.CTLD>:
  match bk:
    case C.CBook{tlds, _, _, _}: tlds

def bk_ctrs(bk: C.CBook) -> C.NameMap<C.CCtrInfo>:
  match bk:
    case C.CBook{_, ctrs, _, _}: ctrs

def is_ident_byte(+b: U32) -> Bool:
  is_up = Bool.and(U32.is_ge(b, 65), U32.is_le(b, 90))
  is_lo = Bool.and(U32.is_ge(b, 97), U32.is_le(b, 122))
  is_dg = Bool.and(U32.is_ge(b, 48), U32.is_le(b, 57))
  Bool.or(Bool.or(is_up, is_lo), Bool.or(is_dg, U32.is_eq(b, 95)))

def pick_u32(cond: Bool, a: U32, b: U32) -> U32:
  match cond:
    case True{}:
      a
    case False{}:
      b

def pick_str(cond: Bool, a: String, b: String) -> String:
  match cond:
    case True{}:
      a
    case False{}:
      b

def pick_bytes(cond: Bool, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match cond:
    case True{}:
      a
    case False{}:
      b

def pick_strs_if(cond: Bool, a: List<&2, String>, b: List<&2, String>) -> List<&2, String>:
  match cond:
    case True{}:
      a
    case False{}:
      b

def name_clean_go(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{+b, rest}:
      name_clean_go(rest, Con{pick_u32(is_ident_byte(b), b, 95), acc})

def name_clean(k: List<&2, U32>) -> List<&2, U32>:
  name_clean_go(k, Nil{})

def strip_us_step(xs: List<&2, U32>, is_us: Bool, b: U32) -> List<&2, U32>:
  match xs is_us:
    case _ False{}:
      Con{b, xs}
    case Nil{} True{}:
      Nil{}
    case Con{+b2, r2} True{}:
      strip_us_step(r2, U32.is_eq(b2, 95), b2)

def strip_leading_us(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      strip_us_step(rest, U32.is_eq(b, 95), b)

def js_tag_step(rest: List<&2, U32>, is_col: Bool, orig: List<&2, U32>) -> List<&2, U32>:
  match rest is_col:
    case _ True{}:
      rest
    case Nil{} False{}:
      orig
    case Con{b2, r2} False{}:
      js_tag_step(r2, U32.is_eq(b2, 58), orig)

def js_tag(+k: List<&2, U32>) -> List<&2, U32>:
  match k:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      js_tag_step(rest, U32.is_eq(b, 58), k)

def name_key_go(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{+b, rest}:
      name_key_go(rest, Con{pick_u32(U32.is_eq(b, 58), 46, b), acc})

def name_key(k: List<&2, U32>) -> List<&2, U32>:
  name_key_go(k, Nil{})

def hex_char_if(is_lt10: Bool, d: U32) -> Char:
  match is_lt10:
    case True{}:
      Char.from_u32(U32.add(48, d))
    case False{}:
      Char.from_u32(U32.add(87, d))

def hex_char(+d: U32) -> Char:
  hex_char_if(U32.is_lt(d, 10), d)

def u32_hex4(+x: U32) -> String:
  c3 = hex_char(U32.and(U32.shrn(x, 12n), 15))
  c2 = hex_char(U32.and(U32.shrn(x, 8n), 15))
  c1 = hex_char(U32.and(U32.shrn(x, 4n), 15))
  c0 = hex_char(U32.and(x, 15))
  SCon{Chr{92}, SCon{Chr{117}, SCon{c3, SCon{c2, SCon{c1, SCon{c0, SNil{}}}}}}}

def js_esc_non_ascii_if(is_bmp: Bool, is_supp: Bool, +c: U32, acc: List<&2, String>) -> List<&2, String>:
  match is_bmp is_supp:
    case True{} _:
      Con{u32_hex4(c), acc}
    case False{} True{}:
      +u = U32.sub(c, 65536)
      hi = U32.add(55296, U32.shrn(u, 10n))
      lo = U32.add(56320, U32.and(u, 1023))
      Con{u32_hex4(lo), Con{u32_hex4(hi), acc}}
    case False{} False{}:
      p1 = U32.shrn(c, 22n)
      p2 = U32.and(U32.shrn(c, 11n), 2047)
      p3 = U32.and(c, 2047)
      Con{u32_hex4(p3), Con{u32_hex4(p2), Con{u32_hex4(p1), Con{"\\udc00", acc}}}}

def js_esc_non_ascii(+c: U32, acc: List<&2, String>) -> List<&2, String>:
  is_bmp = Bool.or(U32.is_lt(c, 55296), Bool.and(U32.is_ge(c, 57344), U32.is_le(c, 65535)))
  is_supp = Bool.and(U32.is_ge(c, 65536), U32.is_le(c, 1114111))
  js_esc_non_ascii_if(is_bmp, is_supp, c, acc)

def js_esc_cp_plain(is_plain: Bool, c: U32, acc: List<&2, String>) -> List<&2, String>:
  match is_plain:
    case True{}:
      Con{SCon{Char.from_u32(c), SNil{}}, acc}
    case False{}:
      js_esc_non_ascii(c, acc)

def js_esc_cp_ctrl(is_t: Bool, is_b: Bool, is_f: Bool, +c: U32, acc: List<&2, String>) -> List<&2, String>:
  match is_t is_b is_f:
    case True{} _ _:
      Con{"\\t", acc}
    case False{} True{} _:
      Con{"\\b", acc}
    case False{} False{} True{}:
      Con{"\\f", acc}
    case False{} False{} False{}:
      js_esc_cp_plain(Bool.and(U32.is_ge(c, 32), U32.is_lt(c, 127)), c, acc)

def js_esc_cp_main(is_q: Bool, is_bs: Bool, is_nl: Bool, is_cr: Bool, +c: U32, acc: List<&2, String>) -> List<&2, String>:
  match is_q is_bs is_nl is_cr:
    case True{} _ _ _:
      Con{"\\\"", acc}
    case False{} True{} _ _:
      Con{"\\\\", acc}
    case False{} False{} True{} _:
      Con{"\\n", acc}
    case False{} False{} False{} True{}:
      Con{"\\r", acc}
    case False{} False{} False{} False{}:
      js_esc_cp_ctrl(U32.is_eq(c, 9), U32.is_eq(c, 8), U32.is_eq(c, 12), c, acc)

def js_esc_cp(+c: U32, acc: List<&2, String>) -> List<&2, String>:
  js_esc_cp_main(U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_eq(c, 10), U32.is_eq(c, 13), c, acc)

def js_str_lit_go(cs: List<&2, U32>, acc: List<&2, String>) -> String:
  match cs:
    case Nil{}:
      C.flatten_rev_chunks(Con{"\"", acc}, SNil{})
    case Con{c, rest}:
      js_str_lit_go(rest, js_esc_cp(c, acc))

def js_str_lit(cs: List<&2, U32>) -> String:
  js_str_lit_go(cs, Con{"\"", Nil{}})

def js_key_if(is_proto: Bool, lit: String) -> String:
  match is_proto:
    case True{}:
      C.flatten_rev_chunks(Con{"]: ", Con{lit, Con{"[", Nil{}}}}, SNil{})
    case False{}:
      C.flatten_rev_chunks(Con{": ", Con{lit, Nil{}}}, SNil{})

def js_key(+n: List<&2, U32>) -> String:
  js_key_if(bs_eq_str(n, "__proto__"), js_str_lit(n))

def f32_lit_if(is_z: Bool, bits: U32) -> String:
  match is_z:
    case True{}:
      "0"
    case False{}:
      C.flatten_rev_chunks(Con{")", Con{C.u32_show(bits), Con{"f32_from_bits(", Nil{}}}}, SNil{})

def f32_lit(+bits: U32) -> String:
  f32_lit_if(U32.is_eq(bits, 0), bits)

def str_join_go(xs: List<&2, String>, +sep: String, first: Bool, acc: List<&2, String>) -> String:
  match xs first:
    case Nil{} _:
      C.flatten_rev_chunks(acc, SNil{})
    case Con{x, rest} True{}:
      str_join_go(rest, sep, False{}, Con{x, acc})
    case Con{x, rest} False{}:
      str_join_go(rest, sep, False{}, Con{x, Con{sep, acc}})

def str_join(xs: List<&2, String>, sep: String) -> String:
  str_join_go(xs, sep, True{}, Nil{})

def rev_append_strs(rev_xs: List<&2, String>, tail: List<&2, String>) -> List<&2, String>:
  match rev_xs:
    case Nil{}:
      tail
    case Con{x, rest}:
      rev_append_strs(rest, Con{x, tail})

def app_strs(xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:
  rev_append_strs(C.rev_strs(xs, Nil{}), ys)

def u32_min(+a: U32, +b: U32) -> U32:
  pick_u32(U32.is_lt(a, b), a, b)

def u32_max(+a: U32, +b: U32) -> U32:
  pick_u32(U32.is_gt(a, b), a, b)

def quan_is_live(q: A.Quan) -> Bool:
  match q:
    case A.QNone{}:
      False{}
    case _:
      True{}

# ---- Identifier Table (name_id) ----

type IdGen is Data:
  IdGen{ids: C.NameMap<String>, taken: C.NameMap<U32>}

def id_gen_init() -> IdGen:
  t0 = C.nm_emp(U32)
  t1 = C.nm_set(U32, t0, C.str_to_bytes("FID_EXIT"), 1)
  t2 = C.nm_set(U32, t1, C.str_to_bytes("FID_ENTER"), 1)
  t3 = C.nm_set(U32, t2, C.str_to_bytes("FID_T"), 1)
  t4 = C.nm_set(U32, t3, C.str_to_bytes("CID_T"), 1)
  t5 = C.nm_set(U32, t4, C.str_to_bytes("$pc"), 1)
  IdGen{C.nm_emp(String), t5}

type IdPickOut is Data:
  IdPickOut{gen: IdGen, id: String}

type FreeIdSt is Data:
  FICont{n: U32, cand: List<&2, U32>}
  FIDone{cand: List<&2, U32>}

def free_id_step(has_it: Bool, base: List<&2, U32>, +n: U32, cand: List<&2, U32>) -> FreeIdSt:
  match has_it:
    case False{}:
      FIDone{cand}
    case True{}:
      FICont{U32.add(n, 1), C.rev_u32_app(base, Con{95, C.str_to_bytes(C.u32_show(n))})}

def find_free_id_loop(fuel: Nat, +base: List<&2, U32>, +taken: C.NameMap<U32>, st: FreeIdSt) -> List<&2, U32>:
  match fuel st:
    case 0n FICont{_, cand}:
      cand
    case 0n FIDone{cand}:
      cand
    case 1n+f FIDone{cand}:
      cand
    case 1n+f FICont{n, +cand}:
      find_free_id_loop(f, base, taken, free_id_step(C.nm_has(U32, taken, cand), base, n, cand))

def name_id_lookup(mg: Maybe<&2, String>, ids: C.NameMap<String>, +taken: C.NameMap<U32>, key: List<&2, U32>, pre: List<&2, U32>, k: List<&2, U32>) -> IdPickOut:
  match mg:
    case Some{got}:
      IdPickOut{IdGen{ids, taken}, got}
    case None{}:
      +base = C.rev_u32_app(pre, name_clean(k))
      +id_bs = find_free_id_loop(10000n, base, taken, FICont{1, base})
      +id_str = C.bytes_to_str(id_bs)
      IdPickOut{IdGen{C.nm_set(String, ids, key, id_str), C.nm_set(U32, taken, id_bs, 1)}, id_str}

def name_id(gen: IdGen, +pre: List<&2, U32>, +k: List<&2, U32>) -> IdPickOut:
  match gen:
    case IdGen{+ids, taken}:
      +key = C.rev_u32_app(pre, k)
      name_id_lookup(C.nm_get(String, ids, key), ids, taken, key, pre, k)

# ---- Term Substitution (Fuel-Indexed CEK) ----

type SubEnv is Data:
  SubEnv{m: C.IntTrie<Maybe<&2, C.CTerm>>}

def se_emp() -> SubEnv:
  SubEnv{C.ITEmp{}}

def se_set(env: SubEnv, i: U32, t: C.CTerm) -> SubEnv:
  match env:
    case SubEnv{m}:
      SubEnv{C.it_set(Maybe<&2, C.CTerm>, m, i, Some{t})}

def se_del(env: SubEnv, i: U32) -> SubEnv:
  match env:
    case SubEnv{m}:
      SubEnv{C.it_set(Maybe<&2, C.CTerm>, m, i, None{})}

def se_del_many(ids: List<&2, U32>, env: SubEnv) -> SubEnv:
  match ids:
    case Nil{}:
      env
    case Con{i, rest}:
      se_del_many(rest, se_del(env, i))

def se_set_many(ids: List<&2, U32>, vs: List<&2, C.CTerm>, env: SubEnv) -> SubEnv:
  match ids vs:
    case Con{i, ir} Con{v, vr}:
      se_set_many(ir, vr, se_set(env, i, v))
    case _ _:
      env

def se_get_unwrap(m: Maybe<&2, Maybe<&2, C.CTerm>>) -> Maybe<&2, C.CTerm>:
  match m:
    case Some{Some{t}}:
      Some{t}
    case _:
      None{}

def se_get(env: SubEnv, i: U32) -> Maybe<&2, C.CTerm>:
  match env:
    case SubEnv{m}:
      se_get_unwrap(C.it_get(Maybe<&2, C.CTerm>, m, i))

type SubState is Data:
  SSTerm{t: C.CTerm, env: SubEnv}
  SSList{ts: List<&2, C.CTerm>, env: SubEnv, acc: List<&2, C.CTerm>}
  SSRet{t: C.CTerm}

type SubK is Data:
  SKListItem{more: List<&2, C.CTerm>, env: SubEnv, acc: List<&2, C.CTerm>}
  SKLetVs{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, f: C.CTerm, env: SubEnv}
  SKLetF{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, C.CTerm>}
  SKTyp{}
  SKMinA{b: C.CTerm, env: SubEnv}
  SKMinB{a: C.CTerm}
  SKAllA{q: A.Quan, k: List<&2, U32>, i: U32, tyB: C.CTerm, env: SubEnv}
  SKAllB{q: A.Quan, k: List<&2, U32>, i: U32, tyA: C.CTerm}
  SKLam{k: List<&2, U32>, i: U32, q: A.Quan}
  SKAppF{x: C.CTerm, env: SubEnv}
  SKAppX{f: C.CTerm}
  SKADT{k: List<&2, U32>, r: List<&2, List<&2, U32>>}
  SKCtr{k: List<&2, U32>}
  SKMatH{k: List<&2, U32>, m: C.CTerm, env: SubEnv}
  SKMatM{k: List<&2, U32>, h: C.CTerm}
  SKEqlA{b: C.CTerm, T: C.CTerm, env: SubEnv}
  SKEqlB{a: C.CTerm, T: C.CTerm, env: SubEnv}
  SKEqlT{a: C.CTerm, b: C.CTerm}
  SKRwtE{p: C.CTerm, f: C.CTerm, env: SubEnv}
  SKRwtP{e: C.CTerm, f: C.CTerm, env: SubEnv}
  SKRwtF{e: C.CTerm, p: C.CTerm}
  SKAnnX{T: C.CTerm, env: SubEnv}
  SKAnnT{x: C.CTerm}

type SubMach is Data:
  SMRun{st: SubState, ks: List<&2, SubK>}
  SMDone{t: C.CTerm}

def sub_var_step(mv: Maybe<&2, C.CTerm>, orig: C.CTerm, ks: List<&2, SubK>) -> SubMach:
  match mv:
    case Some{r}:
      SMRun{SSRet{r}, ks}
    case None{}:
      SMRun{SSRet{orig}, ks}

def sub_list_done(ts: List<&2, C.CTerm>, ks: List<&2, SubK>) -> SubMach:
  match ks:
    case Con{SKLetVs{lks, +lids, lqs, f, env}, rest}:
      SMRun{SSTerm{f, se_del_many(lids, env)}, Con{SKLetF{lks, lids, lqs, ts}, rest}}
    case Con{SKADT{k, r}, rest}:
      SMRun{SSRet{C.CADT{k, ts, r}}, rest}
    case Con{SKCtr{k}, rest}:
      SMRun{SSRet{C.CCtr{k, ts}}, rest}
    case _:
      SMDone{C.CEfq{}}

def sub_ret_step(t: C.CTerm, ks: List<&2, SubK>) -> SubMach:
  match ks:
    case Nil{}:
      SMDone{t}
    case Con{k, rest}:
      match k:
        case SKListItem{more, env, acc}:
          SMRun{SSList{more, env, Con{t, acc}}, rest}
        case SKLetF{lks, lids, lqs, vs}:
          SMRun{SSRet{C.CLet{lks, lids, lqs, vs, t}}, rest}
        case SKTyp{}:
          SMRun{SSRet{C.CTyp{t}}, rest}
        case SKMinA{b, env}:
          SMRun{SSTerm{b, env}, Con{SKMinB{t}, rest}}
        case SKMinB{a}:
          SMRun{SSRet{C.CMin{a, t}}, rest}
        case SKAllA{q, nm, +i, tyB, env}:
          SMRun{SSTerm{tyB, se_del(env, i)}, Con{SKAllB{q, nm, i, t}, rest}}
        case SKAllB{q, nm, i, tyA}:
          SMRun{SSRet{C.CAll{q, nm, i, tyA, t}}, rest}
        case SKLam{nm, i, q}:
          SMRun{SSRet{C.CLam{nm, i, q, t}}, rest}
        case SKAppF{x, env}:
          SMRun{SSTerm{x, env}, Con{SKAppX{t}, rest}}
        case SKAppX{f}:
          SMRun{SSRet{C.CApp{f, t}}, rest}
        case SKMatH{nm, m, env}:
          SMRun{SSTerm{m, env}, Con{SKMatM{nm, t}, rest}}
        case SKMatM{nm, h}:
          SMRun{SSRet{C.CMat{nm, h, t}}, rest}
        case SKEqlA{b, T, +env}:
          SMRun{SSTerm{b, env}, Con{SKEqlB{t, T, env}, rest}}
        case SKEqlB{a, T, env}:
          SMRun{SSTerm{T, env}, Con{SKEqlT{a, t}, rest}}
        case SKEqlT{a, b}:
          SMRun{SSRet{C.CEql{a, b, t}}, rest}
        case SKRwtE{p, f, +env}:
          SMRun{SSTerm{p, env}, Con{SKRwtP{t, f, env}, rest}}
        case SKRwtP{e, f, env}:
          SMRun{SSTerm{f, env}, Con{SKRwtF{e, t}, rest}}
        case SKRwtF{e, p}:
          SMRun{SSRet{C.CRwt{e, p, t}}, rest}
        case SKAnnX{T, env}:
          SMRun{SSTerm{T, env}, Con{SKAnnT{t}, rest}}
        case SKAnnT{x}:
          SMRun{SSRet{C.CAnn{x, t}}, rest}
        case _:
          SMDone{t}

def sub_step(st: SubState, ks: List<&2, SubK>) -> SubMach:
  match st:
    case SSRet{t}:
      sub_ret_step(t, ks)
    case SSList{ts, +env, acc}:
      match ts:
        case Nil{}:
          sub_list_done(C.rev_cterms(acc, Nil{}), ks)
        case Con{t, more}:
          SMRun{SSTerm{t, env}, Con{SKListItem{more, env, acc}, ks}}
    case SSTerm{t, +env}:
      match t:
        case C.CVar{k, +i, False{}, None{}}:
          sub_var_step(se_get(env, i), C.CVar{k, i, False{}, None{}}, ks)
        case C.CLet{lks, lids, lqs, vs, f}:
          SMRun{SSList{vs, env, Nil{}}, Con{SKLetVs{lks, lids, lqs, f, env}, ks}}
        case C.CTyp{g}:
          SMRun{SSTerm{g, env}, Con{SKTyp{}, ks}}
        case C.CMin{a, b}:
          SMRun{SSTerm{a, env}, Con{SKMinA{b, env}, ks}}
        case C.CAll{q, k, i, tyA, tyB}:
          SMRun{SSTerm{tyA, env}, Con{SKAllA{q, k, i, tyB, env}, ks}}
        case C.CLam{k, +i, q, f}:
          SMRun{SSTerm{f, se_del(env, i)}, Con{SKLam{k, i, q}, ks}}
        case C.CApp{f, x}:
          SMRun{SSTerm{f, env}, Con{SKAppF{x, env}, ks}}
        case C.CADT{k, xs, r}:
          SMRun{SSList{xs, env, Nil{}}, Con{SKADT{k, r}, ks}}
        case C.CCtr{k, xs}:
          SMRun{SSList{xs, env, Nil{}}, Con{SKCtr{k}, ks}}
        case C.CMat{k, h, m}:
          SMRun{SSTerm{h, env}, Con{SKMatH{k, m, env}, ks}}
        case C.CEql{a, b, T}:
          SMRun{SSTerm{a, env}, Con{SKEqlA{b, T, env}, ks}}
        case C.CRwt{e, p, f}:
          SMRun{SSTerm{e, env}, Con{SKRwtE{p, f, env}, ks}}
        case C.CAnn{x, T}:
          SMRun{SSTerm{x, env}, Con{SKAnnX{T, env}, ks}}
        case other:
          o2 : C.CTerm = other
          SMRun{SSRet{o2}, ks}

def sub_loop(fuel: Nat, m: SubMach) -> C.CTerm:
  match fuel:
    case 0n:
      C.CEfq{}
    case 1n+f:
      match m:
        case SMDone{t}:
          t
        case SMRun{st, ks}:
          sub_loop(f, sub_step(st, ks))

def subst_one(t: C.CTerm, i: U32, v: C.CTerm) -> C.CTerm:
  sub_loop(2000000n, SMRun{SSTerm{t, se_set(se_emp(), i, v)}, Nil{}})

def subst_many(t: C.CTerm, ids: List<&2, U32>, vs: List<&2, C.CTerm>) -> C.CTerm:
  sub_loop(2000000n, SMRun{SSTerm{t, se_set_many(ids, vs, se_emp())}, Nil{}})

# ---- WHNF Normalizer for Types & Telescopes (Fuel-Indexed CEK) ----

def apply_args_go(args: List<&2, C.CTerm>, f: C.CTerm) -> C.CTerm:
  match args:
    case Nil{}:
      f
    case Con{a, rest}:
      apply_args_go(rest, C.CApp{f, a})

def apply_args(f: C.CTerm, args: List<&2, C.CTerm>) -> C.CTerm:
  apply_args_go(args, f)

type WHState is Data:
  WSEval{t: C.CTerm, args: List<&2, C.CTerm>}
  WSRet{v: C.CTerm}

type WHK is Data:
  WKMat{ck: List<&2, U32>, h: C.CTerm, m: C.CTerm, rest: List<&2, C.CTerm>}

type WHMach is Data:
  WMRun{st: WHState, ks: List<&2, WHK>}
  WMDone{t: C.CTerm}

def wh_match_ctr_if(eq: Bool, sk: List<&2, U32>, sxs: List<&2, C.CTerm>, h: C.CTerm, m: C.CTerm, rest: List<&2, C.CTerm>, ks: List<&2, WHK>) -> WHMach:
  match eq:
    case True{}:
      WMRun{WSEval{h, C.app_cterms(sxs, rest)}, ks}
    case False{}:
      WMRun{WSEval{m, Con{C.CCtr{sk, sxs}, rest}}, ks}

def wh_match_lit_step(ms: Maybe<&2, C.CTerm>, orig: C.CTerm, ck: List<&2, U32>, h: C.CTerm, m: C.CTerm, rest: List<&2, C.CTerm>, ks: List<&2, WHK>) -> WHMach:
  match ms:
    case Some{C.CCtr{+sk, sxs}}:
      wh_match_ctr_if(C.u32_list_eq(sk, ck), sk, sxs, h, m, rest, ks)
    case _:
      WMRun{WSRet{apply_args(C.CApp{C.CMat{ck, h, m}, orig}, rest)}, ks}

def wh_match_scrut(sv: C.CTerm, +ck: List<&2, U32>, h: C.CTerm, m: C.CTerm, rest: List<&2, C.CTerm>, ks: List<&2, WHK>) -> WHMach:
  match sv:
    case C.CCtr{+sk, sxs}:
      wh_match_ctr_if(C.u32_list_eq(sk, ck), sk, sxs, h, m, rest, ks)
    case C.CLitNat{+n}:
      wh_match_lit_step(F.lit_step(C.CLitNat{n}), C.CLitNat{n}, ck, h, m, rest, ks)
    case C.CLitU32{+n}:
      wh_match_lit_step(F.lit_step(C.CLitU32{n}), C.CLitU32{n}, ck, h, m, rest, ks)
    case C.CLitF32{+b}:
      wh_match_lit_step(F.lit_step(C.CLitF32{b}), C.CLitF32{b}, ck, h, m, rest, ks)
    case C.CLitStr{+cs}:
      wh_match_lit_step(F.lit_step(C.CLitStr{cs}), C.CLitStr{cs}, ck, h, m, rest, ks)
    case other:
      o2 : C.CTerm = other
      WMRun{WSRet{apply_args(C.CApp{C.CMat{ck, h, m}, o2}, rest)}, ks}

def take_cterms_step(xs: List<&2, C.CTerm>, is_z: Bool, n: U32, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match xs is_z:
    case _ True{}:
      C.rev_cterms(acc, Nil{})
    case Nil{} False{}:
      C.rev_cterms(acc, Nil{})
    case Con{x, rest} False{}:
      +n2 = U32.sub(n, 1)
      take_cterms_step(rest, U32.is_eq(n2, 0), n2, Con{x, acc})

def drop_cterms_step(xs: List<&2, C.CTerm>, is_z: Bool, n: U32) -> List<&2, C.CTerm>:
  match xs is_z:
    case _ True{}:
      xs
    case Nil{} False{}:
      Nil{}
    case Con{_, rest} False{}:
      +n2 = U32.sub(n, 1)
      drop_cterms_step(rest, U32.is_eq(n2, 0), n2)

def wh_ref_adt_if(enough: Bool, k: List<&2, U32>, off: Bool, +n: U32, +args: List<&2, C.CTerm>, ks: List<&2, WHK>) -> WHMach:
  match enough:
    case True{}:
      adt_args = take_cterms_step(args, U32.is_eq(n, 0), n, Nil{})
      rem_args = drop_cterms_step(args, U32.is_eq(n, 0), n)
      WMRun{WSRet{apply_args(C.CADT{k, adt_args, Nil{}}, rem_args)}, ks}
    case False{}:
      WMRun{WSRet{apply_args(C.CRef{k, off}, args)}, ks}

def wh_ref_tld(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, off: Bool, +args: List<&2, C.CTerm>, ks: List<&2, WHK>) -> WHMach:
  match mt:
    case Some{C.CDefDecl{_, _, _, Some{v}, _, _, _, _, _}}:
      WMRun{WSEval{v, args}, ks}
    case Some{C.CADTDecl{+n, _, _, _, _}}:
      wh_ref_adt_if(U32.is_ge(C.len_cterms(args), n), k, off, n, args, ks)
    case _:
      WMRun{WSRet{apply_args(C.CRef{k, off}, args)}, ks}

def wh_eval_ref_if(stop: Bool, bk: C.CBook, +k: List<&2, U32>, off: Bool, args: List<&2, C.CTerm>, ks: List<&2, WHK>) -> WHMach:
  match stop:
    case True{}:
      WMRun{WSRet{apply_args(C.CRef{k, off}, args)}, ks}
    case False{}:
      match bk:
        case C.CBook{tlds, _, _, _}:
          wh_ref_tld(C.nm_get(C.CTLD, tlds, k), k, off, args, ks)

def wh_eval_ref(bk: C.CBook, +k: List<&2, U32>, off: Bool, opaque_io: Bool, args: List<&2, C.CTerm>, ks: List<&2, WHK>) -> WHMach:
  wh_eval_ref_if(Bool.and(opaque_io, bs_eq_str(k, "IO")), bk, k, off, args, ks)

def wh_step(bk: C.CBook, opaque_io: Bool, st: WHState, ks: List<&2, WHK>) -> WHMach:
  match st:
    case WSRet{v}:
      match ks:
        case Nil{}:
          WMDone{v}
        case Con{WKMat{ck, h, m, rest}, krest}:
          wh_match_scrut(v, ck, h, m, rest, krest)
    case WSEval{t, args}:
      match t:
        case C.CAnn{x, _}:
          WMRun{WSEval{x, args}, ks}
        case C.CRwt{_, _, f}:
          WMRun{WSEval{f, args}, ks}
        case C.CApp{f, x}:
          WMRun{WSEval{f, Con{x, args}}, ks}
        case C.CRef{k, off}:
          wh_eval_ref(bk, k, off, opaque_io, args, ks)
        case C.CLam{k, bi, q, body}:
          match args:
            case Nil{}:
              WMRun{WSRet{C.CLam{k, bi, q, body}}, ks}
            case Con{a, rest}:
              WMRun{WSEval{subst_one(body, bi, a), rest}, ks}
        case C.CLet{_, ids, _, vs, f}:
          WMRun{WSEval{subst_many(f, ids, vs), args}, ks}
        case C.CMat{ck, h, m}:
          match args:
            case Nil{}:
              WMRun{WSRet{C.CMat{ck, h, m}}, ks}
            case Con{scrut, rest}:
              WMRun{WSEval{scrut, Nil{}}, Con{WKMat{ck, h, m, rest}, ks}}
        case other:
          o2 : C.CTerm = other
          WMRun{WSRet{apply_args(o2, args)}, ks}

def wh_loop(fuel: Nat, +bk: C.CBook, +opaque_io: Bool, m: WHMach) -> C.CTerm:
  match fuel:
    case 0n:
      C.CEfq{}
    case 1n+f:
      match m:
        case WMDone{t}:
          t
        case WMRun{st, ks}:
          wh_loop(f, bk, opaque_io, wh_step(bk, opaque_io, st, ks))

def ty_wnf(bk: C.CBook, t: C.CTerm) -> C.CTerm:
  wh_loop(200000n, bk, False{}, WMRun{WSEval{t, Nil{}}, Nil{}})

def ty_wnf_opaque_io(bk: C.CBook, t: C.CTerm) -> C.CTerm:
  wh_loop(200000n, bk, True{}, WMRun{WSEval{t, Nil{}}, Nil{}})

# ---- Telescope & Type Helpers ----

type CAllParts is Data:
  CAllParts{q: A.Quan, k: List<&2, U32>, bi: U32, tyA: C.CTerm, tyB: C.CTerm}

def as_all_parts(t: C.CTerm) -> Maybe<&2, CAllParts>:
  match t:
    case C.CAll{q, k, bi, A, B}:
      Some{CAllParts{q, k, bi, A, B}}
    case _:
      None{}

def tele_open(bk: C.CBook, T: C.CTerm) -> Maybe<&2, CAllParts>:
  as_all_parts(ty_wnf(bk, T))

def tele_open_maybe(bk: C.CBook, mty: Maybe<&2, C.CTerm>) -> Maybe<&2, CAllParts>:
  match mty:
    case Some{T}:
      tele_open(bk, T)
    case None{}:
      None{}

type CDom is Data:
  CDom{q: A.Quan, k: List<&2, U32>, bi: U32, tyA: C.CTerm}

type TeleOut is Data:
  TeleOut{doms: List<&2, CDom>, ret: C.CTerm}

def rev_doms(xs: List<&2, CDom>, acc: List<&2, CDom>) -> List<&2, CDom>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_doms(rest, Con{x, acc})

type TUSt is Data:
  TUCont{cur: C.CTerm, acc: List<&2, CDom>}
  TUDone{out: TeleOut}

def tu_step_term(w: C.CTerm, acc: List<&2, CDom>) -> TUSt:
  match w:
    case C.CAll{q, k, bi, tyA, tyB}:
      TUCont{tyB, Con{CDom{q, k, bi, tyA}, acc}}
    case other:
      o2 : C.CTerm = other
      TUDone{TeleOut{rev_doms(acc, Nil{}), o2}}

def tele_unbind_loop(fuel: Nat, +bk: C.CBook, st: TUSt) -> TeleOut:
  match fuel st:
    case 0n TUCont{cur, acc}:
      TeleOut{rev_doms(acc, Nil{}), cur}
    case 0n TUDone{out}:
      out
    case 1n+f TUDone{out}:
      out
    case 1n+f TUCont{cur, acc}:
      tele_unbind_loop(f, bk, tu_step_term(ty_wnf(bk, cur), acc))

def tele_unbind(bk: C.CBook, T: C.CTerm) -> TeleOut:
  tele_unbind_loop(10000n, bk, TUCont{T, Nil{}})

def tele_fill_one(mo: Maybe<&2, CAllParts>, T: C.CTerm, x: C.CTerm) -> C.CTerm:
  match mo:
    case Some{CAllParts{_, _, bi, _, tyB}}:
      subst_one(tyB, bi, x)
    case None{}:
      T

def tele_fill_go(+bk: C.CBook, xs: List<&2, C.CTerm>, +T: C.CTerm) -> C.CTerm:
  match xs:
    case Nil{}:
      T
    case Con{x, rest}:
      tele_fill_go(bk, rest, tele_fill_one(tele_open(bk, T), T, x))

def tele_fill(bk: C.CBook, T: C.CTerm, xs: List<&2, C.CTerm>) -> C.CTerm:
  tele_fill_go(bk, xs, T)

def io_base_eq(is_io: Bool, arg: C.CTerm) -> Maybe<&2, C.CTerm>:
  match is_io:
    case True{}:
      Some{arg}
    case False{}:
      None{}

def io_base_term(w: C.CTerm) -> Maybe<&2, C.CTerm>:
  match w:
    case C.CApp{C.CRef{rk, _}, arg}:
      io_base_eq(bs_eq_str(rk, "IO"), arg)
    case _:
      None{}

def io_base_check(mt: Maybe<&2, C.CTLD>, bk: C.CBook, T: C.CTerm) -> Maybe<&2, C.CTerm>:
  match mt:
    case Some{C.CDefDecl{_, _, _, _, True{}, _, _, _, _}}:
      io_base_term(ty_wnf_opaque_io(bk, T))
    case _:
      None{}

def io_base(+bk: C.CBook, T: C.CTerm) -> Maybe<&2, C.CTerm>:
  match bk:
    case C.CBook{tlds, _, _, _}:
      io_base_check(C.nm_get(C.CTLD, tlds, C.str_to_bytes("IO")), bk, T)

type ADTParts is Data:
  ADTParts{k: List<&2, U32>, xs: List<&2, C.CTerm>}

def as_adt_parts(t: C.CTerm) -> Maybe<&2, ADTParts>:
  match t:
    case C.CADT{k, xs, _}:
      Some{ADTParts{k, xs}}
    case _:
      None{}

def ty_adt(bk: C.CBook, A: C.CTerm) -> Maybe<&2, ADTParts>:
  as_adt_parts(ty_wnf(bk, A))

def ty_adt_maybe(bk: C.CBook, mA: Maybe<&2, C.CTerm>) -> Maybe<&2, ADTParts>:
  match mA:
    case Some{A}:
      ty_adt(bk, A)
    case None{}:
      None{}

def len_doms_go(xs: List<&2, CDom>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_doms_go(rest, U32.add(acc, 1))

def len_doms(xs: List<&2, CDom>) -> U32:
  len_doms_go(xs, 0)

def take_doms_step(xs: List<&2, CDom>, is_z: Bool, n: U32, acc: List<&2, CDom>) -> List<&2, CDom>:
  match xs is_z:
    case _ True{}:
      rev_doms(acc, Nil{})
    case Nil{} False{}:
      rev_doms(acc, Nil{})
    case Con{x, rest} False{}:
      +n2 = U32.sub(n, 1)
      take_doms_step(rest, U32.is_eq(n2, 0), n2, Con{x, acc})

def take_doms(xs: List<&2, CDom>, +n: U32) -> List<&2, CDom>:
  take_doms_step(xs, U32.is_eq(n, 0), n, Nil{})

def drop_doms_step(xs: List<&2, CDom>, is_z: Bool, n: U32) -> List<&2, CDom>:
  match xs is_z:
    case _ True{}:
      xs
    case Nil{} False{}:
      Nil{}
    case Con{_, rest} False{}:
      +n2 = U32.sub(n, 1)
      drop_doms_step(rest, U32.is_eq(n2, 0), n2)

def drop_doms(xs: List<&2, CDom>, +n: U32) -> List<&2, CDom>:
  drop_doms_step(xs, U32.is_eq(n, 0), n)

def push_if_live(live: Bool, d: CDom, acc: List<&2, CDom>) -> List<&2, CDom>:
  match live:
    case True{}:
      Con{d, acc}
    case False{}:
      acc

def filter_live_doms_go(xs: List<&2, CDom>, acc: List<&2, CDom>) -> List<&2, CDom>:
  match xs:
    case Nil{}:
      rev_doms(acc, Nil{})
    case Con{CDom{+q, k, bi, tyA}, rest}:
      filter_live_doms_go(rest, push_if_live(quan_is_live(q), CDom{q, k, bi, tyA}, acc))

def is_typ_or_qnt(t: C.CTerm) -> Bool:
  match t:
    case C.CTyp{_}: True{}
    case C.CQnt{}: True{}
    case _: False{}

def is_type_or_quant_ret(tu: TeleOut) -> Bool:
  match tu:
    case TeleOut{_, ret}: is_typ_or_qnt(ret)

def is_type_or_quant_ty(bk: C.CBook, T: C.CTerm) -> Bool:
  is_type_or_quant_ret(tele_unbind(bk, T))

def dom_is_live_q(q_live: Bool, is_tmpl: Bool, bk: C.CBook, tyA: C.CTerm) -> Bool:
  match q_live is_tmpl:
    case True{} _:
      True{}
    case False{} False{}:
      False{}
    case False{} True{}:
      Bool.not(is_type_or_quant_ty(bk, tyA))

def dom_is_live_at(bk: C.CBook, is_tmpl: Bool, q: A.Quan, tyA: C.CTerm) -> Bool:
  dom_is_live_q(quan_is_live(q), is_tmpl, bk, tyA)

def filter_live_doms_tmpl(+bk: C.CBook, xs: List<&2, CDom>, +dx: U32, acc: List<&2, CDom>) -> List<&2, CDom>:
  match xs:
    case Nil{}:
      rev_doms(acc, Nil{})
    case Con{CDom{+q, k, bi, +tyA}, rest}:
      +is_t = U32.is_gt(dx, 0)
      dx2 = pick_u32(is_t, U32.sub(dx, 1), 0)
      filter_live_doms_tmpl(bk, rest, dx2, push_if_live(dom_is_live_at(bk, is_t, q, tyA), CDom{q, k, bi, tyA}, acc))

def ctr_tail_finish(tu: TeleOut, +n: U32) -> List<&2, CDom>:
  match tu:
    case TeleOut{+doms, _}:
      +total = len_doms(doms)
      skip = pick_u32(U32.is_ge(total, n), U32.sub(total, n), 0)
      drop_doms(doms, skip)

def ctr_tail_fill(bk: C.CBook, T: C.CTerm, madt_xs: Maybe<&2, List<&2, C.CTerm>>) -> C.CTerm:
  match madt_xs:
    case Some{xs}:
      tele_fill(bk, T, xs)
    case None{}:
      T

def ctr_tail(+bk: C.CBook, ctr: C.CCtrInfo, madt_xs: Maybe<&2, List<&2, C.CTerm>>) -> List<&2, CDom>:
  match ctr:
    case C.CCtrInfo{_, n, T, _}:
      ctr_tail_finish(tele_unbind(bk, ctr_tail_fill(bk, T, madt_xs)), n)

def ctr_live(bk: C.CBook, ctr: C.CCtrInfo, madt_xs: Maybe<&2, List<&2, C.CTerm>>) -> List<&2, CDom>:
  filter_live_doms_go(ctr_tail(bk, ctr, madt_xs), Nil{})

# ---- Layout Size (lgs) for Array.new Depth Bound ----

def cls_fit(+w: U32) -> U32:
  r8 = pick_u32(U32.is_le(w, 128), 7, 8)
  r7 = pick_u32(U32.is_le(w, 64), 6, r8)
  r6 = pick_u32(U32.is_le(w, 32), 5, r7)
  r5 = pick_u32(U32.is_le(w, 16), 4, r6)
  r4 = pick_u32(U32.is_le(w, 8), 3, r5)
  r3 = pick_u32(U32.is_le(w, 4), 2, r4)
  r2 = pick_u32(U32.is_le(w, 2), 1, r3)
  pick_u32(U32.is_le(w, 1), 0, r2)

type LayWork is Data:
  LWType{t: C.CTerm, seen: C.NameMap<U32>}
  LWCtrs{cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, tag: U32, best: U32, seen: C.NameMap<U32>}
  LWDoms{ds: List<&2, CDom>, acc: U32, seen: C.NameMap<U32>}
  LWRet{w: U32}

type LayK is Data:
  LKField{rest: List<&2, CDom>, acc: U32, seen: C.NameMap<U32>}
  LKCtr{cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, tag: U32, best: U32, seen: C.NameMap<U32>}

type LayMach is Data:
  LMRun{st: LayWork, ks: List<&2, LayK>}
  LMDone{w: U32}

def is_word_or_box_adt(+k: List<&2, U32>) -> Bool:
  is_w = Bool.or(bs_eq_str(k, "U32"), Bool.or(bs_eq_str(k, "F32"), bs_eq_str(k, "Nat")))
  is_b = Bool.or(bs_eq_str(k, "Array"), bs_eq_str(k, "IO.OP"))
  Bool.or(is_w, is_b)

def ctrs_gt1(cs: List<&2, C.CCtrInfo>) -> U32:
  match cs:
    case Con{_, Con{_, _}}:
      1
    case _:
      0

def lay_cap_wide(+w: U32) -> U32:
  pick_u32(U32.is_gt(w, 247), 1, w)

def lay_step_tld(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, xs: List<&2, C.CTerm>, seen: C.NameMap<U32>, ks: List<&2, LayK>) -> LayMach:
  match mt:
    case Some{C.CADTDecl{_, _, _, +cs, _}}:
      +tag = ctrs_gt1(cs)
      LMRun{LWCtrs{cs, xs, tag, tag, C.nm_set(U32, seen, k, 1)}, ks}
    case _:
      LMRun{LWRet{1}, ks}

def lay_step_stop(stop: Bool, bk: C.CBook, +k: List<&2, U32>, xs: List<&2, C.CTerm>, seen: C.NameMap<U32>, ks: List<&2, LayK>) -> LayMach:
  match stop:
    case True{}:
      LMRun{LWRet{1}, ks}
    case False{}:
      match bk:
        case C.CBook{tlds, _, _, _}:
          lay_step_tld(C.nm_get(C.CTLD, tlds, k), k, xs, seen, ks)

def lay_step_adt(ma: Maybe<&2, ADTParts>, bk: C.CBook, +seen: C.NameMap<U32>, ks: List<&2, LayK>) -> LayMach:
  match ma:
    case None{}:
      LMRun{LWRet{1}, ks}
    case Some{ADTParts{+k, xs}}:
      lay_step_stop(Bool.or(is_word_or_box_adt(k), C.nm_has(U32, seen, k)), bk, k, xs, seen, ks)

def lay_step(+bk: C.CBook, st: LayWork, ks: List<&2, LayK>) -> LayMach:
  match st:
    case LWRet{+w}:
      match ks:
        case Nil{}:
          LMDone{w}
        case Con{LKField{rest, acc, seen}, krest}:
          LMRun{LWDoms{rest, U32.add(acc, w), seen}, krest}
        case Con{LKCtr{cs, adt_xs, +tag, best, seen}, krest}:
          LMRun{LWCtrs{cs, adt_xs, tag, u32_max(best, U32.add(tag, w)), seen}, krest}
    case LWDoms{ds, acc, +seen}:
      match ds:
        case Nil{}:
          LMRun{LWRet{acc}, ks}
        case Con{CDom{_, _, _, tyA}, rest}:
          LMRun{LWType{tyA, seen}, Con{LKField{rest, acc, seen}, ks}}
    case LWCtrs{cs, +adt_xs, +tag, best, +seen}:
      match cs:
        case Nil{}:
          LMRun{LWRet{lay_cap_wide(best)}, ks}
        case Con{c, rest}:
          LMRun{LWDoms{ctr_live(bk, c, Some{adt_xs}), 0, seen}, Con{LKCtr{rest, adt_xs, tag, best, seen}, ks}}
    case LWType{t, seen}:
      lay_step_adt(ty_adt(bk, t), bk, seen, ks)

def lay_loop(fuel: Nat, +bk: C.CBook, m: LayMach) -> U32:
  match fuel:
    case 0n:
      1
    case 1n+f:
      match m:
        case LMDone{w}:
          w
        case LMRun{st, ks}:
          lay_loop(f, bk, lay_step(bk, st, ks))

def lay_el_ret(tu: TeleOut) -> C.CTerm:
  match tu:
    case TeleOut{_, ret}:
      ret

def lay_el_tld(mt: Maybe<&2, C.CTLD>, bk: C.CBook, A: C.CTerm) -> C.CTerm:
  match mt:
    case Some{C.CADTDecl{_, _, _, Con{C.CCtrInfo{_, _, cT, _}, _}, _}}:
      lay_el_ret(tele_unbind(bk, cT))
    case _:
      A

def lay_words_adt(ma: Maybe<&2, ADTParts>, +bk: C.CBook, A: C.CTerm) -> U32:
  match ma:
    case None{}:
      1
    case Some{ADTParts{k, _}}:
      match bk:
        case C.CBook{tlds, _, _, _}:
          A2 = lay_el_tld(C.nm_get(C.CTLD, tlds, k), bk, A)
          lay_loop(50000n, bk, LMRun{LWType{A2, C.nm_emp(U32)}, Nil{}})

def array_lgs(+bk: C.CBook, +elem_ty: C.CTerm) -> U32:
  cls_fit(lay_words_adt(ty_adt(bk, elem_ty), bk, elem_ty))

# ---- Intrinsics Table (All JS OPERATIONS from bend2/comp.ts) ----

type IntrEntry is Data:
  IntrEntry{k: String, tpl: String}

def intr_scan_step(xs: List<&2, IntrEntry>, eq: Bool, tpl: String, +k: List<&2, U32>) -> Maybe<&2, String>:
  match xs eq:
    case _ True{}:
      Some{tpl}
    case Nil{} False{}:
      None{}
    case Con{IntrEntry{ek2, tpl2}, r2} False{}:
      intr_scan_step(r2, bs_eq_str(k, ek2), tpl2, k)

def intr_scan(xs: List<&2, IntrEntry>, +k: List<&2, U32>) -> Maybe<&2, String>:
  match xs:
    case Nil{}:
      None{}
    case Con{IntrEntry{ek, tpl}, rest}:
      intr_scan_step(rest, bs_eq_str(k, ek), tpl, k)

def intr_u32_table() -> List<&2, IntrEntry>:
  [
    IntrEntry{"add", "(($0 + $1) >>> 0)"},
    IntrEntry{"sub", "(($0 - $1) >>> 0)"},
    IntrEntry{"and", "(($0 & $1) >>> 0)"},
    IntrEntry{"or", "(($0 | $1) >>> 0)"},
    IntrEntry{"xor", "(($0 ^ $1) >>> 0)"},
    IntrEntry{"mul", "(Math.imul($0, $1) >>> 0)"},
    IntrEntry{"div", "($1 === 0 ? 0 : ($0 / $1) >>> 0)"},
    IntrEntry{"mod", "($1 === 0 ? $0 : $0 % $1)"},
    IntrEntry{"is_eq", "($0 === $1)"},
    IntrEntry{"is_ne", "($0 !== $1)"},
    IntrEntry{"is_lt", "($0 < $1)"},
    IntrEntry{"is_le", "($0 <= $1)"},
    IntrEntry{"is_gt", "($0 > $1)"},
    IntrEntry{"is_ge", "($0 >= $1)"},
    IntrEntry{"inc", "(($0 + 1) >>> 0)"},
    IntrEntry{"shl", "(($0 << 1) >>> 0)"},
    IntrEntry{"shr", "(($0 >>> 1) >>> 0)"},
    IntrEntry{"shln", "($1 >= 32 ? 0 : ($0 << $1) >>> 0)"},
    IntrEntry{"shrn", "($1 >= 32 ? 0 : ($0 >>> $1) >>> 0)"},
    IntrEntry{"not", "(~$0 >>> 0)"},
    IntrEntry{"is_zero", "($0 === 0)"},
    IntrEntry{"cmp", "cmp_new($0, $1)"},
    IntrEntry{"to_f32", "Math.fround($0 >>>0)"},
    IntrEntry{"to_nat", "($0)"},
    IntrEntry{"from_nat", "($0 >>>0)"}
  ]

def intr_f32_table() -> List<&2, IntrEntry>:
  [
    IntrEntry{"add", "Math.fround($0 + $1)"},
    IntrEntry{"sub", "Math.fround($0 - $1)"},
    IntrEntry{"mul", "Math.fround($0 * $1)"},
    IntrEntry{"div", "Math.fround($0 / $1)"},
    IntrEntry{"neg", "(-$0)"},
    IntrEntry{"is_eq", "($0 === $1)"},
    IntrEntry{"is_ne", "($0 !== $1)"},
    IntrEntry{"is_lt", "($0 < $1)"},
    IntrEntry{"is_le", "($0 <= $1)"},
    IntrEntry{"is_gt", "($0 > $1)"},
    IntrEntry{"is_ge", "($0 >= $1)"},
    IntrEntry{"sqrt", "Math.fround(Math.sqrt($0))"},
    IntrEntry{"exp", "Math.fround(Math.exp($0))"},
    IntrEntry{"log", "Math.fround(Math.log($0))"},
    IntrEntry{"log2", "Math.fround(Math.log2($0))"},
    IntrEntry{"log10", "Math.fround(Math.log10($0))"},
    IntrEntry{"sin", "Math.fround(Math.sin($0))"},
    IntrEntry{"cos", "Math.fround(Math.cos($0))"},
    IntrEntry{"tan", "Math.fround(Math.tan($0))"},
    IntrEntry{"asin", "Math.fround(Math.asin($0))"},
    IntrEntry{"acos", "Math.fround(Math.acos($0))"},
    IntrEntry{"atan", "Math.fround(Math.atan($0))"},
    IntrEntry{"sinh", "Math.fround(Math.sinh($0))"},
    IntrEntry{"cosh", "Math.fround(Math.cosh($0))"},
    IntrEntry{"tanh", "Math.fround(Math.tanh($0))"},
    IntrEntry{"floor", "Math.fround(Math.floor($0))"},
    IntrEntry{"ceil", "Math.fround(Math.ceil($0))"},
    IntrEntry{"trunc", "Math.fround(Math.trunc($0))"},
    IntrEntry{"abs", "Math.fround(Math.abs($0))"},
    IntrEntry{"atan2", "Math.fround(Math.atan2($0, $1))"},
    IntrEntry{"pow", "($0 === 1 || $0 === -1 && Math.abs($1) === Infinity ? 1 : Math.fround(Math.pow($0, $1)))"},
    IntrEntry{"mod", "Math.fround($0 % $1)"},
    IntrEntry{"to_u32", "($0 >= 1 && $0 < 4294967296 ? Math.floor($0) : 0)"},
    IntrEntry{"bits", "f32_bits($0)"},
    IntrEntry{"show", "f32_show($0)"},
    IntrEntry{"read", "f32_read($0)"},
    IntrEntry{"from_nat", "Math.fround($0)"}
  ]

def intr_nat_table() -> List<&2, IntrEntry>:
  [
    IntrEntry{"add", "nat_chk($0 + $1)"},
    IntrEntry{"double", "nat_chk($0 + $0)"},
    IntrEntry{"mul", "nat_chk($0 * $1)"},
    IntrEntry{"cmp", "cmp_new($0, $1)"},
    IntrEntry{"sub", "($0 < $1 ? 0 : $0 - $1)"},
    IntrEntry{"is_lt", "($0 < $1)"},
    IntrEntry{"min", "($0 < $1 ? $0 : $1)"},
    IntrEntry{"max", "($0 > $1 ? $0 : $1)"},
    IntrEntry{"divmod", "nat_divmod($0, $1)"}
  ]

def intr_array_table() -> List<&2, IntrEntry>:
  [
    IntrEntry{"new", "array_new($0, $1, $2)"},
    IntrEntry{"set", "($0[$1 & $0.length - 1] = $2, $0)"},
    IntrEntry{"get", "tup_new($0, $0[$1 & $0.length - 1])"},
    IntrEntry{"get_unchecked", "tup_new($0, $0[$1])"},
    IntrEntry{"swap", "array_swap($0, $1, $2)"},
    IntrEntry{"size", "tup_new($0, $0.length)"},
    IntrEntry{"clone", "tup_new($0, $0.slice())"},
    IntrEntry{"atomic.add", "array_swap($0, $1, ($0[$1 & $0.length - 1] + $2) >>> 0)"},
    IntrEntry{"atomic.min", "array_swap($0, $1, Math.min($0[$1 & $0.length - 1], $2))"},
    IntrEntry{"atomic.max", "array_swap($0, $1, Math.max($0[$1 & $0.length - 1], $2))"},
    IntrEntry{"atomic.and", "array_swap($0, $1, ($0[$1 & $0.length - 1] & $2) >>> 0)"},
    IntrEntry{"atomic.or", "array_swap($0, $1, ($0[$1 & $0.length - 1] | $2) >>> 0)"},
    IntrEntry{"atomic.xor", "array_swap($0, $1, ($0[$1 & $0.length - 1] ^ $2) >>> 0)"},
    IntrEntry{"atomic.exch", "array_swap($0, $1, $2)"},
    IntrEntry{"atomic.cas", "array_swap($0, $1, $0[$1 & $0.length - 1] === $2 ? $3 : $0[$1 & $0.length - 1])"},
    IntrEntry{"atomic.fadd", "array_swap($0, $1, Math.fround($0[$1 & $0.length - 1] + $2))"}
  ]

def intr_bool_table() -> List<&2, IntrEntry>:
  [
    IntrEntry{"or", "($0 || $1)"},
    IntrEntry{"xor", "($0 !== $1)"}
  ]

def intr_string_table() -> List<&2, IntrEntry>:
  [
    IntrEntry{"append", "($0 + $1)"},
    IntrEntry{"contains", "string_contains($0, $1)"},
    IntrEntry{"eq", "($0 === $1)"},
    IntrEntry{"length", "[...str_out($0)].length"}
  ]

def intr_dispatch_2(is_arr: Bool, is_bool: Bool, is_str: Bool, sfx: List<&2, U32>) -> Maybe<&2, String>:
  match is_arr is_bool is_str:
    case True{} _ _:
      intr_scan(intr_array_table(), sfx)
    case False{} True{} _:
      intr_scan(intr_bool_table(), sfx)
    case False{} False{} True{}:
      intr_scan(intr_string_table(), sfx)
    case False{} False{} False{}:
      None{}

def intr_dispatch_1(is_u32: Bool, is_f32: Bool, is_nat: Bool, +pfx: List<&2, U32>, sfx: List<&2, U32>) -> Maybe<&2, String>:
  match is_u32 is_f32 is_nat:
    case True{} _ _:
      intr_scan(intr_u32_table(), sfx)
    case False{} True{} _:
      intr_scan(intr_f32_table(), sfx)
    case False{} False{} True{}:
      intr_scan(intr_nat_table(), sfx)
    case False{} False{} False{}:
      intr_dispatch_2(bs_eq_str(pfx, "Array"), bs_eq_str(pfx, "Bool"), bs_eq_str(pfx, "String"), sfx)

def intr_template_dot(ds: C.DotSplit) -> Maybe<&2, String>:
  match ds:
    case C.DotNone{}:
      None{}
    case C.DotSome{+pfx, sfx}:
      intr_dispatch_1(bs_eq_str(pfx, "U32"), bs_eq_str(pfx, "F32"), bs_eq_str(pfx, "Nat"), pfx, sfx)

def intr_of_tld(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>) -> Maybe<&2, String>:
  match mt:
    case Some{C.CDefDecl{_, _, _, _, True{}, _, None{}, _, _}}:
      intr_template_dot(C.split_first_dot(k))
    case _:
      None{}

def intr_of(bk: C.CBook, +k: List<&2, U32>) -> Maybe<&2, String>:
  match bk:
    case C.CBook{tlds, _, _, _}:
      intr_of_tld(C.nm_get(C.CTLD, tlds, k), k)

def nth_str_step(xs: List<&2, String>, is_z: Bool, idx: U32) -> String:
  match xs is_z:
    case Nil{} _:
      "null"
    case Con{x, _} True{}:
      x
    case Con{_, rest} False{}:
      +n2 = U32.sub(idx, 1)
      nth_str_step(rest, U32.is_eq(n2, 0), n2)

def nth_str(xs: List<&2, String>, +idx: U32) -> String:
  nth_str_step(xs, U32.is_eq(idx, 0), idx)

def expand_tpl_digit(is_dg: Bool, u2: U32, xs: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match is_dg:
    case True{}:
      Con{nth_str(xs, U32.sub(u2, 48)), acc}
    case False{}:
      Con{SCon{Char.from_u32(u2), SNil{}}, Con{"$", acc}}

def expand_tpl_loop(s: String, in_dol: Bool, +xs: List<&2, String>, +acc: List<&2, String>) -> String:
  match s in_dol:
    case SNil{} True{}:
      C.flatten_rev_chunks(Con{"$", acc}, SNil{})
    case SNil{} False{}:
      C.flatten_rev_chunks(acc, SNil{})
    case SCon{c, rest} True{}:
      +u = Char.to_u32(c)
      expand_tpl_loop(rest, False{}, xs, expand_tpl_digit(Bool.and(U32.is_ge(u, 48), U32.is_le(u, 57)), u, xs, acc))
    case SCon{c, rest} False{}:
      +u = Char.to_u32(c)
      +is_d = U32.is_eq(u, 36)
      acc2 = pick_strs_if(is_d, acc, Con{SCon{Char.from_u32(u), SNil{}}, acc})
      expand_tpl_loop(rest, is_d, xs, acc2)

def expand_tpl(tpl: String, xs: List<&2, String>) -> String:
  expand_tpl_loop(tpl, False{}, xs, Nil{})

# ---- Fun Info, Arity Raising & Constant Literal Peeling ----

type FunInfo is Data:
  FunInfo{n: U32, live: List<&2, CDom>, live_len: U32, arity: U32, is_foreign: Bool, body: Maybe<&2, C.CTerm>, ty: C.CTerm, dx: U32}

def strip_ann_rwt(t: C.CTerm) -> C.CTerm:
  match t:
    case C.CAnn{x, _}:
      strip_ann_rwt(x)
    case C.CRwt{_, _, f}:
      strip_ann_rwt(f)
    case other:
      other

type DRState is Data:
  DRGo{t: C.CTerm, left: U32}
  DRRet{n: U32}

type DRK is Data:
  DRKAdd1{}
  DRKMatM{m: C.CTerm, left: U32}
  DRKMin{a: U32}

type DRMach is Data:
  DRMRun{st: DRState, ks: List<&2, DRK>}
  DRMDone{n: U32}

def ctr_arity_of(mc: Maybe<&2, C.CCtrInfo>) -> U32:
  match mc:
    case Some{C.CCtrInfo{_, n, _, _}}:
      n
    case None{}:
      0

def dr_lam_step(gt0: Bool, b: C.CTerm, left: U32, ks: List<&2, DRK>) -> DRMach:
  match gt0:
    case True{}:
      DRMRun{DRGo{b, U32.sub(left, 1)}, ks}
    case False{}:
      DRMRun{DRGo{b, 0}, Con{DRKAdd1{}, ks}}

def dr_go_stripped(bk: C.CBook, s: C.CTerm, +left: U32, ks: List<&2, DRK>) -> DRMach:
  match s:
    case C.CLam{_, _, _, b}:
      dr_lam_step(U32.is_gt(left, 0), b, left, ks)
    case C.CMat{ck, h, m}:
      +cn = ctr_arity_of(C.nm_get(C.CCtrInfo, bk_ctrs(bk), ck))
      left2 = pick_u32(U32.is_gt(left, 0), U32.add(U32.sub(left, 1), cn), cn)
      DRMRun{DRGo{h, left2}, Con{DRKMatM{m, left}, ks}}
    case C.CEfq{}:
      DRMRun{DRRet{1000000}, ks}
    case _:
      DRMRun{DRRet{0}, ks}

def dr_step(bk: C.CBook, st: DRState, ks: List<&2, DRK>) -> DRMach:
  match st:
    case DRRet{n}:
      match ks:
        case Nil{}:
          DRMDone{n}
        case Con{DRKAdd1{}, rest}:
          DRMRun{DRRet{U32.add(n, 1)}, rest}
        case Con{DRKMatM{m, left}, rest}:
          DRMRun{DRGo{m, left}, Con{DRKMin{n}, rest}}
        case Con{DRKMin{a}, rest}:
          DRMRun{DRRet{u32_min(a, n)}, rest}
    case DRGo{t, left}:
      dr_go_stripped(bk, strip_ann_rwt(t), left, ks)

def dr_loop(fuel: Nat, +bk: C.CBook, m: DRMach) -> U32:
  match fuel:
    case 0n:
      0
    case 1n+f:
      match m:
        case DRMDone{n}:
          n
        case DRMRun{st, ks}:
          dr_loop(f, bk, dr_step(bk, st, ks))

def def_raise(bk: C.CBook, t: C.CTerm, left: U32) -> U32:
  dr_loop(50000n, bk, DRMRun{DRGo{t, left}, Nil{}})

def fun_of_finish_body(+bk: C.CBook, +dn: U32, +dx: U32, T: C.CTerm, mv: Maybe<&2, C.CTerm>, mf: Maybe<&2, List<&2, List<&2, U32>>>, +doms: List<&2, CDom>, +dlen: U32) -> Maybe<&2, FunInfo>:
  match mv mf:
    case _ Some{_}:
      +live = filter_live_doms_tmpl(bk, take_doms(doms, dn), dx, Nil{})
      +ll = len_doms(live)
      Some{FunInfo{dn, live, ll, U32.add(ll, 1), True{}, None{}, T, dx}}
    case None{} None{}:
      None{}
    case Some{+v} None{}:
      extra = pick_u32(U32.is_ge(dlen, dn), u32_min(def_raise(bk, v, dn), U32.sub(dlen, dn)), 0)
      +n2 = U32.add(dn, extra)
      +live = filter_live_doms_tmpl(bk, take_doms(doms, n2), dx, Nil{})
      +ll = len_doms(live)
      Some{FunInfo{n2, live, ll, ll, False{}, Some{v}, T, dx}}

def fun_of_finish(bk: C.CBook, dn: U32, dx: U32, T: C.CTerm, mv: Maybe<&2, C.CTerm>, mf: Maybe<&2, List<&2, List<&2, U32>>>, tu: TeleOut) -> Maybe<&2, FunInfo>:
  match tu:
    case TeleOut{+doms, _}:
      fun_of_finish_body(bk, dn, dx, T, mv, mf, doms, len_doms(doms))

def fun_of_tld(mt: Maybe<&2, C.CTLD>, +bk: C.CBook) -> Maybe<&2, FunInfo>:
  match mt:
    case Some{C.CDefDecl{dn, dx, +T, mv, _, _, mf, _, _}}:
      fun_of_finish(bk, dn, dx, T, mv, mf, tele_unbind(bk, T))
    case _:
      None{}

def fun_of(+bk: C.CBook, k: List<&2, U32>) -> Maybe<&2, FunInfo>:
  match bk:
    case C.CBook{tlds, _, _, _}:
      fun_of_tld(C.nm_get(C.CTLD, tlds, k), bk)

# ---- Constant Term Peeling (U32, F32, Nat, Char, String) ----

type WBSt is Data:
  WBCont{t: C.CTerm, i: U32, acc: U32}
  WBDone{res: Maybe<&2, U32>}

def wb_bit_step(is_t: Bool, is_f: Bool, tl: C.CTerm, +i: U32, +acc: U32) -> WBSt:
  match is_t is_f:
    case True{} _:
      WBCont{tl, U32.add(i, 1), U32.or(acc, U32.shln(1, U32.to_nat(i)))}
    case False{} True{}:
      WBCont{tl, U32.add(i, 1), acc}
    case False{} False{}:
      WBDone{None{}}

def wb_head_ctr(b: C.CTerm, tl: C.CTerm, i: U32, acc: U32) -> WBSt:
  match b:
    case C.CCtr{+bk, Nil{}}:
      wb_bit_step(bs_eq_str(bk, "True"), bs_eq_str(bk, "False"), tl, i, acc)
    case _:
      WBDone{None{}}

def wb_ctr_step(is_wcon: Bool, is_wnil32: Bool, xs: List<&2, C.CTerm>, i: U32, acc: U32) -> WBSt:
  match is_wcon is_wnil32:
    case True{} _:
      match xs:
        case Con{b, Con{tl, Nil{}}}:
          wb_head_ctr(strip_ann_rwt(b), tl, i, acc)
        case _:
          WBDone{None{}}
    case False{} True{}:
      WBDone{Some{acc}}
    case False{} False{}:
      WBDone{None{}}

def wb_term_step(s: C.CTerm, +i: U32, acc: U32) -> WBSt:
  match s:
    case C.CCtr{+ck, xs}:
      wb_ctr_step(bs_eq_str(ck, "WCon"), Bool.and(bs_eq_str(ck, "WNil"), U32.is_eq(i, 32)), xs, i, acc)
    case _:
      WBDone{None{}}

def word_bits_loop(fuel: Nat, st: WBSt) -> Maybe<&2, U32>:
  match fuel st:
    case 0n _:
      None{}
    case 1n+f WBDone{res}:
      res
    case 1n+f WBCont{t, i, acc}:
      word_bits_loop(f, wb_term_step(strip_ann_rwt(t), i, acc))

def u32_from_ctr_if(ok: Bool, w: C.CTerm) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      word_bits_loop(34n, WBCont{w, 0, 0})
    case False{}:
      None{}

def u32_from_stripped(s: C.CTerm, want_f32: Bool) -> Maybe<&2, U32>:
  match s want_f32:
    case C.CLitU32{v} False{}:
      Some{v}
    case C.CLitF32{b} True{}:
      Some{b}
    case C.CCtr{ck, Con{w, Nil{}}} False{}:
      u32_from_ctr_if(bs_eq_str(ck, "U32"), w)
    case C.CCtr{ck, Con{w, Nil{}}} True{}:
      u32_from_ctr_if(bs_eq_str(ck, "F32"), w)
    case _ _:
      None{}

def u32_from_term(t: C.CTerm, want_f32: Bool) -> Maybe<&2, U32>:
  u32_from_stripped(strip_ann_rwt(t), want_f32)

type NatPeel is Data:
  NatPeel{base: Maybe<&2, C.CTerm>, n: U32}

type NPSt is Data:
  NPCont{t: C.CTerm, n: U32}
  NPDone{res: NatPeel}

def np_lit_step(fits: Bool, +v: U32, +n: U32) -> NPSt:
  match fits:
    case True{}:
      NPDone{NatPeel{None{}, U32.add(n, v)}}
    case False{}:
      NPDone{NatPeel{Some{C.CLitNat{v}}, n}}

def np_ctr_step(is_succ: Bool, is_zero: Bool, ck: List<&2, U32>, xs: List<&2, C.CTerm>, n: U32) -> NPSt:
  match is_succ is_zero:
    case True{} _:
      match xs:
        case Con{p, Nil{}}:
          NPCont{p, U32.add(n, 1)}
        case _:
          NPDone{NatPeel{None{}, n}}
    case False{} True{}:
      NPDone{NatPeel{None{}, n}}
    case False{} False{}:
      NPDone{NatPeel{Some{C.CCtr{ck, xs}}, n}}

def np_term_step(s: C.CTerm, +n: U32) -> NPSt:
  match s:
    case C.CLitNat{+v}:
      np_lit_step(U32.is_le(v, U32.sub(4294967295, n)), v, n)
    case C.CCtr{+ck, xs}:
      np_ctr_step(bs_eq_str(ck, "Succ"), bs_eq_str(ck, "Zero"), ck, xs, n)
    case other:
      o2 : C.CTerm = other
      NPDone{NatPeel{Some{o2}, n}}

def nat_peel_loop(fuel: Nat, st: NPSt) -> NatPeel:
  match fuel st:
    case 0n NPCont{t, n}:
      NatPeel{Some{t}, n}
    case 0n NPDone{res}:
      res
    case 1n+f NPDone{res}:
      res
    case 1n+f NPCont{t, n}:
      nat_peel_loop(f, np_term_step(strip_ann_rwt(t), n))

def nat_peel(t: C.CTerm) -> NatPeel:
  nat_peel_loop(100000n, NPCont{t, 0})

def const_char_if(is_chr: Bool, arg: C.CTerm) -> Maybe<&2, U32>:
  match is_chr:
    case True{}:
      u32_from_term(arg, False{})
    case False{}:
      None{}

def const_char_stripped(s: C.CTerm) -> Maybe<&2, U32>:
  match s:
    case C.CCtr{ck, Con{arg, Nil{}}}:
      const_char_if(bs_eq_str(ck, "Chr"), arg)
    case _:
      None{}

def const_char_cp(t: C.CTerm) -> Maybe<&2, U32>:
  const_char_stripped(strip_ann_rwt(t))

type CSSt is Data:
  CSCont{t: C.CTerm, acc: List<&2, U32>}
  CSDone{res: Maybe<&2, List<&2, U32>>}

def cs_scon_cp(mcp: Maybe<&2, U32>, tl: C.CTerm, acc: List<&2, U32>) -> CSSt:
  match mcp:
    case Some{cp}:
      CSCont{tl, Con{cp, acc}}
    case None{}:
      CSDone{None{}}

def cs_ctr_step(is_nil: Bool, is_con: Bool, xs: List<&2, C.CTerm>, acc: List<&2, U32>) -> CSSt:
  match is_nil is_con:
    case True{} _:
      CSDone{Some{C.rev_u32(acc, Nil{})}}
    case False{} True{}:
      match xs:
        case Con{ch, Con{tl, Nil{}}}:
          cs_scon_cp(const_char_cp(ch), tl, acc)
        case _:
          CSDone{None{}}
    case False{} False{}:
      CSDone{None{}}

def cs_term_step(s: C.CTerm, acc: List<&2, U32>) -> CSSt:
  match s:
    case C.CLitStr{cs}:
      CSDone{Some{C.rev_u32(acc, cs)}}
    case C.CCtr{+ck, xs}:
      cs_ctr_step(bs_eq_str(ck, "SNil"), bs_eq_str(ck, "SCon"), xs, acc)
    case _:
      CSDone{None{}}

def const_str_loop(fuel: Nat, st: CSSt) -> Maybe<&2, List<&2, U32>>:
  match fuel st:
    case 0n _:
      None{}
    case 1n+f CSDone{res}:
      res
    case 1n+f CSCont{t, acc}:
      const_str_loop(f, cs_term_step(strip_ann_rwt(t), acc))

def const_str_cps(t: C.CTerm) -> Maybe<&2, List<&2, U32>>:
  const_str_loop(100000n, CSCont{t, Nil{}})

# ---- Variable Usage Check (for let_live) ----

def ids_has_step(rest: List<&2, U32>, eq: Bool, +target: U32) -> Bool:
  match rest eq:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{i2, r2} False{}:
      ids_has_step(r2, U32.is_eq(i2, target), target)

def ids_has(ids: List<&2, U32>, +target: U32) -> Bool:
  match ids:
    case Nil{}:
      False{}
    case Con{i, rest}:
      ids_has_step(rest, U32.is_eq(i, target), target)

type VUSt is Data:
  VUCont{stk: List<&2, C.CTerm>}
  VUDone{used: Bool}

def vu_var_eq(eq: Bool, rest: List<&2, C.CTerm>) -> VUSt:
  match eq:
    case True{}:
      VUDone{True{}}
    case False{}:
      VUCont{rest}

def vu_lam_eq(eq: Bool, b: C.CTerm, rest: List<&2, C.CTerm>) -> VUSt:
  match eq:
    case True{}:
      VUCont{rest}
    case False{}:
      VUCont{Con{b, rest}}

def vu_let_has(shadowed: Bool, vs: List<&2, C.CTerm>, b: C.CTerm, rest: List<&2, C.CTerm>) -> VUSt:
  match shadowed:
    case True{}:
      VUCont{C.app_cterms(vs, rest)}
    case False{}:
      VUCont{C.app_cterms(vs, Con{b, rest})}

def vu_step(+target: U32, stk: List<&2, C.CTerm>) -> VUSt:
  match stk:
    case Nil{}:
      VUDone{False{}}
    case Con{t, rest}:
      match t:
        case C.CVar{_, i, False{}, _}:
          vu_var_eq(U32.is_eq(i, target), rest)
        case C.CAnn{x, _}:
          VUCont{Con{x, rest}}
        case C.CRwt{_, _, b}:
          VUCont{Con{b, rest}}
        case C.CApp{fn, x}:
          VUCont{Con{fn, Con{x, rest}}}
        case C.CLam{_, i, _, b}:
          vu_lam_eq(U32.is_eq(i, target), b, rest)
        case C.CLet{_, ids, _, vs, b}:
          vu_let_has(ids_has(ids, target), vs, b, rest)
        case C.CCtr{_, xs}:
          VUCont{C.app_cterms(xs, rest)}
        case C.CMat{_, h, m}:
          VUCont{Con{h, Con{m, rest}}}
        case _:
          VUCont{rest}

def var_used_loop(fuel: Nat, +target: U32, st: VUSt) -> Bool:
  match fuel st:
    case 0n _:
      True{}
    case 1n+f VUDone{used}:
      used
    case 1n+f VUCont{stk}:
      var_used_loop(f, target, vu_step(target, stk))

def var_used(target: U32, t: C.CTerm) -> Bool:
  var_used_loop(2000000n, target, VUCont{Con{t, Nil{}}})

# ---- Lightweight Type Inference & Spine Analysis ----

def infer_ref_tld(mt: Maybe<&2, C.CTLD>) -> Maybe<&2, C.CTerm>:
  match mt:
    case Some{C.CDefDecl{_, _, T, _, _, _, _, _, _}}:
      Some{T}
    case Some{C.CADTDecl{_, _, T, _, _}}:
      Some{T}
    case None{}:
      None{}

def infer_ctr_adt(mt: Maybe<&2, C.CTLD>, fam: List<&2, U32>) -> Maybe<&2, C.CTerm>:
  match mt:
    case Some{C.CADTDecl{0, _, _, _, _}}:
      Some{C.CADT{fam, Nil{}, Nil{}}}
    case _:
      None{}

def infer_ctr_info(mc: Maybe<&2, C.CCtrInfo>, tlds: C.NameMap<C.CTLD>) -> Maybe<&2, C.CTerm>:
  match mc:
    case Some{C.CCtrInfo{_, _, _, +fam}}:
      infer_ctr_adt(C.nm_get(C.CTLD, tlds, fam), fam)
    case None{}:
      None{}

def infer_app_open(mo: Maybe<&2, CAllParts>, x: C.CTerm) -> Maybe<&2, C.CTerm>:
  match mo:
    case Some{CAllParts{_, _, bi, _, B}}:
      Some{subst_one(B, bi, x)}
    case None{}:
      None{}

def infer_app_fn(mTf: Maybe<&2, C.CTerm>, bk: C.CBook, x: C.CTerm) -> Maybe<&2, C.CTerm>:
  match mTf:
    case Some{Tf}:
      infer_app_open(tele_open(bk, Tf), x)
    case None{}:
      None{}

def infer_ty_loop(fuel: Nat, +bk: C.CBook, +ty_env: C.IntTrie<C.CTerm>, t: C.CTerm) -> Maybe<&2, C.CTerm>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match t:
        case C.CAnn{_, T}:
          Some{T}
        case C.CRwt{_, _, b}:
          infer_ty_loop(f, bk, ty_env, b)
        case C.CVar{_, i, False{}, _}:
          C.it_get(C.CTerm, ty_env, i)
        case C.CRef{k, _}:
          infer_ref_tld(C.nm_get(C.CTLD, bk_tlds(bk), k))
        case C.CLitNat{_}:
          Some{C.CADT{C.str_to_bytes("Nat"), Nil{}, Nil{}}}
        case C.CLitU32{_}:
          Some{C.CADT{C.str_to_bytes("U32"), Nil{}, Nil{}}}
        case C.CLitF32{_}:
          Some{C.CADT{C.str_to_bytes("F32"), Nil{}, Nil{}}}
        case C.CLitStr{_}:
          Some{C.CADT{C.str_to_bytes("String"), Nil{}, Nil{}}}
        case C.CCtr{k, _}:
          infer_ctr_info(C.nm_get(C.CCtrInfo, bk_ctrs(bk), k), bk_tlds(bk))
        case C.CApp{fn, x}:
          infer_app_fn(infer_ty_loop(f, bk, ty_env, fn), bk, x)
        case C.CLet{_, _, _, _, b}:
          infer_ty_loop(f, bk, ty_env, b)
        case _:
          None{}

def infer_ty(bk: C.CBook, ty_env: C.IntTrie<C.CTerm>, t: C.CTerm) -> Maybe<&2, C.CTerm>:
  infer_ty_loop(200n, bk, ty_env, t)

type AppStep is Data:
  AppStep{fn_part: C.CTerm, arg: C.CTerm}

type TypedArg is Data:
  TypedArg{tm: C.CTerm, mty: Maybe<&2, C.CTerm>}

def rev_targs(xs: List<&2, TypedArg>, acc: List<&2, TypedArg>) -> List<&2, TypedArg>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_targs(rest, Con{x, acc})

def len_targs_go(xs: List<&2, TypedArg>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_targs_go(rest, U32.add(acc, 1))

def len_targs(xs: List<&2, TypedArg>) -> U32:
  len_targs_go(xs, 0)

type UnwindOut is Data:
  UnwindOut{head: C.CTerm, apps: List<&2, AppStep>}

def unwind_apps_loop(fuel: Nat, t: C.CTerm, acc: List<&2, AppStep>) -> UnwindOut:
  match fuel:
    case 0n:
      UnwindOut{t, acc}
    case 1n+f:
      match t:
        case C.CAnn{x, _}:
          unwind_apps_loop(f, x, acc)
        case C.CRwt{_, _, b}:
          unwind_apps_loop(f, b, acc)
        case C.CApp{+fn, x}:
          unwind_apps_loop(f, fn, Con{AppStep{fn, x}, acc})
        case other:
          o2 : C.CTerm = other
          UnwindOut{o2, acc}

type SpineArgsOut is Data:
  SpineArgsOut{all_args: List<&2, C.CTerm>, live_args: List<&2, TypedArg>, last_live_fn: Maybe<&2, C.CTerm>, last_live_arg: Maybe<&2, TypedArg>}

type ClassAppStep is Data:
  CASNext{mT: Maybe<&2, C.CTerm>, all_acc: List<&2, C.CTerm>, live_acc: List<&2, TypedArg>, last_fn: Maybe<&2, C.CTerm>, last_arg: Maybe<&2, TypedArg>}

def class_one_live(is_live: Bool, fn_part: C.CTerm, +arg: C.CTerm, tyA: C.CTerm, next_T: Maybe<&2, C.CTerm>, all_acc: List<&2, C.CTerm>, live_acc: List<&2, TypedArg>, last_fn: Maybe<&2, C.CTerm>, last_arg: Maybe<&2, TypedArg>) -> ClassAppStep:
  match is_live:
    case True{}:
      +ta : TypedArg = TypedArg{arg, Some{tyA}}
      CASNext{next_T, Con{arg, all_acc}, Con{ta, live_acc}, Some{fn_part}, Some{ta}}
    case False{}:
      CASNext{next_T, Con{arg, all_acc}, live_acc, last_fn, last_arg}

def class_one_open(bk: C.CBook, mo: Maybe<&2, CAllParts>, is_t: Bool, fn_part: C.CTerm, +arg: C.CTerm, all_acc: List<&2, C.CTerm>, live_acc: List<&2, TypedArg>, last_fn: Maybe<&2, C.CTerm>, last_arg: Maybe<&2, TypedArg>) -> ClassAppStep:
  match mo:
    case Some{CAllParts{q, _, bi, +tyA, tyB}}:
      class_one_live(dom_is_live_at(bk, is_t, q, tyA), fn_part, arg, tyA, Some{subst_one(tyB, bi, arg)}, all_acc, live_acc, last_fn, last_arg)
    case None{}:
      +ta : TypedArg = TypedArg{arg, None{}}
      CASNext{None{}, Con{arg, all_acc}, Con{ta, live_acc}, Some{fn_part}, Some{ta}}

def cas_mT(c: ClassAppStep) -> Maybe<&2, C.CTerm>:
  match c:
    case CASNext{x, _, _, _, _}: x

def cas_all(c: ClassAppStep) -> List<&2, C.CTerm>:
  match c:
    case CASNext{_, x, _, _, _}: x

def cas_live(c: ClassAppStep) -> List<&2, TypedArg>:
  match c:
    case CASNext{_, _, x, _, _}: x

def cas_lfn(c: ClassAppStep) -> Maybe<&2, C.CTerm>:
  match c:
    case CASNext{_, _, _, x, _}: x

def cas_larg(c: ClassAppStep) -> Maybe<&2, TypedArg>:
  match c:
    case CASNext{_, _, _, _, x}: x

def classify_apps_go(+bk: C.CBook, apps: List<&2, AppStep>, mT: Maybe<&2, C.CTerm>, +dx: U32, all_acc: List<&2, C.CTerm>, live_acc: List<&2, TypedArg>, last_fn: Maybe<&2, C.CTerm>, last_arg: Maybe<&2, TypedArg>) -> SpineArgsOut:
  match apps:
    case Nil{}:
      SpineArgsOut{C.rev_cterms(all_acc, Nil{}), rev_targs(live_acc, Nil{}), last_fn, last_arg}
    case Con{AppStep{fn_part, arg}, rest}:
      +is_t = U32.is_gt(dx, 0)
      dx2 = pick_u32(is_t, U32.sub(dx, 1), 0)
      +cs = class_one_open(bk, tele_open_maybe(bk, mT), is_t, fn_part, arg, all_acc, live_acc, last_fn, last_arg)
      classify_apps_go(bk, rest, cas_mT(cs), dx2, cas_all(cs), cas_live(cs), cas_lfn(cs), cas_larg(cs))

type SpineRes is Data:
  SpADT{}
  SpDef{k: List<&2, U32>, args: List<&2, TypedArg>, is_foreign: Bool}
  SpForeignPartial{k: List<&2, U32>, args: List<&2, TypedArg>}
  SpIntr{k: List<&2, U32>, tpl: String, all_args: List<&2, C.CTerm>, args: List<&2, TypedArg>}
  SpCloApply{fn_part: C.CTerm, arg: TypedArg}
  SpUnder{k: List<&2, U32>, n_eta: U32, rem_ty: C.CTerm, dx_rem: U32}
  SpDropErased{inner: C.CTerm}
  SpErr{msg: String}

def sp_clo_or_drop(mlast_fn: Maybe<&2, C.CTerm>, mlast_arg: Maybe<&2, TypedArg>, head: C.CTerm) -> SpineRes:
  match mlast_fn mlast_arg:
    case Some{lfn} Some{larg}:
      SpCloApply{lfn, larg}
    case _ _:
      SpDropErased{head}

def sp_intr_cmp(is_eq: Bool, is_lt: Bool, bk: C.CBook, rk: List<&2, U32>, tpl: String, +fn_n: U32, fn_ll: U32, +fn_dx: U32, fn_T: C.CTerm, +all_args: List<&2, C.CTerm>, live_args: List<&2, TypedArg>, +n_live: U32, +n_all: U32, mlast_fn: Maybe<&2, C.CTerm>, mlast_arg: Maybe<&2, TypedArg>, head: C.CTerm) -> SpineRes:
  match is_eq is_lt:
    case True{} _:
      SpIntr{rk, tpl, all_args, live_args}
    case False{} True{}:
      n_eta = pick_u32(U32.is_gt(fn_n, n_all), U32.sub(fn_n, n_all), U32.sub(fn_ll, n_live))
      dx_rem = pick_u32(U32.is_gt(fn_dx, n_all), U32.sub(fn_dx, n_all), 0)
      SpUnder{rk, n_eta, tele_fill(bk, fn_T, all_args), dx_rem}
    case False{} False{}:
      sp_clo_or_drop(mlast_fn, mlast_arg, head)

def sp_intr_fun(mf: Maybe<&2, FunInfo>, bk: C.CBook, rk: List<&2, U32>, tpl: String, all_args: List<&2, C.CTerm>, live_args: List<&2, TypedArg>, +n_live: U32, n_all: U32, mlast_fn: Maybe<&2, C.CTerm>, mlast_arg: Maybe<&2, TypedArg>, head: C.CTerm) -> SpineRes:
  match mf:
    case None{}:
      SpErr{"emit error: missing intrinsic def"}
    case Some{FunInfo{fn_n, _, +fn_ll, _, _, _, fn_T, fn_dx}}:
      sp_intr_cmp(U32.is_eq(n_live, fn_ll), U32.is_lt(n_live, fn_ll), bk, rk, tpl, fn_n, fn_ll, fn_dx, fn_T, all_args, live_args, n_live, n_all, mlast_fn, mlast_arg, head)

def sp_def_cmp(is_eq: Bool, is_gt: Bool, is_for_part: Bool, bk: C.CBook, rk: List<&2, U32>, +fn_n: U32, fn_ll: U32, is_for: Bool, +fn_dx: U32, fn_T: C.CTerm, all_args: List<&2, C.CTerm>, live_args: List<&2, TypedArg>, +n_live: U32, +n_all: U32, mlast_fn: Maybe<&2, C.CTerm>, mlast_arg: Maybe<&2, TypedArg>, head: C.CTerm) -> SpineRes:
  match is_eq is_gt is_for_part:
    case True{} _ _:
      SpDef{rk, live_args, is_for}
    case False{} True{} _:
      sp_clo_or_drop(mlast_fn, mlast_arg, head)
    case False{} False{} True{}:
      SpForeignPartial{rk, live_args}
    case False{} False{} False{}:
      n_eta = pick_u32(U32.is_gt(fn_n, n_all), U32.sub(fn_n, n_all), U32.sub(fn_ll, n_live))
      dx_rem = pick_u32(U32.is_gt(fn_dx, n_all), U32.sub(fn_dx, n_all), 0)
      SpUnder{rk, n_eta, tele_fill(bk, fn_T, all_args), dx_rem}

def sp_def_fun(mf: Maybe<&2, FunInfo>, bk: C.CBook, +rk: List<&2, U32>, all_args: List<&2, C.CTerm>, live_args: List<&2, TypedArg>, +n_live: U32, n_all: U32, mlast_fn: Maybe<&2, C.CTerm>, mlast_arg: Maybe<&2, TypedArg>, head: C.CTerm) -> SpineRes:
  match mf:
    case None{}:
      SpErr{C.flatten_rev_chunks(Con{C.bytes_to_str(name_key(rk)), Con{"a live call into the law ", Nil{}}}, SNil{})}
    case Some{FunInfo{fn_n, _, +fn_ll, +fn_ar, +is_for, _, fn_T, fn_dx}}:
      sp_def_cmp(U32.is_eq(n_live, fn_ar), U32.is_gt(n_live, fn_ar), Bool.and(is_for, U32.is_eq(n_live, fn_ll)), bk, rk, fn_n, fn_ll, is_for, fn_dx, fn_T, all_args, live_args, n_live, n_all, mlast_fn, mlast_arg, head)

def intr_fun_of_tu(bk: C.CBook, +dx: U32, T: C.CTerm, tu: TeleOut) -> Maybe<&2, FunInfo>:
  match tu:
    case TeleOut{+doms, _}:
      +dlen = len_doms(doms)
      +live = filter_live_doms_tmpl(bk, doms, dx, Nil{})
      +ll = len_doms(live)
      Some{FunInfo{dlen, live, ll, ll, False{}, None{}, T, dx}}

def intr_fun_of_tld(mt: Maybe<&2, C.CTLD>, +bk: C.CBook) -> Maybe<&2, FunInfo>:
  match mt:
    case Some{C.CDefDecl{_, dx, +T, _, _, _, _, _, _}}:
      intr_fun_of_tu(bk, dx, T, tele_unbind(bk, T))
    case _:
      None{}

def intr_fun_of(+bk: C.CBook, k: List<&2, U32>) -> Maybe<&2, FunInfo>:
  intr_fun_of_tld(C.nm_get(C.CTLD, bk_tlds(bk), k), bk)

def sp_ref_intr(mi: Maybe<&2, String>, +bk: C.CBook, +rk: List<&2, U32>, all_args: List<&2, C.CTerm>, live_args: List<&2, TypedArg>, n_live: U32, n_all: U32, mlast_fn: Maybe<&2, C.CTerm>, mlast_arg: Maybe<&2, TypedArg>, head: C.CTerm) -> SpineRes:
  match mi:
    case Some{tpl}:
      sp_intr_fun(intr_fun_of(bk, rk), bk, rk, tpl, all_args, live_args, n_live, n_all, mlast_fn, mlast_arg, head)
    case None{}:
      sp_def_fun(fun_of(bk, rk), bk, rk, all_args, live_args, n_live, n_all, mlast_fn, mlast_arg, head)

def sp_ref_tld(mt: Maybe<&2, C.CTLD>, +bk: C.CBook, +rk: List<&2, U32>, all_args: List<&2, C.CTerm>, live_args: List<&2, TypedArg>, n_live: U32, n_all: U32, mlast_fn: Maybe<&2, C.CTerm>, mlast_arg: Maybe<&2, TypedArg>, head: C.CTerm) -> SpineRes:
  match mt:
    case Some{C.CADTDecl{_, _, _, _, _}}:
      SpADT{}
    case Some{C.CDefDecl{_, _, _, _, _, _, _, _, _}}:
      sp_ref_intr(intr_of(bk, rk), bk, rk, all_args, live_args, n_live, n_all, mlast_fn, mlast_arg, head)
    case None{}:
      SpErr{C.flatten_rev_chunks(Con{C.bytes_to_str(rk), Con{"emit error: unknown ref ", Nil{}}}, SNil{})}

def analyze_spine_head(+bk: C.CBook, head: C.CTerm, all_args: List<&2, C.CTerm>, live_args: List<&2, TypedArg>, n_live: U32, n_all: U32, mlast_fn: Maybe<&2, C.CTerm>, mlast_arg: Maybe<&2, TypedArg>) -> SpineRes:
  match head:
    case C.CRef{+rk, off}:
      sp_ref_tld(C.nm_get(C.CTLD, bk_tlds(bk), rk), bk, rk, all_args, live_args, n_live, n_all, mlast_fn, mlast_arg, C.CRef{rk, off})
    case other:
      o2 : C.CTerm = other
      sp_clo_or_drop(mlast_fn, mlast_arg, o2)

def analyze_spine_finish(+bk: C.CBook, head: C.CTerm, sa: SpineArgsOut) -> SpineRes:
  match sa:
    case SpineArgsOut{+all_args, +live_args, mlast_fn, mlast_arg}:
      analyze_spine_head(bk, head, all_args, live_args, len_targs(live_args), C.len_cterms(all_args), mlast_fn, mlast_arg)

def tld_tmpl_x(mt: Maybe<&2, C.CTLD>) -> U32:
  match mt:
    case Some{C.CDefDecl{_, dx, _, _, _, _, _, _, _}}: dx
    case _: 0

def head_tmpl_x(bk: C.CBook, head: C.CTerm) -> U32:
  match head:
    case C.CRef{rk, _}: tld_tmpl_x(C.nm_get(C.CTLD, bk_tlds(bk), rk))
    case _: 0

def analyze_spine_uw(+bk: C.CBook, ty_env: C.IntTrie<C.CTerm>, uw: UnwindOut) -> SpineRes:
  match uw:
    case UnwindOut{+head, apps}:
      mT = infer_ty(bk, ty_env, head)
      dx = head_tmpl_x(bk, head)
      analyze_spine_finish(bk, head, classify_apps_go(bk, apps, mT, dx, Nil{}, Nil{}, None{}, None{}))

def analyze_spine(bk: C.CBook, ty_env: C.IntTrie<C.CTerm>, tm: C.CTerm) -> SpineRes:
  analyze_spine_uw(bk, ty_env, unwind_apps_loop(10000n, tm, Nil{}))

type EtaFrame is Data:
  EtaFrame{id: U32, q: A.Quan, mT: Maybe<&2, C.CTerm>}

def wrap_eta_one(mT: Maybe<&2, C.CTerm>, lam: C.CTerm) -> C.CTerm:
  match mT:
    case Some{T}: C.CAnn{lam, T}
    case None{}: lam

def wrap_eta_rev(fs: List<&2, EtaFrame>, body: C.CTerm) -> C.CTerm:
  match fs:
    case Nil{}:
      body
    case Con{EtaFrame{id, q, mT}, rest}:
      wrap_eta_rev(rest, wrap_eta_one(mT, C.CLam{C.str_to_bytes("x"), id, q, body}))

type EtaSt is Data:
  EtaCont{t: C.CTerm, T: C.CTerm, n: U32, dx: U32, frs: U32, acc: List<&2, EtaFrame>}
  EtaDone{res: C.CTerm}

def pick_quan(cond: Bool, a: A.Quan, b: A.Quan) -> A.Quan:
  match cond:
    case True{}: a
    case False{}: b

def eta_open_with_v(bk: C.CBook, mo: Maybe<&2, CAllParts>, t: C.CTerm, T: C.CTerm, n: U32, +dx: U32, frs: U32, id: U32, +v: C.CTerm, acc: List<&2, EtaFrame>) -> EtaSt:
  match mo:
    case Some{CAllParts{q, ak, +bi, +tyA, +B}}:
      +is_t = U32.is_gt(dx, 0)
      dx2 = pick_u32(is_t, U32.sub(dx, 1), 0)
      +q2 = pick_quan(dom_is_live_at(bk, is_t, q, tyA), A.QLone{}, A.QNone{})
      annT : C.CTerm = C.CAll{q2, ak, bi, tyA, B}
      EtaCont{C.CApp{t, v}, subst_one(B, bi, v), U32.sub(n, 1), dx2, U32.add(frs, 1), Con{EtaFrame{id, q2, Some{annT}}, acc}}
    case None{}:
      dx2 = pick_u32(U32.is_gt(dx, 0), U32.sub(dx, 1), 0)
      EtaCont{C.CApp{t, v}, T, U32.sub(n, 1), dx2, U32.add(frs, 1), Con{EtaFrame{id, A.QLone{}, None{}}, acc}}

def eta_open_step(bk: C.CBook, mo: Maybe<&2, CAllParts>, t: C.CTerm, T: C.CTerm, n: U32, dx: U32, +frs: U32, acc: List<&2, EtaFrame>) -> EtaSt:
  +id = U32.add(80000000, frs)
  eta_open_with_v(bk, mo, t, T, n, dx, frs, id, C.CVar{C.str_to_bytes("x"), id, False{}, None{}}, acc)

def eta_check_z(is_z: Bool, +bk: C.CBook, t: C.CTerm, +T: C.CTerm, n: U32, dx: U32, frs: U32, acc: List<&2, EtaFrame>) -> EtaSt:
  match is_z:
    case True{}:
      EtaDone{wrap_eta_rev(acc, t)}
    case False{}:
      eta_open_step(bk, tele_open(bk, T), t, T, n, dx, frs, acc)

def term_eta_loop(fuel: Nat, +bk: C.CBook, st: EtaSt) -> C.CTerm:
  match fuel st:
    case 0n EtaCont{t, _, _, _, _, acc}:
      wrap_eta_rev(acc, t)
    case 0n EtaDone{res}:
      res
    case 1n+f EtaDone{res}:
      res
    case 1n+f EtaCont{t, T, +n, dx, frs, acc}:
      term_eta_loop(f, bk, eta_check_z(U32.is_eq(n, 0), bk, t, T, n, dx, frs, acc))

def term_eta(bk: C.CBook, t: C.CTerm, T: C.CTerm, n: U32, dx: U32, frs: U32) -> C.CTerm:
  term_eta_loop(1000n, bk, EtaCont{t, T, n, dx, frs, Nil{}})

# ---- Tail-Call Graph & SCC (loop_of) ----

def name_list_has_step(rest: List<&2, List<&2, U32>>, eq: Bool, +target: List<&2, U32>) -> Bool:
  match rest eq:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{x2, r2} False{}:
      name_list_has_step(r2, C.u32_list_eq(x2, target), target)

def name_list_has(xs: List<&2, List<&2, U32>>, +target: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      name_list_has_step(rest, C.u32_list_eq(x, target), target)

def name_list_idx_step(rest: List<&2, List<&2, U32>>, eq: Bool, idx: U32, +target: List<&2, U32>) -> Maybe<&2, U32>:
  match rest eq:
    case _ True{}:
      Some{idx}
    case Nil{} False{}:
      None{}
    case Con{x2, r2} False{}:
      name_list_idx_step(r2, C.u32_list_eq(x2, target), U32.add(idx, 1), target)

def name_list_index(xs: List<&2, List<&2, U32>>, +target: List<&2, U32>) -> Maybe<&2, U32>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, rest}:
      name_list_idx_step(rest, C.u32_list_eq(x, target), 0, target)

def push_unique_name(has: Bool, x: List<&2, U32>, xs: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match has:
    case True{}:
      xs
    case False{}:
      Con{x, xs}

def map_add_edge_got(mg: Maybe<&2, List<&2, List<&2, U32>>>, m: C.NameMap<List<&2, List<&2, U32>>>, from: List<&2, U32>, +to: List<&2, U32>) -> C.NameMap<List<&2, List<&2, U32>>>:
  match mg:
    case None{}:
      C.nm_set(List<&2, List<&2, U32>>, m, from, Con{to, Nil{}})
    case Some{+xs}:
      C.nm_set(List<&2, List<&2, U32>>, m, from, push_unique_name(name_list_has(xs, to), to, xs))

def map_add_edge(+m: C.NameMap<List<&2, List<&2, U32>>>, +from: List<&2, U32>, to: List<&2, U32>) -> C.NameMap<List<&2, List<&2, U32>>>:
  map_add_edge_got(C.nm_get(List<&2, List<&2, U32>>, m, from), m, from, to)

type TailScanItem is Data:
  TSTerm{t: C.CTerm, left: U32}

type TSRes is Data:
  TSRes{stk: List<&2, TailScanItem>, acc: List<&2, List<&2, U32>>}

def ts_lam_step(gt0: Bool, b: C.CTerm, left: U32, rest: List<&2, TailScanItem>, acc: List<&2, List<&2, U32>>) -> TSRes:
  match gt0:
    case True{}:
      TSRes{Con{TSTerm{b, U32.sub(left, 1)}, rest}, acc}
    case False{}:
      TSRes{rest, acc}

def ts_leaf_spine(sp: SpineRes, rest: List<&2, TailScanItem>, +acc: List<&2, List<&2, U32>>) -> TSRes:
  match sp:
    case SpDef{+k, _, False{}}:
      TSRes{rest, push_unique_name(name_list_has(acc, k), k, acc)}
    case _:
      TSRes{rest, acc}

def ts_leaf_step(is_z: Bool, bk: C.CBook, t: C.CTerm, rest: List<&2, TailScanItem>, acc: List<&2, List<&2, U32>>) -> TSRes:
  match is_z:
    case False{}:
      TSRes{rest, acc}
    case True{}:
      ts_leaf_spine(analyze_spine(bk, C.ITEmp{}, t), rest, acc)

def ts_step_term(bk: C.CBook, s: C.CTerm, +left: U32, rest: List<&2, TailScanItem>, acc: List<&2, List<&2, U32>>) -> TSRes:
  match s:
    case C.CLam{_, _, _, b}:
      ts_lam_step(U32.is_gt(left, 0), b, left, rest, acc)
    case C.CLet{_, _, _, _, b}:
      TSRes{Con{TSTerm{b, left}, rest}, acc}
    case C.CMat{ck, h, m}:
      +cn = ctr_arity_of(C.nm_get(C.CCtrInfo, bk_ctrs(bk), ck))
      l2 = pick_u32(U32.is_gt(left, 0), U32.add(U32.sub(left, 1), cn), cn)
      TSRes{Con{TSTerm{h, l2}, Con{TSTerm{m, left}, rest}}, acc}
    case C.CEfq{}:
      TSRes{rest, acc}
    case other:
      o2 : C.CTerm = other
      ts_leaf_step(U32.is_eq(left, 0), bk, o2, rest, acc)

def ts_stk(r: TSRes) -> List<&2, TailScanItem>:
  match r:
    case TSRes{s, _}: s

def ts_acc(r: TSRes) -> List<&2, List<&2, U32>>:
  match r:
    case TSRes{_, a}: a

def scan_tails_loop(fuel: Nat, +bk: C.CBook, stk: List<&2, TailScanItem>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match fuel stk:
    case 0n _:
      acc
    case 1n+f Nil{}:
      acc
    case 1n+f Con{TSTerm{t, left}, rest}:
      +r = ts_step_term(bk, strip_ann_rwt(t), left, rest, acc)
      scan_tails_loop(f, bk, ts_stk(r), ts_acc(r))

def def_direct_tails_fun(mf: Maybe<&2, FunInfo>, bk: C.CBook) -> List<&2, List<&2, U32>>:
  match mf:
    case Some{FunInfo{n, _, _, _, False{}, Some{v}, _, _}}:
      scan_tails_loop(100000n, bk, Con{TSTerm{v, n}, Nil{}}, Nil{})
    case _:
      Nil{}

def def_direct_tails(+bk: C.CBook, k: List<&2, U32>) -> List<&2, List<&2, U32>>:
  def_direct_tails_fun(fun_of(bk, k), bk)

type TGBuild is Data:
  TGBuild{fwd: C.NameMap<List<&2, List<&2, U32>>>, rev: C.NameMap<List<&2, List<&2, U32>>>}

type TGState is Data:
  TGState{q: List<&2, List<&2, U32>>, seen: C.NameMap<U32>, fwd: C.NameMap<List<&2, List<&2, U32>>>, rev: C.NameMap<List<&2, List<&2, U32>>>}

def add_rev_edges_go(dsts: List<&2, List<&2, U32>>, +src: List<&2, U32>, rev: C.NameMap<List<&2, List<&2, U32>>>) -> C.NameMap<List<&2, List<&2, U32>>>:
  match dsts:
    case Nil{}:
      rev
    case Con{d, rest}:
      add_rev_edges_go(rest, src, map_add_edge(rev, d, src))

def add_rev_edges(rev: C.NameMap<List<&2, List<&2, U32>>>, src: List<&2, U32>, dsts: List<&2, List<&2, U32>>) -> C.NameMap<List<&2, List<&2, U32>>>:
  add_rev_edges_go(dsts, src, rev)

def tg_visit_if(seen_u: Bool, bk: C.CBook, +u: List<&2, U32>, rest: List<&2, List<&2, U32>>, seen: C.NameMap<U32>, fwd: C.NameMap<List<&2, List<&2, U32>>>, rev: C.NameMap<List<&2, List<&2, U32>>>) -> TGState:
  match seen_u:
    case True{}:
      TGState{rest, seen, fwd, rev}
    case False{}:
      +ts = def_direct_tails(bk, u)
      q2 = C.rev_names(C.rev_names(ts, Nil{}), rest)
      TGState{q2, C.nm_set(U32, seen, u, 1), C.nm_set(List<&2, List<&2, U32>>, fwd, u, ts), add_rev_edges(rev, u, ts)}

def build_tail_graph_loop(fuel: Nat, +bk: C.CBook, st: TGState) -> TGBuild:
  match fuel st:
    case 0n TGState{_, _, fwd, rev}:
      TGBuild{fwd, rev}
    case 1n+f TGState{Nil{}, _, fwd, rev}:
      TGBuild{fwd, rev}
    case 1n+f TGState{Con{+u, rest}, +seen, fwd, rev}:
      build_tail_graph_loop(f, bk, tg_visit_if(C.nm_has(U32, seen, u), bk, u, rest, seen, fwd, rev))

type DFSState is Data:
  DFSState{stk: List<&2, List<&2, U32>>, seen: C.NameMap<U32>, acc: List<&2, List<&2, U32>>}

def adj_get_opt(m: Maybe<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, U32>>:
  match m:
    case Some{xs}: xs
    case None{}: Nil{}

def adj_get(adj: C.NameMap<List<&2, List<&2, U32>>>, u: List<&2, U32>) -> List<&2, List<&2, U32>>:
  adj_get_opt(C.nm_get(List<&2, List<&2, U32>>, adj, u))

def dfs_visit_if(seen_u: Bool, adj: C.NameMap<List<&2, List<&2, U32>>>, +u: List<&2, U32>, rest: List<&2, List<&2, U32>>, seen: C.NameMap<U32>, acc: List<&2, List<&2, U32>>) -> DFSState:
  match seen_u:
    case True{}:
      DFSState{rest, seen, acc}
    case False{}:
      ns = adj_get(adj, u)
      DFSState{C.rev_names(C.rev_names(ns, Nil{}), rest), C.nm_set(U32, seen, u, 1), Con{u, acc}}

def dfs_reach_loop(fuel: Nat, +adj: C.NameMap<List<&2, List<&2, U32>>>, st: DFSState) -> List<&2, List<&2, U32>>:
  match fuel st:
    case 0n DFSState{_, _, acc}:
      acc
    case 1n+f DFSState{Nil{}, _, acc}:
      acc
    case 1n+f DFSState{Con{+u, rest}, +seen, acc}:
      dfs_reach_loop(f, adj, dfs_visit_if(C.nm_has(U32, seen, u), adj, u, rest, seen, acc))

def intersect_push(has: Bool, x: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match has:
    case True{}: Con{x, acc}
    case False{}: acc

def intersect_names(xs: List<&2, List<&2, U32>>, +ys: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      acc
    case Con{+x, rest}:
      intersect_names(rest, ys, intersect_push(name_list_has(ys, x), x, acc))

def loop_self_if(has_self: Bool, only: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match has_self:
    case True{}: Con{only, Nil{}}
    case False{}: Nil{}

def loop_from_scc(scc: List<&2, List<&2, U32>>, fwd: C.NameMap<List<&2, List<&2, U32>>>) -> List<&2, List<&2, U32>>:
  match scc:
    case Con{a, Con{b, rest}}:
      Con{a, Con{b, rest}}
    case Con{+only, Nil{}}:
      loop_self_if(name_list_has(adj_get(fwd, only), only), only)
    case Nil{}:
      Nil{}

def loop_of_tg(tg: TGBuild, +k: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match tg:
    case TGBuild{+fwd, rev}:
      r_fwd = dfs_reach_loop(10000n, fwd, DFSState{Con{k, Nil{}}, C.nm_emp(U32), Nil{}})
      r_rev = dfs_reach_loop(10000n, rev, DFSState{Con{k, Nil{}}, C.nm_emp(U32), Nil{}})
      loop_from_scc(intersect_names(r_fwd, r_rev, Nil{}), fwd)

def loop_of(bk: C.CBook, +k: List<&2, U32>) -> List<&2, List<&2, U32>>:
  tg0 : TGState = TGState{Con{k, Nil{}}, C.nm_emp(U32), C.nm_emp(List<&2, List<&2, U32>>), C.nm_emp(List<&2, List<&2, U32>>)}
  loop_of_tg(build_tail_graph_loop(10000n, bk, tg0), k)

# ---- Match Helpers (mat_arms, mat_lits for U32/F32) ----

type MatArm is Data:
  MatArm{ck: List<&2, U32>, h: C.CTerm}

type MatArmsOut is Data:
  MatArmsOut{arms: List<&2, MatArm>, end: C.CTerm}

def rev_mat_arms(xs: List<&2, MatArm>, acc: List<&2, MatArm>) -> List<&2, MatArm>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_mat_arms(rest, Con{x, acc})

def len_mat_arms_go(xs: List<&2, MatArm>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_mat_arms_go(rest, U32.add(acc, 1))

type MASt is Data:
  MACont{t: C.CTerm, acc: List<&2, MatArm>}
  MADone{out: MatArmsOut}

def ma_step_term(s: C.CTerm, acc: List<&2, MatArm>) -> MASt:
  match s:
    case C.CMat{ck, h, m}:
      MACont{m, Con{MatArm{ck, h}, acc}}
    case other:
      o2 : C.CTerm = other
      MADone{MatArmsOut{rev_mat_arms(acc, Nil{}), o2}}

def mat_arms_loop(fuel: Nat, st: MASt) -> MatArmsOut:
  match fuel st:
    case 0n MACont{t, acc}:
      MatArmsOut{rev_mat_arms(acc, Nil{}), t}
    case 0n MADone{out}:
      out
    case 1n+f MADone{out}:
      out
    case 1n+f MACont{t, acc}:
      mat_arms_loop(f, ma_step_term(strip_ann_rwt(t), acc))

def mat_arms(t: C.CTerm) -> MatArmsOut:
  mat_arms_loop(10000n, MACont{t, Nil{}})

type LitRow is Data:
  LitRow{arm: C.CTerm, bits: U32, val: U32, flds: U32}

def rev_lit_rows(xs: List<&2, LitRow>, acc: List<&2, LitRow>) -> List<&2, LitRow>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_lit_rows(rest, Con{x, acc})

def quan_eq(a: A.Quan, b: A.Quan) -> Bool:
  match a b:
    case A.QNone{} A.QNone{}: True{}
    case A.QLone{} A.QLone{}: True{}
    case A.QMany{} A.QMany{}: True{}
    case _ _: False{}

def beta_apply1_stripped(s: C.CTerm, a: C.CTerm) -> C.CTerm:
  match s:
    case C.CLam{_, i, _, body}:
      subst_one(body, i, a)
    case other:
      o2 : C.CTerm = other
      C.CApp{o2, a}

def beta_apply1(f: C.CTerm, a: C.CTerm) -> C.CTerm:
  beta_apply1_stripped(strip_ann_rwt(f), a)

def beta_apply2(f: C.CTerm, a: C.CTerm, b: C.CTerm) -> C.CTerm:
  beta_apply1(beta_apply1(f, a), b)

type TSPair is Data:
  TSPair{a: C.CTerm, b: C.CTerm}

type TSSt is Data:
  TSCont{stk: List<&2, TSPair>, d: U32}
  TSDone{eq: Bool}

def ts_zip_terms(xs: List<&2, C.CTerm>, ys: List<&2, C.CTerm>, acc: List<&2, TSPair>, d: U32) -> TSSt:
  match xs ys:
    case Nil{} Nil{}:
      TSCont{acc, d}
    case Con{x, xr} Con{y, yr}:
      ts_zip_terms(xr, yr, Con{TSPair{x, y}, acc}, d)
    case _ _:
      TSDone{False{}}

def ts_check_bool(ok: Bool, next: TSSt) -> TSSt:
  match ok:
    case True{}: next
    case False{}: TSDone{False{}}

type LetRen is Data:
  LetRen{ok: Bool, fa: C.CTerm, fb: C.CTerm, d: U32}

def ts_ren_let_ids(idsa: List<&2, U32>, idsb: List<&2, U32>, fa: C.CTerm, fb: C.CTerm, +d: U32) -> LetRen:
  match idsa idsb:
    case Nil{} Nil{}:
      LetRen{True{}, fa, fb, d}
    case Con{ia, ira} Con{ib, irb}:
      +v : C.CTerm = C.CVar{C.str_to_bytes("v"), d, False{}, None{}}
      ts_ren_let_ids(ira, irb, subst_one(fa, ia, v), subst_one(fb, ib, v), U32.add(d, 1))
    case _ _:
      LetRen{False{}, fa, fb, d}

def ts_let_finish(lr: LetRen, vsa: List<&2, C.CTerm>, vsb: List<&2, C.CTerm>, rest: List<&2, TSPair>) -> TSSt:
  match lr:
    case LetRen{False{}, _, _, _}:
      TSDone{False{}}
    case LetRen{True{}, fa2, fb2, d2}:
      ts_zip_terms(vsa, vsb, Con{TSPair{fa2, fb2}, rest}, d2)

def ts_step_pair(sa: C.CTerm, sb: C.CTerm, rest: List<&2, TSPair>, +d: U32) -> TSSt:
  match sa sb:
    case C.CVar{_, ia, _, _} C.CVar{_, ib, _, _}:
      ts_check_bool(U32.is_eq(ia, ib), TSCont{rest, d})
    case C.CRef{ka, _} C.CRef{kb, _}:
      ts_check_bool(C.u32_list_eq(ka, kb), TSCont{rest, d})
    case C.CLam{+ka, ia, qa, fa} C.CLam{_, ib, qb, fb}:
      +v : C.CTerm = C.CVar{ka, d, False{}, None{}}
      ts_check_bool(quan_eq(qa, qb), TSCont{Con{TSPair{subst_one(fa, ia, v), subst_one(fb, ib, v)}, rest}, U32.add(d, 1)})
    case C.CApp{fa, xa} C.CApp{fb, xb}:
      TSCont{Con{TSPair{fa, fb}, Con{TSPair{xa, xb}, rest}}, d}
    case C.CCtr{ka, xsa} C.CCtr{kb, xsb}:
      ts_check_bool(C.u32_list_eq(ka, kb), ts_zip_terms(xsa, xsb, rest, d))
    case C.CMat{ka, ha, ma} C.CMat{kb, hb, mb}:
      ts_check_bool(C.u32_list_eq(ka, kb), TSCont{Con{TSPair{ha, hb}, Con{TSPair{ma, mb}, rest}}, d})
    case C.CEfq{} C.CEfq{}:
      TSCont{rest, d}
    case C.CRfl{} C.CRfl{}:
      TSCont{rest, d}
    case C.CLitNat{va} C.CLitNat{vb}:
      ts_check_bool(U32.is_eq(va, vb), TSCont{rest, d})
    case C.CLitU32{va} C.CLitU32{vb}:
      ts_check_bool(U32.is_eq(va, vb), TSCont{rest, d})
    case C.CLitF32{va} C.CLitF32{vb}:
      ts_check_bool(U32.is_eq(va, vb), TSCont{rest, d})
    case C.CLitStr{va} C.CLitStr{vb}:
      ts_check_bool(C.u32_list_eq(va, vb), TSCont{rest, d})
    case C.CLet{_, idsa, _, vsa, fa} C.CLet{_, idsb, _, vsb, fb}:
      ts_let_finish(ts_ren_let_ids(idsa, idsb, fa, fb, d), vsa, vsb, rest)
    case _ _:
      TSDone{False{}}

def term_same_loop(fuel: Nat, st: TSSt) -> Bool:
  match fuel st:
    case 0n _:
      False{}
    case 1n+f TSDone{eq}:
      eq
    case 1n+f TSCont{Nil{}, _}:
      True{}
    case 1n+f TSCont{Con{TSPair{a, b}, rest}, d}:
      term_same_loop(f, ts_step_pair(strip_ann_rwt(a), strip_ann_rwt(b), rest, d))

def term_same(a: C.CTerm, b: C.CTerm) -> Bool:
  term_same_loop(200000n, TSCont{Con{TSPair{a, b}, Nil{}}, 91000000})

type LitCov is Data:
  LitCov{end: C.CTerm, is_h: Bool, pref: List<&2, Bool>}

def bool_ctr_term(is_t: Bool) -> C.CTerm:
  match is_t:
    case True{}: C.CCtr{C.str_to_bytes("True"), Nil{}}
    case False{}: C.CCtr{C.str_to_bytes("False"), Nil{}}

def cov_wrap_bits(pref: List<&2, Bool>, w: C.CTerm) -> C.CTerm:
  match pref:
    case Nil{}:
      w
    case Con{b, rest}:
      cov_wrap_bits(rest, C.CCtr{C.str_to_bytes("WCon"), Con{bool_ctr_term(b), Con{w, Nil{}}}})

def apply_w_end(is_h: Bool, end: C.CTerm, w: C.CTerm) -> C.CTerm:
  match is_h:
    case False{}:
      beta_apply1(end, w)
    case True{}:
      match w:
        case C.CCtr{_, Con{hd, Con{tl, _}}}:
          beta_apply2(end, hd, tl)
        case other:
          o2 : C.CTerm = other
          beta_apply1(end, o2)

def eval_cov(c: LitCov, w: C.CTerm) -> C.CTerm:
  match c:
    case LitCov{end, is_h, pref}:
      apply_w_end(is_h, end, cov_wrap_bits(pref, w))

def cov_push(mc: Maybe<&2, LitCov>, is_t: Bool) -> Maybe<&2, LitCov>:
  match mc:
    case None{}: None{}
    case Some{LitCov{end, is_h, pref}}: Some{LitCov{end, is_h, Con{is_t, pref}}}

def ml_check_own(lt2: Bool, mcov: Maybe<&2, LitCov>, end: C.CTerm, is_h: Bool) -> Bool:
  match lt2 mcov:
    case False{} _:
      False{}
    case True{} None{}:
      True{}
    case True{} Some{c}:
      pb : C.CTerm = C.CVar{C.str_to_bytes("_pb"), 90000001, False{}, None{}}
      pt : C.CTerm = C.CVar{C.str_to_bytes("_pt"), 90000002, False{}, None{}}
      +w : C.CTerm = C.CCtr{C.str_to_bytes("WCon"), Con{pb, Con{pt, Nil{}}}}
      Bool.not(term_same(eval_cov(c, w), apply_w_end(is_h, end, w)))

def pick_cov(own: Bool, end: C.CTerm, is_h: Bool, mcov: Maybe<&2, LitCov>) -> Maybe<&2, LitCov>:
  match own:
    case True{}: Some{LitCov{end, is_h, Nil{}}}
    case False{}: mcov

type LitWalkItem is Data:
  LWNode{t: C.CTerm, bits: U32, val: U32, cov: Maybe<&2, LitCov>}
  LWEmit{row: LitRow}

def push_bool_arms(arms: List<&2, MatArm>, +bits: U32, +val: U32, +sub: Maybe<&2, LitCov>, stk: List<&2, LitWalkItem>) -> List<&2, LitWalkItem>:
  match arms:
    case Nil{}:
      stk
    case Con{MatArm{ck, a}, rest}:
      +is_t = bs_eq_str(ck, "True")
      v2 = pick_u32(is_t, U32.add(val, U32.shln(1, U32.to_nat(bits))), val)
      push_bool_arms(rest, bits, val, sub, Con{LWNode{a, U32.add(bits, 1), v2, cov_push(sub, is_t)}, stk})

type MLStep is Data:
  MLStep{stk: List<&2, LitWalkItem>, acc: List<&2, LitRow>}

def ml_push_default_stk(own: Bool, row: LitRow, stk: List<&2, LitWalkItem>) -> List<&2, LitWalkItem>:
  match own:
    case True{}: Con{LWEmit{row}, stk}
    case False{}: stk

def ml_inner_arms(ma: MatArmsOut, +is_h: Bool, +bits: U32, +val: U32, +cov: Maybe<&2, LitCov>, rest: List<&2, LitWalkItem>, acc: List<&2, LitRow>) -> MLStep:
  match ma:
    case MatArmsOut{+barms, +bend}:
      n_b = len_mat_arms_go(barms, 0)
      +own = ml_check_own(U32.is_lt(n_b, 2), cov, bend, is_h)
      sub = pick_cov(own, bend, is_h, cov)
      flds = pick_u32(is_h, 2, 1)
      stk1 = ml_push_default_stk(own, LitRow{bend, bits, val, flds}, rest)
      MLStep{push_bool_arms(barms, bits, val, sub, stk1), acc}

def ml_wcon_step(is32: Bool, h: C.CTerm, bits: U32, val: U32, cov: Maybe<&2, LitCov>, rest: List<&2, LitWalkItem>, acc: List<&2, LitRow>) -> MLStep:
  match is32:
    case True{}:
      MLStep{rest, Con{LitRow{h, 32, val, 0}, acc}}
    case False{}:
      ml_inner_arms(mat_arms(h), True{}, bits, val, cov, rest, acc)

def ml_outer_arms(ma: MatArmsOut, +bits: U32, val: U32, cov: Maybe<&2, LitCov>, rest: List<&2, LitWalkItem>, acc: List<&2, LitRow>) -> MLStep:
  match ma:
    case MatArmsOut{Con{MatArm{_, h}, _}, _}:
      ml_wcon_step(U32.is_eq(bits, 32), h, bits, val, cov, rest, acc)
    case MatArmsOut{Nil{}, end}:
      ml_inner_arms(MatArmsOut{Nil{}, end}, False{}, bits, val, cov, rest, acc)

def ml_stk(s: MLStep) -> List<&2, LitWalkItem>:
  match s:
    case MLStep{x, _}: x

def ml_acc(s: MLStep) -> List<&2, LitRow>:
  match s:
    case MLStep{_, x}: x

def mat_lits_loop(fuel: Nat, stk: List<&2, LitWalkItem>, acc: List<&2, LitRow>) -> List<&2, LitRow>:
  match fuel stk:
    case 0n _:
      rev_lit_rows(acc, Nil{})
    case 1n+f Nil{}:
      rev_lit_rows(acc, Nil{})
    case 1n+f Con{LWEmit{row}, rest}:
      mat_lits_loop(f, rest, Con{row, acc})
    case 1n+f Con{LWNode{t, bits, val, cov}, rest}:
      +s = ml_outer_arms(mat_arms(t), bits, val, cov, rest, acc)
      mat_lits_loop(f, ml_stk(s), ml_acc(s))

def mat_lits_from(ma: MatArmsOut) -> List<&2, LitRow>:
  match ma:
    case MatArmsOut{Con{MatArm{_, h0}, _}, _}:
      mat_lits_loop(500000n, Con{LWNode{h0, 0, 0, None{}}, Nil{}}, Nil{})
    case _:
      Nil{}

def mat_lits(x: C.CTerm) -> List<&2, LitRow>:
  mat_lits_from(mat_arms(x))

def lits_cond_if(is_ge32: Bool, is_z: Bool, bits_expr: String, bits: U32, val: U32) -> String:
  match is_ge32 is_z:
    case True{} _:
      C.flatten_rev_chunks(Con{C.u32_show(val), Con{" === ", Con{bits_expr, Nil{}}}}, SNil{})
    case False{} True{}:
      "true"
    case False{} False{}:
      mask = U32.sub(U32.shln(1, U32.to_nat(bits)), 1)
      C.flatten_rev_chunks(Con{C.u32_show(val), Con{") >>> 0) === ", Con{C.u32_show(mask), Con{" & ", Con{bits_expr, Con{"((", Nil{}}}}}}}, SNil{})

def lits_cond(bits_expr: String, +bits: U32, val: U32) -> String:
  lits_cond_if(U32.is_ge(bits, 32), U32.is_eq(bits, 0), bits_expr, bits, val)

def wd_expr_go(d: Nat, acc: List<&2, String>) -> String:
  match d:
    case 0n:
      C.flatten_rev_chunks(acc, SNil{})
    case 1n+f:
      wd_expr_go(f, Con{"[\"tail\"]", acc})

def wd_expr(bits_expr: String, bits: U32) -> String:
  wd_expr_go(U32.to_nat(bits), Con{")", Con{bits_expr, Con{"u32_to_word(", Nil{}}}})

# ---- Unified Fuel-Indexed CEK JS Emitter ----

type EffReq is Data:
  EffReq{path: List<&2, U32>, ns: List<&2, U32>}

type JSGlobal is Data:
  JSGlobal{
    bk: C.CBook,
    idg: IdGen,
    fresh: U32,
    cur_def: List<&2, U32>,
    queued: C.NameMap<U32>,
    work: List<&2, List<&2, U32>>,
    entries: C.NameMap<U32>,
    entry_list: List<&2, List<&2, U32>>,
    tails: C.NameMap<List<&2, List<&2, U32>>>,
    eff_seen: C.NameMap<U32>,
    effs: List<&2, EffReq>,
    clos: List<&2, String>
  }

def g_book(g: JSGlobal) -> C.CBook:
  match g:
    case JSGlobal{b, _, _, _, _, _, _, _, _, _, _, _}:
      b

def g_add_def_if(has: Bool, g: JSGlobal, +k: List<&2, U32>) -> JSGlobal:
  match has:
    case True{}:
      g
    case False{}:
      match g:
        case JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, cl}:
          JSGlobal{bk, idg, fr, cd, C.nm_set(U32, qd, k, 1), Con{k, wk}, ent, el, tls, es, ef, cl}

def g_add_def(g: JSGlobal, +k: List<&2, U32>) -> JSGlobal:
  match g:
    case JSGlobal{bk, idg, fr, cd, +qd, wk, ent, el, tls, es, ef, cl}:
      g_add_def_if(C.nm_has(U32, qd, k), JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, cl}, k)

def g_add_entry_if(has: Bool, g: JSGlobal, +k: List<&2, U32>) -> JSGlobal:
  match has:
    case True{}:
      g
    case False{}:
      match g:
        case JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, cl}:
          JSGlobal{bk, idg, fr, cd, qd, wk, C.nm_set(U32, ent, k, 1), Con{k, el}, tls, es, ef, cl}

def g_add_entry(g: JSGlobal, +k: List<&2, U32>) -> JSGlobal:
  match g:
    case JSGlobal{bk, idg, fr, cd, qd, wk, +ent, el, tls, es, ef, cl}:
      g_add_entry_if(C.nm_has(U32, ent, k), JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, cl}, k)

def g_add_tail(g: JSGlobal, callee: List<&2, U32>) -> JSGlobal:
  match g:
    case JSGlobal{bk, idg, fr, +cd, qd, wk, ent, el, tls, es, ef, cl}:
      JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, map_add_edge(tls, cd, callee), es, ef, cl}

def g_add_eff_if(has: Bool, g: JSGlobal, +path: List<&2, U32>, ns: List<&2, U32>) -> JSGlobal:
  match has:
    case True{}:
      g
    case False{}:
      match g:
        case JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, cl}:
          JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, C.nm_set(U32, es, path, 1), Con{EffReq{path, ns}, ef}, cl}

def g_add_eff(g: JSGlobal, +path: List<&2, U32>, ns: List<&2, U32>) -> JSGlobal:
  match g:
    case JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, +es, ef, cl}:
      g_add_eff_if(C.nm_has(U32, es, path), JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, cl}, path, ns)

def g_add_clo(g: JSGlobal, def_str: String) -> JSGlobal:
  match g:
    case JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, cl}:
      JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, Con{def_str, cl}}

def g_set_cur_def(g: JSGlobal, k: List<&2, U32>) -> JSGlobal:
  match g:
    case JSGlobal{bk, idg, fr, _, qd, wk, ent, el, tls, es, ef, cl}:
      JSGlobal{bk, idg, fr, k, qd, wk, ent, el, tls, es, ef, cl}

type LocalPick is Data:
  LocalPick{g: JSGlobal, name: String}

def g_fresh_local(g: JSGlobal, k: List<&2, U32>) -> LocalPick:
  match g:
    case JSGlobal{bk, idg, +fr, cd, qd, wk, ent, el, tls, es, ef, cl}:
      base = strip_leading_us(name_clean(k))
      nm = C.flatten_rev_chunks(Con{C.u32_show(fr), Con{"_", Con{C.bytes_to_str(base), Con{"_", Nil{}}}}}, SNil{})
      LocalPick{JSGlobal{bk, idg, U32.add(fr, 1), cd, qd, wk, ent, el, tls, es, ef, cl}, nm}

type GIdPick is Data:
  GIdPick{g: JSGlobal, id: String}

def lp_g(x: LocalPick) -> JSGlobal:
  match x:
    case LocalPick{g, _}: g

def lp_nm(x: LocalPick) -> String:
  match x:
    case LocalPick{_, nm}: nm

def idp_gen(x: IdPickOut) -> IdGen:
  match x:
    case IdPickOut{gen, _}: gen

def idp_id(x: IdPickOut) -> String:
  match x:
    case IdPickOut{_, id}: id

def gid_g(x: GIdPick) -> JSGlobal:
  match x:
    case GIdPick{g, _}: g

def gid_id(x: GIdPick) -> String:
  match x:
    case GIdPick{_, id}: id

def g_name_id(g: JSGlobal, pre: List<&2, U32>, k: List<&2, U32>) -> GIdPick:
  match g:
    case JSGlobal{bk, idg, fr, cd, qd, wk, ent, el, tls, es, ef, cl}:
      +r = name_id(idg, pre, k)
      GIdPick{JSGlobal{bk, idp_gen(r), fr, cd, qd, wk, ent, el, tls, es, ef, cl}, idp_id(r)}

def g_fresh_clo(g: JSGlobal) -> GIdPick:
  match g:
    case JSGlobal{bk, idg, +fr, cd, qd, wk, ent, el, tls, es, ef, cl}:
      k = C.str_to_bytes(C.flatten_rev_chunks(Con{C.u32_show(fr), Con{"c_", Nil{}}}, SNil{}))
      +r = name_id(idg, C.str_to_bytes("$"), k)
      GIdPick{JSGlobal{bk, idp_gen(r), U32.add(fr, 1), cd, qd, wk, ent, el, tls, es, ef, cl}, idp_id(r)}

def all_js_id_chars(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{c, rest}:
      +u = Char.to_u32(c)
      Bool.and(Bool.or(is_ident_byte(u), U32.is_eq(u, 36)), all_js_id_chars(rest))

def is_simple_js_var_if(ok: Bool, rest: String) -> Bool:
  match ok:
    case True{}: all_js_id_chars(rest)
    case False{}: False{}

def is_simple_js_var(s: String) -> Bool:
  match s:
    case SCon{c, rest}:
      +u = Char.to_u32(c)
      is_simple_js_var_if(Bool.or(U32.is_eq(u, 95), U32.is_eq(u, 36)), rest)
    case SNil{}:
      False{}

type FVItem is Data:
  FVItem{t: C.CTerm, bound: C.IntTrie<U32>}

type FVState is Data:
  FVState{stk: List<&2, FVItem>, seen: C.NameMap<U32>, acc: List<&2, String>}

def fv_push_terms(xs: List<&2, C.CTerm>, +bound: C.IntTrie<U32>, stk: List<&2, FVItem>) -> List<&2, FVItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      fv_push_terms(rest, bound, Con{FVItem{x, bound}, stk})

def fv_add_bound(ids: List<&2, U32>, bound: C.IntTrie<U32>) -> C.IntTrie<U32>:
  match ids:
    case Nil{}:
      bound
    case Con{i, rest}:
      fv_add_bound(rest, C.it_set(U32, bound, i, 1))

def fv_add_cap_seen(has: Bool, nm: String, bs: List<&2, U32>, rest: List<&2, FVItem>, seen: C.NameMap<U32>, acc: List<&2, String>) -> FVState:
  match has:
    case True{}:
      FVState{rest, seen, acc}
    case False{}:
      FVState{rest, C.nm_set(U32, seen, bs, 1), Con{nm, acc}}

def fv_add_cap_simple(is_sv: Bool, +nm: String, rest: List<&2, FVItem>, +seen: C.NameMap<U32>, acc: List<&2, String>) -> FVState:
  match is_sv:
    case False{}:
      FVState{rest, seen, acc}
    case True{}:
      +bs = C.str_to_bytes(nm)
      fv_add_cap_seen(C.nm_has(U32, seen, bs), nm, bs, rest, seen, acc)

def fv_add_cap_opt(mnm: Maybe<&2, String>, rest: List<&2, FVItem>, seen: C.NameMap<U32>, acc: List<&2, String>) -> FVState:
  match mnm:
    case None{}:
      FVState{rest, seen, acc}
    case Some{+nm}:
      fv_add_cap_simple(is_simple_js_var(nm), nm, rest, seen, acc)

def fv_check_var(mb: Maybe<&2, U32>, i: U32, vns: C.IntTrie<String>, rest: List<&2, FVItem>, seen: C.NameMap<U32>, acc: List<&2, String>) -> FVState:
  match mb:
    case Some{_}:
      FVState{rest, seen, acc}
    case None{}:
      fv_add_cap_opt(C.it_get(String, vns, i), rest, seen, acc)

def fv_step(t: C.CTerm, +bound: C.IntTrie<U32>, vns: C.IntTrie<String>, rest: List<&2, FVItem>, seen: C.NameMap<U32>, acc: List<&2, String>) -> FVState:
  match t:
    case C.CVar{_, +i, False{}, _}:
      fv_check_var(C.it_get(U32, bound, i), i, vns, rest, seen, acc)
    case C.CAnn{x, _}:
      FVState{Con{FVItem{x, bound}, rest}, seen, acc}
    case C.CRwt{_, _, b}:
      FVState{Con{FVItem{b, bound}, rest}, seen, acc}
    case C.CApp{fn, x}:
      FVState{Con{FVItem{fn, bound}, Con{FVItem{x, bound}, rest}}, seen, acc}
    case C.CLam{_, i, _, b}:
      FVState{Con{FVItem{b, C.it_set(U32, bound, i, 1)}, rest}, seen, acc}
    case C.CLet{_, ids, _, vs, b}:
      b2 = fv_add_bound(ids, bound)
      FVState{fv_push_terms(vs, bound, Con{FVItem{b, b2}, rest}), seen, acc}
    case C.CCtr{_, xs}:
      FVState{fv_push_terms(xs, bound, rest), seen, acc}
    case C.CMat{_, h, m}:
      FVState{Con{FVItem{h, bound}, Con{FVItem{m, bound}, rest}}, seen, acc}
    case _:
      FVState{rest, seen, acc}

def free_var_names_loop(fuel: Nat, +vns: C.IntTrie<String>, st: FVState) -> List<&2, String>:
  match fuel st:
    case 0n FVState{_, _, acc}:
      C.rev_strs(acc, Nil{})
    case 1n+f FVState{Nil{}, _, acc}:
      C.rev_strs(acc, Nil{})
    case 1n+f FVState{Con{FVItem{t, bound}, rest}, seen, acc}:
      free_var_names_loop(f, vns, fv_step(t, bound, vns, rest, seen, acc))

def free_var_names(tm: C.CTerm, vns: C.IntTrie<String>) -> List<&2, String>:
  free_var_names_loop(2000000n, vns, FVState{Con{FVItem{tm, C.ITEmp{}}, Nil{}}, C.nm_emp(U32), Nil{}})

def all_digits(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{c, rest}:
      +u = Char.to_u32(c)
      Bool.and(Bool.and(U32.is_ge(u, 48), U32.is_le(u, 57)), all_digits(rest))

def is_simple_atom_if(is_us: Bool, is_dg: Bool, rest: String) -> Bool:
  match is_us is_dg:
    case True{} _:
      all_js_id_chars(rest)
    case False{} True{}:
      all_digits(rest)
    case False{} False{}:
      False{}

def is_simple_atom(s: String) -> Bool:
  match s:
    case SCon{c, rest}:
      +u = Char.to_u32(c)
      is_simple_atom_if(Bool.or(U32.is_eq(u, 95), U32.is_eq(u, 36)), Bool.and(U32.is_ge(u, 48), U32.is_le(u, 57)), rest)
    case SNil{}:
      False{}

def fun_live_open(bk: C.CBook, mo: Maybe<&2, CAllParts>, lq: A.Quan, is_tmpl: Bool) -> Bool:
  match mo:
    case Some{CAllParts{aq, _, _, tyA, _}}:
      dom_is_live_at(bk, is_tmpl, aq, tyA)
    case None{}:
      quan_is_live(lq)

def fun_live(+bk: C.CBook, x: C.CTerm, mty: Maybe<&2, C.CTerm>, is_tmpl: Bool) -> Bool:
  match x:
    case C.CMat{_, _, _}:
      True{}
    case C.CEfq{}:
      True{}
    case C.CLam{_, _, lq, _}:
      fun_live_open(bk, tele_open_maybe(bk, mty), lq, is_tmpl)
    case _:
      False{}

def wrap_doms_all(doms: List<&2, CDom>, ret: C.CTerm) -> C.CTerm:
  match doms:
    case Nil{}:
      ret
    case Con{CDom{q, k, bi, tyA}, rest}:
      C.CAll{q, k, bi, tyA, wrap_doms_all(rest, ret)}

type MatchBranch is Data:
  MatchBranch{cond: String, body: C.CTerm, mty: Maybe<&2, C.CTerm>, flds: List<&2, String>}

def rev_branches(xs: List<&2, MatchBranch>, acc: List<&2, MatchBranch>) -> List<&2, MatchBranch>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_branches(rest, Con{x, acc})

def append_branches(xs: List<&2, MatchBranch>, ys: List<&2, MatchBranch>) -> List<&2, MatchBranch>:
  rev_branches(rev_branches(xs, Nil{}), ys)

type LetBind is Data:
  LetBind{k: List<&2, U32>, id: U32, q: A.Quan, v: C.CTerm}

def zip_let_binds(ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, C.CTerm>) -> List<&2, LetBind>:
  match ks ids qs vs:
    case Con{k, kr} Con{i, ir} Con{q, qr} Con{v, vr}:
      Con{LetBind{k, i, q, v}, zip_let_binds(kr, ir, qr, vr)}
    case _ _ _ _:
      Nil{}

type CtrFieldArg is Data:
  CtrFieldArg{fname: List<&2, U32>, tm: C.CTerm, mty: Maybe<&2, C.CTerm>}

def zip_ctr_push(is_live: Bool, fk: List<&2, U32>, x: C.CTerm, tyA: C.CTerm, rest: List<&2, CtrFieldArg>) -> List<&2, CtrFieldArg>:
  match is_live:
    case True{}:
      Con{CtrFieldArg{fk, x, Some{tyA}}, rest}
    case False{}:
      rest

def zip_ctr_live_fields(xs: List<&2, C.CTerm>, doms: List<&2, CDom>) -> List<&2, CtrFieldArg>:
  match xs doms:
    case Con{x, xr} Con{CDom{q, fk, _, tyA}, dr}:
      zip_ctr_push(quan_is_live(q), fk, x, tyA, zip_ctr_live_fields(xr, dr))
    case Con{x, xr} Nil{}:
      Con{CtrFieldArg{C.str_to_bytes("f"), x, None{}}, zip_ctr_live_fields(xr, Nil{})}
    case Nil{} _:
      Nil{}

def ctr_live_read_push(is_live: Bool, s: String, fk: List<&2, U32>, acc: List<&2, String>) -> List<&2, String>:
  match is_live:
    case True{}:
      rd = C.flatten_rev_chunks(Con{"]", Con{js_str_lit(fk), Con{"[", Con{s, Nil{}}}}}, SNil{})
      Con{rd, acc}
    case False{}:
      acc

def ctr_live_field_reads_go(+s: String, doms: List<&2, CDom>, acc: List<&2, String>) -> List<&2, String>:
  match doms:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{CDom{q, fk, _, _}, rest}:
      ctr_live_field_reads_go(s, rest, ctr_live_read_push(quan_is_live(q), s, fk, acc))

type JSState is Data:
  JSFunc{tm: C.CTerm, mty: Maybe<&2, C.CTerm>, args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, tmpl_left: U32}
  JSExpr{tm: C.CTerm, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>}
  JSExprList{xs: List<&2, TypedArg>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, acc: List<&2, String>}
  JSLets{bs: List<&2, LetBind>, body: C.CTerm, is_func: Bool, mty: Maybe<&2, C.CTerm>, args: List<&2, String>, outer_te: C.IntTrie<C.CTerm>, outer_vns: C.IntTrie<String>, new_te: C.IntTrie<C.CTerm>, new_vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>}
  JSBranches{bs: List<&2, MatchBranch>, first: Bool, rest_args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>}
  JSRetExpr{expr: String}
  JSRetStmt{}

type JSK is Data:
  JKReturn{}
  JKListItem{more: List<&2, TypedArg>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, acc: List<&2, String>}
  JKLetVal{k: List<&2, U32>, id: U32, v_ty: Maybe<&2, C.CTerm>, rest_bs: List<&2, LetBind>, body: C.CTerm, is_func: Bool, mty: Maybe<&2, C.CTerm>, args: List<&2, String>, outer_te: C.IntTrie<C.CTerm>, outer_vns: C.IntTrie<String>, new_te: C.IntTrie<C.CTerm>, new_vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>}
  JKCallDef{k: List<&2, U32>, is_foreign: Bool, tail: Bool}
  JKCallLoop{at: U32, multi: Bool}
  JKCallForPart{k: List<&2, U32>}
  JKCallIntr{k: List<&2, U32>, tpl: String, extra_lgs: Maybe<&2, U32>}
  JKCloApplyF{arg: TypedArg, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, tail: Bool}
  JKCloApplyX{ef: String, tail: Bool}
  JKCtrObj{tag: List<&2, U32>, fnames: List<&2, List<&2, U32>>}
  JKWrapPreSfx{pre: String, sfx: String}
  JKSConH{tl: C.CTerm, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>}
  JKSConT{eh: String}
  JKANodeA{b: C.CTerm, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>}
  JKANodeB{ea: String}
  JKCloseClo{arg: String, clo_name: String, caps_str: String, saved_stmts: List<&2, String>}
  JKBranchNext{rest: List<&2, MatchBranch>, rest_args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, has_if: Bool}

type JSMach is Data:
  JMRun{st: JSState, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal}
  JMDone{stmts: List<&2, String>, g: JSGlobal}
  JMErr{msg: String}

def peel_term_ty(tm: C.CTerm, mty: Maybe<&2, C.CTerm>) -> TypedArg:
  match tm:
    case C.CAnn{x, T}:
      peel_term_ty(x, Some{T})
    case C.CRwt{_, _, b}:
      peel_term_ty(b, mty)
    case other:
      TypedArg{other, mty}

def emit_loop_assigns(xs: List<&2, String>, +idx: U32, stmts: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      stmts
    case Con{e, rest}:
      line = C.flatten_rev_chunks(Con{";\n", Con{e, Con{" = ", Con{C.u32_show(idx), Con{"  $", Nil{}}}}}}, SNil{})
      emit_loop_assigns(rest, U32.add(idx, 1), Con{line, stmts})

type HoldOut is Data:
  HoldOut{exprs: List<&2, String>, stmts: List<&2, String>, g: JSGlobal}

type HoldStep is Data:
  HoldStep{nm: String, stmts: List<&2, String>, g: JSGlobal}

def hs_nm(x: HoldStep) -> String:
  match x:
    case HoldStep{a, _, _}: a

def hs_stmts(x: HoldStep) -> List<&2, String>:
  match x:
    case HoldStep{_, b, _}: b

def hs_g(x: HoldStep) -> JSGlobal:
  match x:
    case HoldStep{_, _, c}: c

def ho_exprs(x: HoldOut) -> List<&2, String>:
  match x:
    case HoldOut{a, _, _}: a

def ho_stmts(x: HoldOut) -> List<&2, String>:
  match x:
    case HoldOut{_, b, _}: b

def ho_g(x: HoldOut) -> JSGlobal:
  match x:
    case HoldOut{_, _, c}: c

def hold_one_if(is_s: Bool, e: String, stmts: List<&2, String>, g: JSGlobal) -> HoldStep:
  match is_s:
    case True{}:
      HoldStep{e, stmts, g}
    case False{}:
      +lp = g_fresh_local(g, C.str_to_bytes("x"))
      +nm = lp_nm(lp)
      stmt = C.flatten_rev_chunks(Con{";\n", Con{e, Con{" = ", Con{nm, Con{"  const ", Nil{}}}}}}, SNil{})
      HoldStep{nm, Con{stmt, stmts}, lp_g(lp)}

def hold_non_simple_go(xs: List<&2, String>, stmts: List<&2, String>, g: JSGlobal, acc: List<&2, String>) -> HoldOut:
  match xs:
    case Nil{}:
      HoldOut{C.rev_strs(acc, Nil{}), stmts, g}
    case Con{+e, rest}:
      +hs = hold_one_if(is_simple_atom(e), e, stmts, g)
      hold_non_simple_go(rest, hs_stmts(hs), hs_g(hs), Con{hs_nm(hs), acc})

def build_ctr_fields_go(fns: List<&2, List<&2, U32>>, es: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match fns es:
    case Con{fn, fr} Con{e, er}:
      build_ctr_fields_go(fr, er, Con{e, Con{js_key(fn), Con{", ", acc}}})
    case _ _:
      acc

def ctr_fnames_of(xs: List<&2, CtrFieldArg>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{CtrFieldArg{fn, _, _}, rest}:
      Con{fn, ctr_fnames_of(rest)}

def ctr_targs_of(xs: List<&2, CtrFieldArg>) -> List<&2, TypedArg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{CtrFieldArg{_, tm, mty}, rest}:
      Con{TypedArg{tm, mty}, ctr_targs_of(rest)}

def append_lgs_opt(hes: List<&2, String>, mlgs: Maybe<&2, U32>) -> List<&2, String>:
  match mlgs:
    case Some{lgs}:
      app_strs(hes, Con{C.u32_show(lgs), Nil{}})
    case None{}:
      hes

def finish_expr_list(es: List<&2, String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match ks:
    case Con{JKCallDef{k, is_for, tail}, rest}:
      match tail:
        case True{}:
          +gp = g_name_id(g, C.str_to_bytes("$"), k)
          expr = C.flatten_rev_chunks(Con{")", Con{str_join(es, ", "), Con{"(", Con{gid_id(gp), Nil{}}}}}, SNil{})
          line = C.flatten_rev_chunks(Con{";\n", Con{expr, Con{"  return ", Nil{}}}}, SNil{})
          JMRun{JSRetStmt{}, rest, Con{line, stmts}, gid_g(gp)}
        case False{}:
          pre = pick_bytes(is_for, C.str_to_bytes("$"), C.str_to_bytes("$$"))
          +gp = g_name_id(g, pre, k)
          expr = C.flatten_rev_chunks(Con{")", Con{str_join(es, ", "), Con{"(", Con{gid_id(gp), Nil{}}}}}, SNil{})
          JMRun{JSRetExpr{expr}, rest, stmts, gid_g(gp)}
    case Con{JKCallLoop{at, multi}, rest}:
      stmts1 = emit_loop_assigns(es, 0, stmts)
      cont = pick_str(multi, C.flatten_rev_chunks(Con{"; continue;\n", Con{C.u32_show(at), Con{"  $pc = ", Nil{}}}}, SNil{}), "  continue;\n")
      JMRun{JSRetStmt{}, rest, Con{cont, stmts1}, g}
    case Con{JKCallForPart{k}, rest}:
      +gp = g_name_id(g, C.str_to_bytes("$"), k)
      +lp = g_fresh_local(gid_g(gp), C.str_to_bytes("x"))
      +v = lp_nm(lp)
      all_es = app_strs(es, Con{v, Nil{}})
      expr = C.flatten_rev_chunks(Con{")", Con{str_join(all_es, ", "), Con{"(", Con{gid_id(gp), Con{") => ", Con{v, Con{"(", Nil{}}}}}}}}, SNil{})
      JMRun{JSRetExpr{expr}, rest, stmts, lp_g(lp)}
    case Con{JKCallIntr{_, tpl, mlgs}, rest}:
      +ho = hold_non_simple_go(es, stmts, g, Nil{})
      JMRun{JSRetExpr{expand_tpl(tpl, append_lgs_opt(ho_exprs(ho), mlgs))}, rest, ho_stmts(ho), ho_g(ho)}
    case Con{JKCtrObj{tag, fns}, rest}:
      p0 : List<&2, String> = Con{js_str_lit(tag), Con{"{$: ", Nil{}}}
      p1 = build_ctr_fields_go(fns, es, p0)
      expr = C.flatten_rev_chunks(Con{"}", p1}, SNil{})
      JMRun{JSRetExpr{expr}, rest, stmts, g}
    case _:
      JMErr{"emit error: unexpected expr list continuation"}

def set_opt_ty(te: C.IntTrie<C.CTerm>, id: U32, mvty: Maybe<&2, C.CTerm>) -> C.IntTrie<C.CTerm>:
  match mvty:
    case Some{vt}:
      C.it_set(C.CTerm, te, id, vt)
    case None{}:
      te

def js_ret_expr(expr: String, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match ks:
    case Nil{}:
      JMDone{Con{expr, stmts}, g}
    case Con{k, rest}:
      match k:
        case JKReturn{}:
          line = C.flatten_rev_chunks(Con{";\n", Con{expr, Con{"  return ", Nil{}}}}, SNil{})
          JMRun{JSRetStmt{}, rest, Con{line, stmts}, g}
        case JKListItem{more, ty_env, vns, acc}:
          JMRun{JSExprList{more, ty_env, vns, Con{expr, acc}}, rest, stmts, g}
        case JKLetVal{lk, +lid, mvty, rest_bs, body, is_func, mty, args, outer_te, outer_vns, new_te, new_vns, loop_defs}:
          +lp = g_fresh_local(g, lk)
          +nm = lp_nm(lp)
          stmt = C.flatten_rev_chunks(Con{";\n", Con{expr, Con{" = ", Con{nm, Con{"  const ", Nil{}}}}}}, SNil{})
          new_te2 = set_opt_ty(new_te, lid, mvty)
          new_vns2 = C.it_set(String, new_vns, lid, nm)
          JMRun{JSLets{rest_bs, body, is_func, mty, args, outer_te, outer_vns, new_te2, new_vns2, loop_defs}, rest, Con{stmt, stmts}, lp_g(lp)}
        case JKCloApplyF{TypedArg{ax, amty}, ty_env, vns, tail}:
          JMRun{JSExpr{ax, amty, ty_env, vns}, Con{JKCloApplyX{expr, tail}, rest}, stmts, g}
        case JKCloApplyX{ef, tail}:
          match tail:
            case True{}:
              line = C.flatten_rev_chunks(Con{");\n", Con{expr, Con{", ", Con{ef, Con{"  return run_tail(", Nil{}}}}}}, SNil{})
              JMRun{JSRetStmt{}, rest, Con{line, stmts}, g}
            case False{}:
              res = C.flatten_rev_chunks(Con{")", Con{expr, Con{"(", Con{ef, Nil{}}}}}, SNil{})
              JMRun{JSRetExpr{res}, rest, stmts, g}
        case JKWrapPreSfx{pre, sfx}:
          res = C.flatten_rev_chunks(Con{sfx, Con{expr, Con{pre, Nil{}}}}, SNil{})
          JMRun{JSRetExpr{res}, rest, stmts, g}
        case JKSConH{tl, ty_env, vns}:
          JMRun{JSExpr{tl, Some{C.CADT{C.str_to_bytes("String"), Nil{}, Nil{}}}, ty_env, vns}, Con{JKSConT{expr}, rest}, stmts, g}
        case JKSConT{eh}:
          res = C.flatten_rev_chunks(Con{")", Con{expr, Con{" + ", Con{eh, Con{"(", Nil{}}}}}}, SNil{})
          JMRun{JSRetExpr{res}, rest, stmts, g}
        case JKANodeA{b, ty_env, vns}:
          JMRun{JSExpr{b, None{}, ty_env, vns}, Con{JKANodeB{expr}, rest}, stmts, g}
        case JKANodeB{ea}:
          res = C.flatten_rev_chunks(Con{")", Con{expr, Con{", ", Con{ea, Con{"array_node(", Nil{}}}}}}, SNil{})
          JMRun{JSRetExpr{res}, rest, stmts, g}
        case _:
          JMErr{"emit error: unexpected expr continuation"}

def close_if_stmt(has_if: Bool, stmts: List<&2, String>) -> List<&2, String>:
  match has_if:
    case True{}:
      Con{"  }\n", stmts}
    case False{}:
      stmts

def js_ret_stmt(ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match ks:
    case Nil{}:
      JMDone{stmts, g}
    case Con{JKCloseClo{arg, +clo_name, +caps_str, saved_stmts}, rest}:
      body_str = C.flatten_rev_chunks(stmts, SNil{})
      def_str = C.flatten_rev_chunks(Con{"  };\n}\n\n", Con{body_str, Con{") => {\n", Con{arg, Con{") {\n  return (", Con{caps_str, Con{"(", Con{clo_name, Con{"function ", Nil{}}}}}}}}}}, SNil{})
      clo = C.flatten_rev_chunks(Con{"))", Con{caps_str, Con{"(", Con{clo_name, Con{"run_clo(", Nil{}}}}}}, SNil{})
      JMRun{JSRetExpr{clo}, rest, saved_stmts, g_add_clo(g, def_str)}
    case Con{JKBranchNext{brest, rest_args, ty_env, vns, loop_defs, has_if}, rest}:
      match brest:
        case Nil{}:
          JMRun{JSRetStmt{}, rest, close_if_stmt(has_if, stmts), g}
        case non_empty:
          JMRun{JSBranches{non_empty, False{}, rest_args, ty_env, vns, loop_defs}, rest, stmts, g}
    case _:
      JMErr{"emit error: unexpected stmt continuation"}

def lit_row_flds(is0: Bool, is1: Bool, +bits_expr: String, +bits: U32) -> List<&2, String>:
  match is0 is1:
    case True{} _:
      Nil{}
    case False{} True{}:
      Con{wd_expr(bits_expr, bits), Nil{}}
    case False{} False{}:
      hd = C.flatten_rev_chunks(Con{"[\"head\"]", Con{wd_expr(bits_expr, bits), Nil{}}}, SNil{})
      tl = wd_expr(bits_expr, U32.add(bits, 1))
      Con{hd, Con{tl, Nil{}}}

def pick_opt_ty(use_it: Bool, mret: Maybe<&2, C.CTerm>) -> Maybe<&2, C.CTerm>:
  match use_it:
    case True{}:
      mret
    case False{}:
      None{}

def build_lit_branches_go(rows: List<&2, LitRow>, +bits_expr: String, +mret: Maybe<&2, C.CTerm>, acc: List<&2, MatchBranch>) -> List<&2, MatchBranch>:
  match rows:
    case Nil{}:
      rev_branches(acc, Nil{})
    case Con{LitRow{arm, +bits, val, +flds}, rest}:
      cond = lits_cond(bits_expr, bits, val)
      fs = lit_row_flds(U32.is_eq(flds, 0), U32.is_eq(flds, 1), bits_expr, bits)
      bty = pick_opt_ty(U32.is_eq(flds, 0), mret)
      build_lit_branches_go(rest, bits_expr, mret, Con{MatchBranch{cond, arm, bty, fs}, acc})

def native_br_bool(is_false: Bool, +s: String, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> MatchBranch:
  MatchBranch{pick_str(is_false, C.flatten_rev_chunks(Con{s, Con{"!", Nil{}}}, SNil{}), s), h, h_ty, Nil{}}

def native_br_nat(is_zero: Bool, +s: String, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> MatchBranch:
  match is_zero:
    case True{}:
      MatchBranch{C.flatten_rev_chunks(Con{" === 0", Con{s, Nil{}}}, SNil{}), h, h_ty, Nil{}}
    case False{}:
      MatchBranch{C.flatten_rev_chunks(Con{" !== 0", Con{s, Nil{}}}, SNil{}), h, h_ty, Con{C.flatten_rev_chunks(Con{" - 1)", Con{s, Con{"(", Nil{}}}}, SNil{}), Nil{}}}

def native_br_str(is_nil: Bool, +s: String, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> MatchBranch:
  match is_nil:
    case True{}:
      MatchBranch{C.flatten_rev_chunks(Con{" === \"\"", Con{s, Nil{}}}, SNil{}), h, h_ty, Nil{}}
    case False{}:
      f0 = C.flatten_rev_chunks(Con{"))", Con{s, Con{".slice(0, char_len(", Con{s, Nil{}}}}}, SNil{})
      f1 = C.flatten_rev_chunks(Con{"))", Con{s, Con{".slice(char_len(", Con{s, Nil{}}}}}, SNil{})
      MatchBranch{C.flatten_rev_chunks(Con{" !== \"\"", Con{s, Nil{}}}, SNil{}), h, h_ty, Con{f0, Con{f1, Nil{}}}}

def native_br_arr(is_leaf: Bool, +s: String, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> MatchBranch:
  match is_leaf:
    case True{}:
      MatchBranch{C.flatten_rev_chunks(Con{".length === 1", Con{s, Nil{}}}, SNil{}), h, h_ty, Con{C.flatten_rev_chunks(Con{"[0]", Con{s, Nil{}}}, SNil{}), Nil{}}}
    case False{}:
      f0 = C.flatten_rev_chunks(Con{".length >> 1)", Con{s, Con{".slice(0, ", Con{s, Nil{}}}}}, SNil{})
      f1 = C.flatten_rev_chunks(Con{".length >> 1)", Con{s, Con{".slice(", Con{s, Nil{}}}}}, SNil{})
      MatchBranch{C.flatten_rev_chunks(Con{".length !== 1", Con{s, Nil{}}}, SNil{}), h, h_ty, Con{f0, Con{f1, Nil{}}}}

def build_native_branch_2(is_str: Bool, is_arr: Bool, ck: List<&2, U32>, s: String, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> Maybe<&2, MatchBranch>:
  match is_str is_arr:
    case True{} _:
      Some{native_br_str(bs_eq_str(ck, "SNil"), s, h, h_ty)}
    case False{} True{}:
      Some{native_br_arr(bs_eq_str(ck, "ALeaf"), s, h, h_ty)}
    case False{} False{}:
      None{}

def build_native_branch_1(is_bool: Bool, is_nat: Bool, is_chr: Bool, +adt_k: List<&2, U32>, ck: List<&2, U32>, s: String, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> Maybe<&2, MatchBranch>:
  match is_bool is_nat is_chr:
    case True{} _ _:
      Some{native_br_bool(bs_eq_str(ck, "False"), s, h, h_ty)}
    case False{} True{} _:
      Some{native_br_nat(bs_eq_str(ck, "Zero"), s, h, h_ty)}
    case False{} False{} True{}:
      Some{MatchBranch{"", h, h_ty, Con{C.flatten_rev_chunks(Con{")", Con{s, Con{"char_code(", Nil{}}}}, SNil{}), Nil{}}}}
    case False{} False{} False{}:
      build_native_branch_2(bs_eq_str(adt_k, "String"), bs_eq_str(adt_k, "Array"), ck, s, h, h_ty)

def build_native_branch(+adt_k: List<&2, U32>, ck: List<&2, U32>, s: String, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> Maybe<&2, MatchBranch>:
  build_native_branch_1(bs_eq_str(adt_k, "Bool"), bs_eq_str(adt_k, "Nat"), bs_eq_str(adt_k, "Char"), adt_k, ck, s, h, h_ty)

def wrap_opt_ret(doms: List<&2, CDom>, mret: Maybe<&2, C.CTerm>) -> Maybe<&2, C.CTerm>:
  match mret:
    case Some{ret}:
      Some{wrap_doms_all(doms, ret)}
    case None{}:
      None{}

def ctr_doms_opt(bk: C.CBook, mc: Maybe<&2, C.CCtrInfo>, madt_xs: Maybe<&2, List<&2, C.CTerm>>) -> List<&2, CDom>:
  match mc:
    case Some{ctr}:
      ctr_tail(bk, ctr, madt_xs)
    case None{}:
      Nil{}

def pick_native_or_obj(mnb: Maybe<&2, MatchBranch>, ck: List<&2, U32>, s: String, doms: List<&2, CDom>, h: C.CTerm, h_ty: Maybe<&2, C.CTerm>) -> MatchBranch:
  match mnb:
    case Some{nb}:
      nb
    case None{}:
      +s2 = s
      cond = C.flatten_rev_chunks(Con{js_str_lit(js_tag(ck)), Con{".$ === ", Con{s2, Nil{}}}}, SNil{})
      MatchBranch{cond, h, h_ty, ctr_live_field_reads_go(s2, doms, Nil{})}

def build_ctr_branches_go(+bk: C.CBook, +adt_k: List<&2, U32>, +madt_xs: Maybe<&2, List<&2, C.CTerm>>, +mret: Maybe<&2, C.CTerm>, +s: String, arms: List<&2, MatArm>, acc: List<&2, MatchBranch>) -> List<&2, MatchBranch>:
  match arms:
    case Nil{}:
      rev_branches(acc, Nil{})
    case Con{MatArm{+ck, +h}, rest}:
      +doms = ctr_doms_opt(bk, C.nm_get(C.CCtrInfo, bk_ctrs(bk), ck), madt_xs)
      +h_ty = wrap_opt_ret(doms, mret)
      br = pick_native_or_obj(build_native_branch(adt_k, ck, s, h, h_ty), ck, s, doms, h, h_ty)
      build_ctr_branches_go(bk, adt_k, madt_xs, mret, s, rest, Con{br, acc})

def is_efq_stripped(s: C.CTerm) -> Bool:
  match s:
    case C.CEfq{}:
      True{}
    case _:
      False{}

def is_efq_term(t: C.CTerm) -> Bool:
  is_efq_stripped(strip_ann_rwt(t))

def len_cctrs_go(cs: List<&2, C.CCtrInfo>, acc: U32) -> U32:
  match cs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_cctrs_go(rest, U32.add(acc, 1))

def adt_ctr_count_tld(mt: Maybe<&2, C.CTLD>) -> U32:
  match mt:
    case Some{C.CADTDecl{_, _, _, cs, _}}:
      len_cctrs_go(cs, 0)
    case _:
      0

def adt_ctr_count(bk: C.CBook, adt_k: List<&2, U32>) -> U32:
  match bk:
    case C.CBook{tlds, _, _, _}:
      adt_ctr_count_tld(C.nm_get(C.CTLD, tlds, adt_k))

def ctr_fam_of(mc: Maybe<&2, C.CCtrInfo>) -> List<&2, U32>:
  match mc:
    case Some{C.CCtrInfo{_, _, _, fam}}:
      fam
    case None{}:
      Nil{}

def adt_parts_xs(ma: Maybe<&2, ADTParts>) -> Maybe<&2, List<&2, C.CTerm>>:
  match ma:
    case Some{ADTParts{_, xs}}: Some{xs}
    case None{}: None{}

def open_adt_xs(bk: C.CBook, mopen: Maybe<&2, CAllParts>) -> Maybe<&2, List<&2, C.CTerm>>:
  match mopen:
    case Some{CAllParts{_, _, _, tyA, _}}:
      adt_parts_xs(ty_adt(bk, tyA))
    case None{}:
      None{}

def open_ret_ty(mopen: Maybe<&2, CAllParts>) -> Maybe<&2, C.CTerm>:
  match mopen:
    case Some{CAllParts{_, _, _, _, tyB}}: Some{tyB}
    case None{}: None{}

def match_io_op_end(is_efq: Bool, bs0: List<&2, MatchBranch>, end: C.CTerm, +mty: Maybe<&2, C.CTerm>, +s: String) -> List<&2, MatchBranch>:
  match is_efq:
    case True{}:
      append_branches(bs0, Con{MatchBranch{"", end, mty, Con{s, Nil{}}}, Nil{}})
    case False{}:
      op_cond = C.flatten_rev_chunks(Con{".$ === \"Exit\"", Con{s, Con{".$ === \"Halt\" || ", Con{s, Con{".$ === \"Emit\" || ", Con{s, Nil{}}}}}}}, SNil{})
      append_branches(bs0, Con{MatchBranch{op_cond, end, mty, Con{s, Nil{}}}, Con{MatchBranch{"", C.CEfq{}, mty, Con{s, Nil{}}}, Nil{}}})

def match_ctr_add_default(need_def: Bool, bs0: List<&2, MatchBranch>, end: C.CTerm, mty: Maybe<&2, C.CTerm>, s: String) -> List<&2, MatchBranch>:
  match need_def:
    case True{}:
      append_branches(bs0, Con{MatchBranch{"", end, mty, Con{s, Nil{}}}, Nil{}})
    case False{}:
      bs0

def match_ctr_finish(is_io_op: Bool, bs0: List<&2, MatchBranch>, n_arms: U32, tot: U32, +end: C.CTerm, mty: Maybe<&2, C.CTerm>, s: String) -> List<&2, MatchBranch>:
  match is_io_op:
    case True{}:
      match_io_op_end(is_efq_term(end), bs0, end, mty, s)
    case False{}:
      match_ctr_add_default(U32.is_lt(n_arms, tot), bs0, end, mty, s)

def js_match_word_f32(is_f32: Bool, rows: List<&2, LitRow>, s: String, mret: Maybe<&2, C.CTerm>, rest_args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_f32:
    case True{}:
      +lp = g_fresh_local(g, C.str_to_bytes("b"))
      +bvar = lp_nm(lp)
      bstmt = C.flatten_rev_chunks(Con{");\n", Con{s, Con{" = f32_bits(", Con{bvar, Con{"  const ", Nil{}}}}}}, SNil{})
      bs = build_lit_branches_go(rows, bvar, mret, Nil{})
      JMRun{JSBranches{bs, True{}, rest_args, ty_env, vns, loop_defs}, ks, Con{bstmt, stmts}, lp_g(lp)}
    case False{}:
      bs = build_lit_branches_go(rows, s, mret, Nil{})
      JMRun{JSBranches{bs, True{}, rest_args, ty_env, vns, loop_defs}, ks, stmts, g}

def js_match_ctrs_ma(ma: MatArmsOut, +bk: C.CBook, +adt_k: List<&2, U32>, mty: Maybe<&2, C.CTerm>, madt_xs: Maybe<&2, List<&2, C.CTerm>>, mret: Maybe<&2, C.CTerm>, +s: String, rest_args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match ma:
    case MatArmsOut{+arms, end}:
      bs0 = build_ctr_branches_go(bk, adt_k, madt_xs, mret, s, arms, Nil{})
      bs = match_ctr_finish(bs_eq_str(adt_k, "IO.OP"), bs0, len_mat_arms_go(arms, 0), adt_ctr_count(bk, adt_k), end, mty, s)
      JMRun{JSBranches{bs, True{}, rest_args, ty_env, vns, loop_defs}, ks, stmts, g}

def js_match_dispatch(is_word: Bool, bk: C.CBook, +adt_k: List<&2, U32>, mat_x: C.CTerm, mty: Maybe<&2, C.CTerm>, madt_xs: Maybe<&2, List<&2, C.CTerm>>, mret: Maybe<&2, C.CTerm>, s: String, rest_args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_word:
    case True{}:
      js_match_word_f32(bs_eq_str(adt_k, "F32"), mat_lits(mat_x), s, mret, rest_args, ty_env, vns, loop_defs, ks, stmts, g)
    case False{}:
      js_match_ctrs_ma(mat_arms(mat_x), bk, adt_k, mty, madt_xs, mret, s, rest_args, ty_env, vns, loop_defs, ks, stmts, g)

def js_match_with_s(+bk: C.CBook, mat_x: C.CTerm, ck0: List<&2, U32>, +mty: Maybe<&2, C.CTerm>, s: String, rest_args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match bk:
    case C.CBook{_, ctrs, _, _}:
      +adt_k = ctr_fam_of(C.nm_get(C.CCtrInfo, ctrs, ck0))
      +mopen = tele_open_maybe(bk, mty)
      madt_xs = open_adt_xs(bk, mopen)
      mret = open_ret_ty(mopen)
      is_word = Bool.or(bs_eq_str(adt_k, "U32"), bs_eq_str(adt_k, "F32"))
      js_match_dispatch(is_word, bk, adt_k, mat_x, mty, madt_xs, mret, s, rest_args, ty_env, vns, loop_defs, ks, stmts, g)

def js_match_alias(is_s: Bool, bk: C.CBook, mat_x: C.CTerm, ck0: List<&2, U32>, mty: Maybe<&2, C.CTerm>, arg0: String, rest_args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_s:
    case True{}:
      js_match_with_s(bk, mat_x, ck0, mty, arg0, rest_args, ty_env, vns, loop_defs, ks, stmts, g)
    case False{}:
      +lp = g_fresh_local(g, C.str_to_bytes("t"))
      +s = lp_nm(lp)
      stmt = C.flatten_rev_chunks(Con{";\n", Con{arg0, Con{" = ", Con{s, Con{"  const ", Nil{}}}}}}, SNil{})
      js_match_with_s(bk, mat_x, ck0, mty, s, rest_args, ty_env, vns, loop_defs, ks, Con{stmt, stmts}, lp_g(lp))

def js_start_match(bk: C.CBook, x: C.CTerm, mty: Maybe<&2, C.CTerm>, args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match x:
    case C.CEfq{}:
      JMRun{JSRetStmt{}, ks, Con{"  throw \"bend: runtime fail-stop\";\n", stmts}, g}
    case C.CMat{+ck0, h0, m0}:
      match args:
        case Nil{}:
          JMErr{"emit error: match with no scrutinee arg"}
        case Con{+arg0, rest_args}:
          js_match_alias(is_simple_js_var(arg0), bk, C.CMat{ck0, h0, m0}, ck0, mty, arg0, rest_args, ty_env, vns, loop_defs, ks, stmts, g)
    case _:
      JMErr{"emit error: expected Mat or Efq"}

def array_lgs_opt(is_an: Bool, bk: C.CBook, all_args: List<&2, C.CTerm>) -> Maybe<&2, U32>:
  match is_an all_args:
    case True{} Con{elem_ty, _}:
      Some{array_lgs(bk, elem_ty)}
    case True{} Nil{}:
      Some{0}
    case False{} _:
      None{}

def g_maybe_add_entry(is_for: Bool, g: JSGlobal, k: List<&2, U32>) -> JSGlobal:
  match is_for:
    case True{}: g
    case False{}: g_add_entry(g, k)

def js_expr_spine_res(sp: SpineRes, bk: C.CBook, x: C.CTerm, mty: Maybe<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match sp:
    case SpADT{}:
      JMRun{JSRetExpr{"null"}, ks, stmts, g}
    case SpErr{msg}:
      JMErr{msg}
    case SpDropErased{inner}:
      JMRun{JSExpr{inner, mty, ty_env, vns}, ks, stmts, g}
    case SpUnder{_, +n_eta, rem_ty, dx_rem}:
      match g:
        case JSGlobal{gbk, gidg, +gfr, gcd, gqd, gwk, gent, gel, gtls, ges, gef, gcl}:
          eta = term_eta(bk, x, rem_ty, n_eta, dx_rem, gfr)
          g2 : JSGlobal = JSGlobal{gbk, gidg, U32.add(gfr, n_eta), gcd, gqd, gwk, gent, gel, gtls, ges, gef, gcl}
          JMRun{JSExpr{eta, mty, ty_env, vns}, ks, stmts, g2}
    case SpDef{+k, args, +is_for}:
      g2 = g_maybe_add_entry(is_for, g_add_def(g, k), k)
      JMRun{JSExprList{args, ty_env, vns, Nil{}}, Con{JKCallDef{k, is_for, False{}}, ks}, stmts, g2}
    case SpForeignPartial{+k, args}:
      JMRun{JSExprList{args, ty_env, vns, Nil{}}, Con{JKCallForPart{k}, ks}, stmts, g_add_def(g, k)}
    case SpIntr{+k, tpl, all_args, args}:
      mlgs = array_lgs_opt(bs_eq_str(k, "Array.new"), bk, all_args)
      JMRun{JSExprList{args, ty_env, vns, Nil{}}, Con{JKCallIntr{k, tpl, mlgs}, ks}, stmts, g}
    case SpCloApply{fn_part, arg}:
      JMRun{JSExpr{fn_part, None{}, ty_env, vns}, Con{JKCloApplyF{arg, ty_env, vns, False{}}, ks}, stmts, g}

def js_expr_spine(+bk: C.CBook, +x: C.CTerm, mty: Maybe<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  js_expr_spine_res(analyze_spine(bk, ty_env, x), bk, x, mty, ty_env, vns, ks, stmts, g)

def js_ctr_u32(mu: Maybe<&2, U32>, xs: List<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match mu:
    case Some{u}:
      JMRun{JSRetExpr{C.u32_show(u)}, ks, stmts, g}
    case None{}:
      match xs:
        case Con{w, _}:
          JMRun{JSExpr{w, None{}, ty_env, vns}, Con{JKWrapPreSfx{"word_to_u32(", ")"}, ks}, stmts, g}
        case Nil{}:
          JMRun{JSRetExpr{"0"}, ks, stmts, g}

def js_ctr_f32(mu: Maybe<&2, U32>, xs: List<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match mu:
    case Some{u}:
      JMRun{JSRetExpr{f32_lit(u)}, ks, stmts, g}
    case None{}:
      match xs:
        case Con{w, _}:
          JMRun{JSExpr{w, None{}, ty_env, vns}, Con{JKWrapPreSfx{"f32_from_bits(word_to_u32(", "))"}, ks}, stmts, g}
        case Nil{}:
          JMRun{JSRetExpr{"0"}, ks, stmts, g}

def js_ctr_nat(np: NatPeel, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match np:
    case NatPeel{None{}, n}:
      JMRun{JSRetExpr{C.u32_show(n)}, ks, stmts, g}
    case NatPeel{Some{b}, n}:
      sfx = C.flatten_rev_chunks(Con{")", Con{C.u32_show(n), Con{" + ", Nil{}}}}, SNil{})
      JMRun{JSExpr{b, Some{C.CADT{C.str_to_bytes("Nat"), Nil{}, Nil{}}}, ty_env, vns}, Con{JKWrapPreSfx{"nat_chk(", sfx}, ks}, stmts, g}

def js_ctr_char(mcp: Maybe<&2, U32>, xs: List<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match mcp:
    case Some{cp}:
      JMRun{JSRetExpr{js_str_lit(Con{cp, Nil{}})}, ks, stmts, g}
    case None{}:
      match xs:
        case Con{c_arg, _}:
          JMRun{JSExpr{c_arg, Some{C.CADT{C.str_to_bytes("U32"), Nil{}, Nil{}}}, ty_env, vns}, Con{JKWrapPreSfx{"char_new(", ")"}, ks}, stmts, g}
        case Nil{}:
          JMRun{JSRetExpr{"\"\""}, ks, stmts, g}

def js_ctr_str_nonconst(is_nil: Bool, xs: List<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_nil:
    case True{}:
      JMRun{JSRetExpr{"\"\""}, ks, stmts, g}
    case False{}:
      match xs:
        case Con{ch, Con{tl, _}}:
          JMRun{JSExpr{ch, Some{C.CADT{C.str_to_bytes("Char"), Nil{}, Nil{}}}, ty_env, vns}, Con{JKSConH{tl, ty_env, vns}, ks}, stmts, g}
        case _:
          JMRun{JSRetExpr{"\"\""}, ks, stmts, g}

def js_ctr_str(mcps: Maybe<&2, List<&2, U32>>, ck: List<&2, U32>, xs: List<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match mcps:
    case Some{cps}:
      JMRun{JSRetExpr{js_str_lit(cps)}, ks, stmts, g}
    case None{}:
      js_ctr_str_nonconst(bs_eq_str(ck, "SNil"), xs, ty_env, vns, ks, stmts, g)

def js_ctr_arr(is_leaf: Bool, xs: List<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_leaf:
    case True{}:
      match xs:
        case Con{v, _}:
          JMRun{JSExpr{v, None{}, ty_env, vns}, Con{JKWrapPreSfx{"[", "]"}, ks}, stmts, g}
        case Nil{}:
          JMRun{JSRetExpr{"[]"}, ks, stmts, g}
    case False{}:
      match xs:
        case Con{a, Con{b, _}}:
          JMRun{JSExpr{a, None{}, ty_env, vns}, Con{JKANodeA{b, ty_env, vns}, ks}, stmts, g}
        case _:
          JMRun{JSRetExpr{"[]"}, ks, stmts, g}

def adt_xs_from_mty(bk: C.CBook, mty: Maybe<&2, C.CTerm>) -> Maybe<&2, List<&2, C.CTerm>>:
  adt_parts_xs(ty_adt_maybe(bk, mty))

def js_ctr_dispatch_2(is_chr: Bool, is_str: Bool, is_arr: Bool, +bk: C.CBook, +ck: List<&2, U32>, cn: U32, cT: C.CTerm, fam: List<&2, U32>, +xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_chr is_str is_arr:
    case True{} _ _:
      js_ctr_char(const_char_cp(C.CCtr{ck, xs}), xs, ty_env, vns, ks, stmts, g)
    case False{} True{} _:
      js_ctr_str(const_str_cps(C.CCtr{ck, xs}), ck, xs, ty_env, vns, ks, stmts, g)
    case False{} False{} True{}:
      js_ctr_arr(bs_eq_str(ck, "ALeaf"), xs, ty_env, vns, ks, stmts, g)
    case False{} False{} False{}:
      doms = ctr_tail(bk, C.CCtrInfo{ck, cn, cT, fam}, adt_xs_from_mty(bk, mty))
      +live_fs = zip_ctr_live_fields(xs, doms)
      JMRun{JSExprList{ctr_targs_of(live_fs), ty_env, vns, Nil{}}, Con{JKCtrObj{js_tag(ck), ctr_fnames_of(live_fs)}, ks}, stmts, g}

def js_ctr_dispatch_1(is_bool: Bool, is_u32: Bool, is_f32: Bool, is_nat: Bool, bk: C.CBook, +ck: List<&2, U32>, cn: U32, cT: C.CTerm, +fam: List<&2, U32>, +xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_bool is_u32 is_f32 is_nat:
    case True{} _ _ _:
      JMRun{JSRetExpr{pick_str(bs_eq_str(ck, "True"), "true", "false")}, ks, stmts, g}
    case False{} True{} _ _:
      js_ctr_u32(u32_from_term(C.CCtr{ck, xs}, False{}), xs, ty_env, vns, ks, stmts, g)
    case False{} False{} True{} _:
      js_ctr_f32(u32_from_term(C.CCtr{ck, xs}, True{}), xs, ty_env, vns, ks, stmts, g)
    case False{} False{} False{} True{}:
      js_ctr_nat(nat_peel(C.CCtr{ck, xs}), ty_env, vns, ks, stmts, g)
    case False{} False{} False{} False{}:
      js_ctr_dispatch_2(bs_eq_str(fam, "Char"), bs_eq_str(fam, "String"), bs_eq_str(fam, "Array"), bk, ck, cn, cT, fam, xs, mty, ty_env, vns, ks, stmts, g)

def js_ctr_lookup(mctr: Maybe<&2, C.CCtrInfo>, bk: C.CBook, ck: List<&2, U32>, xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match mctr:
    case None{}:
      JMErr{"emit error: unknown constructor"}
    case Some{C.CCtrInfo{_, cn, cT, +fam}}:
      js_ctr_dispatch_1(bs_eq_str(fam, "Bool"), bs_eq_str(fam, "U32"), bs_eq_str(fam, "F32"), bs_eq_str(fam, "Nat"), bk, ck, cn, cT, fam, xs, mty, ty_env, vns, ks, stmts, g)

def js_expr_ctr(+bk: C.CBook, +ck: List<&2, U32>, xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match bk:
    case C.CBook{_, ctrs, _, _}:
      js_ctr_lookup(C.nm_get(C.CCtrInfo, ctrs, ck), bk, ck, xs, mty, ty_env, vns, ks, stmts, g)

def lookup_vname(mv: Maybe<&2, String>, k: List<&2, U32>) -> String:
  match mv:
    case Some{got}: got
    case None{}: C.bytes_to_str(name_clean(k))

def open_bind_ty(mopen: Maybe<&2, CAllParts>, ty_env: C.IntTrie<C.CTerm>, li: U32) -> C.IntTrie<C.CTerm>:
  match mopen:
    case Some{CAllParts{_, _, _, tyA, _}}: C.it_set(C.CTerm, ty_env, li, tyA)
    case None{}: ty_env

def pick_sub_ty(same: Bool, tyB: C.CTerm, bi: U32, lk: List<&2, U32>, li: U32) -> C.CTerm:
  match same:
    case True{}:
      tyB
    case False{}:
      subst_one(tyB, bi, C.CVar{lk, li, False{}, None{}})

def open_body_ty_real(mopen: Maybe<&2, CAllParts>, lk: List<&2, U32>, li: U32) -> Maybe<&2, C.CTerm>:
  match mopen:
    case Some{CAllParts{_, _, +bi, _, tyB}}:
      +li2 = li
      Some{pick_sub_ty(U32.is_eq(bi, li2), tyB, bi, lk, li2)}
    case None{}:
      None{}

def js_make_clo(+clo_tm: C.CTerm, mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  +lp = g_fresh_local(g, C.str_to_bytes("x"))
  +arg = lp_nm(lp)
  +cp = g_fresh_clo(lp_g(lp))
  caps_str = str_join(free_var_names(clo_tm, vns), ", ")
  JMRun{JSFunc{clo_tm, mty, Con{arg, Nil{}}, ty_env, vns, Nil{}, 0}, Con{JKCloseClo{arg, gid_id(cp), caps_str, stmts}, ks}, Nil{}, gid_g(cp)}

def js_expr_lam_if(is_live: Bool, bk: C.CBook, lk: List<&2, U32>, +li: U32, lq: A.Quan, lb: C.CTerm, +mty: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_live:
    case False{}:
      +mopen = tele_open_maybe(bk, mty)
      ty_env2 = open_bind_ty(mopen, ty_env, li)
      mty2 = open_body_ty_real(mopen, lk, li)
      JMRun{JSExpr{lb, mty2, ty_env2, C.it_set(String, vns, li, "null")}, ks, stmts, g}
    case True{}:
      js_make_clo(C.CLam{lk, li, lq, lb}, mty, ty_env, vns, ks, stmts, g)

def js_step_expr_peeled(+bk: C.CBook, ta: TypedArg, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match ta:
    case TypedArg{x, +mty}:
      match x:
        case C.CVar{k, i, _, _}:
          JMRun{JSRetExpr{lookup_vname(C.it_get(String, vns, i), k)}, ks, stmts, g}
        case C.CLitNat{v}:
          JMRun{JSRetExpr{C.u32_show(v)}, ks, stmts, g}
        case C.CLitU32{v}:
          JMRun{JSRetExpr{C.u32_show(v)}, ks, stmts, g}
        case C.CLitF32{bits}:
          JMRun{JSRetExpr{f32_lit(bits)}, ks, stmts, g}
        case C.CLitStr{cs}:
          JMRun{JSRetExpr{js_str_lit(cs)}, ks, stmts, g}
        case C.CRef{rk, off}:
          js_expr_spine(bk, C.CRef{rk, off}, mty, ty_env, vns, ks, stmts, g)
        case C.CApp{fn, ax}:
          js_expr_spine(bk, C.CApp{fn, ax}, mty, ty_env, vns, ks, stmts, g)
        case C.CCtr{ck, xs}:
          js_expr_ctr(bk, ck, xs, mty, ty_env, vns, ks, stmts, g)
        case C.CLet{lks, lids, lqs, vs, body}:
          bs = zip_let_binds(lks, lids, lqs, vs)
          JMRun{JSLets{bs, body, False{}, mty, Nil{}, ty_env, vns, ty_env, vns, Nil{}}, ks, stmts, g}
        case C.CLam{+lk, +li, +lq, +lb}:
          js_expr_lam_if(fun_live(bk, C.CLam{lk, li, lq, lb}, mty, False{}), bk, lk, li, lq, lb, mty, ty_env, vns, ks, stmts, g)
        case C.CMat{mk, mh, mm}:
          js_make_clo(C.CMat{mk, mh, mm}, mty, ty_env, vns, ks, stmts, g)
        case C.CEfq{}:
          js_make_clo(C.CEfq{}, mty, ty_env, vns, ks, stmts, g)
        case _:
          JMRun{JSRetExpr{"null"}, ks, stmts, g}

def js_step_expr(bk: C.CBook, tm: C.CTerm, mty0: Maybe<&2, C.CTerm>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  js_step_expr_peeled(bk, peel_term_ty(tm, mty0), ty_env, vns, ks, stmts, g)

def js_func_lam_used(is_used: Bool, lk: List<&2, U32>, li: U32, lb: C.CTerm, mty2: Maybe<&2, C.CTerm>, e: String, rest: List<&2, String>, ty_env2: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, tl2: U32, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_used:
    case False{}:
      JMRun{JSFunc{lb, mty2, rest, ty_env2, C.it_set(String, vns, li, "null"), loop_defs, tl2}, ks, stmts, g}
    case True{}:
      +lp = g_fresh_local(g, lk)
      +nm = lp_nm(lp)
      stmt = C.flatten_rev_chunks(Con{";\n", Con{e, Con{" = ", Con{nm, Con{"  const ", Nil{}}}}}}, SNil{})
      JMRun{JSFunc{lb, mty2, rest, ty_env2, C.it_set(String, vns, li, nm), loop_defs, tl2}, ks, Con{stmt, stmts}, lp_g(lp)}

def js_func_lam_bind(is_s: Bool, lk: List<&2, U32>, +li: U32, +lb: C.CTerm, mty2: Maybe<&2, C.CTerm>, e: String, rest: List<&2, String>, ty_env2: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, tl2: U32, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_s:
    case True{}:
      JMRun{JSFunc{lb, mty2, rest, ty_env2, C.it_set(String, vns, li, e), loop_defs, tl2}, ks, stmts, g}
    case False{}:
      js_func_lam_used(var_used(li, lb), lk, li, lb, mty2, e, rest, ty_env2, vns, loop_defs, tl2, ks, stmts, g)

def js_func_lam_live(is_live: Bool, lk: List<&2, U32>, +li: U32, lq: A.Quan, lb: C.CTerm, mty: Maybe<&2, C.CTerm>, mty2: Maybe<&2, C.CTerm>, args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, ty_env2: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, tl2: U32, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_live:
    case False{}:
      JMRun{JSFunc{lb, mty2, args, ty_env2, C.it_set(String, vns, li, "null"), loop_defs, tl2}, ks, stmts, g}
    case True{}:
      match args:
        case Nil{}:
          JMRun{JSExpr{C.CLam{lk, li, lq, lb}, mty, ty_env, vns}, Con{JKReturn{}, ks}, stmts, g}
        case Con{+e, rest}:
          js_func_lam_bind(is_simple_js_var(e), lk, li, lb, mty2, e, rest, ty_env2, vns, loop_defs, tl2, ks, stmts, g)

def list_has_gt1(xs: List<&2, List<&2, U32>>) -> Bool:
  match xs:
    case Con{_, Con{_, _}}: True{}
    case _: False{}

def js_func_tail_def(mat: Maybe<&2, U32>, +k: List<&2, U32>, cargs: List<&2, TypedArg>, is_for: Bool, loop_defs: List<&2, List<&2, U32>>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match mat:
    case Some{at}:
      JMRun{JSExprList{cargs, ty_env, vns, Nil{}}, Con{JKCallLoop{at, list_has_gt1(loop_defs)}, ks}, stmts, g}
    case None{}:
      g1 = g_add_def(g_add_tail(g, k), k)
      JMRun{JSExprList{cargs, ty_env, vns, Nil{}}, Con{JKCallDef{k, is_for, True{}}, ks}, stmts, g1}

def js_func_tail_spine(sp: SpineRes, x: C.CTerm, mty: Maybe<&2, C.CTerm>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<String>, +loop_defs: List<&2, List<&2, U32>>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match sp:
    case SpDef{+k, cargs, is_for}:
      js_func_tail_def(name_list_index(loop_defs, k), k, cargs, is_for, loop_defs, ty_env, vns, ks, stmts, g)
    case SpCloApply{fn_part, arg}:
      g1 = g_add_tail(g, C.str_to_bytes("Clo~apply"))
      JMRun{JSExpr{fn_part, None{}, ty_env, vns}, Con{JKCloApplyF{arg, ty_env, vns, True{}}, ks}, stmts, g1}
    case _:
      JMRun{JSExpr{x, mty, ty_env, vns}, Con{JKReturn{}, ks}, stmts, g}

def opt_ty_or_typ(mty: Maybe<&2, C.CTerm>) -> C.CTerm:
  match mty:
    case Some{T}: T
    case None{}: C.CTyp{C.CQua{A.QLone{}}}

def js_func_body(is_ret_clo: Bool, +bk: C.CBook, +x: C.CTerm, +mty: Maybe<&2, C.CTerm>, args: List<&2, String>, +ty_env: C.IntTrie<C.CTerm>, +vns: C.IntTrie<String>, +loop_defs: List<&2, List<&2, U32>>, +tmpl_left: U32, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_ret_clo:
    case True{}:
      JMRun{JSExpr{x, mty, ty_env, vns}, Con{JKReturn{}, ks}, stmts, g}
    case False{}:
      match x:
        case C.CLam{+lk, +li, +lq, lb}:
          +mopen = tele_open_maybe(bk, mty)
          +is_t = U32.is_gt(tmpl_left, 0)
          tl2 = pick_u32(is_t, U32.sub(tmpl_left, 1), 0)
          is_live = fun_live_open(bk, mopen, lq, is_t)
          ty_env2 = open_bind_ty(mopen, ty_env, li)
          mty2 = open_body_ty_real(mopen, lk, li)
          js_func_lam_live(is_live, lk, li, lq, lb, mty, mty2, args, ty_env, ty_env2, vns, loop_defs, tl2, ks, stmts, g)
        case C.CMat{mk, mh, mm}:
          js_start_match(bk, C.CMat{mk, mh, mm}, mty, args, ty_env, vns, loop_defs, ks, stmts, g)
        case C.CEfq{}:
          js_start_match(bk, C.CEfq{}, mty, args, ty_env, vns, loop_defs, ks, stmts, g)
        case C.CLet{lks, lids, lqs, vs, body}:
          bs = zip_let_binds(lks, lids, lqs, vs)
          JMRun{JSLets{bs, body, True{}, mty, args, ty_env, vns, ty_env, vns, loop_defs}, ks, stmts, g}
        case _:
          match args:
            case Con{a0, ar}:
              match g:
                case JSGlobal{gbk, gidg, +gfr, gcd, gqd, gwk, gent, gel, gtls, ges, gef, gcl}:
                  eta = term_eta(bk, x, opt_ty_or_typ(mty), 1, tmpl_left, gfr)
                  g2 : JSGlobal = JSGlobal{gbk, gidg, U32.add(gfr, 1), gcd, gqd, gwk, gent, gel, gtls, ges, gef, gcl}
                  JMRun{JSFunc{eta, mty, Con{a0, ar}, ty_env, vns, loop_defs, 0}, ks, stmts, g2}
            case Nil{}:
              js_func_tail_spine(analyze_spine(bk, ty_env, x), x, mty, ty_env, vns, loop_defs, ks, stmts, g)

def is_ret_clo_check(args: List<&2, String>, bk: C.CBook, x: C.CTerm, mty: Maybe<&2, C.CTerm>, tmpl_left: U32) -> Bool:
  match args:
    case Nil{}:
      fun_live(bk, x, mty, U32.is_gt(tmpl_left, 0))
    case Con{_, _}:
      False{}

def js_step_func_peeled(+bk: C.CBook, ta: TypedArg, +args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, +tmpl_left: U32, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match ta:
    case TypedArg{+x, +mty}:
      js_func_body(is_ret_clo_check(args, bk, x, mty, tmpl_left), bk, x, mty, args, ty_env, vns, loop_defs, tmpl_left, ks, stmts, g)

def js_step_func(bk: C.CBook, tm: C.CTerm, mty0: Maybe<&2, C.CTerm>, args: List<&2, String>, ty_env: C.IntTrie<C.CTerm>, vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, tmpl_left: U32, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  js_step_func_peeled(bk, peel_term_ty(tm, mty0), args, ty_env, vns, loop_defs, tmpl_left, ks, stmts, g)

def let_is_on_if(q_live: Bool, lid: U32, body: C.CTerm) -> Bool:
  match q_live:
    case False{}: False{}
    case True{}: var_used(lid, body)

def js_let_one(is_on: Bool, lk: List<&2, U32>, +lid: U32, lv: C.CTerm, +mvty: Maybe<&2, C.CTerm>, rest: List<&2, LetBind>, body: C.CTerm, is_func: Bool, mty: Maybe<&2, C.CTerm>, args: List<&2, String>, +outer_te: C.IntTrie<C.CTerm>, +outer_vns: C.IntTrie<String>, new_te: C.IntTrie<C.CTerm>, new_vns: C.IntTrie<String>, loop_defs: List<&2, List<&2, U32>>, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal) -> JSMach:
  match is_on:
    case False{}:
      new_te2 = set_opt_ty(new_te, lid, mvty)
      new_vns2 = C.it_set(String, new_vns, lid, "null")
      JMRun{JSLets{rest, body, is_func, mty, args, outer_te, outer_vns, new_te2, new_vns2, loop_defs}, ks, stmts, g}
    case True{}:
      JMRun{JSExpr{lv, mvty, outer_te, outer_vns}, Con{JKLetVal{lk, lid, mvty, rest, body, is_func, mty, args, outer_te, outer_vns, new_te, new_vns, loop_defs}, ks}, stmts, g}

def branch_header(first: Bool, brest: List<&2, MatchBranch>, cond: String, stmts: List<&2, String>) -> List<&2, String>:
  match first brest:
    case True{} Nil{}:
      stmts
    case True{} Con{_, _}:
      Con{C.flatten_rev_chunks(Con{") {\n", Con{cond, Con{"  if (", Nil{}}}}, SNil{}), stmts}
    case False{} Nil{}:
      Con{"  } else {\n", stmts}
    case False{} Con{_, _}:
      Con{C.flatten_rev_chunks(Con{") {\n", Con{cond, Con{"  } else if (", Nil{}}}}, SNil{}), stmts}

def branch_has_if(first: Bool, brest: List<&2, MatchBranch>) -> Bool:
  match first brest:
    case True{} Nil{}: False{}
    case _ _: True{}

def js_step_with_bk(st: JSState, ks: List<&2, JSK>, stmts: List<&2, String>, g: JSGlobal, +bk: C.CBook) -> JSMach:
  match st:
    case JSRetExpr{expr}:
      js_ret_expr(expr, ks, stmts, g)
    case JSRetStmt{}:
      js_ret_stmt(ks, stmts, g)
    case JSExprList{xs, +ty_env, +vns, acc}:
      match xs:
        case Nil{}:
          finish_expr_list(C.rev_strs(acc, Nil{}), ks, stmts, g)
        case Con{TypedArg{ax, amty}, rest}:
          JMRun{JSExpr{ax, amty, ty_env, vns}, Con{JKListItem{rest, ty_env, vns, acc}, ks}, stmts, g}
    case JSLets{bs, +body, is_func, mty, args, +outer_te, outer_vns, new_te, new_vns, loop_defs}:
      match bs:
        case Nil{}:
          match is_func:
            case True{}:
              JMRun{JSFunc{body, mty, args, new_te, new_vns, loop_defs, 0}, ks, stmts, g}
            case False{}:
              JMRun{JSExpr{body, mty, new_te, new_vns}, ks, stmts, g}
        case Con{LetBind{lk, +lid, lq, +lv}, rest}:
          is_on = let_is_on_if(quan_is_live(lq), lid, body)
          mvty = infer_ty(bk, outer_te, lv)
          js_let_one(is_on, lk, lid, lv, mvty, rest, body, is_func, mty, args, outer_te, outer_vns, new_te, new_vns, loop_defs, ks, stmts, g)
    case JSBranches{bs, +first, +rest_args, +ty_env, +vns, +loop_defs}:
      match bs:
        case Nil{}:
          JMRun{JSRetStmt{}, ks, stmts, g}
        case Con{MatchBranch{cond, b_body, b_mty, b_flds}, +brest}:
          stmts1 = branch_header(first, brest, cond, stmts)
          has_if = branch_has_if(first, brest)
          b_args = app_strs(b_flds, rest_args)
          JMRun{JSFunc{b_body, b_mty, b_args, ty_env, vns, loop_defs, 0}, Con{JKBranchNext{brest, rest_args, ty_env, vns, loop_defs, has_if}, ks}, stmts1, g}
    case JSExpr{tm, mty, ty_env, vns}:
      js_step_expr(bk, tm, mty, ty_env, vns, ks, stmts, g)
    case JSFunc{tm, mty, args, ty_env, vns, loop_defs, tmpl_left}:
      js_step_func(bk, tm, mty, args, ty_env, vns, loop_defs, tmpl_left, ks, stmts, g)

def js_step(st: JSState, ks: List<&2, JSK>, stmts: List<&2, String>, +g: JSGlobal) -> JSMach:
  js_step_with_bk(st, ks, stmts, g, g_book(g))

type RunBodyRes is Data:
  RBOk{stmts: List<&2, String>, g: JSGlobal}
  RBErr{msg: String}

def js_loop(fuel: Nat, m: JSMach) -> RunBodyRes:
  match fuel:
    case 0n:
      RBErr{"emit error: js_loop out of fuel"}
    case 1n+f:
      match m:
        case JMDone{stmts, g}:
          RBOk{stmts, g}
        case JMErr{msg}:
          RBErr{msg}
        case JMRun{st, ks, stmts, g}:
          js_loop(f, js_step(st, ks, stmts, g))

# ---- Top-Level Def Emitter (js_def, foreign defs, tail loops) ----

def host_wrap_in(is_nat: Bool, is_f32: Bool, is_u32: Bool, x: String) -> String:
  match is_nat is_f32 is_u32:
    case True{} _ _:
      C.flatten_rev_chunks(Con{")", Con{x, Con{"nat_in(", Nil{}}}}, SNil{})
    case False{} True{} _:
      C.flatten_rev_chunks(Con{")", Con{x, Con{"Math.fround(", Nil{}}}}, SNil{})
    case False{} False{} True{}:
      C.flatten_rev_chunks(Con{" >>> 0)", Con{x, Con{"(", Nil{}}}}, SNil{})
    case False{} False{} False{}:
      x

def host_wrap_adt_if(is_text: Bool, is_out: Bool, +k: List<&2, U32>, x: String) -> String:
  match is_text is_out:
    case True{} True{}:
      C.flatten_rev_chunks(Con{")", Con{x, Con{"str_out(", Nil{}}}}, SNil{})
    case True{} False{}:
      C.flatten_rev_chunks(Con{")", Con{x, Con{"str_in(", Nil{}}}}, SNil{})
    case False{} True{}:
      x
    case False{} False{}:
      host_wrap_in(bs_eq_str(k, "Nat"), bs_eq_str(k, "F32"), bs_eq_str(k, "U32"), x)

def host_wrap_parts(ma: Maybe<&2, ADTParts>, x: String, is_out: Bool) -> String:
  match ma:
    case None{}:
      x
    case Some{ADTParts{+k, _}}:
      host_wrap_adt_if(Bool.or(bs_eq_str(k, "Char"), bs_eq_str(k, "String")), is_out, k, x)

def host_wrap(bk: C.CBook, mA: Maybe<&2, C.CTerm>, x: String, is_out: Bool) -> String:
  host_wrap_parts(ty_adt_maybe(bk, mA), x, is_out)

def ends_with_js_rev(rev_p: List<&2, U32>) -> Bool:
  match rev_p:
    case Con{115, Con{106, Con{46, _}}}:
      True{}
    case _:
      False{}

def find_js_step(rest: List<&2, List<&2, U32>>, ok: Bool, p: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match rest ok:
    case _ True{}:
      Some{LD.path_normalize(p)}
    case Nil{} False{}:
      None{}
    case Con{+p2, r2} False{}:
      find_js_step(r2, ends_with_js_rev(C.rev_u32(p2, Nil{})), p2)

def find_js_path(fps: List<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match fps:
    case Nil{}:
      None{}
    case Con{+p, rest}:
      find_js_step(rest, ends_with_js_rev(C.rev_u32(p, Nil{})), p)

def last_dom(xs: List<&2, CDom>) -> Maybe<&2, CDom>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, Nil{}}:
      Some{x}
    case Con{_, rest}:
      last_dom(rest)

type ParamListOut is Data:
  ParamListOut{params: List<&2, String>, g: JSGlobal}

def pl_ps(x: ParamListOut) -> List<&2, String>:
  match x:
    case ParamListOut{p, _}: p

def pl_g(x: ParamListOut) -> JSGlobal:
  match x:
    case ParamListOut{_, g}: g

def alloc_params_go(doms: List<&2, CDom>, g: JSGlobal, acc: List<&2, String>) -> ParamListOut:
  match doms:
    case Nil{}:
      ParamListOut{C.rev_strs(acc, Nil{}), g}
    case Con{CDom{_, k, _, _}, rest}:
      +lp = g_fresh_local(g, k)
      alloc_params_go(rest, lp_g(lp), Con{lp_nm(lp), acc})

type NumListSt is Data:
  NLCont{i: U32, acc: List<&2, String>}
  NLDone{res: List<&2, String>}

def num_list_step(done: Bool, pfx: String, +i: U32, acc: List<&2, String>) -> NumListSt:
  match done:
    case True{}:
      NLDone{C.rev_strs(acc, Nil{})}
    case False{}:
      nm = C.flatten_rev_chunks(Con{C.u32_show(i), Con{pfx, Nil{}}}, SNil{})
      NLCont{U32.add(i, 1), Con{nm, acc}}

def num_params_loop(fuel: Nat, +n: U32, +pfx: String, st: NumListSt) -> List<&2, String>:
  match fuel st:
    case 0n NLCont{_, acc}:
      C.rev_strs(acc, Nil{})
    case 0n NLDone{res}:
      res
    case 1n+f NLDone{res}:
      res
    case 1n+f NLCont{+i, acc}:
      num_params_loop(f, n, pfx, num_list_step(U32.is_ge(i, n), pfx, i, acc))

def dollar_params(n: U32) -> List<&2, String>:
  num_params_loop(10000n, n, "$", NLCont{0, Nil{}})

def a_params(n: U32) -> List<&2, String>:
  num_params_loop(10000n, n, "a", NLCont{0, Nil{}})

def fun_live_len(mf: Maybe<&2, FunInfo>) -> U32:
  match mf:
    case Some{FunInfo{_, _, n, _, _, _, _, _}}: n
    case None{}: 0

def max_loop_arity(+bk: C.CBook, loop: List<&2, List<&2, U32>>, best: U32) -> U32:
  match loop:
    case Nil{}:
      best
    case Con{d, rest}:
      max_loop_arity(bk, rest, u32_max(best, fun_live_len(fun_of(bk, d))))

def zip_host_args(+bk: C.CBook, doms: List<&2, CDom>, ps: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match doms ps:
    case Con{CDom{_, _, _, tyA}, dr} Con{p, pr}:
      zip_host_args(bk, dr, pr, Con{host_wrap(bk, Some{tyA}, p, True{}), acc})
    case _ _:
      C.rev_strs(acc, Nil{})

def emit_const_binds(ps: List<&2, String>, +idx: U32, acc: List<&2, String>) -> List<&2, String>:
  match ps:
    case Nil{}:
      acc
    case Con{p, rest}:
      line = C.flatten_rev_chunks(Con{";\n", Con{C.u32_show(idx), Con{" = $", Con{p, Con{"  const ", Nil{}}}}}}, SNil{})
      emit_const_binds(rest, U32.add(idx, 1), Con{line, acc})

def emit_loop_case_one(mf: Maybe<&2, FunInfo>, +loop: List<&2, List<&2, U32>>, idx: U32, multi: Bool, stmts: List<&2, String>, g: JSGlobal) -> RunBodyRes:
  match mf:
    case Some{FunInfo{_, live, _, _, False{}, Some{body}, dT, dx}}:
      +plo = alloc_params_go(live, g, Nil{})
      +ps = pl_ps(plo)
      hdr = pick_str(multi, C.flatten_rev_chunks(Con{": {\n", Con{C.u32_show(idx), Con{"case ", Nil{}}}}, SNil{}), "{\n")
      s1 = emit_const_binds(ps, 0, Con{hdr, stmts})
      js_loop(10000000n, JMRun{JSFunc{body, Some{dT}, ps, C.ITEmp{}, C.ITEmp{}, loop, dx}, Nil{}, s1, pl_g(plo)})
    case _:
      RBErr{"emit error: missing loop def"}

type LCSt is Data:
  LCCont{rem: List<&2, List<&2, U32>>, idx: U32, stmts: List<&2, String>, g: JSGlobal}
  LCDone{res: RunBodyRes}

def lc_after_one(rb: RunBodyRes, rest: List<&2, List<&2, U32>>, idx: U32) -> LCSt:
  match rb:
    case RBErr{msg}:
      LCDone{RBErr{msg}}
    case RBOk{s2, g2}:
      LCCont{rest, U32.add(idx, 1), Con{"}\n", s2}, g2}

def emit_loop_cases_loop(fuel: Nat, +bk: C.CBook, +loop: List<&2, List<&2, U32>>, +multi: Bool, st: LCSt) -> RunBodyRes:
  match fuel st:
    case 0n _:
      RBErr{"emit error: loop cases out of fuel"}
    case 1n+f LCDone{res}:
      res
    case 1n+f LCCont{Nil{}, _, stmts, g}:
      RBOk{stmts, g}
    case 1n+f LCCont{Con{d, rest}, +idx, stmts, g}:
      emit_loop_cases_loop(f, bk, loop, multi, lc_after_one(emit_loop_case_one(fun_of(bk, d), loop, idx, multi, stmts, g), rest, idx))

def emit_loop_cases_go(bk: C.CBook, loop: List<&2, List<&2, U32>>, rem: List<&2, List<&2, U32>>, idx: U32, multi: Bool, stmts: List<&2, String>, g: JSGlobal) -> RunBodyRes:
  emit_loop_cases_loop(10000n, bk, loop, multi, LCCont{rem, idx, stmts, g})

def fk_open_dom(mo: Maybe<&2, CAllParts>) -> Maybe<&2, C.CTerm>:
  match mo:
    case Some{CAllParts{_, _, _, kA, _}}: Some{kA}
    case None{}: None{}

def fk_last_dom(md: Maybe<&2, CDom>, bk: C.CBook) -> Maybe<&2, C.CTerm>:
  match md:
    case Some{CDom{_, _, _, kT}}:
      fk_open_dom(tele_open(bk, kT))
    case None{}:
      None{}

def foreign_kont_arg_ty(bk: C.CBook, tu: TeleOut) -> Maybe<&2, C.CTerm>:
  match tu:
    case TeleOut{doms, _}:
      fk_last_dom(last_dom(doms), bk)

def emit_foreign_with_path(mjsp: Maybe<&2, List<&2, U32>>, +bk: C.CBook, +k: List<&2, U32>, T: C.CTerm, +live: List<&2, CDom>, ns: List<&2, U32>, fid: String, g1: JSGlobal) -> RunBodyRes:
  match mjsp:
    case None{}:
      RBErr{C.flatten_rev_chunks(Con{C.bytes_to_str(name_key(k)), Con{"a foreign def without a .js import: ", Nil{}}}, SNil{})}
    case Some{jsp}:
      g2 = g_add_eff(g1, jsp, ns)
      +plo = alloc_params_go(live, g2, Nil{})
      +ps = pl_ps(plo)
      +lp = g_fresh_local(pl_g(plo), C.str_to_bytes("k"))
      +kparam = lp_nm(lp)
      all_ps = app_strs(ps, Con{kparam, Nil{}})
      hargs = zip_host_args(bk, live, ps, Nil{})
      kx = host_wrap(bk, foreign_kont_arg_ty(bk, tele_unbind(bk, T)), "x", False{})
      fn_code = C.flatten_rev_chunks(Con{") };\n}\n\n", Con{kx, Con{"(", Con{kparam, Con{"], kont: (x) => ", Con{str_join(hargs, ", "), Con{", args: [", Con{js_str_lit(k), Con{") {\n  return { $: ", Con{str_join(all_ps, ", "), Con{"(", Con{fid, Con{"function ", Nil{}}}}}}}}}}}}}}, SNil{})
      RBOk{Con{fn_code, Nil{}}, lp_g(lp)}

def opt_u32_or0(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{i}: i
    case None{}: 0

def wrap_rb_close(rb: RunBodyRes, sfx: String) -> RunBodyRes:
  match rb:
    case RBErr{msg}: RBErr{msg}
    case RBOk{s1, g3}: RBOk{Con{sfx, s1}, g3}

def emit_normal_with_loop(lp: List<&2, List<&2, U32>>, +bk: C.CBook, k: List<&2, U32>, T: C.CTerm, body: C.CTerm, live: List<&2, CDom>, dx: U32, fid: String, g1: JSGlobal) -> RunBodyRes:
  match lp:
    case Nil{}:
      +plo = alloc_params_go(live, g1, Nil{})
      +ps = pl_ps(plo)
      hdr = C.flatten_rev_chunks(Con{") {\n", Con{str_join(ps, ", "), Con{"(", Con{fid, Con{"function ", Nil{}}}}}}, SNil{})
      wrap_rb_close(js_loop(10000000n, JMRun{JSFunc{body, Some{T}, ps, C.ITEmp{}, C.ITEmp{}, Nil{}, dx}, Nil{}, Con{hdr, Nil{}}, pl_g(plo)}), "}\n\n")
    case Con{a, rest}:
      +full_lp : List<&2, List<&2, U32>> = Con{a, rest}
      max_n = max_loop_arity(bk, full_lp, 0)
      dps = dollar_params(max_n)
      +multi = list_has_gt1(full_lp)
      at = opt_u32_or0(name_list_index(full_lp, k))
      hdr = C.flatten_rev_chunks(Con{") {\n", Con{str_join(dps, ", "), Con{"(", Con{fid, Con{"function ", Nil{}}}}}}, SNil{})
      pc_line = pick_str(multi, C.flatten_rev_chunks(Con{";\nfor (;;) switch ($pc) {\n", Con{C.u32_show(at), Con{"  let $pc = ", Nil{}}}}, SNil{}), "for (;;) {\n")
      s0 : List<&2, String> = Con{pc_line, Con{hdr, Nil{}}}
      wrap_rb_close(emit_loop_cases_go(bk, full_lp, full_lp, 0, multi, s0, g1), "}\n}\n\n")

def emit_def_body_kind(is_for: Bool, +bk: C.CBook, +k: List<&2, U32>, T: C.CTerm, mv: Maybe<&2, C.CTerm>, mf: Maybe<&2, List<&2, List<&2, U32>>>, live: List<&2, CDom>, dx: U32, ns: List<&2, U32>, fid: String, g1: JSGlobal) -> RunBodyRes:
  match is_for:
    case True{}:
      match mf:
        case Some{fps}:
          emit_foreign_with_path(find_js_path(fps), bk, k, T, live, ns, fid, g1)
        case None{}:
          RBErr{"emit error: internal foreign mismatch"}
    case False{}:
      match mv:
        case None{}:
          RBErr{"emit error: missing def body"}
        case Some{body}:
          emit_normal_with_loop(loop_of(bk, k), bk, k, T, body, live, dx, fid, g1)

def emit_def_with_fun(mfun: Maybe<&2, FunInfo>, bk: C.CBook, +k: List<&2, U32>, T: C.CTerm, mv: Maybe<&2, C.CTerm>, mf: Maybe<&2, List<&2, List<&2, U32>>>, ns: List<&2, U32>, g: JSGlobal) -> RunBodyRes:
  match mfun:
    case None{}:
      RBErr{C.flatten_rev_chunks(Con{C.bytes_to_str(name_key(k)), Con{"emit error: cannot emit unfilled law ", Nil{}}}, SNil{})}
    case Some{FunInfo{_, live, _, _, is_for, _, _, dx}}:
      +gp = g_name_id(g, C.str_to_bytes("$"), k)
      emit_def_body_kind(is_for, bk, k, T, mv, mf, live, dx, ns, gid_id(gp), gid_g(gp))

def emit_def_tld(mt: Maybe<&2, C.CTLD>, +bk: C.CBook, +k: List<&2, U32>, g: JSGlobal) -> RunBodyRes:
  match mt:
    case Some{C.CDefDecl{_, _, T, mv, _, _, mf, ns, _}}:
      emit_def_with_fun(fun_of(bk, k), bk, k, T, mv, mf, ns, g)
    case _:
      RBErr{"emit error: unknown def"}

def emit_def_js(+bk: C.CBook, +k: List<&2, U32>, g0: JSGlobal) -> RunBodyRes:
  match bk:
    case C.CBook{tlds, _, _, _}:
      emit_def_tld(C.nm_get(C.CTLD, tlds, k), bk, k, g_set_cur_def(g0, k))

# ---- Pure Main Show Generator ----

type ShowState is Data:
  ShowState{seen: C.NameMap<String>, count: U32, chunks: List<&2, String>}

def term_key_bs(t: C.CTerm) -> List<&2, U32>:
  C.str_to_bytes(C.flatten_rev_chunks(C.emit_term_chunks(t, Nil{}), SNil{}))

def show_field_wrap(fn_expr: String, x_expr: String, o_lit: String) -> String:
  C.flatten_rev_chunks(Con{")", Con{o_lit, Con{", ", Con{x_expr, Con{"(", Con{fn_expr, Nil{}}}}}}}, SNil{})

type ShowWork is Data:
  SWExpr{T: C.CTerm, x_expr: String, o_lit: String}
  SWCtrs{cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, fname: String, first: Bool, acc: List<&2, String>}
  SWFields{ck: List<&2, U32>, doms: List<&2, CDom>, idx: U32, acc: List<&2, String>}
  SWRet{expr: String}

type ShowK is Data:
  SKArray{x_expr: String}
  SKFieldItem{ck: List<&2, U32>, rest: List<&2, CDom>, idx: U32, acc: List<&2, String>}
  SKCtrBody{ck: List<&2, U32>, rest_cs: List<&2, C.CCtrInfo>, adt_xs: List<&2, C.CTerm>, fname: String, first: Bool, acc: List<&2, String>}
  SKFinishDef{fname: String, x_expr: String, o_lit: String}

type ShowMach is Data:
  SHMRun{st: ShowWork, ks: List<&2, ShowK>, ss: ShowState}
  SHMDone{expr: String, ss: ShowState}
  SHMErr{msg: String}

def show_ctr_open_if(is_tup: Bool, is_nil: Bool, is_con: Bool, ck: List<&2, U32>) -> String:
  match is_tup is_nil is_con:
    case True{} _ _: "(o === \"(\" ? \"\" : \"(\")"
    case False{} True{} _: "(o === \"[\" ? \"\" : \"[\")"
    case False{} False{} True{}: "(o === \"[\" ? \", \" : \"[\")"
    case False{} False{} False{}: js_str_lit(C.rev_u32_app(name_key(ck), Con{123, Nil{}}))

def show_ctr_open(+ck: List<&2, U32>) -> String:
  show_ctr_open_if(bs_eq_str(ck, "Tuple"), bs_eq_str(ck, "Nil"), bs_eq_str(ck, "Con"), ck)

def show_ctr_close_if(is_tup: Bool, is_list: Bool) -> String:
  match is_tup is_list:
    case True{} _: "(o === \"(\" ? \"\" : \")\")"
    case False{} True{}: "(o === \"[\" ? \"\" : \"]\")"
    case False{} False{}: "\"}\""

def show_ctr_close(+ck: List<&2, U32>) -> String:
  show_ctr_close_if(bs_eq_str(ck, "Tuple"), Bool.or(bs_eq_str(ck, "Nil"), bs_eq_str(ck, "Con")))

def show_field_o_if(is1: Bool, is_tup: Bool, is_con: Bool) -> String:
  match is1 is_tup is_con:
    case True{} True{} _: "\"(\""
    case True{} False{} True{}: "\"[\""
    case _ _ _: "\"\""

def show_field_o(+ck: List<&2, U32>, idx: U32) -> String:
  show_field_o_if(U32.is_eq(idx, 1), bs_eq_str(ck, "Tuple"), bs_eq_str(ck, "Con"))

def show_field_sep(+ck: List<&2, U32>, idx: U32) -> String:
  pick_str(Bool.or(U32.is_eq(idx, 0), bs_eq_str(ck, "Con")), "", " + \", \"")

def show_field_live(is_live: Bool, +ck: List<&2, U32>, fk: List<&2, U32>, tyA: C.CTerm, frest: List<&2, CDom>, +idx: U32, acc: List<&2, String>, ks: List<&2, ShowK>, ss: ShowState) -> ShowMach:
  match is_live:
    case False{}:
      SHMErr{"main's type cannot be printed (an erased field)"}
    case True{}:
      rd = C.flatten_rev_chunks(Con{"]", Con{js_str_lit(fk), Con{"x[", Nil{}}}}, SNil{})
      SHMRun{SWExpr{tyA, rd, show_field_o(ck, idx)}, Con{SKFieldItem{ck, frest, idx, acc}, ks}, ss}

def show_adt_tld(mt: Maybe<&2, C.CTLD>, adt_xs: List<&2, C.CTerm>, tkey: List<&2, U32>, x_expr: String, o_lit: String, ks: List<&2, ShowK>, seen: C.NameMap<String>, +cnt: U32, chunks: List<&2, String>) -> ShowMach:
  match mt:
    case Some{C.CADTDecl{_, _, _, cs, _}}:
      +fname = C.flatten_rev_chunks(Con{C.u32_show(cnt), Con{"$show_", Nil{}}}, SNil{})
      ss2 : ShowState = ShowState{C.nm_set(String, seen, tkey, fname), U32.add(cnt, 1), chunks}
      SHMRun{SWCtrs{cs, adt_xs, fname, True{}, Nil{}}, Con{SKFinishDef{fname, x_expr, o_lit}, ks}, ss2}
    case _:
      SHMErr{"main's type cannot be printed"}

def show_adt_seen(ms: Maybe<&2, String>, bk: C.CBook, adt_k: List<&2, U32>, adt_xs: List<&2, C.CTerm>, tkey: List<&2, U32>, x_expr: String, o_lit: String, ks: List<&2, ShowK>, seen: C.NameMap<String>, cnt: U32, chunks: List<&2, String>) -> ShowMach:
  match ms:
    case Some{fn_nm}:
      SHMRun{SWRet{show_field_wrap(fn_nm, x_expr, o_lit)}, ks, ShowState{seen, cnt, chunks}}
    case None{}:
      match bk:
        case C.CBook{tlds, _, _, _}:
          show_adt_tld(C.nm_get(C.CTLD, tlds, adt_k), adt_xs, tkey, x_expr, o_lit, ks, seen, cnt, chunks)

def show_adt_open_ss(ss: ShowState, bk: C.CBook, adt_k: List<&2, U32>, adt_xs: List<&2, C.CTerm>, +tkey: List<&2, U32>, x_expr: String, o_lit: String, ks: List<&2, ShowK>) -> ShowMach:
  match ss:
    case ShowState{+seen, cnt, chunks}:
      show_adt_seen(C.nm_get(String, seen, tkey), bk, adt_k, adt_xs, tkey, x_expr, o_lit, ks, seen, cnt, chunks)

def show_adt_dispatch_2(is_str: Bool, is_bool: Bool, is_arr: Bool, is_ioop: Bool, bk: C.CBook, adt_k: List<&2, U32>, adt_xs: List<&2, C.CTerm>, w: C.CTerm, x_expr: String, o_lit: String, ks: List<&2, ShowK>, ss: ShowState) -> ShowMach:
  match is_str is_bool is_arr is_ioop:
    case True{} _ _ _:
      SHMRun{SWRet{C.flatten_rev_chunks(Con{")", Con{x_expr, Con{"show_str(", Nil{}}}}, SNil{})}, ks, ss}
    case False{} True{} _ _:
      SHMRun{SWRet{C.flatten_rev_chunks(Con{" ? \"True{}\" : \"False{}\")", Con{x_expr, Con{"(", Nil{}}}}, SNil{})}, ks, ss}
    case False{} False{} True{} _:
      match adt_xs:
        case Con{elem_ty, _}:
          SHMRun{SWExpr{elem_ty, "y", "\"\""}, Con{SKArray{x_expr}, ks}, ss}
        case Nil{}:
          SHMErr{"main's type cannot be printed (malformed Array)"}
    case False{} False{} False{} True{}:
      SHMErr{"main's type cannot be printed (IO.OP)"}
    case False{} False{} False{} False{}:
      show_adt_open_ss(ss, bk, adt_k, adt_xs, term_key_bs(w), x_expr, o_lit, ks)

def show_adt_dispatch_1(is_u32: Bool, is_f32: Bool, is_nat: Bool, is_chr: Bool, bk: C.CBook, +adt_k: List<&2, U32>, adt_xs: List<&2, C.CTerm>, w: C.CTerm, x_expr: String, o_lit: String, ks: List<&2, ShowK>, ss: ShowState) -> ShowMach:
  match is_u32 is_f32 is_nat is_chr:
    case True{} _ _ _:
      SHMRun{SWRet{C.flatten_rev_chunks(Con{")", Con{x_expr, Con{"String(", Nil{}}}}, SNil{})}, ks, ss}
    case False{} True{} _ _:
      SHMRun{SWRet{C.flatten_rev_chunks(Con{")", Con{x_expr, Con{"show_f32(", Nil{}}}}, SNil{})}, ks, ss}
    case False{} False{} True{} _:
      SHMRun{SWRet{C.flatten_rev_chunks(Con{") + \"n\")", Con{x_expr, Con{"(String(", Nil{}}}}, SNil{})}, ks, ss}
    case False{} False{} False{} True{}:
      SHMRun{SWRet{C.flatten_rev_chunks(Con{")", Con{x_expr, Con{"show_char(", Nil{}}}}, SNil{})}, ks, ss}
    case False{} False{} False{} False{}:
      show_adt_dispatch_2(bs_eq_str(adt_k, "String"), bs_eq_str(adt_k, "Bool"), bs_eq_str(adt_k, "Array"), bs_eq_str(adt_k, "IO.OP"), bk, adt_k, adt_xs, w, x_expr, o_lit, ks, ss)

def show_expr_wnf(w: C.CTerm, bk: C.CBook, x_expr: String, o_lit: String, ks: List<&2, ShowK>, ss: ShowState) -> ShowMach:
  match w:
    case C.CEql{_, _, _}:
      SHMRun{SWRet{"\"{==}\""}, ks, ss}
    case C.CADT{+adt_k, +adt_xs, r}:
      show_adt_dispatch_1(bs_eq_str(adt_k, "U32"), bs_eq_str(adt_k, "F32"), bs_eq_str(adt_k, "Nat"), bs_eq_str(adt_k, "Char"), bk, adt_k, adt_xs, C.CADT{adt_k, adt_xs, r}, x_expr, o_lit, ks, ss)
    case _:
      SHMErr{"main's type cannot be printed"}

def show_step(+bk: C.CBook, st: ShowWork, ks: List<&2, ShowK>, ss: ShowState) -> ShowMach:
  match st:
    case SWRet{expr}:
      match ks:
        case Nil{}:
          SHMDone{expr, ss}
        case Con{SKArray{x_expr}, rest}:
          res = C.flatten_rev_chunks(Con{").join(\", \") + \"]\")", Con{expr, Con{".map((y) => ", Con{x_expr, Con{"(\"[\" + ", Nil{}}}}}}, SNil{})
          SHMRun{SWRet{res}, rest, ss}
        case Con{SKFieldItem{+ck, frest, +idx, acc}, rest}:
          sep = show_field_sep(ck, idx)
          SHMRun{SWFields{ck, frest, U32.add(idx, 1), Con{expr, Con{" + ", Con{sep, acc}}}}, rest, ss}
        case Con{SKCtrBody{ck, rest_cs, adt_xs, fname, first, acc}, rest}:
          cond = C.flatten_rev_chunks(Con{js_str_lit(js_tag(ck)), Con{"x.$ === ", Nil{}}}, SNil{})
          kw = pick_str(first, "  if (", "  else if (")
          line = C.flatten_rev_chunks(Con{";\n", Con{expr, Con{") return ", Con{cond, Con{kw, Nil{}}}}}}, SNil{})
          SHMRun{SWCtrs{rest_cs, adt_xs, fname, False{}, Con{line, acc}}, rest, ss}
        case Con{SKFinishDef{+fname, x_expr, o_lit}, rest}:
          match ss:
            case ShowState{seen, cnt, chunks}:
              def_str = C.flatten_rev_chunks(Con{"}\n\n", Con{expr, Con{"(x, o) {\n", Con{fname, Con{"function ", Nil{}}}}}}, SNil{})
              SHMRun{SWRet{show_field_wrap(fname, x_expr, o_lit)}, rest, ShowState{seen, cnt, Con{def_str, chunks}}}
    case SWFields{+ck, doms, idx, acc}:
      match doms:
        case Nil{}:
          SHMRun{SWRet{C.flatten_rev_chunks(Con{show_ctr_close(ck), Con{" + ", acc}}, SNil{})}, ks, ss}
        case Con{CDom{q, fk, _, tyA}, frest}:
          show_field_live(quan_is_live(q), ck, fk, tyA, frest, idx, acc, ks, ss)
    case SWCtrs{cs, +adt_xs, fname, first, acc}:
      match cs:
        case Nil{}:
          SHMRun{SWRet{C.flatten_rev_chunks(acc, SNil{})}, ks, ss}
        case Con{C.CCtrInfo{+ck, cn, cT, fam}, rest_cs}:
          doms = ctr_tail(bk, C.CCtrInfo{ck, cn, cT, fam}, Some{adt_xs})
          SHMRun{SWFields{ck, doms, 0, Con{show_ctr_open(ck), Nil{}}}, Con{SKCtrBody{ck, rest_cs, adt_xs, fname, first, acc}, ks}, ss}
    case SWExpr{T, x_expr, o_lit}:
      show_expr_wnf(ty_wnf(bk, T), bk, x_expr, o_lit, ks, ss)

type ShowGenRes is Data:
  SGOk{expr: String, defs: List<&2, String>}
  SGErr{msg: String}

def show_loop(fuel: Nat, +bk: C.CBook, m: ShowMach) -> ShowGenRes:
  match fuel:
    case 0n:
      SGErr{"emit error: show generator out of fuel"}
    case 1n+f:
      match m:
        case SHMDone{expr, ShowState{_, _, chunks}}:
          SGOk{expr, C.rev_strs(chunks, Nil{})}
        case SHMErr{msg}:
          SGErr{msg}
        case SHMRun{st, ks, ss}:
          show_loop(f, bk, show_step(bk, st, ks, ss))

def gen_show_for_type(bk: C.CBook, T: C.CTerm) -> ShowGenRes:
  show_loop(100000n, bk, SHMRun{SWExpr{T, "_r", "\"\""}, Nil{}, ShowState{C.nm_emp(String), 0, Nil{}}})

# ---- Entries, Jumps Closure & Worklist Loop ----

def build_rev_tails_go(nodes: List<&2, List<&2, U32>>, +tails: C.NameMap<List<&2, List<&2, U32>>>, rev: C.NameMap<List<&2, List<&2, U32>>>) -> C.NameMap<List<&2, List<&2, U32>>>:
  match nodes:
    case Nil{}:
      rev
    case Con{+u, rest}:
      build_rev_tails_go(rest, tails, add_rev_edges(rev, u, adj_get(tails, u)))

type EntriesOut is Data:
  EntriesOut{chunks: List<&2, String>, g: JSGlobal}

def entry_line_if(is_jmp: Bool, bk: C.CBook, k: List<&2, U32>, f_id: String, g_id: String) -> String:
  match is_jmp:
    case True{}:
      +ps = str_join(a_params(fun_live_len(fun_of(bk, k))), ", ")
      C.flatten_rev_chunks(Con{"));\n", Con{ps, Con{"(", Con{f_id, Con{") => run_loop(", Con{ps, Con{" = (", Con{g_id, Con{"const ", Nil{}}}}}}}}}}, SNil{})
    case False{}:
      C.flatten_rev_chunks(Con{";\n", Con{f_id, Con{" = ", Con{g_id, Con{"const ", Nil{}}}}}}, SNil{})

def eo_chunks(x: EntriesOut) -> List<&2, String>:
  match x:
    case EntriesOut{c, _}: c

def eo_g(x: EntriesOut) -> JSGlobal:
  match x:
    case EntriesOut{_, g}: g

def emit_entries_go(+bk: C.CBook, ks: List<&2, List<&2, U32>>, +jumps: List<&2, List<&2, U32>>, g: JSGlobal, acc: List<&2, String>) -> EntriesOut:
  match ks:
    case Nil{}:
      EntriesOut{C.rev_strs(acc, Nil{}), g}
    case Con{+k, rest}:
      +gp1 = g_name_id(g, C.str_to_bytes("$"), k)
      +gp2 = g_name_id(gid_g(gp1), C.str_to_bytes("$$"), k)
      line = entry_line_if(name_list_has(jumps, k), bk, k, gid_id(gp1), gid_id(gp2))
      emit_entries_go(bk, rest, jumps, gid_g(gp2), Con{line, acc})

type WorkRes is Data:
  WorkOk{funs: List<&2, String>, emitted: List<&2, List<&2, U32>>, g: JSGlobal}
  WorkErr{msg: String}

type WLStep is Data:
  WLCont{emitted: List<&2, List<&2, U32>>, acc_funs: List<&2, String>, g: JSGlobal}
  WLDone{res: WorkRes}

def wl_after_emit(rb: RunBodyRes, k: List<&2, U32>, emitted: List<&2, List<&2, U32>>, acc_funs: List<&2, String>) -> WLStep:
  match rb:
    case RBErr{msg}:
      WLDone{WorkErr{msg}}
    case RBOk{stmts_rev, g2}:
      WLCont{Con{k, emitted}, Con{C.flatten_rev_chunks(stmts_rev, SNil{}), acc_funs}, g2}

def wl_step(bk: C.CBook, emitted: List<&2, List<&2, U32>>, acc_funs: List<&2, String>, g: JSGlobal) -> WLStep:
  match g:
    case JSGlobal{gbk, gidg, gfr, gcd, gqd, wk, gent, gel, gtls, ges, gef, gcl}:
      match wk:
        case Nil{}:
          WLDone{WorkOk{acc_funs, emitted, JSGlobal{gbk, gidg, gfr, gcd, gqd, Nil{}, gent, gel, gtls, ges, gef, gcl}}}
        case Con{+k, wrest}:
          g1 : JSGlobal = JSGlobal{gbk, gidg, gfr, gcd, gqd, wrest, gent, gel, gtls, ges, gef, gcl}
          wl_after_emit(emit_def_js(bk, k, g1), k, emitted, acc_funs)

def worklist_loop(fuel: Nat, +bk: C.CBook, st: WLStep) -> WorkRes:
  match fuel st:
    case 0n _:
      WorkErr{"emit error: worklist out of fuel"}
    case 1n+f WLDone{res}:
      res
    case 1n+f WLCont{emitted, acc_funs, g}:
      worklist_loop(f, bk, wl_step(bk, emitted, acc_funs, g))

# ---- Pure Compile Driver ----

type CompileJSRes is Data:
  CJSOk{prog_chunks: List<&2, String>, eff_reqs: List<&2, EffReq>, is_pure: Bool}
  CJSErr{msg: String}

def compile_finish_pure(sg: ShowGenRes, prog0: List<&2, String>, main_id: String, effs: List<&2, EffReq>) -> CompileJSRes:
  match sg:
    case SGErr{msg}:
      CJSErr{msg}
    case SGOk{show_expr, show_defs}:
      main_wrap = C.flatten_rev_chunks(
        Con{" + \"\\n\")); return k({$: \"Unit\"}); });\n", Con{show_expr, Con{"()); io_std(io_bytes(", Con{main_id, Con{"\ncli(process.argv.slice(1));\nio_exit(() => (k) => { const _r = run_loop(", Nil{}}}}}},
        SNil{}
      )
      prog1 = app_strs(prog0, app_strs(RJS.runtime_show_js(), app_strs(show_defs, app_strs(RJS.runtime_main_js(), Con{main_wrap, Nil{}}))))
      CJSOk{prog1, effs, True{}}

def compile_finish_mode(is_io: Bool, bk: C.CBook, main_T: C.CTerm, prog0: List<&2, String>, main_id: String, effs: List<&2, EffReq>) -> CompileJSRes:
  match is_io:
    case True{}:
      footer = C.flatten_rev_chunks(Con{");\n", Con{main_id, Con{"\ncli(process.argv.slice(1));\nio_exit(", Nil{}}}}, SNil{})
      CJSOk{app_strs(prog0, app_strs(RJS.runtime_main_js(), Con{footer, Nil{}})), effs, False{}}
    case False{}:
      compile_finish_pure(gen_show_for_type(bk, main_T), prog0, main_id, effs)

def compile_after_work(wr: WorkRes, +bk: C.CBook, main_k: List<&2, U32>, main_T: C.CTerm, is_io: Bool) -> CompileJSRes:
  match wr:
    case WorkErr{msg}:
      CJSErr{msg}
    case WorkOk{funs_rev, emitted, +g1}:
      match g1:
        case JSGlobal{_, _, _, _, _, _, _, elist, tls, _, effs, clos_rev}:
          rev_tls = build_rev_tails_go(emitted, tls, C.nm_emp(List<&2, List<&2, U32>>))
          jumps = dfs_reach_loop(100000n, rev_tls, DFSState{Con{C.str_to_bytes("Clo~apply"), Nil{}}, C.nm_emp(U32), Nil{}})
          +eo = emit_entries_go(bk, C.rev_names(elist, Nil{}), jumps, g1, Nil{})
          +gp = g_name_id(eo_g(eo), C.str_to_bytes("$"), main_k)
          prog0 : List<&2, String> = Con{"// Program\n// =======\n\n", app_strs(C.rev_strs(funs_rev, Nil{}), app_strs(C.rev_strs(clos_rev, Nil{}), eo_chunks(eo)))}
          compile_finish_mode(is_io, bk, main_T, prog0, gid_id(gp), effs)

def is_some_term(mt: Maybe<&2, C.CTerm>) -> Bool:
  match mt:
    case Some{_}: True{}
    case None{}: False{}

def compile_with_main(mt: Maybe<&2, C.CTLD>, +bk: C.CBook, +main_k: List<&2, U32>) -> CompileJSRes:
  match mt:
    case Some{C.CDefDecl{_, _, +main_T, Some{_}, _, _, None{}, _, _}}:
      is_io = is_some_term(io_base(bk, main_T))
      g0 : JSGlobal = JSGlobal{bk, id_gen_init(), 0, main_k, C.nm_set(U32, C.nm_emp(U32), main_k, 1), Con{main_k, Nil{}}, C.nm_emp(U32), Nil{}, C.nm_emp(List<&2, List<&2, U32>>), C.nm_emp(U32), Nil{}, Nil{}}
      compile_after_work(worklist_loop(100000n, bk, WLCont{Nil{}, Nil{}, g0}), bk, main_k, main_T, is_io)
    case _:
      CJSErr{"no main to run"}

def compile_with_io(mio: Maybe<&2, C.CTLD>, +bk: C.CBook) -> CompileJSRes:
  match mio:
    case None{}:
      CJSErr{"a build needs import Base"}
    case Some{_}:
      match bk:
        case C.CBook{tlds, _, _, _}:
          +main_k = C.str_to_bytes("main")
          compile_with_main(C.nm_get(C.CTLD, tlds, main_k), bk, main_k)

def compile_book_js(+bk: C.CBook) -> CompileJSRes:
  match bk:
    case C.CBook{tlds, _, _, _}:
      compile_with_io(C.nm_get(C.CTLD, tlds, C.str_to_bytes("IO")), bk)

# ---- c_ids JS Preprocessor for Foreign Effect .js Files ----

def is_cid_word_byte(+b: U32) -> Bool:
  is_al = is_ident_byte(b)
  is_sp = Bool.or(U32.is_eq(b, 46), Bool.or(U32.is_eq(b, 47), Bool.or(U32.is_eq(b, 126), U32.is_eq(b, 45))))
  Bool.or(is_al, is_sp)

def is_js_line_term(+b: U32) -> Bool:
  Bool.or(U32.is_eq(b, 10), Bool.or(U32.is_eq(b, 13), Bool.or(U32.is_eq(b, 8232), U32.is_eq(b, 8233))))

def is_id_cont(+b: U32) -> Bool:
  is_non_ascii_id = Bool.and(U32.is_ge(b, 128), Bool.not(is_js_line_term(b)))
  Bool.or(is_ident_byte(b), Bool.or(U32.is_eq(b, 36), Bool.or(U32.is_eq(b, 35), is_non_ascii_id)))

type ReadCidName is Data:
  RCNFound{name: List<&2, U32>, rest: List<&2, U32>}
  RCNNone{}

def rcn_step(xs: List<&2, U32>, is_rp: Bool, is_wd: Bool, b: U32, acc: List<&2, U32>) -> ReadCidName:
  match xs is_rp is_wd:
    case _ True{} _:
      match acc:
        case Nil{}: RCNNone{}
        case Con{a, ar}: RCNFound{C.rev_u32(Con{a, ar}, Nil{}), xs}
    case _ False{} False{}:
      RCNNone{}
    case Nil{} False{} True{}:
      RCNNone{}
    case Con{+b2, r2} False{} True{}:
      rcn_step(r2, U32.is_eq(b2, 41), is_cid_word_byte(b2), b2, Con{b, acc})

def read_cid_name(xs: List<&2, U32>) -> ReadCidName:
  match xs:
    case Nil{}:
      RCNNone{}
    case Con{+b, rest}:
      rcn_step(rest, U32.is_eq(b, 41), is_cid_word_byte(b), b, Nil{})

def qual_cand(ns: List<&2, U32>, k: List<&2, U32>) -> List<&2, U32>:
  match ns:
    case Nil{}: k
    case Con{a, ar}: C.rev_u32_app(Con{a, ar}, Con{58, k})

def resolve_cid_check(in_c: Bool, in_t: Bool, is_cid: Bool, +cand: List<&2, U32>) -> Maybe<&2, String>:
  match in_c in_t:
    case True{} _:
      Some{js_str_lit(pick_bytes(is_cid, js_tag(cand), cand))}
    case False{} True{}:
      Some{js_str_lit(cand)}
    case False{} False{}:
      None{}

def resolve_cid_fallback(m1: Maybe<&2, String>, ctrs: C.NameMap<C.CCtrInfo>, tlds: C.NameMap<C.CTLD>, is_cid: Bool, +k: List<&2, U32>) -> Maybe<&2, String>:
  match m1:
    case Some{s}:
      Some{s}
    case None{}:
      resolve_cid_check(C.nm_has(C.CCtrInfo, ctrs, k), C.nm_has(C.CTLD, tlds, k), is_cid, k)

def resolve_cid_with_cand(bk: C.CBook, +is_cid: Bool, +cand1: List<&2, U32>, +k: List<&2, U32>) -> Maybe<&2, String>:
  match bk:
    case C.CBook{+tlds, +ctrs, _, _}:
      m1 = resolve_cid_check(C.nm_has(C.CCtrInfo, ctrs, cand1), C.nm_has(C.CTLD, tlds, cand1), is_cid, cand1)
      resolve_cid_fallback(m1, ctrs, tlds, is_cid, k)

def resolve_cid_js(bk: C.CBook, is_cid: Bool, ns: List<&2, U32>, +k: List<&2, U32>) -> Maybe<&2, String>:
  resolve_cid_with_cand(bk, is_cid, qual_cand(ns, k), k)

type SkipOut is Data:
  SkipOut{rem: List<&2, U32>, acc: List<&2, U32>}

def skip_line_step(xs: List<&2, U32>, is_nl: Bool, b: U32, acc: List<&2, U32>) -> SkipOut:
  match xs is_nl:
    case _ True{}:
      SkipOut{xs, Con{b, acc}}
    case Nil{} False{}:
      SkipOut{Nil{}, Con{b, acc}}
    case Con{+b2, r2} False{}:
      skip_line_step(r2, is_js_line_term(b2), b2, Con{b, acc})

def skip_line_c(xs: List<&2, U32>, acc: List<&2, U32>) -> SkipOut:
  match xs:
    case Nil{}:
      SkipOut{Nil{}, acc}
    case Con{+b, rest}:
      skip_line_step(rest, is_js_line_term(b), b, acc)

def skip_block_c(xs: List<&2, U32>, acc: List<&2, U32>) -> SkipOut:
  match xs:
    case Nil{}:
      SkipOut{Nil{}, acc}
    case Con{42, Con{47, rest}}:
      SkipOut{rest, Con{47, Con{42, acc}}}
    case Con{b, rest}:
      skip_block_c(rest, Con{b, acc})

def skip_quoted_step(xs: List<&2, U32>, is_bs: Bool, is_q: Bool, b: U32, +q: U32, acc: List<&2, U32>) -> SkipOut:
  match xs is_bs is_q:
    case _ False{} True{}:
      SkipOut{xs, Con{b, acc}}
    case Nil{} _ _:
      SkipOut{Nil{}, Con{b, acc}}
    case Con{b2, Nil{}} True{} _:
      SkipOut{Nil{}, Con{b2, Con{b, acc}}}
    case Con{b2, Con{+b3, r3}} True{} _:
      skip_quoted_step(r3, U32.is_eq(b3, 92), U32.is_eq(b3, q), b3, q, Con{b2, Con{b, acc}})
    case Con{+b2, r2} False{} False{}:
      skip_quoted_step(r2, U32.is_eq(b2, 92), U32.is_eq(b2, q), b2, q, Con{b, acc})

def skip_quoted_c(xs: List<&2, U32>, +q: U32, acc: List<&2, U32>) -> SkipOut:
  match xs:
    case Nil{}:
      SkipOut{Nil{}, acc}
    case Con{+b, rest}:
      skip_quoted_step(rest, U32.is_eq(b, 92), U32.is_eq(b, q), b, q, acc)

type CidStep is Data:
  CidCont{xs: List<&2, U32>, prev_id: Bool, acc: List<&2, U32>}
  CidDone{out: List<&2, U32>}

def cid_try_rep(mrep: Maybe<&2, String>, rem: List<&2, U32>, fb_b: U32, fb_rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match mrep:
    case Some{rep}:
      CidCont{rem, False{}, C.rev_u32(C.str_to_bytes(rep), acc)}
    case None{}:
      CidCont{fb_rest, True{}, Con{fb_b, acc}}

def cid_try_parse(rcn: ReadCidName, bk: C.CBook, is_cid: Bool, ns: List<&2, U32>, fb_b: U32, fb_rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match rcn:
    case RCNFound{nm, rem}:
      cid_try_rep(resolve_cid_js(bk, is_cid, ns, nm), rem, fb_b, fb_rest, acc)
    case RCNNone{}:
      CidCont{fb_rest, True{}, Con{fb_b, acc}}

def cid_try_call(prev_id: Bool, bk: C.CBook, is_cid: Bool, ns: List<&2, U32>, fb_b: U32, +rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match prev_id:
    case True{}:
      CidCont{Con{73, Con{68, Con{40, rest}}}, True{}, Con{fb_b, acc}}
    case False{}:
      cid_try_parse(read_cid_name(rest), bk, is_cid, ns, fb_b, Con{73, Con{68, Con{40, rest}}}, acc)

def cid_from_skip(so: SkipOut) -> CidStep:
  match so:
    case SkipOut{rem, acc2}:
      CidCont{rem, False{}, acc2}

def cid_try_id_40(is_40: Bool, prev_id: Bool, bk: C.CBook, is_cid: Bool, ns: List<&2, U32>, fb_b: U32, rest_after_40: List<&2, U32>, fb_rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match is_40:
    case True{}:
      cid_try_call(prev_id, bk, is_cid, ns, fb_b, rest_after_40, acc)
    case False{}:
      CidCont{fb_rest, True{}, Con{fb_b, acc}}

def cid_try_id_68(is_68: Bool, prev_id: Bool, bk: C.CBook, is_cid: Bool, ns: List<&2, U32>, fb_b: U32, rest_after_68: List<&2, U32>, fb_rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match is_68 rest_after_68:
    case True{} Con{b3, r3}:
      cid_try_id_40(U32.is_eq(b3, 40), prev_id, bk, is_cid, ns, fb_b, r3, fb_rest, acc)
    case _ _:
      CidCont{fb_rest, True{}, Con{fb_b, acc}}

def cid_try_id_73(is_73: Bool, prev_id: Bool, bk: C.CBook, is_cid: Bool, ns: List<&2, U32>, fb_b: U32, rest_after_73: List<&2, U32>, fb_rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match is_73 rest_after_73:
    case True{} Con{b2, r2}:
      cid_try_id_68(U32.is_eq(b2, 68), prev_id, bk, is_cid, ns, fb_b, r2, fb_rest, acc)
    case _ _:
      CidCont{fb_rest, True{}, Con{fb_b, acc}}

def cid_try_id_hdr(prev_id: Bool, bk: C.CBook, is_cid: Bool, ns: List<&2, U32>, fb_b: U32, rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match rest:
    case Con{+b1, +r1}:
      cid_try_id_73(U32.is_eq(b1, 73), prev_id, bk, is_cid, ns, fb_b, r1, Con{b1, r1}, acc)
    case Nil{}:
      CidCont{Nil{}, True{}, Con{fb_b, acc}}

def cid_slash_next(is_slash: Bool, is_star: Bool, rest_after: List<&2, U32>, fb_rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match is_slash is_star:
    case True{} _:
      cid_from_skip(skip_line_c(rest_after, Con{47, Con{47, acc}}))
    case False{} True{}:
      cid_from_skip(skip_block_c(rest_after, Con{42, Con{47, acc}}))
    case False{} False{}:
      CidCont{fb_rest, False{}, Con{47, acc}}

def cid_slash(rest: List<&2, U32>, acc: List<&2, U32>) -> CidStep:
  match rest:
    case Con{+b2, +r2}:
      cid_slash_next(U32.is_eq(b2, 47), U32.is_eq(b2, 42), r2, Con{b2, r2}, acc)
    case Nil{}:
      CidCont{Nil{}, False{}, Con{47, acc}}

def cid_step_byte(is_sl: Bool, is_q: Bool, is_c: Bool, is_f: Bool, bk: C.CBook, ns: List<&2, U32>, +b: U32, rest: List<&2, U32>, prev_id: Bool, acc: List<&2, U32>) -> CidStep:
  match is_sl is_q is_c is_f:
    case True{} _ _ _:
      cid_slash(rest, acc)
    case False{} True{} _ _:
      cid_from_skip(skip_quoted_c(rest, b, Con{b, acc}))
    case False{} False{} True{} _:
      cid_try_id_hdr(prev_id, bk, True{}, ns, 67, rest, acc)
    case False{} False{} False{} True{}:
      cid_try_id_hdr(prev_id, bk, False{}, ns, 70, rest, acc)
    case False{} False{} False{} False{}:
      CidCont{rest, is_id_cont(b), Con{b, acc}}

def cid_step_one(bk: C.CBook, ns: List<&2, U32>, xs: List<&2, U32>, prev_id: Bool, acc: List<&2, U32>) -> CidStep:
  match xs:
    case Nil{}:
      CidDone{C.rev_u32(acc, Nil{})}
    case Con{+b, rest}:
      is_sl = U32.is_eq(b, 47)
      is_q = Bool.or(U32.is_eq(b, 34), Bool.or(U32.is_eq(b, 39), U32.is_eq(b, 96)))
      is_c = U32.is_eq(b, 67)
      is_f = U32.is_eq(b, 70)
      cid_step_byte(is_sl, is_q, is_c, is_f, bk, ns, b, rest, prev_id, acc)

def c_ids_js_loop(fuel: Nat, +bk: C.CBook, +ns: List<&2, U32>, st: CidStep) -> List<&2, U32>:
  match fuel st:
    case 0n CidDone{out}:
      out
    case 0n CidCont{xs, _, acc}:
      C.rev_u32(acc, xs)
    case 1n+f CidDone{out}:
      out
    case 1n+f CidCont{xs, prev_id, acc}:
      c_ids_js_loop(f, bk, ns, cid_step_one(bk, ns, xs, prev_id, acc))

type Utf8St is Data:
  U8Cont{xs: List<&2, U32>, acc: List<&2, U32>}
  U8Done{out: List<&2, U32>}

def u8_step_tag(is1: Bool, is2: Bool, is3: Bool, +b0: U32, rest: List<&2, U32>, acc: List<&2, U32>) -> Utf8St:
  match is1 is2 is3 rest:
    case True{} _ _ _:
      U8Cont{rest, Con{b0, acc}}
    case False{} True{} _ Con{b1, r1}:
      cp = U32.or(U32.shln(U32.and(b0, 31), 6n), U32.and(b1, 63))
      U8Cont{r1, Con{cp, acc}}
    case False{} False{} True{} Con{b1, Con{b2, r2}}:
      cp = U32.or(U32.shln(U32.and(b0, 15), 12n), U32.or(U32.shln(U32.and(b1, 63), 6n), U32.and(b2, 63)))
      U8Cont{r2, Con{cp, acc}}
    case False{} False{} False{} Con{b1, Con{b2, Con{b3, r3}}}:
      cp = U32.or(U32.shln(U32.and(b0, 7), 18n), U32.or(U32.shln(U32.and(b1, 63), 12n), U32.or(U32.shln(U32.and(b2, 63), 6n), U32.and(b3, 63))))
      U8Cont{r3, Con{cp, acc}}
    case _ _ _ _:
      U8Cont{rest, Con{b0, acc}}

def utf8_decode_loop(fuel: Nat, st: Utf8St) -> List<&2, U32>:
  match fuel st:
    case 0n U8Done{out}:
      out
    case 0n U8Cont{xs, acc}:
      C.rev_u32(acc, xs)
    case 1n+f U8Done{out}:
      out
    case 1n+f U8Cont{Nil{}, acc}:
      C.rev_u32(acc, Nil{})
    case 1n+f U8Cont{Con{+b0, rest}, acc}:
      utf8_decode_loop(f, u8_step_tag(U32.is_lt(b0, 128), U32.is_lt(b0, 224), U32.is_lt(b0, 240), b0, rest, acc))

def utf8_decode(bs: List<&2, U32>) -> List<&2, U32>:
  utf8_decode_loop(5000000n, U8Cont{bs, Nil{}})

def c_ids_js(bk: C.CBook, ns: List<&2, U32>, src: List<&2, U32>) -> String:
  C.bytes_to_str(c_ids_js_loop(5000000n, bk, ns, CidCont{utf8_decode(src), False{}, Nil{}}))

# ---- IO Effect Loader & Full Stream Emitter ----

def write_chunks(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{s, rest}:
      do IO<Unit>:
        _ : Unit <- IO.write(s)
        write_chunks(rest)

type LoadEffsRes is Data:
  LEOk{chunks: List<&2, String>}
  LEErr{msg: String}

type LoadEffStep is Data:
  LESNext{reqs: List<&2, EffReq>, acc: List<&2, String>}
  LESDone{res: LoadEffsRes}

def load_eff_one(rr: Result<&1, &1, U32 & String, List<&2, U32>>, +bk: C.CBook, ns: List<&2, U32>, rest: List<&2, EffReq>, acc: List<&2, String>) -> LoadEffStep:
  match rr:
    case Fail{(_, msg)}:
      LESDone{LEErr{msg}}
    case Done{bs}:
      wrapped = C.flatten_rev_chunks(Con{"\n})();\n\n", Con{c_ids_js(bk, ns, bs), Con{"(() => {\n", Nil{}}}}, SNil{})
      LESNext{rest, Con{wrapped, acc}}

def load_effs_loop(fuel: Nat, +bk: C.CBook, st: LoadEffStep) -> IO(LoadEffsRes):
  match fuel st:
    case 0n _:
      IO.pure(LoadEffsRes, LEErr{"emit error: too many effect files"})
    case 1n+f LESDone{res}:
      IO.pure(LoadEffsRes, res)
    case 1n+f LESNext{Nil{}, acc}:
      IO.pure(LoadEffsRes, LEOk{acc})
    case 1n+f LESNext{Con{EffReq{path, ns}, rest}, acc}:
      do IO<LoadEffsRes>:
        rr : Result<&1, &1, U32 & String, List<&2, U32>> <- LD.read_file_bytes(path)
        load_effs_loop(f, bk, load_eff_one(rr, bk, ns, rest, acc))

def load_effs_go(+bk: C.CBook, reqs: List<&2, EffReq>, acc: List<&2, String>) -> IO(LoadEffsRes):
  load_effs_loop(1000n, bk, LESNext{reqs, acc})

def emit_loaded_effs(er: LoadEffsRes, prog_chunks: List<&2, String>) -> IO(Unit):
  match er:
    case LEErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print_err(msg)
        IO.exit(1)
    case LEOk{eff_chunks}:
      do IO<Unit>:
        _ : Unit <- write_chunks(RJS.runtime_js())
        _ : Unit <- write_chunks(eff_chunks)
        write_chunks(prog_chunks)

def emit_book_js_res(res: CompileJSRes, +bk: C.CBook) -> IO(Unit):
  match res:
    case CJSErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print_err(msg)
        IO.exit(1)
    case CJSOk{prog_chunks, eff_reqs, _}:
      do IO<Unit>:
        er : LoadEffsRes <- load_effs_go(bk, eff_reqs, Nil{})
        emit_loaded_effs(er, prog_chunks)

def emit_book_js_io(+bk: C.CBook) -> IO(Unit):
  emit_book_js_res(compile_book_js(bk), bk)
