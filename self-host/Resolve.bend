# Pure Bend 2 Name Resolver, Desugarer & Book Lowering (proto/self-host)
# Exact 1-to-1 mirror of bend2/bend.ts lines 1682-2694:
#   - Scoped variable resolution, top-level tlds/ctrs/alias resolution (parse_qual/reso/own/fresh)
#   - Implicit quant parameter filling (parse_fill), operator namespace patching (parse_term_ns)
#   - Do-notation, literals (U32/Nat/F32/Char/String/List/Array/Tuple), operators, rewrites, laws, types, defs
#   - Pattern lowering (parse_patt) + flattening (Flatten.body_flatten) + NbE normalization (Flatten.normalize)
# Zero mutual recursion, fuel-indexed tail-recursive CEK machines, zero @unsafe.
import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./Flatten.bend as F

# ---- Resolution Environment & Helpers ----

type REnv is Data:
  REnv{book: C.CBook, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>}

type StrRes is Data:
  StrOk{nm: List<&2, U32>}
  StrErr{msg: String}

def parse_qual(ns: List<&2, U32>, k: List<&2, U32>) -> List<&2, U32>:
  match ns:
    case Nil{}:
      k
    case non_empty:
      ns2 : List<&2, U32> = non_empty
      C.rev_u32_app(ns2, Con{58, k})

def pick_name(cond: Bool, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match cond:
    case True{}:
      a
    case False{}:
      b

def reso_tlds_final(tlds: C.NameMap<C.CTLD>, +q: List<&2, U32>, +k: List<&2, U32>) -> List<&2, U32>:
  +t2 = tlds
  pick_name(Bool.or(C.nm_has(C.CTLD, t2, q), Bool.not(C.nm_has(C.CTLD, t2, k))), q, k)

def reso_tlds_ambig(bad: Bool, tlds: C.NameMap<C.CTLD>, q: List<&2, U32>, k: List<&2, U32>) -> StrRes:
  match bad:
    case True{}:
      StrErr{"resolve error: ambiguous aliased name"}
    case False{}:
      StrOk{reso_tlds_final(tlds, q, k)}

def reso_tlds_alias(ms: Maybe<&2, List<&2, U32>>, +tlds: C.NameMap<C.CTLD>, ns: List<&2, U32>, +k: List<&2, U32>, sfx: List<&2, U32>) -> StrRes:
  match ms:
    case None{}:
      StrOk{reso_tlds_final(tlds, parse_qual(ns, k), k)}
    case Some{sub}:
      +q = C.rev_u32_app(sub, Con{58, sfx})
      amb = Bool.and(Bool.not(C.u32_list_eq(q, k)), Bool.and(C.nm_has(C.CTLD, tlds, q), C.nm_has(C.CTLD, tlds, k)))
      reso_tlds_ambig(amb, tlds, q, k)

def reso_tlds_dot(ds: C.DotSplit, tlds: C.NameMap<C.CTLD>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>, +k: List<&2, U32>) -> StrRes:
  match ds:
    case C.DotNone{}:
      StrOk{reso_tlds_final(tlds, parse_qual(ns, k), k)}
    case C.DotSome{pfx, sfx}:
      reso_tlds_alias(C.nm_get(List<&2, U32>, al, pfx), tlds, ns, k, sfx)

def parse_reso_tlds(env: REnv, +k: List<&2, U32>) -> StrRes:
  match env:
    case REnv{C.CBook{tlds, _, _, _}, _, ns, al}:
      reso_tlds_dot(C.split_first_dot(k), tlds, ns, al, k)

def reso_ctrs_final(ctrs: C.NameMap<C.CCtrInfo>, +q: List<&2, U32>, +k: List<&2, U32>) -> List<&2, U32>:
  +c2 = ctrs
  pick_name(Bool.or(C.nm_has(C.CCtrInfo, c2, q), Bool.not(C.nm_has(C.CCtrInfo, c2, k))), q, k)

def reso_ctrs_ambig(bad: Bool, ctrs: C.NameMap<C.CCtrInfo>, q: List<&2, U32>, k: List<&2, U32>) -> StrRes:
  match bad:
    case True{}:
      StrErr{"resolve error: ambiguous aliased constructor"}
    case False{}:
      StrOk{reso_ctrs_final(ctrs, q, k)}

def reso_ctrs_alias(ms: Maybe<&2, List<&2, U32>>, +ctrs: C.NameMap<C.CCtrInfo>, ns: List<&2, U32>, +k: List<&2, U32>, sfx: List<&2, U32>) -> StrRes:
  match ms:
    case None{}:
      StrOk{reso_ctrs_final(ctrs, parse_qual(ns, k), k)}
    case Some{sub}:
      +q = C.rev_u32_app(sub, Con{58, sfx})
      amb = Bool.and(Bool.not(C.u32_list_eq(q, k)), Bool.and(C.nm_has(C.CCtrInfo, ctrs, q), C.nm_has(C.CCtrInfo, ctrs, k)))
      reso_ctrs_ambig(amb, ctrs, q, k)

def reso_ctrs_dot(ds: C.DotSplit, ctrs: C.NameMap<C.CCtrInfo>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>, +k: List<&2, U32>) -> StrRes:
  match ds:
    case C.DotNone{}:
      StrOk{reso_ctrs_final(ctrs, parse_qual(ns, k), k)}
    case C.DotSome{pfx, sfx}:
      reso_ctrs_alias(C.nm_get(List<&2, U32>, al, pfx), ctrs, ns, k, sfx)

def parse_reso_ctrs(env: REnv, +k: List<&2, U32>) -> StrRes:
  match env:
    case REnv{C.CBook{_, ctrs, _, _}, _, ns, al}:
      reso_ctrs_dot(C.split_first_dot(k), ctrs, ns, al, k)

def parse_own_tlds(env: REnv, +k: List<&2, U32>) -> List<&2, U32>:
  match env:
    case REnv{C.CBook{tlds, _, _, _}, _, ns, _}:
      reso_tlds_final(tlds, parse_qual(ns, k), k)

def parse_own_ctrs(env: REnv, +k: List<&2, U32>) -> List<&2, U32>:
  match env:
    case REnv{C.CBook{_, ctrs, _, _}, _, ns, _}:
      reso_ctrs_final(ctrs, parse_qual(ns, k), k)

def dot_pfx_in_al(ds: C.DotSplit, al: C.NameMap<List<&2, U32>>) -> Bool:
  match ds:
    case C.DotNone{}:
      False{}
    case C.DotSome{pfx, _}:
      C.nm_has(List<&2, U32>, al, pfx)

def fresh_check(bad: Bool, k: List<&2, U32>, msg: String) -> StrRes:
  match bad:
    case True{}:
      StrErr{msg}
    case False{}:
      StrOk{k}

def parse_fresh_tlds(env: REnv, +nm: List<&2, U32>) -> StrRes:
  match env:
    case REnv{C.CBook{+tlds, _, _, _}, _, ns, al}:
      +k = parse_qual(ns, nm)
      bad = Bool.or(C.nm_has(C.CTLD, tlds, k), Bool.or(C.nm_has(C.CTLD, tlds, nm), dot_pfx_in_al(C.split_first_dot(nm), al)))
      fresh_check(bad, k, "resolve error: duplicate declaration or aliased name")

def parse_fresh_ctrs(env: REnv, +nm: List<&2, U32>) -> StrRes:
  match env:
    case REnv{C.CBook{_, +ctrs, _, _}, _, ns, al}:
      +k = parse_qual(ns, nm)
      bad = Bool.or(C.nm_has(C.CCtrInfo, ctrs, k), Bool.or(C.nm_has(C.CCtrInfo, ctrs, nm), dot_pfx_in_al(C.split_first_dot(nm), al)))
      fresh_check(bad, k, "resolve error: duplicate constructor or aliased name")

def is_underscore(k: List<&2, U32>) -> Bool:
  match k:
    case Con{b, Nil{}}:
      U32.is_eq(b, 95)
    case _:
      False{}

type OpenOut is Data:
  OpenOut{id: U32, idx: C.NameMap<U32>, frs: U32}

def open_bind_if(is_us: Bool, k: List<&2, U32>, +i: U32, idx: C.NameMap<U32>) -> OpenOut:
  match is_us:
    case True{}:
      OpenOut{i, idx, U32.add(i, 1)}
    case False{}:
      OpenOut{i, C.nm_set(U32, idx, k, i), U32.add(i, 1)}

def parse_open(idx: C.NameMap<U32>, frs: U32, +k: List<&2, U32>) -> OpenOut:
  open_bind_if(is_underscore(k), k, frs, idx)

# ---- Implicit Quant Parameter Filling (parse_fill, lines 2319-2323) ----

def prepend_quas(d: Nat, q: A.Quan, xs: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match d:
    case 0n:
      xs
    case 1n+d2:
      +q2 = q
      prepend_quas(d2, q2, Con{C.CQua{q2}, xs})

def parse_fill_check(match_len: Bool, g: U32, xs: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match match_len:
    case True{}:
      prepend_quas(U32.to_nat(g), A.QLone{}, xs)
    case False{}:
      xs

def parse_fill_tld(mt: Maybe<&2, C.CTLD>, +xs: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match mt:
    case Some{C.CADTDecl{n, +g, _, _, _}}:
      parse_fill_check(U32.is_eq(U32.add(C.len_cterms(xs), g), n), g, xs)
    case _:
      xs

def parse_fill(env: REnv, k: List<&2, U32>, xs: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match env:
    case REnv{C.CBook{tlds, _, _, _}, _, _, _}:
      parse_fill_tld(C.nm_get(C.CTLD, tlds, k), xs)

def replace_prefix_many(d: Nat, xs: List<&2, C.CTerm>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match d:
    case 0n:
      C.rev_cterms(acc, xs)
    case 1n+d2:
      match xs:
        case Nil{}:
          C.rev_cterms(acc, Nil{})
        case Con{_, rest}:
          replace_prefix_many(d2, rest, Con{C.CQua{A.QMany{}}, acc})

# ---- Numeric, Literal & Array Helpers ----

type NumRes is Data:
  NumOk{v: U32}
  NumErr{msg: String}

def parse_u32_step(rest: List<&2, U32>, ovf: Bool, acc: U32, d: U32) -> NumRes:
  match rest ovf:
    case _ True{}:
      NumErr{"resolve error: numeric literal exceeds 4294967295"}
    case Nil{} False{}:
      NumOk{U32.add(U32.mul(acc, 10), d)}
    case Con{b, r2} False{}:
      +n2 = U32.add(U32.mul(acc, 10), d)
      +d2 = U32.sub(b, 48)
      ov2 = Bool.or(U32.is_gt(n2, 429496729), Bool.and(U32.is_eq(n2, 429496729), U32.is_gt(d2, 5)))
      parse_u32_step(r2, ov2, n2, d2)

def parse_u32_raw(raw: List<&2, U32>) -> NumRes:
  match raw:
    case Nil{}:
      NumErr{"resolve error: empty numeric literal"}
    case Con{b, rest}:
      parse_u32_step(rest, False{}, 0, U32.sub(b, 48))

def check_f32_finite(fin: Bool, bits: U32) -> NumRes:
  match fin:
    case True{}:
      NumOk{bits}
    case False{}:
      NumErr{"resolve error: non-finite f32 literal"}

def parse_f32_maybe(mf: Maybe<&2, F32>) -> NumRes:
  match mf:
    case None{}:
      NumErr{"resolve error: invalid f32 literal"}
    case Some{f}:
      +bits = F32.bits(f)
      check_f32_finite(U32.is_ne(U32.and(bits, 2139095040), 2139095040), bits)

def parse_f32_raw(raw: List<&2, U32>) -> NumRes:
  parse_f32_maybe(F32.read(C.bytes_to_str(raw)))

def is_scalar_cp(+c: U32) -> Bool:
  Bool.and(U32.is_le(c, 1114111), Bool.or(U32.is_lt(c, 55296), U32.is_gt(c, 57343)))

def all_scalar_go(cs: List<&2, U32>, ok: Bool) -> Bool:
  match cs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{c, rest} True{}:
      all_scalar_go(rest, is_scalar_cp(c))

def lit_str_chain_rev(rev_cs: List<&2, U32>, acc: C.CTerm) -> C.CTerm:
  match rev_cs:
    case Nil{}:
      acc
    case Con{c, rest}:
      ch : C.CTerm = C.CCtr{C.str_to_bytes("Chr"), Con{C.CLitU32{c}, Nil{}}}
      lit_str_chain_rev(rest, C.CCtr{C.str_to_bytes("SCon"), Con{ch, Con{acc, Nil{}}}})

def lit_of_if(is_sc: Bool, cs: List<&2, U32>) -> C.CTerm:
  match is_sc:
    case True{}:
      C.CLitStr{cs}
    case False{}:
      lit_str_chain_rev(C.rev_u32(cs, Nil{}), C.CCtr{C.str_to_bytes("SNil"), Nil{}})

def lit_of(+cs: List<&2, U32>) -> C.CTerm:
  lit_of_if(all_scalar_go(cs, True{}), cs)

def wrap_succ(d: Nat, t: C.CTerm) -> C.CTerm:
  match d:
    case 0n:
      t
    case 1n+d2:
      wrap_succ(d2, C.CCtr{C.str_to_bytes("Succ"), Con{t, Nil{}}})

def nat_from_succ_if(eq: Bool, fuel: Nat, inner: C.CTerm, acc: U32) -> Maybe<&2, U32>:
  match eq:
    case True{}:
      Some{acc}
    case False{}:
      None{}

type NatTermSt is Data:
  NTCont{t: C.CTerm, acc: U32}
  NTDone{r: Maybe<&2, U32>}

def nt_succ_if(eq: Bool, inner: C.CTerm, acc: U32) -> NatTermSt:
  match eq:
    case True{}:
      NTCont{inner, U32.add(acc, 1)}
    case False{}:
      NTDone{None{}}

def nt_zero_if(eq: Bool, acc: U32) -> NatTermSt:
  match eq:
    case True{}:
      NTDone{Some{acc}}
    case False{}:
      NTDone{None{}}

def nt_lit_if(fits: Bool, acc: U32, v: U32) -> NatTermSt:
  match fits:
    case True{}:
      NTDone{Some{U32.add(acc, v)}}
    case False{}:
      NTDone{None{}}

def nat_from_term_step(t: C.CTerm, +acc: U32) -> NatTermSt:
  match t:
    case C.CCtr{k, Con{inner, Nil{}}}:
      nt_succ_if(C.u32_list_eq(k, C.str_to_bytes("Succ")), inner, acc)
    case C.CCtr{k, Nil{}}:
      nt_zero_if(C.u32_list_eq(k, C.str_to_bytes("Zero")), acc)
    case C.CLitNat{+v}:
      nt_lit_if(U32.is_le(v, U32.sub(4294967295, acc)), acc, v)
    case _:
      NTDone{None{}}

def nat_from_term_loop(fuel: Nat, st: NatTermSt) -> Maybe<&2, U32>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match st:
        case NTDone{r}:
          r
        case NTCont{t, acc}:
          nat_from_term_loop(f, nat_from_term_step(t, acc))

def nat_from_term(t: C.CTerm) -> Maybe<&2, U32>:
  nat_from_term_loop(1000000n, NTCont{t, 0})

type Log2St is Data:
  L2Cont{k: U32, d: U32}
  L2Done{r: Maybe<&2, U32>}

def log2_is_one(is_one: Bool, d: U32) -> Log2St:
  match is_one:
    case True{}:
      L2Done{Some{d}}
    case False{}:
      L2Done{None{}}

def log2_step(even: Bool, +k: U32, d: U32) -> Log2St:
  match even:
    case True{}:
      L2Cont{U32.shr(k), U32.add(d, 1)}
    case False{}:
      log2_is_one(U32.is_eq(k, 1), d)

def log2_loop(fuel: Nat, st: Log2St) -> Maybe<&2, U32>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match st:
        case L2Done{r}:
          r
        case L2Cont{+k, d}:
          log2_loop(f, log2_step(U32.is_eq(U32.and(k, 1), 0), k, d))

def log2_pow2_nz(is_z: Bool, k: U32) -> Maybe<&2, U32>:
  match is_z:
    case True{}:
      None{}
    case False{}:
      log2_loop(33n, L2Cont{k, 0})

def log2_pow2(+k: U32) -> Maybe<&2, U32>:
  log2_pow2_nz(U32.is_eq(k, 0), k)

# ---- Unapply & Operator Namespace Patching (parse_term_ns, lines 2198-2216) ----

type UnappOut is Data:
  UnappOut{head: C.CTerm, args: List<&2, C.CTerm>}

def unapply_go(fuel: Nat, t: C.CTerm, acc: List<&2, C.CTerm>) -> UnappOut:
  match fuel:
    case 0n:
      UnappOut{t, acc}
    case 1n+f:
      match t:
        case C.CApp{fn, x}:
          unapply_go(f, fn, Con{x, acc})
        case other:
          o2 : C.CTerm = other
          UnappOut{o2, acc}

def term_unapply(t: C.CTerm) -> UnappOut:
  unapply_go(1000000n, t, Nil{})

def apply_cterms_go(xs: List<&2, C.CTerm>, f: C.CTerm) -> C.CTerm:
  match xs:
    case Nil{}:
      f
    case Con{x, rest}:
      apply_cterms_go(rest, C.CApp{f, x})

def apply_cterms(f: C.CTerm, xs: List<&2, C.CTerm>) -> C.CTerm:
  apply_cterms_go(xs, f)

def head_ns_name(h: C.CTerm) -> Maybe<&2, List<&2, U32>>:
  match h:
    case C.CVar{k, _, _, _}:
      Some{k}
    case C.CRef{k, _}:
      Some{k}
    case C.CADT{k, _, _}:
      Some{k}
    case _:
      None{}

type NSRes is Data:
  NSOk{t: C.CTerm}
  NSErr{msg: String}

type NSState is Data:
  NSTerm{t: C.CTerm}
  NSArgs{xs: List<&2, C.CTerm>, acc: List<&2, C.CTerm>}
  NSRet{t: C.CTerm}

type NSK is Data:
  NSKLet{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, C.CTerm>}
  NSKApp{head: C.CTerm}
  NSKArg{more: List<&2, C.CTerm>, acc: List<&2, C.CTerm>}

type NSMach is Data:
  NSRun{st: NSState, ks: List<&2, NSK>}
  NSDone{t: C.CTerm}
  NSFail{msg: String}

def is_ns_prop_op(env: REnv, +fk: List<&2, U32>) -> Bool:
  +e2 = env
  a = C.u32_list_eq(fk, parse_own_tlds(e2, C.str_to_bytes("Bool.and")))
  b = C.u32_list_eq(fk, parse_own_tlds(e2, C.str_to_bytes("Bool.or")))
  c = C.u32_list_eq(fk, parse_own_tlds(e2, C.str_to_bytes("String.append")))
  Bool.or(a, Bool.or(b, c))

def ns_bare_reso(sr: StrRes, off: Bool, xs: List<&2, C.CTerm>, ks: List<&2, NSK>) -> NSMach:
  match sr:
    case StrErr{msg}:
      NSFail{msg}
    case StrOk{fk2}:
      NSRun{NSArgs{xs, Nil{}}, Con{NSKApp{C.CRef{fk2, off}}, ks}}

def ns_bare_head(mh: Maybe<&2, List<&2, U32>>, env: REnv, fk: List<&2, U32>, off: Bool, xs: List<&2, C.CTerm>, ks: List<&2, NSK>) -> NSMach:
  match mh:
    case None{}:
      NSFail{"resolve error: expected a type name after : for operator namespace"}
    case Some{hname}:
      ns_bare_reso(parse_reso_tlds(env, C.rev_u32_app(hname, fk)), off, xs, ks)

def ns_prop_if(is_p: Bool, orig: C.CTerm, fk: List<&2, U32>, off: Bool, xs: List<&2, C.CTerm>, ks: List<&2, NSK>) -> NSMach:
  match is_p:
    case True{}:
      NSRun{NSArgs{xs, Nil{}}, Con{NSKApp{C.CRef{fk, off}}, ks}}
    case False{}:
      NSRun{NSRet{orig}, ks}

def ns_ref_check(is_bare: Bool, env: REnv, mh: Maybe<&2, List<&2, U32>>, orig: C.CTerm, +fk: List<&2, U32>, off: Bool, xs: List<&2, C.CTerm>, ks: List<&2, NSK>) -> NSMach:
  match is_bare:
    case True{}:
      ns_bare_head(mh, env, fk, off, xs, ks)
    case False{}:
      ns_prop_if(is_ns_prop_op(env, fk), orig, fk, off, xs, ks)

def ns_unapp_dispatch(u: UnappOut, orig: C.CTerm, env: REnv, mh: Maybe<&2, List<&2, U32>>, ks: List<&2, NSK>) -> NSMach:
  match u:
    case UnappOut{C.CRef{+fk, off}, xs}:
      ns_ref_check(C.is_bare_op(fk), env, mh, orig, fk, off, xs, ks)
    case _:
      NSRun{NSRet{orig}, ks}

def ns_step(st: NSState, ks: List<&2, NSK>, env: REnv, mh: Maybe<&2, List<&2, U32>>) -> NSMach:
  match st:
    case NSTerm{t}:
      match t:
        case C.CLet{lks, lids, lqs, vs, f}:
          NSRun{NSTerm{f}, Con{NSKLet{lks, lids, lqs, vs}, ks}}
        case other:
          +o2 : C.CTerm = other
          ns_unapp_dispatch(term_unapply(o2), o2, env, mh, ks)
    case NSArgs{xs, acc}:
      match xs:
        case Nil{}:
          match ks:
            case Con{NSKApp{head}, rest}:
              NSRun{NSRet{apply_cterms(head, C.rev_cterms(acc, Nil{}))}, rest}
            case _:
              NSFail{"resolve error: internal ns app continuation"}
        case Con{x, more}:
          NSRun{NSTerm{x}, Con{NSKArg{more, acc}, ks}}
    case NSRet{t}:
      match ks:
        case Nil{}:
          NSDone{t}
        case Con{NSKLet{lks, lids, lqs, vs}, rest}:
          NSRun{NSRet{C.CLet{lks, lids, lqs, vs, t}}, rest}
        case Con{NSKArg{more, acc}, rest}:
          NSRun{NSArgs{more, Con{t, acc}}, rest}
        case Con{NSKApp{_}, _}:
          NSFail{"resolve error: internal ns ret"}

def ns_loop(fuel: Nat, m: NSMach, +env: REnv, +mh: Maybe<&2, List<&2, U32>>) -> NSRes:
  match fuel:
    case 0n:
      NSErr{"resolve error: term_ns out of fuel"}
    case 1n+f:
      match m:
        case NSDone{t}:
          NSOk{t}
        case NSFail{msg}:
          NSErr{msg}
        case NSRun{st, ks}:
          ns_loop(f, ns_step(st, ks, env, mh), env, mh)

def parse_term_ns_unapp(u: UnappOut, env: REnv, tm: C.CTerm) -> NSRes:
  match u:
    case UnappOut{h, _}:
      ns_loop(10000000n, NSRun{NSTerm{tm}, Nil{}}, env, head_ns_name(h))

def parse_term_ns(env: REnv, tm: C.CTerm, ty: C.CTerm) -> NSRes:
  parse_term_ns_unapp(term_unapply(ty), env, tm)

# ---- Pattern Lowering: parse_patt (lines 1756-1790, CEK) ----

type PPRes is Data:
  PPOk{p: C.CPatt, idx: C.NameMap<U32>, frs: U32}
  PPErr{msg: String}

type PPState is Data:
  PPTerm{t: C.CTerm}
  PPArgs{xs: List<&2, C.CTerm>, acc: List<&2, C.CPatt>}
  PPRet{p: C.CPatt}

type PPK is Data:
  PPKCtr{k: List<&2, U32>}
  PPKArg{more: List<&2, C.CTerm>, acc: List<&2, C.CPatt>}

type PPMach is Data:
  PPRun{st: PPState, ks: List<&2, PPK>, idx: C.NameMap<U32>, frs: U32}
  PPDone{p: C.CPatt, idx: C.NameMap<U32>, frs: U32}
  PPFail{msg: String}

def pick_plus_q(is_plus: Bool) -> A.Quan:
  match is_plus:
    case True{}:
      A.QMany{}
    case False{}:
      A.QLone{}

def pp_var_open(oo: OpenOut, k: List<&2, U32>, is_plus: Bool, ks: List<&2, PPK>) -> PPMach:
  match oo:
    case OpenOut{i, idx2, frs2}:
      PPRun{PPRet{C.PV{C.CPVar{k, i, pick_plus_q(is_plus)}}}, ks, idx2, frs2}

def pp_var_check_ctr(is_ctr: Bool, +k: List<&2, U32>, is_plus: Bool, ks: List<&2, PPK>, idx: C.NameMap<U32>, frs: U32) -> PPMach:
  match is_ctr:
    case True{}:
      PPFail{"resolve error: constructor used as bare pattern without {}"}
    case False{}:
      pp_var_open(parse_open(idx, frs, k), k, is_plus, ks)

def pp_var_reso(sr: StrRes, ctrs: C.NameMap<C.CCtrInfo>, k: List<&2, U32>, is_plus: Bool, ks: List<&2, PPK>, idx: C.NameMap<U32>, frs: U32) -> PPMach:
  match sr:
    case StrErr{msg}:
      PPFail{msg}
    case StrOk{rk}:
      pp_var_check_ctr(C.nm_has(C.CCtrInfo, ctrs, rk), k, is_plus, ks, idx, frs)

def pp_ctr_arity(ok: Bool, k: List<&2, U32>, xs: List<&2, C.CTerm>, ks: List<&2, PPK>, idx: C.NameMap<U32>, frs: U32) -> PPMach:
  match ok:
    case True{}:
      PPRun{PPArgs{xs, Nil{}}, Con{PPKCtr{k}, ks}, idx, frs}
    case False{}:
      PPFail{"resolve error: constructor pattern arity mismatch"}

def pp_ctr_lookup(mc: Maybe<&2, C.CCtrInfo>, k: List<&2, U32>, +xs: List<&2, C.CTerm>, ks: List<&2, PPK>, idx: C.NameMap<U32>, frs: U32) -> PPMach:
  match mc:
    case None{}:
      PPFail{"resolve error: unknown constructor in pattern"}
    case Some{C.CCtrInfo{_, ar, _, _}}:
      pp_ctr_arity(U32.is_eq(ar, C.len_cterms(xs)), k, xs, ks, idx, frs)

def pp_lit_step(ml: Maybe<&2, C.CTerm>, ks: List<&2, PPK>, idx: C.NameMap<U32>, frs: U32) -> PPMach:
  match ml:
    case Some{t2}:
      PPRun{PPTerm{t2}, ks, idx, frs}
    case None{}:
      PPFail{"resolve error: invalid pattern (expected binder or constructor)"}

def pp_step(st: PPState, ks: List<&2, PPK>, idx: C.NameMap<U32>, frs: U32, +env: REnv) -> PPMach:
  match st:
    case PPTerm{t}:
      match t:
        case C.CVar{+k, _, is_plus, _}:
          match env:
            case REnv{C.CBook{_, ctrs, _, _}, _, _, _}:
              pp_var_reso(parse_reso_ctrs(env, k), ctrs, k, is_plus, ks, idx, frs)
        case C.CCtr{+k, xs}:
          match env:
            case REnv{C.CBook{_, ctrs, _, _}, _, _, _}:
              pp_ctr_lookup(C.nm_get(C.CCtrInfo, ctrs, k), k, xs, ks, idx, frs)
        case other:
          o2 : C.CTerm = other
          pp_lit_step(F.lit_step(o2), ks, idx, frs)
    case PPArgs{xs, acc}:
      match xs:
        case Nil{}:
          match ks:
            case Con{PPKCtr{k}, rest}:
              PPRun{PPRet{C.PC{k, C.rev_cpatts(acc, Nil{})}}, rest, idx, frs}
            case _:
              PPFail{"resolve error: internal pattern ctr continuation"}
        case Con{x, more}:
          PPRun{PPTerm{x}, Con{PPKArg{more, acc}, ks}, idx, frs}
    case PPRet{p}:
      match ks:
        case Nil{}:
          PPDone{p, idx, frs}
        case Con{PPKArg{more, acc}, rest}:
          PPRun{PPArgs{more, Con{p, acc}}, rest, idx, frs}
        case Con{PPKCtr{_}, _}:
          PPFail{"resolve error: internal pattern ret"}

def pp_loop(fuel: Nat, m: PPMach, +env: REnv) -> PPRes:
  match fuel:
    case 0n:
      PPErr{"resolve error: parse_patt out of fuel"}
    case 1n+f:
      match m:
        case PPDone{p, idx, frs}:
          PPOk{p, idx, frs}
        case PPFail{msg}:
          PPErr{msg}
        case PPRun{st, ks, idx, frs}:
          pp_loop(f, pp_step(st, ks, idx, frs, env), env)

def parse_patt(env: REnv, t: C.CTerm, idx: C.NameMap<U32>, frs: U32) -> PPRes:
  pp_loop(10000000n, PPRun{PPTerm{t}, Nil{}, idx, frs}, env)

type PPListRes is Data:
  PPLOk{ps: List<&2, C.CPatt>, idx: C.NameMap<U32>, frs: U32}
  PPLErr{msg: String}

def parse_patts_step(rest: List<&2, C.CTerm>, pr: PPRes, acc: List<&2, C.CPatt>, +env: REnv) -> PPListRes:
  match rest pr:
    case _ PPErr{msg}:
      PPLErr{msg}
    case Nil{} PPOk{p, idx2, frs2}:
      PPLOk{C.rev_cpatts(Con{p, acc}, Nil{}), idx2, frs2}
    case Con{x, more} PPOk{p, idx2, frs2}:
      parse_patts_step(more, parse_patt(env, x, idx2, frs2), Con{p, acc}, env)

def parse_patts(env: REnv, ts: List<&2, C.CTerm>, idx: C.NameMap<U32>, frs: U32) -> PPListRes:
  match ts:
    case Nil{}:
      PPLOk{Nil{}, idx, frs}
    case Con{x, more}:
      +e2 = env
      parse_patts_step(more, parse_patt(e2, x, idx, frs), Nil{}, e2)

def all_vars_only(ts: List<&2, C.CTerm>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{C.CVar{_, _, _, _}, rest}:
      all_vars_only(rest)
    case _:
      False{}

# ---- Unroll Surface App Spine for Template Arg Checking ----

type SpineOut is Data:
  SpineOut{head: A.Term, args: List<&2, A.Term>}

def unroll_surf_app(fuel: Nat, t: A.Term, acc: List<&2, A.Term>) -> SpineOut:
  match fuel:
    case 0n:
      SpineOut{t, acc}
    case 1n+f:
      match t:
        case A.TApp{fn, x}:
          unroll_surf_app(f, fn, Con{x, acc})
        case other:
          o2 : A.Term = other
          SpineOut{o2, acc}

type TmplCheck is Data:
  TmplOk{args: List<&2, A.Term>}
  TmplErr{msg: String}

def rev_surf_terms(xs: List<&2, A.Term>, acc: List<&2, A.Term>) -> List<&2, A.Term>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_surf_terms(rest, Con{x, acc})

type TmplSt is Data:
  TSCont{xs: List<&2, A.Term>, seen_plain: Bool, rem: U32, acc: List<&2, A.Term>}
  TSDone{r: TmplCheck}

def tmpl_zero_check(is_z: Bool, inner: A.Term, rest: List<&2, A.Term>, rem: U32, acc: List<&2, A.Term>) -> TmplSt:
  match is_z:
    case True{}:
      TSDone{TmplErr{"resolve error: too many template '~' arguments"}}
    case False{}:
      TSCont{rest, False{}, U32.sub(rem, 1), Con{inner, acc}}

def tmpl_step(xs: List<&2, A.Term>, seen_plain: Bool, +rem: U32, acc: List<&2, A.Term>) -> TmplSt:
  match xs:
    case Nil{}:
      TSDone{TmplOk{rev_surf_terms(acc, Nil{})}}
    case Con{A.TTmplArg{inner}, rest}:
      match seen_plain:
        case True{}:
          TSDone{TmplErr{"resolve error: template '~' argument after plain argument"}}
        case False{}:
          tmpl_zero_check(U32.is_eq(rem, 0), inner, rest, rem, acc)
    case Con{other, rest}:
      o2 : A.Term = other
      TSCont{rest, True{}, rem, Con{o2, acc}}

def tmpl_loop(fuel: Nat, st: TmplSt) -> TmplCheck:
  match fuel:
    case 0n:
      TmplErr{"resolve error: template args out of fuel"}
    case 1n+f:
      match st:
        case TSDone{r}:
          r
        case TSCont{xs, sp, rem, acc}:
          tmpl_loop(f, tmpl_step(xs, sp, rem, acc))

def check_tmpl_args(xs: List<&2, A.Term>, rem: U32) -> TmplCheck:
  tmpl_loop(100000n, TSCont{xs, False{}, rem, Nil{}})

def def_tmpl_arity(mt: Maybe<&2, C.CTLD>) -> U32:
  match mt:
    case Some{C.CDefDecl{_, x, _, _, _, _, _, _, _}}:
      x
    case _:
      0

def head_tmpl_arity(head: C.CTerm, env: REnv) -> U32:
  match head:
    case C.CRef{k, _}:
      match env:
        case REnv{C.CBook{tlds, _, _, _}, _, _, _}:
          def_tmpl_arity(C.nm_get(C.CTLD, tlds, k))
    case _:
      0

def force_call_head(t: C.CTerm) -> C.CTerm:
  match t:
    case C.CVar{_, _, False{}, Some{rv}}:
      rv
    case other:
      other

# ---- BinOp Metadata ----

type BinMeta is Data:
  BMArrow{}
  BMMin{}
  BMCons{}
  BMOwn{nm: List<&2, U32>}
  BMBare{nm: List<&2, U32>}

def binop_meta(op: A.BinOp) -> BinMeta:
  match op:
    case A.OpArrow{}:
      BMArrow{}
    case A.OpMin{}:
      BMMin{}
    case A.OpCons{}:
      BMCons{}
    case A.OpAnd{}:
      BMOwn{C.str_to_bytes("Pair")}
    case A.OpOr{}:
      BMOwn{C.str_to_bytes("Or")}
    case A.OpOrOr{}:
      BMOwn{C.str_to_bytes("Bool.or")}
    case A.OpAndAnd{}:
      BMOwn{C.str_to_bytes("Bool.and")}
    case A.OpAppend{}:
      BMOwn{C.str_to_bytes("String.append")}
    case A.OpLt{}:
      BMBare{C.str_to_bytes(".is_lt")}
    case A.OpLe{}:
      BMBare{C.str_to_bytes(".is_le")}
    case A.OpGt{}:
      BMBare{C.str_to_bytes(".is_gt")}
    case A.OpGe{}:
      BMBare{C.str_to_bytes(".is_ge")}
    case A.OpBitOr{}:
      BMBare{C.str_to_bytes(".or")}
    case A.OpBitXor{}:
      BMBare{C.str_to_bytes(".xor")}
    case A.OpBitAnd{}:
      BMBare{C.str_to_bytes(".and")}
    case A.OpShl{}:
      BMBare{C.str_to_bytes(".shln")}
    case A.OpShr{}:
      BMBare{C.str_to_bytes(".shrn")}
    case A.OpAdd{}:
      BMBare{C.str_to_bytes(".add")}
    case A.OpSub{}:
      BMBare{C.str_to_bytes(".sub")}
    case A.OpMul{}:
      BMBare{C.str_to_bytes(".mul")}
    case A.OpDiv{}:
      BMBare{C.str_to_bytes(".div")}
    case A.OpMod{}:
      BMBare{C.str_to_bytes(".mod")}

# ---- Do-Notation Slice Helper (ts.slice(0, -1), ts.slice(-1)) ----

type SplitLast is Data:
  SLEmpty{}
  SLSome{init: List<&2, C.CTerm>, last: C.CTerm}

def split_last_go(rest: List<&2, C.CTerm>, x: C.CTerm, acc: List<&2, C.CTerm>) -> SplitLast:
  match rest:
    case Nil{}:
      SLSome{C.rev_cterms(acc, Nil{}), x}
    case Con{y, more}:
      split_last_go(more, y, Con{x, acc})

def split_last(xs: List<&2, C.CTerm>) -> SplitLast:
  match xs:
    case Nil{}:
      SLEmpty{}
    case Con{x, rest}:
      split_last_go(rest, x, Nil{})

def do_bind_args_sl(sl: SplitLast, tyA: C.CTerm, val: C.CTerm, cont: C.CTerm) -> List<&2, C.CTerm>:
  match sl:
    case SLEmpty{}:
      Con{tyA, Con{val, Con{cont, Nil{}}}}
    case SLSome{init, last}:
      C.app_cterms(init, Con{tyA, Con{last, Con{val, Con{cont, Nil{}}}}})

def do_bind_args(ts: List<&2, C.CTerm>, tyA: C.CTerm, val: C.CTerm, cont: C.CTerm) -> List<&2, C.CTerm>:
  do_bind_args_sl(split_last(ts), tyA, val, cont)

# ---- Single Tail-Recursive CEK Term & Body Resolver ----

type RVal is Data:
  RVTerm{t: C.CTerm}
  RVBody{b: C.CBody}
  RVTerms{xs: List<&2, C.CTerm>}
  RVArms{ks: List<&2, List<&2, U32>>, hs: List<&2, C.CTerm>}

type RState is Data:
  RSTerm{t: A.Term}
  RSTerms{xs: List<&2, A.Term>, acc: List<&2, C.CTerm>}
  RSBody{b: A.Body}
  RSRows{rows: List<&2, A.CaseRow>, nscruts: U32, acc: List<&2, C.CCase>}
  RSMatArms{arms: List<&2, A.MatArm>, acc_k: List<&2, List<&2, U32>>, acc_h: List<&2, C.CTerm>}
  RSDo{m: List<&2, U32>, ts: List<&2, C.CTerm>, stmts: List<&2, A.DoStmt>}
  RSRet{v: RVal}

type RK is Data:
  RKTermsItem{more: List<&2, A.Term>, acc: List<&2, C.CTerm>}
  RKTyp{}
  RKAllA{q: A.Quan, nm: List<&2, U32>, tyB: A.Term}
  RKAllB{q: A.Quan, nm: List<&2, U32>, bi: U32, tyA: C.CTerm, saved_idx: C.NameMap<U32>}
  RKExiA{nm: List<&2, U32>, tyB: A.Term}
  RKExiB{nm: List<&2, U32>, bi: U32, tyA: C.CTerm, saved_idx: C.NameMap<U32>}
  RKLamBody{q: A.Quan, nm: List<&2, U32>, bi: U32, saved_idx: C.NameMap<U32>}
  RKAppHead{args: List<&2, A.Term>}
  RKAppArgs{head: C.CTerm}
  RKOffload{}
  RKAdtArgs{nm: List<&2, U32>}
  RKPlusAdtArgs{nm: List<&2, U32>}
  RKCtrArgs{nm: List<&2, U32>}
  RKMatArmRhs{ck: List<&2, U32>, more: List<&2, A.MatArm>, acc_k: List<&2, List<&2, U32>>, acc_h: List<&2, C.CTerm>}
  RKMatArmsDone{tail: A.Term}
  RKMatTail{ks: List<&2, List<&2, U32>>, hs: List<&2, C.CTerm>}
  RKAnnX{T: A.Term}
  RKAnnT{cx: C.CTerm}
  RKEqlA{b: A.Term, T: A.Term, is_neq: Bool}
  RKEqlB{ca: C.CTerm, T: A.Term, is_neq: Bool}
  RKEqlT{ca: C.CTerm, cb: C.CTerm, is_neq: Bool}
  RKRwtE{vnm: List<&2, U32>, P: A.Term, f: A.Body}
  RKRwtP{ce: C.CTerm, xi: U32, vnm: List<&2, U32>, ei: U32, f: A.Body, saved_idx: C.NameMap<U32>}
  RKRwtF{ce: C.CTerm, cp: C.CTerm}
  RKListArgs{}
  RKArrVal{ty: A.Term, is_mul: Bool, n: A.Term}
  RKArrTy{cval: C.CTerm, is_mul: Bool, n: A.Term}
  RKArrN{cval: C.CTerm, cty: C.CTerm, is_mul: Bool}
  RKIdxGetX{ix: A.Term}
  RKIdxGetI{cx: C.CTerm}
  RKIdxSetX{ix: A.Term, v: A.Term}
  RKIdxSetI{cx: C.CTerm, v: A.Term}
  RKIdxSetV{cx: C.CTerm, ci: C.CTerm}
  RKTupA{b: A.Term}
  RKTupB{ca: C.CTerm}
  RKGrpBody{}
  RKOpAnnBody{T: A.Term}
  RKOpAnnTy{flat: C.CTerm}
  RKBinA{op: A.BinOp, b: A.Term}
  RKBinB{op: A.BinOp, ca: C.CTerm}
  RKNatSucc{n: U32}
  RKDoArgs{m: List<&2, U32>, stmts: List<&2, A.DoStmt>}
  RKDoRet{m: List<&2, U32>, ts: List<&2, C.CTerm>}
  RKDoFinal{m: List<&2, U32>, ts: List<&2, C.CTerm>}
  RKDoLetTy{m: List<&2, U32>, ts: List<&2, C.CTerm>, q: A.Quan, nm: List<&2, U32>, val: A.Term, rest_stmts: List<&2, A.DoStmt>}
  RKDoLetVal{m: List<&2, U32>, ts: List<&2, C.CTerm>, q: A.Quan, nm: List<&2, U32>, cty: C.CTerm, rest_stmts: List<&2, A.DoStmt>}
  RKDoLetBody{q: A.Quan, nm: List<&2, U32>, bi: U32, cval: C.CTerm, cty: C.CTerm, saved_idx: C.NameMap<U32>}
  RKDoBindTy{m: List<&2, U32>, ts: List<&2, C.CTerm>, q: A.Quan, nm: List<&2, U32>, val: A.Term, rest_stmts: List<&2, A.DoStmt>}
  RKDoBindVal{m: List<&2, U32>, ts: List<&2, C.CTerm>, q: A.Quan, nm: List<&2, U32>, cty: C.CTerm, rest_stmts: List<&2, A.DoStmt>}
  RKDoBindBody{m: List<&2, U32>, ts: List<&2, C.CTerm>, q: A.Quan, nm: List<&2, U32>, bi: U32, cty: C.CTerm, cval: C.CTerm, saved_idx: C.NameMap<U32>}
  RKDoStepVal{m: List<&2, U32>, ts: List<&2, C.CTerm>, tyA: C.CTerm, rest_stmts: List<&2, A.DoStmt>}
  RKReplyBody{}
  # Body continuations
  RKMatchScruts{rows: List<&2, A.CaseRow>}
  RKMatchRows{es: List<&2, C.CTerm>}
  RKCasePats{body: A.Body, more: List<&2, A.CaseRow>, nscruts: U32, acc: List<&2, C.CCase>}
  RKCaseBody{patts: List<&2, C.CPatt>, more: List<&2, A.CaseRow>, nscruts: U32, acc: List<&2, C.CCase>, saved_idx: C.NameMap<U32>}
  RKLocalRhs{q: A.Quan, lhs: List<&2, A.Term>, ty: Maybe<&2, A.Term>, next: A.Body}
  RKLocalTy{q: A.Quan, lhs: List<&2, A.Term>, cvs: List<&2, C.CTerm>, next: A.Body}
  RKLocalLhs{q: A.Quan, has_ty: Bool, cvs: List<&2, C.CTerm>, next: A.Body}
  RKLocalNext{q: A.Quan, patts: List<&2, C.CPatt>, cvs: List<&2, C.CTerm>, saved_idx: C.NameMap<U32>}

type RMach is Data:
  RMRun{st: RState, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32}
  RMDone{v: RVal, frs: U32}
  RMErr{msg: String}

def fold_mat_rev(ks: List<&2, List<&2, U32>>, hs: List<&2, C.CTerm>, acc: C.CTerm) -> C.CTerm:
  match ks hs:
    case Con{k, kr} Con{h, hr}:
      fold_mat_rev(kr, hr, C.CMat{k, h, acc})
    case _ _:
      acc

def fold_list_rev(rev_xs: List<&2, C.CTerm>, +con_k: List<&2, U32>, acc: C.CTerm) -> C.CTerm:
  match rev_xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      fold_list_rev(rest, con_k, C.CCtr{con_k, Con{x, Con{acc, Nil{}}}})

def parse_var_reso(sr: StrRes, k: List<&2, U32>, has_dot: Bool, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{q}:
      match has_dot:
        case True{}:
          RMRun{RSRet{RVTerm{C.CRef{q, False{}}}}, ks, idx, frs}
        case False{}:
          +f0 = frs
          RMRun{RSRet{RVTerm{C.CVar{k, f0, False{}, Some{C.CRef{q, False{}}}}}}, ks, idx, U32.add(f0, 1)}

def parse_var_lookup(mi: Maybe<&2, U32>, +k: List<&2, U32>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32, env: REnv) -> RMach:
  match mi:
    case Some{i}:
      RMRun{RSRet{RVTerm{C.CVar{k, i, False{}, None{}}}}, ks, idx, frs}
    case None{}:
      parse_var_reso(parse_reso_tlds(env, k), k, C.u32_has_byte(k, 46), ks, idx, frs)

def r_plus_var_bad(bad: Bool, k: List<&2, U32>, n: U32, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match bad:
    case True{}:
      RMErr{"resolve error: +D requires a quant-only datatype"}
    case False{}:
      RMRun{RSRet{RVTerm{C.CADT{k, prepend_quas(U32.to_nat(n), A.QMany{}, Nil{}), Nil{}}}}, ks, idx, frs}

def r_plus_var_adt(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, nm: List<&2, U32>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match mt:
    case Some{C.CADTDecl{+n, +g, _, _, _}}:
      r_plus_var_bad(Bool.or(U32.is_eq(g, 0), U32.is_lt(g, n)), k, n, ks, idx, frs)
    case _:
      RMRun{RSRet{RVTerm{C.CVar{nm, 0, True{}, None{}}}}, ks, idx, frs}

def r_plus_var_reso(sr: StrRes, tlds: C.NameMap<C.CTLD>, nm: List<&2, U32>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{+k}:
      r_plus_var_adt(C.nm_get(C.CTLD, tlds, k), k, nm, ks, idx, frs)

def r_num_done(nr: NumRes, kind: A.NumKind, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match nr:
    case NumErr{msg}:
      RMErr{msg}
    case NumOk{v}:
      match kind:
        case A.NKNat{}:
          RMRun{RSRet{RVTerm{C.CLitNat{v}}}, ks, idx, frs}
        case A.NKU32{}:
          RMRun{RSRet{RVTerm{C.CLitU32{v}}}, ks, idx, frs}
        case A.NKF32{}:
          RMRun{RSRet{RVTerm{C.CLitF32{v}}}, ks, idx, frs}

def r_natsucc_num(nr: NumRes, rest_t: A.Term, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match nr:
    case NumErr{msg}:
      RMErr{msg}
    case NumOk{n}:
      RMRun{RSTerm{rest_t}, Con{RKNatSucc{n}, ks}, idx, frs}

def r_lam_open(oo: OpenOut, q: A.Quan, nm: List<&2, U32>, body: A.Body, saved_idx: C.NameMap<U32>, ks: List<&2, RK>) -> RMach:
  match oo:
    case OpenOut{bi, idx2, frs2}:
      RMRun{RSBody{body}, Con{RKLamBody{q, nm, bi, saved_idx}, ks}, idx2, frs2}

def r_app_spine(so: SpineOut, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match so:
    case SpineOut{head, args}:
      RMRun{RSTerm{head}, Con{RKAppHead{args}, ks}, idx, frs}

def r_step_term(t: A.Term, ks: List<&2, RK>, +idx: C.NameMap<U32>, frs: U32, +env: REnv) -> RMach:
  match t:
    case A.TVar{+nm}:
      parse_var_lookup(C.nm_get(U32, idx, nm), nm, ks, idx, frs, env)
    case A.TTyp{g}:
      RMRun{RSTerm{g}, Con{RKTyp{}, ks}, idx, frs}
    case A.TQnt{}:
      RMRun{RSRet{RVTerm{C.CQnt{}}}, ks, idx, frs}
    case A.TQua{q}:
      RMRun{RSRet{RVTerm{C.CQua{q}}}, ks, idx, frs}
    case A.TAll{q, nm, tyA, tyB}:
      RMRun{RSTerm{tyA}, Con{RKAllA{q, nm, tyB}, ks}, idx, frs}
    case A.TExi{nm, tyA, tyB}:
      RMRun{RSTerm{tyA}, Con{RKExiA{nm, tyB}, ks}, idx, frs}
    case A.TLam{q, +nm, body}:
      r_lam_open(parse_open(idx, frs, nm), q, nm, body, idx, ks)
    case A.TApp{fn, x}:
      r_app_spine(unroll_surf_app(1000000n, A.TApp{fn, x}, Nil{}), ks, idx, frs)
    case A.TOffload{f}:
      RMRun{RSTerm{f}, Con{RKOffload{}, ks}, idx, frs}
    case A.TTmplArg{_}:
      RMErr{"resolve error: unexpected '~' outside template call"}
    case A.TAdt{nm, args}:
      RMRun{RSTerms{args, Nil{}}, Con{RKAdtArgs{nm}, ks}, idx, frs}
    case A.TCtr{nm, args}:
      RMRun{RSTerms{args, Nil{}}, Con{RKCtrArgs{nm}, ks}, idx, frs}
    case A.TMat{arms, tail}:
      RMRun{RSMatArms{arms, Nil{}, Nil{}}, Con{RKMatArmsDone{tail}, ks}, idx, frs}
    case A.TEfq{}:
      RMRun{RSRet{RVTerm{C.CEfq{}}}, ks, idx, frs}
    case A.TAnn{x, T}:
      RMRun{RSTerm{x}, Con{RKAnnX{T}, ks}, idx, frs}
    case A.TEql{a, b, T, is_neq}:
      RMRun{RSTerm{a}, Con{RKEqlA{b, T, is_neq}, ks}, idx, frs}
    case A.TRfl{}:
      RMRun{RSRet{RVTerm{C.CRfl{}}}, ks, idx, frs}
    case A.TRwt{vnm, e, P, f}:
      RMRun{RSTerm{e}, Con{RKRwtE{vnm, P, f}, ks}, idx, frs}
    case A.THol{nm}:
      RMRun{RSRet{RVTerm{C.CHol{nm}}}, ks, idx, frs}
    case A.TNum{kind, raw}:
      match kind:
        case A.NKNat{}:
          r_num_done(parse_u32_raw(raw), A.NKNat{}, ks, idx, frs)
        case A.NKU32{}:
          r_num_done(parse_u32_raw(raw), A.NKU32{}, ks, idx, frs)
        case A.NKF32{}:
          r_num_done(parse_f32_raw(raw), A.NKF32{}, ks, idx, frs)
    case A.TStr{cs}:
      RMRun{RSRet{RVTerm{lit_of(cs)}}, ks, idx, frs}
    case A.TChr{c}:
      RMRun{RSRet{RVTerm{C.CCtr{C.str_to_bytes("Chr"), Con{C.CLitU32{c}, Nil{}}}}}, ks, idx, frs}
    case A.TList{xs}:
      RMRun{RSTerms{xs, Nil{}}, Con{RKListArgs{}, ks}, idx, frs}
    case A.TArrNew{val, ty, is_mul, n}:
      RMRun{RSTerm{val}, Con{RKArrVal{ty, is_mul, n}, ks}, idx, frs}
    case A.TIdxGet{x, ix}:
      RMRun{RSTerm{x}, Con{RKIdxGetX{ix}, ks}, idx, frs}
    case A.TIdxSet{x, ix, v}:
      RMRun{RSTerm{x}, Con{RKIdxSetX{ix, v}, ks}, idx, frs}
    case A.TTup{a, b}:
      RMRun{RSTerm{a}, Con{RKTupA{b}, ks}, idx, frs}
    case A.TGrp{b}:
      RMRun{RSBody{b}, Con{RKGrpBody{}, ks}, idx, frs}
    case A.TOpAnn{b, T}:
      RMRun{RSBody{b}, Con{RKOpAnnBody{T}, ks}, idx, frs}
    case A.TPlus{inner}:
      match inner:
        case A.TAdt{nm, args}:
          RMRun{RSTerms{args, Nil{}}, Con{RKPlusAdtArgs{nm}, ks}, idx, frs}
        case A.TVar{+nm}:
          match env:
            case REnv{C.CBook{tlds, _, _, _}, _, _, _}:
              r_plus_var_reso(parse_reso_tlds(env, nm), tlds, nm, ks, idx, frs)
        case _:
          RMErr{"resolve error: expected datatype or binder name after +"}
    case A.TDo{m, args, stmts}:
      RMRun{RSTerms{args, Nil{}}, Con{RKDoArgs{m, stmts}, ks}, idx, frs}
    case A.TBin{op, a, b}:
      RMRun{RSTerm{a}, Con{RKBinA{op, b}, ks}, idx, frs}
    case A.TNatSucc{raw, rest_t}:
      r_natsucc_num(parse_u32_raw(raw), rest_t, ks, idx, frs)

def r_do_unit_reso(sr: StrRes, unit_nm: List<&2, U32>, m: List<&2, U32>, ts: List<&2, C.CTerm>, val: A.Term, rest: List<&2, A.DoStmt>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{uq}:
      +f0 = frs
      tyA : C.CTerm = C.CVar{unit_nm, f0, False{}, Some{C.CRef{uq, False{}}}}
      RMRun{RSTerm{val}, Con{RKDoStepVal{m, ts, tyA, rest}, ks}, idx, U32.add(f0, 1)}

def r_do_unit_lookup(mi: Maybe<&2, U32>, +unit_nm: List<&2, U32>, m: List<&2, U32>, ts: List<&2, C.CTerm>, val: A.Term, rest: List<&2, A.DoStmt>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32, env: REnv) -> RMach:
  match mi:
    case Some{ui}:
      RMRun{RSTerm{val}, Con{RKDoStepVal{m, ts, C.CVar{unit_nm, ui, False{}, None{}}, rest}, ks}, idx, frs}
    case None{}:
      r_do_unit_reso(parse_reso_tlds(env, unit_nm), unit_nm, m, ts, val, rest, ks, idx, frs)

def r_do_step(m: List<&2, U32>, ts: List<&2, C.CTerm>, stmts: List<&2, A.DoStmt>, ks: List<&2, RK>, +idx: C.NameMap<U32>, frs: U32, env: REnv) -> RMach:
  match stmts:
    case Nil{}:
      RMErr{"resolve error: empty do block"}
    case Con{st, rest}:
      match st:
        case A.DoReturn{e}:
          RMRun{RSTerm{e}, Con{RKDoRet{m, ts}, ks}, idx, frs}
        case A.DoFinal{e}:
          RMRun{RSTerm{e}, Con{RKDoFinal{m, ts}, ks}, idx, frs}
        case A.DoLet{q, nm, ty, val}:
          RMRun{RSTerm{ty}, Con{RKDoLetTy{m, ts, q, nm, val, rest}, ks}, idx, frs}
        case A.DoBind{q, nm, ty, val}:
          RMRun{RSTerm{ty}, Con{RKDoBindTy{m, ts, q, nm, val, rest}, ks}, idx, frs}
        case A.DoExec{ty, val}:
          RMRun{RSTerm{ty}, Con{RKDoBindTy{m, ts, A.QLone{}, C.str_to_bytes("_"), val, rest}, ks}, idx, frs}
        case A.DoStep{val}:
          +unit_nm = C.str_to_bytes("Unit")
          r_do_unit_lookup(C.nm_get(U32, idx, unit_nm), unit_nm, m, ts, val, rest, ks, idx, frs, env)

def r_step_body(b: A.Body, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match b:
    case A.BMatch{scruts, rows}:
      RMRun{RSTerms{scruts, Nil{}}, Con{RKMatchScruts{rows}, ks}, idx, frs}
    case A.BLocal{q, lhs, ty, rhs, next}:
      RMRun{RSTerms{rhs, Nil{}}, Con{RKLocalRhs{q, lhs, ty, next}, ks}, idx, frs}
    case A.BReply{t}:
      RMRun{RSTerm{t}, Con{RKReplyBody{}, ks}, idx, frs}

# ---- Continuation Helpers for r_ret ----

def r_call_reso(sr: StrRes, args: List<&2, C.CTerm>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{rk}:
      RMRun{RSRet{RVTerm{apply_cterms(C.CRef{rk, False{}}, args)}}, ks, idx, frs}

def r_do_final_adt(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, ts: List<&2, C.CTerm>, e: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match mt:
    case Some{C.CADTDecl{_, _, _, _, _}}:
      RMRun{RSRet{RVTerm{C.CAnn{e, C.CADT{k, ts, Nil{}}}}}, ks, idx, frs}
    case _:
      RMRun{RSRet{RVTerm{C.CAnn{e, apply_cterms(C.CRef{k, False{}}, ts)}}}, ks, idx, frs}

def r_do_final_reso(sr: StrRes, tlds: C.NameMap<C.CTLD>, ts: List<&2, C.CTerm>, e: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{+k}:
      r_do_final_adt(C.nm_get(C.CTLD, tlds, k), k, ts, e, ks, idx, frs)

def r_do_args_reso(sr: StrRes, env: REnv, m: List<&2, U32>, cargs: List<&2, C.CTerm>, stmts: List<&2, A.DoStmt>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{rk}:
      ts = parse_fill(env, rk, cargs)
      RMRun{RSDo{m, ts, stmts}, ks, idx, frs}

def r_adt_reso(sr: StrRes, env: REnv, cargs: List<&2, C.CTerm>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{+rk}:
      RMRun{RSRet{RVTerm{C.CADT{rk, parse_fill(env, rk, cargs), Nil{}}}}, ks, idx, frs}

def r_plus_adt_zero(is_z: Bool, env: REnv, +rk: List<&2, U32>, g: U32, cargs: List<&2, C.CTerm>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match is_z:
    case True{}:
      RMErr{"resolve error: +D<..> requires a datatype with leading Quant parameters"}
    case False{}:
      xs = parse_fill(env, rk, cargs)
      RMRun{RSRet{RVTerm{C.CADT{rk, replace_prefix_many(U32.to_nat(g), xs, Nil{}), Nil{}}}}, ks, idx, frs}

def r_plus_adt_tld(mt: Maybe<&2, C.CTLD>, env: REnv, +rk: List<&2, U32>, cargs: List<&2, C.CTerm>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match mt:
    case Some{C.CADTDecl{_, +g, _, _, _}}:
      r_plus_adt_zero(U32.is_eq(g, 0), env, rk, g, cargs, ks, idx, frs)
    case _:
      RMErr{"resolve error: +D<..> requires a declared datatype"}

def r_plus_adt_reso(sr: StrRes, +env: REnv, cargs: List<&2, C.CTerm>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{+rk}:
      match env:
        case REnv{C.CBook{tlds, _, _, _}, _, _, _}:
          r_plus_adt_tld(C.nm_get(C.CTLD, tlds, rk), env, rk, cargs, ks, idx, frs)

def r_ctr_reso(sr: StrRes, cargs: List<&2, C.CTerm>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{rk}:
      RMRun{RSRet{RVTerm{C.CCtr{rk, cargs}}}, ks, idx, frs}

def r_arr_mul_log2(ml: Maybe<&2, U32>, env: REnv, cty: C.CTerm, cval2: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match ml:
    case None{}:
      RMErr{"resolve error: array '*' count must be a power of two"}
    case Some{d}:
      an : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("Array.new")), False{}}
      RMRun{RSRet{RVTerm{C.CApp{C.CApp{C.CApp{an, cty}, C.CLitNat{d}}, cval2}}}, ks, idx, frs}

def r_arr_mul_nat(mn: Maybe<&2, U32>, env: REnv, cty: C.CTerm, cval2: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match mn:
    case None{}:
      RMErr{"resolve error: array '*' count must be a closed power of two Nat"}
    case Some{k}:
      r_arr_mul_log2(log2_pow2(k), env, cty, cval2, ks, idx, frs)

def r_arr_ns_done(nr: NSRes, env: REnv, cty: C.CTerm, is_mul: Bool, cn: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match nr:
    case NSErr{msg}:
      RMErr{msg}
    case NSOk{cval2}:
      match is_mul:
        case True{}:
          r_arr_mul_nat(nat_from_term(cn), env, cty, cval2, ks, idx, frs)
        case False{}:
          an : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("Array.new")), False{}}
          RMRun{RSRet{RVTerm{C.CApp{C.CApp{C.CApp{an, cty}, cn}, cval2}}}, ks, idx, frs}

def r_idx_get_ns(nr: NSRes, env: REnv, u: C.CTerm, cx: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match nr:
    case NSErr{msg}:
      RMErr{msg}
    case NSOk{ci2}:
      ag : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("Array.get")), False{}}
      RMRun{RSRet{RVTerm{C.CApp{C.CApp{C.CApp{ag, u}, cx}, ci2}}}, ks, idx, frs}

def r_idx_set_ns(nr: NSRes, cx: C.CTerm, v: A.Term, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match nr:
    case NSErr{msg}:
      RMErr{msg}
    case NSOk{ci2}:
      RMRun{RSTerm{v}, Con{RKIdxSetV{cx, ci2}, ks}, idx, frs}

def r_flat_to_term(fr: F.FlattenRes, ks: List<&2, RK>, idx: C.NameMap<U32>) -> RMach:
  match fr:
    case F.FlatErr{msg}:
      RMErr{msg}
    case F.FlatOk{t, frs2}:
      RMRun{RSRet{RVTerm{t}}, ks, idx, frs2}

def r_flat_lam(fr: F.FlattenRes, q: A.Quan, nm: List<&2, U32>, bi: U32, ks: List<&2, RK>, saved_idx: C.NameMap<U32>) -> RMach:
  match fr:
    case F.FlatErr{msg}:
      RMErr{msg}
    case F.FlatOk{cf, frs2}:
      RMRun{RSRet{RVTerm{C.CLam{nm, bi, q, cf}}}, ks, saved_idx, frs2}

def r_flat_rwt(fr: F.FlattenRes, ce: C.CTerm, cp: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>) -> RMach:
  match fr:
    case F.FlatErr{msg}:
      RMErr{msg}
    case F.FlatOk{cf, frs2}:
      RMRun{RSRet{RVTerm{C.CRwt{ce, cp, cf}}}, ks, idx, frs2}

def r_flat_opann(fr: F.FlattenRes, T: A.Term, ks: List<&2, RK>, idx: C.NameMap<U32>) -> RMach:
  match fr:
    case F.FlatErr{msg}:
      RMErr{msg}
    case F.FlatOk{flat, frs2}:
      RMRun{RSTerm{T}, Con{RKOpAnnTy{flat}, ks}, idx, frs2}

def r_opann_ns(nr: NSRes, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match nr:
    case NSErr{msg}:
      RMErr{msg}
    case NSOk{out}:
      RMRun{RSRet{RVTerm{out}}, ks, idx, frs}

def r_bin_meta(bm: BinMeta, ca: C.CTerm, cb: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32, env: REnv) -> RMach:
  match bm:
    case BMArrow{}:
      +f0 = frs
      RMRun{RSRet{RVTerm{C.CAll{A.QLone{}, C.str_to_bytes("_"), f0, ca, cb}}}, ks, idx, U32.add(f0, 1)}
    case BMMin{}:
      RMRun{RSRet{RVTerm{C.CMin{ca, cb}}}, ks, idx, frs}
    case BMCons{}:
      RMRun{RSRet{RVTerm{C.CCtr{parse_own_ctrs(env, C.str_to_bytes("Con")), Con{ca, Con{cb, Nil{}}}}}}, ks, idx, frs}
    case BMOwn{nm}:
      fref : C.CTerm = C.CRef{parse_own_tlds(env, nm), False{}}
      RMRun{RSRet{RVTerm{C.CApp{C.CApp{fref, ca}, cb}}}, ks, idx, frs}
    case BMBare{nm}:
      fref : C.CTerm = C.CRef{nm, False{}}
      RMRun{RSRet{RVTerm{C.CApp{C.CApp{fref, ca}, cb}}}, ks, idx, frs}

def r_bin_build(op: A.BinOp, ca: C.CTerm, cb: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32, env: REnv) -> RMach:
  r_bin_meta(binop_meta(op), ca, cb, ks, idx, frs, env)

def r_natsucc_big(is_big: Bool, n: U32, ct: C.CTerm, env: REnv, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match is_big:
    case True{}:
      na : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("Nat.add")), False{}}
      RMRun{RSRet{RVTerm{C.CApp{C.CApp{na, C.CLitNat{n}}, ct}}}, ks, idx, frs}
    case False{}:
      RMRun{RSRet{RVTerm{wrap_succ(U32.to_nat(n), ct)}}, ks, idx, frs}

def r_natsucc_add(fits: Bool, +n: U32, v: U32, env: REnv, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match fits:
    case True{}:
      RMRun{RSRet{RVTerm{C.CLitNat{U32.add(n, v)}}}, ks, idx, frs}
    case False{}:
      r_natsucc_big(U32.is_gt(n, 256), n, C.CLitNat{v}, env, ks, idx, frs)

def r_natsucc_term(+n: U32, ct: C.CTerm, env: REnv, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match ct:
    case C.CLitNat{+v}:
      r_natsucc_add(U32.is_le(v, U32.sub(4294967295, n)), n, v, env, ks, idx, frs)
    case other:
      o2 : C.CTerm = other
      r_natsucc_big(U32.is_gt(n, 256), n, o2, env, ks, idx, frs)

def r_tmpl_check_res(tc: TmplCheck, head: C.CTerm, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match tc:
    case TmplErr{msg}:
      RMErr{msg}
    case TmplOk{args2}:
      RMRun{RSTerms{args2, Nil{}}, Con{RKAppArgs{head}, ks}, idx, frs}

def r_case_patts_res(pr: PPListRes, body: A.Body, more: List<&2, A.CaseRow>, nscruts: U32, acc: List<&2, C.CCase>, ks: List<&2, RK>, saved_idx: C.NameMap<U32>) -> RMach:
  match pr:
    case PPLErr{msg}:
      RMErr{msg}
    case PPLOk{patts, idx2, frs2}:
      RMRun{RSBody{body}, Con{RKCaseBody{patts, more, nscruts, acc, saved_idx}, ks}, idx2, frs2}

def r_case_patts_len(ok: Bool, env: REnv, cts: List<&2, C.CTerm>, body: A.Body, more: List<&2, A.CaseRow>, nscruts: U32, acc: List<&2, C.CCase>, ks: List<&2, RK>, +idx: C.NameMap<U32>, frs: U32) -> RMach:
  match ok:
    case False{}:
      RMErr{"resolve error: case pattern count does not match scrutinee count"}
    case True{}:
      r_case_patts_res(parse_patts(env, cts, idx, frs), body, more, nscruts, acc, ks, idx)

def r_local_patts_res(pr: PPListRes, q: A.Quan, cvs: List<&2, C.CTerm>, next: A.Body, ks: List<&2, RK>, saved_idx: C.NameMap<U32>) -> RMach:
  match pr:
    case PPLErr{msg}:
      RMErr{msg}
    case PPLOk{patts, idx2, frs2}:
      RMRun{RSBody{next}, Con{RKLocalNext{q, patts, cvs, saved_idx}, ks}, idx2, frs2}

def r_local_lhs_check(ok: Bool, env: REnv, clhs: List<&2, C.CTerm>, q: A.Quan, cvs: List<&2, C.CTerm>, next: A.Body, ks: List<&2, RK>, +idx: C.NameMap<U32>, frs: U32) -> RMach:
  match ok:
    case False{}:
      RMErr{"resolve error: parallel or typed let must bind variable names"}
    case True{}:
      r_local_patts_res(parse_patts(env, clhs, idx, frs), q, cvs, next, ks, idx)

def r_local_ann_vs(cvs: List<&2, C.CTerm>, cty: C.CTerm) -> List<&2, C.CTerm>:
  match cvs:
    case Con{v0, rest}:
      Con{C.CAnn{v0, cty}, rest}
    case Nil{}:
      Nil{}

def r_mat_arm_reso(sr: StrRes, rhs: A.Term, more: List<&2, A.MatArm>, acc_k: List<&2, List<&2, U32>>, acc_h: List<&2, C.CTerm>, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match sr:
    case StrErr{msg}:
      RMErr{msg}
    case StrOk{ck}:
      RMRun{RSTerm{rhs}, Con{RKMatArmRhs{ck, more, acc_k, acc_h}, ks}, idx, frs}

def r_open_all_b(oo: OpenOut, q: A.Quan, nm: List<&2, U32>, tyA: C.CTerm, tyB: A.Term, saved_idx: C.NameMap<U32>, rest: List<&2, RK>) -> RMach:
  match oo:
    case OpenOut{bi, idx2, frs2}:
      RMRun{RSTerm{tyB}, Con{RKAllB{q, nm, bi, tyA, saved_idx}, rest}, idx2, frs2}

def r_open_exi_b(oo: OpenOut, nm: List<&2, U32>, tyA: C.CTerm, tyB: A.Term, saved_idx: C.NameMap<U32>, rest: List<&2, RK>) -> RMach:
  match oo:
    case OpenOut{bi, idx2, frs2}:
      RMRun{RSTerm{tyB}, Con{RKExiB{nm, bi, tyA, saved_idx}, rest}, idx2, frs2}

def r_open_rwt_p(oo: OpenOut, ce: C.CTerm, xi: U32, vnm: List<&2, U32>, P: A.Term, f: A.Body, saved_idx: C.NameMap<U32>, rest: List<&2, RK>) -> RMach:
  match oo:
    case OpenOut{ei, idx2, frs2}:
      RMRun{RSTerm{P}, Con{RKRwtP{ce, xi, vnm, ei, f, saved_idx}, rest}, idx2, frs2}

def r_open_do_let(oo: OpenOut, m: List<&2, U32>, ts: List<&2, C.CTerm>, q: A.Quan, nm: List<&2, U32>, cval: C.CTerm, cty: C.CTerm, rest_stmts: List<&2, A.DoStmt>, saved_idx: C.NameMap<U32>, rest: List<&2, RK>) -> RMach:
  match oo:
    case OpenOut{bi, idx2, frs2}:
      RMRun{RSDo{m, ts, rest_stmts}, Con{RKDoLetBody{q, nm, bi, cval, cty, saved_idx}, rest}, idx2, frs2}

def r_open_do_bind(oo: OpenOut, +m: List<&2, U32>, +ts: List<&2, C.CTerm>, q: A.Quan, nm: List<&2, U32>, cty: C.CTerm, cval: C.CTerm, rest_stmts: List<&2, A.DoStmt>, saved_idx: C.NameMap<U32>, rest: List<&2, RK>) -> RMach:
  match oo:
    case OpenOut{bi, idx2, frs2}:
      RMRun{RSDo{m, ts, rest_stmts}, Con{RKDoBindBody{m, ts, q, nm, bi, cty, cval, saved_idx}, rest}, idx2, frs2}

def r_eql_finish(is_neq: Bool, ca: C.CTerm, cb: C.CTerm, cT: C.CTerm, rest: List<&2, RK>, idx: C.NameMap<U32>, frs: U32, env: REnv) -> RMach:
  match is_neq:
    case False{}:
      RMRun{RSRet{RVTerm{C.CEql{ca, cb, cT}}}, rest, idx, frs}
    case True{}:
      +f0 = frs
      emp : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("Empty")), False{}}
      RMRun{RSRet{RVTerm{C.CAll{A.QLone{}, C.str_to_bytes("_"), f0, C.CEql{ca, cb, cT}, emp}}}, rest, idx, U32.add(f0, 1)}

def r_local_rhs_ty(ty: Maybe<&2, A.Term>, q: A.Quan, lhs: List<&2, A.Term>, cvs: List<&2, C.CTerm>, next: A.Body, rest: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match ty:
    case None{}:
      RMRun{RSTerms{lhs, Nil{}}, Con{RKLocalLhs{q, False{}, cvs, next}, rest}, idx, frs}
    case Some{T}:
      RMRun{RSTerm{T}, Con{RKLocalTy{q, lhs, cvs, next}, rest}, idx, frs}

def r_offload_head(h: C.CTerm, rest: List<&2, RK>, idx: C.NameMap<U32>, frs: U32) -> RMach:
  match h:
    case C.CRef{rk, _}:
      RMRun{RSRet{RVTerm{C.CRef{rk, True{}}}}, rest, idx, frs}
    case _:
      RMErr{"resolve error: expected a named def before !"}

def r_ret(ks: List<&2, RK>, v: RVal, +idx: C.NameMap<U32>, frs: U32, +env: REnv) -> RMach:
  match ks:
    case Nil{}:
      RMDone{v, frs}
    case Con{k, rest}:
      match k:
        case RKTermsItem{more, acc}:
          match v:
            case RVTerm{ct}:
              RMRun{RSTerms{more, Con{ct, acc}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected term"}
        case RKTyp{}:
          match v:
            case RVTerm{cg}:
              RMRun{RSRet{RVTerm{C.CTyp{cg}}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected kind"}
        case RKAllA{q, +nm, tyB}:
          match v:
            case RVTerm{tyA}:
              r_open_all_b(parse_open(idx, frs, nm), q, nm, tyA, tyB, idx, rest)
            case _:
              RMErr{"resolve error: internal expected all A"}
        case RKAllB{q, nm, bi, tyA, saved_idx}:
          match v:
            case RVTerm{tyB}:
              RMRun{RSRet{RVTerm{C.CAll{q, nm, bi, tyA, tyB}}}, rest, saved_idx, frs}
            case _:
              RMErr{"resolve error: internal expected all B"}
        case RKExiA{+nm, tyB}:
          match v:
            case RVTerm{tyA}:
              r_open_exi_b(parse_open(idx, frs, nm), nm, tyA, tyB, idx, rest)
            case _:
              RMErr{"resolve error: internal expected exi A"}
        case RKExiB{nm, bi, tyA, saved_idx}:
          match v:
            case RVTerm{tyB}:
              ex : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("Exists")), False{}}
              lam : C.CTerm = C.CLam{nm, bi, A.QLone{}, tyB}
              RMRun{RSRet{RVTerm{C.CApp{C.CApp{ex, tyA}, lam}}}, rest, saved_idx, frs}
            case _:
              RMErr{"resolve error: internal expected exi B"}
        case RKLamBody{q, nm, bi, saved_idx}:
          match v:
            case RVBody{cb}:
              r_flat_lam(F.body_flatten(cb, Nil{}, frs), q, nm, bi, rest, saved_idx)
            case _:
              RMErr{"resolve error: internal expected lam body"}
        case RKAppHead{args}:
          match v:
            case RVTerm{chead0}:
              +chead = force_call_head(chead0)
              r_tmpl_check_res(check_tmpl_args(args, head_tmpl_arity(chead, env)), chead, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected app head"}
        case RKAppArgs{head}:
          match v:
            case RVTerms{cargs}:
              RMRun{RSRet{RVTerm{apply_cterms(head, cargs)}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected app args"}
        case RKOffload{}:
          match v:
            case RVTerm{cf}:
              r_offload_head(force_call_head(cf), rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected offload head"}
        case RKAdtArgs{nm}:
          match v:
            case RVTerms{cargs}:
              r_adt_reso(parse_reso_tlds(env, nm), env, cargs, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected adt args"}
        case RKPlusAdtArgs{nm}:
          match v:
            case RVTerms{cargs}:
              r_plus_adt_reso(parse_reso_tlds(env, nm), env, cargs, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected plus adt args"}
        case RKCtrArgs{nm}:
          match v:
            case RVTerms{cargs}:
              r_ctr_reso(parse_reso_ctrs(env, nm), cargs, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected ctr args"}
        case RKMatArmRhs{ck, more, acc_k, acc_h}:
          match v:
            case RVTerm{ch}:
              RMRun{RSMatArms{more, Con{ck, acc_k}, Con{ch, acc_h}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected mat arm rhs"}
        case RKMatArmsDone{tail}:
          match v:
            case RVArms{aks, ahs}:
              RMRun{RSTerm{tail}, Con{RKMatTail{aks, ahs}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected mat arms"}
        case RKMatTail{aks, ahs}:
          match v:
            case RVTerm{ctail}:
              RMRun{RSRet{RVTerm{fold_mat_rev(aks, ahs, ctail)}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected mat tail"}
        case RKAnnX{T}:
          match v:
            case RVTerm{cx}:
              RMRun{RSTerm{T}, Con{RKAnnT{cx}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected ann x"}
        case RKAnnT{cx}:
          match v:
            case RVTerm{cT}:
              RMRun{RSRet{RVTerm{C.CAnn{cx, cT}}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected ann T"}
        case RKEqlA{b, T, is_neq}:
          match v:
            case RVTerm{ca}:
              RMRun{RSTerm{b}, Con{RKEqlB{ca, T, is_neq}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected eql a"}
        case RKEqlB{ca, T, is_neq}:
          match v:
            case RVTerm{cb}:
              RMRun{RSTerm{T}, Con{RKEqlT{ca, cb, is_neq}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected eql b"}
        case RKEqlT{ca, cb, is_neq}:
          match v:
            case RVTerm{cT}:
              r_eql_finish(is_neq, ca, cb, cT, rest, idx, frs, env)
            case _:
              RMErr{"resolve error: internal expected eql T"}
        case RKRwtE{+vnm, P, f}:
          match v:
            case RVTerm{ce}:
              +xi = frs
              idx1 = C.nm_set(U32, idx, C.str_to_bytes("_"), xi)
              r_open_rwt_p(parse_open(idx1, U32.add(xi, 1), vnm), ce, xi, vnm, P, f, idx, rest)
            case _:
              RMErr{"resolve error: internal expected rwt e"}
        case RKRwtP{ce, xi, vnm, ei, f, saved_idx}:
          match v:
            case RVTerm{cP}:
              cp : C.CTerm = C.CLam{C.str_to_bytes("_"), xi, A.QLone{}, C.CLam{vnm, ei, A.QLone{}, cP}}
              RMRun{RSBody{f}, Con{RKRwtF{ce, cp}, rest}, saved_idx, frs}
            case _:
              RMErr{"resolve error: internal expected rwt P"}
        case RKRwtF{ce, cp}:
          match v:
            case RVBody{cb}:
              r_flat_rwt(F.body_flatten(cb, Nil{}, frs), ce, cp, rest, idx)
            case _:
              RMErr{"resolve error: internal expected rwt f"}
        case RKListArgs{}:
          match v:
            case RVTerms{cxs}:
              con_k = parse_own_ctrs(env, C.str_to_bytes("Con"))
              nil_t : C.CTerm = C.CCtr{parse_own_ctrs(env, C.str_to_bytes("Nil")), Nil{}}
              RMRun{RSRet{RVTerm{fold_list_rev(C.rev_cterms(cxs, Nil{}), con_k, nil_t)}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected list args"}
        case RKArrVal{ty, is_mul, n}:
          match v:
            case RVTerm{cval}:
              RMRun{RSTerm{ty}, Con{RKArrTy{cval, is_mul, n}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected arr val"}
        case RKArrTy{cval, is_mul, n}:
          match v:
            case RVTerm{cty}:
              RMRun{RSTerm{n}, Con{RKArrN{cval, cty, is_mul}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected arr ty"}
        case RKArrN{cval, +cty, is_mul}:
          match v:
            case RVTerm{cn}:
              r_arr_ns_done(parse_term_ns(env, cval, cty), env, cty, is_mul, cn, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected arr n"}
        case RKIdxGetX{ix}:
          match v:
            case RVTerm{cx}:
              RMRun{RSTerm{ix}, Con{RKIdxGetI{cx}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected idx x"}
        case RKIdxGetI{cx}:
          match v:
            case RVTerm{ci}:
              +u : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("U32")), False{}}
              r_idx_get_ns(parse_term_ns(env, ci, u), env, u, cx, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected idx i"}
        case RKIdxSetX{ix, val}:
          match v:
            case RVTerm{cx}:
              RMRun{RSTerm{ix}, Con{RKIdxSetI{cx, val}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected idx set x"}
        case RKIdxSetI{cx, val}:
          match v:
            case RVTerm{ci}:
              u : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("U32")), False{}}
              r_idx_set_ns(parse_term_ns(env, ci, u), cx, val, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected idx set i"}
        case RKIdxSetV{cx, ci}:
          match v:
            case RVTerm{cv}:
              u : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("U32")), False{}}
              as_ref : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("Array.set")), False{}}
              RMRun{RSRet{RVTerm{C.CApp{C.CApp{C.CApp{C.CApp{as_ref, u}, cx}, ci}, cv}}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected idx set v"}
        case RKTupA{b}:
          match v:
            case RVTerm{ca}:
              RMRun{RSTerm{b}, Con{RKTupB{ca}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected tup a"}
        case RKTupB{ca}:
          match v:
            case RVTerm{cb}:
              RMRun{RSRet{RVTerm{C.CCtr{parse_own_ctrs(env, C.str_to_bytes("Tuple")), Con{ca, Con{cb, Nil{}}}}}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected tup b"}
        case RKGrpBody{}:
          match v:
            case RVBody{cb}:
              r_flat_to_term(F.body_flatten(cb, Nil{}, frs), rest, idx)
            case _:
              RMErr{"resolve error: internal expected grp body"}
        case RKOpAnnBody{T}:
          match v:
            case RVBody{cb}:
              r_flat_opann(F.body_flatten(cb, Nil{}, frs), T, rest, idx)
            case _:
              RMErr{"resolve error: internal expected opann body"}
        case RKOpAnnTy{flat}:
          match v:
            case RVTerm{cT}:
              r_opann_ns(parse_term_ns(env, flat, cT), rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected opann T"}
        case RKBinA{op, b}:
          match v:
            case RVTerm{ca}:
              RMRun{RSTerm{b}, Con{RKBinB{op, ca}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected bin a"}
        case RKBinB{op, ca}:
          match v:
            case RVTerm{cb}:
              r_bin_build(op, ca, cb, rest, idx, frs, env)
            case _:
              RMErr{"resolve error: internal expected bin b"}
        case RKNatSucc{n}:
          match v:
            case RVTerm{ct}:
              r_natsucc_term(n, ct, env, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected nat succ term"}
        case RKDoArgs{+m, stmts}:
          match v:
            case RVTerms{cargs}:
              r_do_args_reso(parse_reso_tlds(env, m), env, m, cargs, stmts, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected do args"}
        case RKDoRet{m, ts}:
          match v:
            case RVTerm{ce}:
              pure_nm = C.rev_u32_app(m, C.str_to_bytes(".pure"))
              r_call_reso(parse_reso_tlds(env, pure_nm), C.app_cterms(ts, Con{ce, Nil{}}), rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected do ret"}
        case RKDoFinal{m, ts}:
          match v:
            case RVTerm{ce}:
              match env:
                case REnv{C.CBook{tlds, _, _, _}, _, _, _}:
                  r_do_final_reso(parse_reso_tlds(env, m), tlds, ts, ce, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected do final"}
        case RKDoLetTy{m, ts, q, nm, val, rest_stmts}:
          match v:
            case RVTerm{cty}:
              RMRun{RSTerm{val}, Con{RKDoLetVal{m, ts, q, nm, cty, rest_stmts}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected do let ty"}
        case RKDoLetVal{m, ts, q, +nm, cty, rest_stmts}:
          match v:
            case RVTerm{cval}:
              r_open_do_let(parse_open(idx, frs, nm), m, ts, q, nm, cval, cty, rest_stmts, idx, rest)
            case _:
              RMErr{"resolve error: internal expected do let val"}
        case RKDoLetBody{q, nm, bi, cval, cty, saved_idx}:
          match v:
            case RVTerm{cf}:
              lt : C.CTerm = C.CLet{Con{nm, Nil{}}, Con{bi, Nil{}}, Con{q, Nil{}}, Con{C.CAnn{cval, cty}, Nil{}}, cf}
              RMRun{RSRet{RVTerm{lt}}, rest, saved_idx, frs}
            case _:
              RMErr{"resolve error: internal expected do let body"}
        case RKDoBindTy{m, ts, q, nm, val, rest_stmts}:
          match v:
            case RVTerm{cty}:
              RMRun{RSTerm{val}, Con{RKDoBindVal{m, ts, q, nm, cty, rest_stmts}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected do bind ty"}
        case RKDoBindVal{m, ts, q, +nm, cty, rest_stmts}:
          match v:
            case RVTerm{cval}:
              r_open_do_bind(parse_open(idx, frs, nm), m, ts, q, nm, cty, cval, rest_stmts, idx, rest)
            case _:
              RMErr{"resolve error: internal expected do bind val"}
        case RKDoBindBody{m, ts, q, nm, bi, cty, cval, saved_idx}:
          match v:
            case RVTerm{cf}:
              bind_nm = C.rev_u32_app(m, C.str_to_bytes(".bind"))
              args = do_bind_args(ts, cty, cval, C.CLam{nm, bi, q, cf})
              r_call_reso(parse_reso_tlds(env, bind_nm), args, rest, saved_idx, frs)
            case _:
              RMErr{"resolve error: internal expected do bind body"}
        case RKDoStepVal{m, ts, tyA, rest_stmts}:
          match v:
            case RVTerm{cval}:
              +us = C.str_to_bytes("_")
              r_open_do_bind(parse_open(idx, frs, us), m, ts, A.QLone{}, us, tyA, cval, rest_stmts, idx, rest)
            case _:
              RMErr{"resolve error: internal expected do step val"}
        case RKReplyBody{}:
          match v:
            case RVTerm{ct}:
              RMRun{RSRet{RVBody{C.CBTerm{ct}}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected reply term"}
        case RKMatchScruts{rows}:
          match v:
            case RVTerms{+ces}:
              RMRun{RSRows{rows, C.len_cterms(ces), Nil{}}, Con{RKMatchRows{ces}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected match scruts"}
        case RKMatchRows{ces}:
          match v:
            case RVBody{C.CBMatch{_, crs}}:
              RMRun{RSRet{RVBody{C.CBMatch{ces, crs}}}, rest, idx, frs}
            case _:
              RMErr{"resolve error: internal expected match rows"}
        case RKCasePats{body, more, +nscruts, acc}:
          match v:
            case RVTerms{+cts}:
              r_case_patts_len(U32.is_eq(C.len_cterms(cts), nscruts), env, cts, body, more, nscruts, acc, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected case pats"}
        case RKCaseBody{patts, more, nscruts, acc, saved_idx}:
          match v:
            case RVBody{cb}:
              RMRun{RSRows{more, nscruts, Con{C.CCase{patts, cb}, acc}}, rest, saved_idx, frs}
            case _:
              RMErr{"resolve error: internal expected case body"}
        case RKLocalRhs{q, lhs, ty, next}:
          match v:
            case RVTerms{cvs}:
              r_local_rhs_ty(ty, q, lhs, cvs, next, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected local rhs"}
        case RKLocalTy{q, lhs, cvs, next}:
          match v:
            case RVTerm{cT}:
              RMRun{RSTerms{lhs, Nil{}}, Con{RKLocalLhs{q, True{}, r_local_ann_vs(cvs, cT), next}, rest}, idx, frs}
            case _:
              RMErr{"resolve error: internal expected local ty"}
        case RKLocalLhs{q, has_ty, cvs, next}:
          match v:
            case RVTerms{+clhs}:
              need_vars = Bool.or(has_ty, U32.is_gt(C.len_cterms(clhs), 1))
              ok = Bool.or(Bool.not(need_vars), all_vars_only(clhs))
              r_local_lhs_check(ok, env, clhs, q, cvs, next, rest, idx, frs)
            case _:
              RMErr{"resolve error: internal expected local lhs"}
        case RKLocalNext{q, patts, cvs, saved_idx}:
          match v:
            case RVBody{cb}:
              RMRun{RSRet{RVBody{C.CBLocal{patts, q, cvs, cb}}}, rest, saved_idx, frs}
            case _:
              RMErr{"resolve error: internal expected local next"}

def r_step(st: RState, ks: List<&2, RK>, idx: C.NameMap<U32>, frs: U32, +env: REnv) -> RMach:
  match st:
    case RSTerm{t}:
      r_step_term(t, ks, idx, frs, env)
    case RSTerms{xs, acc}:
      match xs:
        case Nil{}:
          RMRun{RSRet{RVTerms{C.rev_cterms(acc, Nil{})}}, ks, idx, frs}
        case Con{x, more}:
          RMRun{RSTerm{x}, Con{RKTermsItem{more, acc}, ks}, idx, frs}
    case RSBody{b}:
      r_step_body(b, ks, idx, frs)
    case RSRows{rows, nscruts, acc}:
      match rows:
        case Nil{}:
          RMRun{RSRet{RVBody{C.CBMatch{Nil{}, C.rev_ccases(acc, Nil{})}}}, ks, idx, frs}
        case Con{A.CaseRow{pats, body}, more}:
          RMRun{RSTerms{pats, Nil{}}, Con{RKCasePats{body, more, nscruts, acc}, ks}, idx, frs}
    case RSMatArms{arms, acc_k, acc_h}:
      match arms:
        case Nil{}:
          RMRun{RSRet{RVArms{acc_k, acc_h}}, ks, idx, frs}
        case Con{A.MatArm{anm, rhs}, more}:
          r_mat_arm_reso(parse_reso_ctrs(env, anm), rhs, more, acc_k, acc_h, ks, idx, frs)
    case RSDo{m, ts, stmts}:
      r_do_step(m, ts, stmts, ks, idx, frs, env)
    case RSRet{v}:
      r_ret(ks, v, idx, frs, env)

type ResValOut is Data:
  RVOutOk{v: RVal, frs: U32}
  RVOutErr{msg: String}

def r_loop(fuel: Nat, m: RMach, +env: REnv) -> ResValOut:
  match fuel:
    case 0n:
      RVOutErr{"resolve error: out of fuel"}
    case 1n+f:
      match m:
        case RMDone{v, frs}:
          RVOutOk{v, frs}
        case RMErr{msg}:
          RVOutErr{msg}
        case RMRun{st, ks, idx, frs}:
          r_loop(f, r_step(st, ks, idx, frs, env), env)

type TermRes is Data:
  TermOk{t: C.CTerm, frs: U32}
  TermErr{msg: String}

def resolve_term_out(ro: ResValOut) -> TermRes:
  match ro:
    case RVOutErr{msg}:
      TermErr{msg}
    case RVOutOk{RVTerm{t}, frs}:
      TermOk{t, frs}
    case RVOutOk{_, _}:
      TermErr{"resolve error: internal expected term"}

def resolve_term(env: REnv, t: A.Term, idx: C.NameMap<U32>, frs: U32) -> TermRes:
  resolve_term_out(r_loop(20000000n, RMRun{RSTerm{t}, Nil{}, idx, frs}, env))

type BodyRes is Data:
  BodyOk{b: C.CBody, frs: U32}
  BodyErr{msg: String}

def resolve_body_out(ro: ResValOut) -> BodyRes:
  match ro:
    case RVOutErr{msg}:
      BodyErr{msg}
    case RVOutOk{RVBody{b}, frs}:
      BodyOk{b, frs}
    case RVOutOk{_, _}:
      BodyErr{"resolve error: internal expected body"}

def resolve_body(env: REnv, b: A.Body, idx: C.NameMap<U32>, frs: U32) -> BodyRes:
  resolve_body_out(r_loop(20000000n, RMRun{RSBody{b}, Nil{}, idx, frs}, env))

# ---- Telescope Lowering & Top-Level Book Lowering (lines 2469-2694) ----

type CTeleItem is Data:
  CTeleItem{q: A.Quan, k: List<&2, U32>, i: U32, T: C.CTerm, is_tmpl: Bool}

def rev_tele(xs: List<&2, CTeleItem>, acc: List<&2, CTeleItem>) -> List<&2, CTeleItem>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_tele(rest, Con{x, acc})

def app_tele(xs: List<&2, CTeleItem>, ys: List<&2, CTeleItem>) -> List<&2, CTeleItem>:
  rev_tele(rev_tele(xs, Nil{}), ys)

def tele_bind_rev(rev_ts: List<&2, CTeleItem>, end: C.CTerm) -> C.CTerm:
  match rev_ts:
    case Nil{}:
      end
    case Con{CTeleItem{q, k, i, T, _}, rest}:
      tele_bind_rev(rest, C.CAll{q, k, i, T, end})

def tele_bind(ts: List<&2, CTeleItem>, end: C.CTerm) -> C.CTerm:
  tele_bind_rev(rev_tele(ts, Nil{}), end)

def tele_to_vars_go(ts: List<&2, CTeleItem>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match ts:
    case Nil{}:
      C.rev_cterms(acc, Nil{})
    case Con{CTeleItem{_, k, i, _, _}, rest}:
      tele_to_vars_go(rest, Con{C.CVar{k, i, False{}, None{}}, acc})

def tele_to_pvars_go(ts: List<&2, CTeleItem>, acc: List<&2, C.CPVar>) -> List<&2, C.CPVar>:
  match ts:
    case Nil{}:
      C.rev_cpvars(acc, Nil{})
    case Con{CTeleItem{_, k, i, _, _}, rest}:
      tele_to_pvars_go(rest, Con{C.CPVar{k, i, A.QLone{}}, acc})

def tele_len_go(ts: List<&2, CTeleItem>, acc: U32) -> U32:
  match ts:
    case Nil{}:
      acc
    case Con{_, rest}:
      tele_len_go(rest, U32.add(acc, 1))

def tele_len(ts: List<&2, CTeleItem>) -> U32:
  tele_len_go(ts, 0)

def tele_count_leading_qnt_go(ts: List<&2, CTeleItem>, acc: U32) -> U32:
  match ts:
    case Nil{}:
      acc
    case Con{CTeleItem{_, _, _, C.CQnt{}, _}, rest}:
      tele_count_leading_qnt_go(rest, U32.add(acc, 1))
    case _:
      acc

def tele_all_qnt(ts: List<&2, CTeleItem>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{CTeleItem{_, _, _, C.CQnt{}, _}, rest}:
      tele_all_qnt(rest)
    case _:
      False{}

type TeleRes is Data:
  TeleOk{items: List<&2, CTeleItem>, ntmpl: U32, idx: C.NameMap<U32>, frs: U32}
  TeleErr{msg: String}

type TeleSt is Data:
  TStep{bs: List<&2, A.Bind>, check_dup: Bool, allow_tmpl: Bool, seen_plain: Bool, seen: C.NameMap<U32>, acc: List<&2, CTeleItem>, nt: U32, idx: C.NameMap<U32>, frs: U32}
  TDone{r: TeleRes}

def tele_push_item(oo: OpenOut, q: A.Quan, nm: List<&2, U32>, cT: C.CTerm, is_tmpl: Bool, rest: List<&2, A.Bind>, check_dup: Bool, allow_tmpl: Bool, seen_plain: Bool, seen: C.NameMap<U32>, acc: List<&2, CTeleItem>, nt: U32) -> TeleSt:
  match oo:
    case OpenOut{bi, idx2, frs2}:
      item : CTeleItem = CTeleItem{q, nm, bi, cT, is_tmpl}
      TStep{rest, check_dup, allow_tmpl, seen_plain, seen, Con{item, acc}, nt, idx2, frs2}

def tele_after_ty(tr: TermRes, q: A.Quan, +nm: List<&2, U32>, is_tmpl: Bool, rest: List<&2, A.Bind>, check_dup: Bool, allow_tmpl: Bool, seen_plain: Bool, seen: C.NameMap<U32>, acc: List<&2, CTeleItem>, nt: U32, idx: C.NameMap<U32>) -> TeleSt:
  match tr:
    case TermErr{msg}:
      TDone{TeleErr{msg}}
    case TermOk{cT, frs2}:
      tele_push_item(parse_open(idx, frs2, nm), q, nm, cT, is_tmpl, rest, check_dup, allow_tmpl, seen_plain, seen, acc, nt)

def tele_bind_ty(has_ty: Bool, ty: A.Term, env: REnv, q: A.Quan, +nm: List<&2, U32>, is_tmpl: Bool, rest: List<&2, A.Bind>, check_dup: Bool, allow_tmpl: Bool, seen_plain: Bool, seen: C.NameMap<U32>, acc: List<&2, CTeleItem>, nt: U32, +idx: C.NameMap<U32>, frs: U32) -> TeleSt:
  match has_ty:
    case False{}:
      tele_push_item(parse_open(idx, frs, nm), A.QNone{}, nm, C.CQnt{}, is_tmpl, rest, check_dup, allow_tmpl, seen_plain, seen, acc, nt)
    case True{}:
      tele_after_ty(resolve_term(env, ty, idx, frs), q, nm, is_tmpl, rest, check_dup, allow_tmpl, seen_plain, seen, acc, nt, idx)

def tele_check_dup_if(is_dup: Bool, has_ty: Bool, ty: A.Term, env: REnv, q: A.Quan, +nm: List<&2, U32>, is_tmpl: Bool, rest: List<&2, A.Bind>, check_dup: Bool, allow_tmpl: Bool, seen_plain: Bool, seen: C.NameMap<U32>, acc: List<&2, CTeleItem>, nt: U32, idx: C.NameMap<U32>, frs: U32) -> TeleSt:
  match is_dup:
    case True{}:
      TDone{TeleErr{"resolve error: duplicate field name in constructor"}}
    case False{}:
      seen2 = C.nm_set(U32, seen, nm, 1)
      tele_bind_ty(has_ty, ty, env, q, nm, is_tmpl, rest, check_dup, allow_tmpl, seen_plain, seen2, acc, nt, idx, frs)

def tele_check_tmpl(is_tmpl: Bool, allow_tmpl: Bool, seen_plain: Bool, has_ty: Bool, ty: A.Term, env: REnv, q: A.Quan, +nm: List<&2, U32>, rest: List<&2, A.Bind>, +check_dup: Bool, +seen: C.NameMap<U32>, acc: List<&2, CTeleItem>, nt: U32, idx: C.NameMap<U32>, frs: U32) -> TeleSt:
  match is_tmpl:
    case True{}:
      match allow_tmpl seen_plain has_ty:
        case True{} False{} True{}:
          dup = Bool.and(check_dup, C.nm_has(U32, seen, nm))
          tele_check_dup_if(dup, True{}, ty, env, A.QNone{}, nm, True{}, rest, check_dup, allow_tmpl, False{}, seen, acc, U32.add(nt, 1), idx, frs)
        case _ _ _:
          TDone{TeleErr{"resolve error: '~' requires explicit ': Type' on leading def binders"}}
    case False{}:
      dup = Bool.and(check_dup, C.nm_has(U32, seen, nm))
      tele_check_dup_if(dup, has_ty, ty, env, q, nm, False{}, rest, check_dup, allow_tmpl, True{}, seen, acc, nt, idx, frs)

def tele_loop(fuel: Nat, st: TeleSt, +env: REnv) -> TeleRes:
  match fuel:
    case 0n:
      TeleErr{"resolve error: tele out of fuel"}
    case 1n+f:
      match st:
        case TDone{r}:
          r
        case TStep{bs, check_dup, allow_tmpl, seen_plain, seen, acc, nt, idx, frs}:
          match bs:
            case Nil{}:
              TeleOk{rev_tele(acc, Nil{}), nt, idx, frs}
            case Con{A.Bind{is_tmpl, q, nm, has_ty, ty}, rest}:
              tele_loop(f, tele_check_tmpl(is_tmpl, allow_tmpl, seen_plain, has_ty, ty, env, q, nm, rest, check_dup, seen, acc, nt, idx, frs), env)

def resolve_tele(env: REnv, bs: List<&2, A.Bind>, check_dup: Bool, allow_tmpl: Bool, idx: C.NameMap<U32>, frs: U32) -> TeleRes:
  tele_loop(100000n, TStep{bs, check_dup, allow_tmpl, False{}, C.nm_emp(U32), Nil{}, 0, idx, frs}, env)

# ---- Book Updating Helpers ----

type BookRes is Data:
  BookOk{book: C.CBook}
  BookErr{msg: String}

def book_set_tld(bk: C.CBook, +k: List<&2, U32>, tld: C.CTLD, push_order: Bool) -> C.CBook:
  match bk push_order:
    case C.CBook{tlds, ctrs, order, olen} True{}:
      C.CBook{C.nm_set(C.CTLD, tlds, k, tld), ctrs, Con{k, order}, U32.add(olen, 1)}
    case C.CBook{tlds, ctrs, order, olen} False{}:
      C.CBook{C.nm_set(C.CTLD, tlds, k, tld), ctrs, order, olen}

def book_set_ctr(bk: C.CBook, c: List<&2, U32>, info: C.CCtrInfo) -> C.CBook:
  match bk:
    case C.CBook{tlds, ctrs, order, olen}:
      C.CBook{tlds, C.nm_set(C.CCtrInfo, ctrs, c, info), order, olen}

# ---- Lower Type Declaration ----

type CtrsLoopRes is Data:
  CtrsOk{bk: C.CBook, ctrs: List<&2, C.CCtrInfo>}
  CtrsErr{msg: String}

type CtrsSt is Data:
  CStep{cs: List<&2, A.CtrDecl>, bk: C.CBook, acc: List<&2, C.CCtrInfo>, frs: U32}
  CDone{r: CtrsLoopRes}

def ctr_norm_done(nr: F.NormRes, +ck: List<&2, U32>, ar: U32, tname: List<&2, U32>, bk: C.CBook, acc: List<&2, C.CCtrInfo>, rest: List<&2, A.CtrDecl>, frs: U32) -> CtrsSt:
  match nr:
    case F.NormErr{msg}:
      CDone{CtrsErr{msg}}
    case F.NormOk{cT}:
      +info : C.CCtrInfo = C.CCtrInfo{ck, ar, cT, tname}
      bk2 = book_set_ctr(bk, ck, info)
      CStep{rest, bk2, Con{info, acc}, frs}

def ctr_tele_done(tr: TeleRes, ck: List<&2, U32>, +tname: List<&2, U32>, +params: List<&2, CTeleItem>, bk: C.CBook, acc: List<&2, C.CCtrInfo>, rest: List<&2, A.CtrDecl>) -> CtrsSt:
  match tr:
    case TeleErr{msg}:
      CDone{CtrsErr{msg}}
    case TeleOk{+fs, _, _, frs2}:
      tip : C.CTerm = C.CADT{tname, tele_to_vars_go(params, Nil{}), Nil{}}
      raw_t = tele_bind(app_tele(params, fs), tip)
      ctr_norm_done(F.normalize(raw_t), ck, tele_len(fs), tname, bk, acc, rest, frs2)

def ctr_fresh_done(sr: StrRes, fs: List<&2, A.Bind>, tname: List<&2, U32>, params: List<&2, CTeleItem>, +bk: C.CBook, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>, p_idx: C.NameMap<U32>, acc: List<&2, C.CCtrInfo>, rest: List<&2, A.CtrDecl>, frs: U32) -> CtrsSt:
  match sr:
    case StrErr{msg}:
      CDone{CtrsErr{msg}}
    case StrOk{ck}:
      env : REnv = REnv{bk, dir, ns, al}
      ctr_tele_done(resolve_tele(env, fs, True{}, False{}, p_idx, frs), ck, tname, params, bk, acc, rest)

def ctrs_loop(fuel: Nat, st: CtrsSt, +tname: List<&2, U32>, +params: List<&2, CTeleItem>, +dir: List<&2, U32>, +ns: List<&2, U32>, +al: C.NameMap<List<&2, U32>>, +p_idx: C.NameMap<U32>) -> CtrsLoopRes:
  match fuel:
    case 0n:
      CtrsErr{"resolve error: ctrs loop out of fuel"}
    case 1n+f:
      match st:
        case CDone{r}:
          r
        case CStep{cs, +bk, acc, frs}:
          match cs:
            case Nil{}:
              CtrsOk{bk, C.rev_cctrs(acc, Nil{})}
            case Con{A.CtrDecl{cnm, fs}, rest}:
              env : REnv = REnv{bk, dir, ns, al}
              ctrs_loop(f, ctr_fresh_done(parse_fresh_ctrs(env, cnm), fs, tname, params, bk, dir, ns, al, p_idx, acc, rest, frs), tname, params, dir, ns, al, p_idx)

def lower_type_finish(cr: CtrsLoopRes, k: List<&2, U32>, n: U32, g: U32, cT: C.CTerm) -> BookRes:
  match cr:
    case CtrsErr{msg}:
      BookErr{msg}
    case CtrsOk{bk2, ctrs_list}:
      adt : C.CTLD = C.CADTDecl{n, g, cT, ctrs_list, False{}}
      BookOk{book_set_tld(bk2, k, adt, True{})}

def lower_type_norm(nr: F.NormRes, +k: List<&2, U32>, +params: List<&2, CTeleItem>, cs: List<&2, A.CtrDecl>, bk: C.CBook, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>, p_idx: C.NameMap<U32>, frs: U32) -> BookRes:
  match nr:
    case F.NormErr{msg}:
      BookErr{msg}
    case F.NormOk{+cT}:
      +n = tele_len(params)
      +g = tele_count_leading_qnt_go(params, 0)
      bk1 = book_set_tld(bk, k, C.CADTDecl{n, g, cT, Nil{}, False{}}, False{})
      lower_type_finish(ctrs_loop(100000n, CStep{cs, bk1, Nil{}, frs}, k, params, dir, ns, al, p_idx), k, n, g, cT)

def lower_type_kind(kr: TermRes, k: List<&2, U32>, +params: List<&2, CTeleItem>, cs: List<&2, A.CtrDecl>, bk: C.CBook, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>, p_idx: C.NameMap<U32>) -> BookRes:
  match kr:
    case TermErr{msg}:
      BookErr{msg}
    case TermOk{cK, frs2}:
      lower_type_norm(F.normalize(tele_bind(params, cK)), k, params, cs, bk, dir, ns, al, p_idx, frs2)

def lower_type_params(tr: TeleRes, k: List<&2, U32>, kind: A.Term, cs: List<&2, A.CtrDecl>, +bk: C.CBook, +dir: List<&2, U32>, +ns: List<&2, U32>, +al: C.NameMap<List<&2, U32>>) -> BookRes:
  match tr:
    case TeleErr{msg}:
      BookErr{msg}
    case TeleOk{params, _, +p_idx, frs}:
      env : REnv = REnv{bk, dir, ns, al}
      lower_type_kind(resolve_term(env, kind, p_idx, frs), k, params, cs, bk, dir, ns, al, p_idx)

def lower_type_fresh(sr: StrRes, ps: List<&2, A.Bind>, kind: A.Term, cs: List<&2, A.CtrDecl>, +bk: C.CBook, +dir: List<&2, U32>, +ns: List<&2, U32>, +al: C.NameMap<List<&2, U32>>) -> BookRes:
  match sr:
    case StrErr{msg}:
      BookErr{msg}
    case StrOk{k}:
      env : REnv = REnv{bk, dir, ns, al}
      lower_type_params(resolve_tele(env, ps, False{}, False{}, C.nm_emp(U32), 0), k, kind, cs, bk, dir, ns, al)

# ---- Lower Law Declaration ----

type CLawClause is Data:
  CLawClause{is_all: Bool, q: A.Quan, k: List<&2, U32>, i: U32, tyA: C.CTerm}

def rev_claw_clauses(xs: List<&2, CLawClause>, acc: List<&2, CLawClause>) -> List<&2, CLawClause>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_claw_clauses(rest, Con{x, acc})

def fold_law_clause_one(is_all: Bool, q: A.Quan, k: List<&2, U32>, i: U32, tyA: C.CTerm, ex_nm: List<&2, U32>, acc: C.CTerm) -> C.CTerm:
  match is_all:
    case True{}:
      C.CAll{q, k, i, tyA, acc}
    case False{}:
      C.CApp{C.CApp{C.CRef{ex_nm, False{}}, tyA}, C.CLam{k, i, A.QLone{}, acc}}

def fold_law_clauses_rev(rev_cls: List<&2, CLawClause>, +ex_nm: List<&2, U32>, acc: C.CTerm) -> C.CTerm:
  match rev_cls:
    case Nil{}:
      acc
    case Con{CLawClause{is_all, q, k, i, tyA}, rest}:
      fold_law_clauses_rev(rest, ex_nm, fold_law_clause_one(is_all, q, k, i, tyA, ex_nm, acc))

def count_leading_all_go(cls: List<&2, CLawClause>, acc: U32) -> U32:
  match cls:
    case Nil{}:
      acc
    case Con{CLawClause{True{}, _, _, _, _}, rest}:
      count_leading_all_go(rest, U32.add(acc, 1))
    case _:
      acc

type LawClausesRes is Data:
  LCOk{rev_cls: List<&2, CLawClause>, tc: U32, idx: C.NameMap<U32>, frs: U32}
  LCErr{msg: String}

type LCSt is Data:
  LCStep{cls: List<&2, A.LawClause>, seen_plain: Bool, tc: U32, acc: List<&2, CLawClause>, idx: C.NameMap<U32>, frs: U32}
  LCDone{r: LawClausesRes}

def lc_push_clause(oo: OpenOut, is_all: Bool, q: A.Quan, nm: List<&2, U32>, tyA: C.CTerm, rest: List<&2, A.LawClause>, seen_plain: Bool, tc: U32, acc: List<&2, CLawClause>) -> LCSt:
  match oo:
    case OpenOut{bi, idx2, frs2}:
      cl : CLawClause = CLawClause{is_all, q, nm, bi, tyA}
      LCStep{rest, seen_plain, tc, Con{cl, acc}, idx2, frs2}

def lc_after_wh(wr: TermRes, env: REnv, is_all: Bool, q: A.Quan, +nm: List<&2, U32>, wi: U32, tyA0: C.CTerm, rest: List<&2, A.LawClause>, seen_plain: Bool, tc: U32, acc: List<&2, CLawClause>, idx: C.NameMap<U32>) -> LCSt:
  match wr:
    case TermErr{msg}:
      LCDone{LCErr{msg}}
    case TermOk{cw, frs2}:
      ex : C.CTerm = C.CRef{parse_own_tlds(env, C.str_to_bytes("Exists")), False{}}
      tyA : C.CTerm = C.CApp{C.CApp{ex, tyA0}, C.CLam{nm, wi, A.QLone{}, cw}}
      lc_push_clause(parse_open(idx, frs2, nm), is_all, q, nm, tyA, rest, seen_plain, tc, acc)

def lc_open_wh(oo: OpenOut, w: A.Term, +env: REnv, is_all: Bool, q: A.Quan, nm: List<&2, U32>, tyA0: C.CTerm, rest: List<&2, A.LawClause>, seen_plain: Bool, tc: U32, acc: List<&2, CLawClause>, saved_idx: C.NameMap<U32>) -> LCSt:
  match oo:
    case OpenOut{+wi, idx_w, frs_w}:
      lc_after_wh(resolve_term(env, w, idx_w, frs_w), env, is_all, q, nm, wi, tyA0, rest, seen_plain, tc, acc, saved_idx)

def lc_after_ty(tr: TermRes, env: REnv, is_all: Bool, q: A.Quan, +nm: List<&2, U32>, wh: Maybe<&2, A.Term>, rest: List<&2, A.LawClause>, seen_plain: Bool, tc: U32, acc: List<&2, CLawClause>, +idx: C.NameMap<U32>) -> LCSt:
  match tr:
    case TermErr{msg}:
      LCDone{LCErr{msg}}
    case TermOk{tyA0, frs2}:
      match wh:
        case None{}:
          lc_push_clause(parse_open(idx, frs2, nm), is_all, q, nm, tyA0, rest, seen_plain, tc, acc)
        case Some{w}:
          lc_open_wh(parse_open(idx, frs2, nm), w, env, is_all, q, nm, tyA0, rest, seen_plain, tc, acc, idx)

def lc_check_tmpl(is_tmpl: Bool, is_all: Bool, seen_plain: Bool, q: A.Quan, nm: List<&2, U32>, ty: A.Term, wh: Maybe<&2, A.Term>, rest: List<&2, A.LawClause>, tc: U32, acc: List<&2, CLawClause>, +idx: C.NameMap<U32>, frs: U32, +env: REnv) -> LCSt:
  match is_tmpl:
    case True{}:
      match is_all seen_plain:
        case True{} False{}:
          lc_after_ty(resolve_term(env, ty, idx, frs), env, True{}, A.QNone{}, nm, wh, rest, False{}, U32.add(tc, 1), acc, idx)
        case _ _:
          LCDone{LCErr{"resolve error: '~' only allowed on leading 'for' clauses of law"}}
    case False{}:
      lc_after_ty(resolve_term(env, ty, idx, frs), env, is_all, q, nm, wh, rest, True{}, tc, acc, idx)

def lc_loop(fuel: Nat, st: LCSt, +env: REnv) -> LawClausesRes:
  match fuel:
    case 0n:
      LCErr{"resolve error: law clauses out of fuel"}
    case 1n+f:
      match st:
        case LCDone{r}:
          r
        case LCStep{cls, seen_plain, tc, acc, idx, frs}:
          match cls:
            case Nil{}:
              LCOk{acc, tc, idx, frs}
            case Con{A.LawClause{is_all, is_tmpl, q, nm, ty, wh}, rest}:
              lc_loop(f, lc_check_tmpl(is_tmpl, is_all, seen_plain, q, nm, ty, wh, rest, tc, acc, idx, frs, env), env)

def lower_law_norm(nr: F.NormRes, k: List<&2, U32>, n: U32, tc: U32, bk: C.CBook, ns: List<&2, U32>) -> BookRes:
  match nr:
    case F.NormErr{msg}:
      BookErr{msg}
    case F.NormOk{cT}:
      def_d : C.CTLD = C.CDefDecl{n, tc, cT, None{}, False{}, False{}, None{}, ns, True{}}
      BookOk{book_set_tld(bk, k, def_d, True{})}

def lower_law_flat(fr: F.FlattenRes, env: REnv, k: List<&2, U32>, +rev_cls: List<&2, CLawClause>, tc: U32, bk: C.CBook, ns: List<&2, U32>) -> BookRes:
  match fr:
    case F.FlatErr{msg}:
      BookErr{msg}
    case F.FlatOk{cbody, _}:
      ex_nm = parse_own_tlds(env, C.str_to_bytes("Exists"))
      raw_t = fold_law_clauses_rev(rev_cls, ex_nm, cbody)
      n = count_leading_all_go(rev_claw_clauses(rev_cls, Nil{}), 0)
      lower_law_norm(F.normalize(raw_t), k, n, tc, bk, ns)

def lower_law_body(br: BodyRes, env: REnv, k: List<&2, U32>, rev_cls: List<&2, CLawClause>, tc: U32, bk: C.CBook, ns: List<&2, U32>) -> BookRes:
  match br:
    case BodyErr{msg}:
      BookErr{msg}
    case BodyOk{cb, frs2}:
      lower_law_flat(F.body_flatten(cb, Nil{}, frs2), env, k, rev_cls, tc, bk, ns)

def lower_law_clauses(lr: LawClausesRes, +env: REnv, k: List<&2, U32>, body: A.Body, bk: C.CBook, ns: List<&2, U32>) -> BookRes:
  match lr:
    case LCErr{msg}:
      BookErr{msg}
    case LCOk{rev_cls, tc, idx, frs}:
      lower_law_body(resolve_body(env, body, idx, frs), env, k, rev_cls, tc, bk, ns)

def lower_law_fresh(sr: StrRes, cls: List<&2, A.LawClause>, body: A.Body, +bk: C.CBook, dir: List<&2, U32>, +ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>) -> BookRes:
  match sr:
    case StrErr{msg}:
      BookErr{msg}
    case StrOk{k}:
      +env : REnv = REnv{bk, dir, ns, al}
      lower_law_clauses(lc_loop(100000n, LCStep{cls, False{}, 0, Nil{}, C.nm_emp(U32), 0}, env), env, k, body, bk, ns)

# ---- Lower Def / Law-Fill Declaration ----

def has_c_or_js_rev(rev_p: List<&2, U32>) -> Bool:
  match rev_p:
    case Con{99, Con{46, _}}:
      True{}
    case Con{115, Con{106, Con{46, _}}}:
      True{}
    case _:
      False{}

def has_c_or_js_ext(p: List<&2, U32>) -> Bool:
  has_c_or_js_rev(C.rev_u32(p, Nil{}))

type ForeignRes is Data:
  FOk{paths: List<&2, List<&2, U32>>}
  FErr{msg: String}

def check_foreign_one(rest: List<&2, List<&2, U32>>, ok: Bool, p: List<&2, U32>, +dir: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> ForeignRes:
  match rest ok:
    case _ False{}:
      FErr{"resolve error: foreign import must be a .c or .js path"}
    case Nil{} True{}:
      FOk{C.rev_names(Con{C.rev_u32_app(dir, p), acc}, Nil{})}
    case Con{+p2, r2} True{}:
      check_foreign_one(r2, has_c_or_js_ext(p2), p2, dir, Con{C.rev_u32_app(dir, p), acc})

def check_foreign_paths(ps: List<&2, List<&2, U32>>, dir: List<&2, U32>) -> ForeignRes:
  match ps:
    case Nil{}:
      FOk{Nil{}}
    case Con{+p, rest}:
      check_foreign_one(rest, has_c_or_js_ext(p), p, dir, Nil{})

def lower_def_val_norm(nr: F.NormRes, k: List<&2, U32>, n: U32, x: U32, T: C.CTerm, is_un: Bool, ns: List<&2, U32>, is_law: Bool, bk: C.CBook) -> BookRes:
  match nr:
    case F.NormErr{msg}:
      BookErr{msg}
    case F.NormOk{cv}:
      d : C.CTLD = C.CDefDecl{n, x, T, Some{cv}, False{}, is_un, None{}, ns, is_law}
      BookOk{book_set_tld(bk, k, d, True{})}

def lower_def_val_flat(fr: F.FlattenRes, k: List<&2, U32>, n: U32, x: U32, T: C.CTerm, is_un: Bool, ns: List<&2, U32>, is_law: Bool, bk: C.CBook) -> BookRes:
  match fr:
    case F.FlatErr{msg}:
      BookErr{msg}
    case F.FlatOk{flat, _}:
      lower_def_val_norm(F.normalize(flat), k, n, x, T, is_un, ns, is_law, bk)

def lower_def_val_body(br: BodyRes, vars: List<&2, C.CPVar>, k: List<&2, U32>, n: U32, x: U32, T: C.CTerm, is_un: Bool, ns: List<&2, U32>, is_law: Bool, bk: C.CBook) -> BookRes:
  match br:
    case BodyErr{msg}:
      BookErr{msg}
    case BodyOk{cb, frs2}:
      lower_def_val_flat(F.body_flatten(cb, vars, frs2), k, n, x, T, is_un, ns, is_law, bk)

def lower_def_foreign_res(fr: ForeignRes, k: List<&2, U32>, n: U32, x: U32, T: C.CTerm, is_un: Bool, ns: List<&2, U32>, is_law: Bool, bk: C.CBook) -> BookRes:
  match fr:
    case FErr{msg}:
      BookErr{msg}
    case FOk{paths}:
      d : C.CTLD = C.CDefDecl{n, x, T, None{}, False{}, is_un, Some{paths}, ns, is_law}
      BookOk{book_set_tld(bk, k, d, True{})}

def lower_def_foreign_check(bad: Bool, fps: List<&2, List<&2, U32>>, dir: List<&2, U32>, k: List<&2, U32>, n: U32, x: U32, T: C.CTerm, is_un: Bool, ns: List<&2, U32>, is_law: Bool, bk: C.CBook) -> BookRes:
  match bad:
    case True{}:
      BookErr{"resolve error: a template def cannot be foreign"}
    case False{}:
      lower_def_foreign_res(check_foreign_paths(fps, dir), k, n, x, T, is_un, ns, is_law, bk)

def lower_def_body_or_foreign(is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, tele: List<&2, CTeleItem>, idx: C.NameMap<U32>, frs: U32, +k: List<&2, U32>, n: U32, +x: U32, T: C.CTerm, is_un: Bool, is_law: Bool, +bk: C.CBook, +dir: List<&2, U32>, +ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>) -> BookRes:
  match is_for:
    case True{}:
      lower_def_foreign_check(U32.is_gt(x, 0), fps, dir, k, n, x, T, is_un, ns, is_law, bk)
    case False{}:
      match mbody:
        case None{}:
          BookErr{"resolve error: missing def body"}
        case Some{b}:
          env : REnv = REnv{bk, dir, ns, al}
          lower_def_val_body(resolve_body(env, b, idx, frs), tele_to_pvars_go(tele, Nil{}), k, n, x, T, is_un, ns, is_law, bk)

def lower_def_new_norm(nr: F.NormRes, tele: List<&2, CTeleItem>, +n: U32, +x: U32, idx: C.NameMap<U32>, frs: U32, +k: List<&2, U32>, +is_un: Bool, is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, bk: C.CBook, dir: List<&2, U32>, +ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>) -> BookRes:
  match nr:
    case F.NormErr{msg}:
      BookErr{msg}
    case F.NormOk{+cT}:
      bk1 = book_set_tld(bk, k, C.CDefDecl{n, x, cT, None{}, False{}, is_un, None{}, ns, False{}}, False{})
      lower_def_body_or_foreign(is_for, mbody, fps, tele, idx, frs, k, n, x, cT, is_un, False{}, bk1, dir, ns, al)

def lower_def_new_ret(rr: TermRes, +tele: List<&2, CTeleItem>, nt: U32, idx: C.NameMap<U32>, k: List<&2, U32>, is_un: Bool, is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, bk: C.CBook, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>) -> BookRes:
  match rr:
    case TermErr{msg}:
      BookErr{msg}
    case TermOk{cret, frs2}:
      lower_def_new_norm(F.normalize(tele_bind(tele, cret)), tele, tele_len(tele), nt, idx, frs2, k, is_un, is_for, mbody, fps, bk, dir, ns, al)

def lower_def_new_tele(tr: TeleRes, ret: A.Term, k: List<&2, U32>, is_un: Bool, is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, +bk: C.CBook, +dir: List<&2, U32>, +ns: List<&2, U32>, +al: C.NameMap<List<&2, U32>>) -> BookRes:
  match tr:
    case TeleErr{msg}:
      BookErr{msg}
    case TeleOk{tele, nt, +idx, frs}:
      env : REnv = REnv{bk, dir, ns, al}
      lower_def_new_ret(resolve_term(env, ret, idx, frs), tele, nt, idx, k, is_un, is_for, mbody, fps, bk, dir, ns, al)

def lower_def_new_fresh(sr: StrRes, ps: List<&2, A.Bind>, has_ret: Bool, ret: A.Term, is_un: Bool, is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, +bk: C.CBook, +dir: List<&2, U32>, +ns: List<&2, U32>, +al: C.NameMap<List<&2, U32>>) -> BookRes:
  match sr:
    case StrErr{msg}:
      BookErr{msg}
    case StrOk{k}:
      match has_ret:
        case False{}:
          BookErr{"resolve error: def without return type requires an unfilled law in scope"}
        case True{}:
          env : REnv = REnv{bk, dir, ns, al}
          lower_def_new_tele(resolve_tele(env, ps, False{}, True{}, C.nm_emp(U32), 0), ret, k, is_un, is_for, mbody, fps, bk, dir, ns, al)

def lower_def_fill_ok(ok: Bool, tele: List<&2, CTeleItem>, n: U32, idx: C.NameMap<U32>, frs: U32, k: List<&2, U32>, lx: U32, lT: C.CTerm, is_un: Bool, is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, bk: C.CBook, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>) -> BookRes:
  match ok:
    case False{}:
      BookErr{"resolve error: invalid law fill parameters"}
    case True{}:
      lower_def_body_or_foreign(is_for, mbody, fps, tele, idx, frs, k, n, lx, lT, is_un, True{}, bk, dir, ns, al)

def lower_def_fill_tele(tr: TeleRes, has_ret: Bool, k: List<&2, U32>, +lx: U32, lT: C.CTerm, is_un: Bool, is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, bk: C.CBook, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>) -> BookRes:
  match tr:
    case TeleErr{msg}:
      BookErr{msg}
    case TeleOk{+tele, nt, idx, frs}:
      +n = tele_len(tele)
      ok = Bool.and(Bool.not(has_ret), Bool.and(U32.is_eq(nt, 0), Bool.and(tele_all_qnt(tele), U32.is_ge(n, lx))))
      lower_def_fill_ok(ok, tele, n, idx, frs, k, lx, lT, is_un, is_for, mbody, fps, bk, dir, ns, al)

def is_unfilled_law_tld(mt: Maybe<&2, C.CTLD>) -> Bool:
  match mt:
    case Some{C.CDefDecl{_, _, _, None{}, False{}, _, None{}, _, _}}:
      True{}
    case _:
      False{}

def lower_def_dispatch(mt: Maybe<&2, C.CTLD>, q: List<&2, U32>, nm: List<&2, U32>, ps: List<&2, A.Bind>, has_ret: Bool, ret: A.Term, is_un: Bool, is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, +bk: C.CBook, +dir: List<&2, U32>, +ns: List<&2, U32>, +al: C.NameMap<List<&2, U32>>) -> BookRes:
  match mt:
    case Some{C.CDefDecl{_, lx, lT, None{}, False{}, lu, None{}, _, _}}:
      env : REnv = REnv{bk, dir, ns, al}
      lower_def_fill_tele(resolve_tele(env, ps, False{}, False{}, C.nm_emp(U32), 0), has_ret, q, lx, lT, Bool.or(lu, is_un), is_for, mbody, fps, bk, dir, ns, al)
    case _:
      env : REnv = REnv{bk, dir, ns, al}
      lower_def_new_fresh(parse_fresh_tlds(env, nm), ps, has_ret, ret, is_un, is_for, mbody, fps, bk, dir, ns, al)

def lower_def_reso(sr: StrRes, nm: List<&2, U32>, ps: List<&2, A.Bind>, has_ret: Bool, ret: A.Term, is_un: Bool, is_for: Bool, mbody: Maybe<&2, A.Body>, fps: List<&2, List<&2, U32>>, +bk: C.CBook, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>) -> BookRes:
  match sr:
    case StrErr{msg}:
      BookErr{msg}
    case StrOk{+q}:
      match bk:
        case C.CBook{tlds, _, _, _}:
          lower_def_dispatch(C.nm_get(C.CTLD, tlds, q), q, nm, ps, has_ret, ret, is_un, is_for, mbody, fps, bk, dir, ns, al)

# ---- Lower Entire Surface Book into CBook ----

def lower_tld(d: A.Tld, +bk: C.CBook, +dir: List<&2, U32>, +ns: List<&2, U32>, +al: C.NameMap<List<&2, U32>>) -> BookRes:
  match d:
    case A.TType{nm, ps, kind, cs}:
      env : REnv = REnv{bk, dir, ns, al}
      lower_type_fresh(parse_fresh_tlds(env, nm), ps, kind, cs, bk, dir, ns, al)
    case A.TLaw{nm, cls, _, body}:
      env : REnv = REnv{bk, dir, ns, al}
      lower_law_fresh(parse_fresh_tlds(env, nm), cls, body, bk, dir, ns, al)
    case A.TDef{+nm, ps, _, has_ret, ret, is_un, is_for, mbody, fps}:
      env : REnv = REnv{bk, dir, ns, al}
      lower_def_reso(parse_reso_tlds(env, nm), nm, ps, has_ret, ret, is_un, is_for, mbody, fps, bk, dir, ns, al)

type LowerBookSt is Data:
  LBCont{tlds: List<&2, A.Tld>, bk: C.CBook}
  LBDone{r: BookRes}

def lb_after_tld(br: BookRes, rest: List<&2, A.Tld>) -> LowerBookSt:
  match br:
    case BookErr{msg}:
      LBDone{BookErr{msg}}
    case BookOk{bk2}:
      LBCont{rest, bk2}

def lb_loop(fuel: Nat, st: LowerBookSt, +dir: List<&2, U32>, +ns: List<&2, U32>, +al: C.NameMap<List<&2, U32>>) -> BookRes:
  match fuel:
    case 0n:
      BookErr{"resolve error: lower_book out of fuel"}
    case 1n+f:
      match st:
        case LBDone{r}:
          r
        case LBCont{tlds, bk}:
          match tlds:
            case Nil{}:
              BookOk{bk}
            case Con{d, rest}:
              lb_loop(f, lb_after_tld(lower_tld(d, bk, dir, ns, al), rest), dir, ns, al)

def lower_book(bk: C.CBook, tlds: List<&2, A.Tld>, dir: List<&2, U32>, ns: List<&2, U32>, al: C.NameMap<List<&2, U32>>) -> BookRes:
  lb_loop(1000000n, LBCont{tlds, bk}, dir, ns, al)

# Mark all TLDs added since n0 as is_base = True (for bend2/base.bend)
def mark_tld_base(tld: C.CTLD) -> C.CTLD:
  match tld:
    case C.CADTDecl{n, g, T, cs, _}:
      C.CADTDecl{n, g, T, cs, True{}}
    case C.CDefDecl{n, x, T, mv, _, u, f, ns, l}:
      C.CDefDecl{n, x, T, mv, True{}, u, f, ns, l}

def mark_one_base(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, tlds: C.NameMap<C.CTLD>) -> C.NameMap<C.CTLD>:
  match mt:
    case None{}:
      tlds
    case Some{tld}:
      C.nm_set(C.CTLD, tlds, k, mark_tld_base(tld))

def mark_keys_base(ks: List<&2, List<&2, U32>>, tlds: C.NameMap<C.CTLD>) -> C.NameMap<C.CTLD>:
  match ks:
    case Nil{}:
      tlds
    case Con{+k, rest}:
      +t2 = tlds
      mark_keys_base(rest, mark_one_base(C.nm_get(C.CTLD, t2, k), k, t2))

def mark_book_base(bk: C.CBook, n0: U32) -> C.CBook:
  match bk:
    case C.CBook{tlds, ctrs, +order, olen}:
      ks = C.drop_names(C.rev_names(order, Nil{}), n0)
      C.CBook{mark_keys_base(ks, tlds), ctrs, order, olen}
