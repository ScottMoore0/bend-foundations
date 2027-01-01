# Pure Bend 2 Pattern-Match Flattener & NbE Normalizer (proto/self-host)
# Exact 1-to-1 mirror of bend2/bend.ts:
#   - word_to_term, lit_step (lines 1085-1119)
#   - body_sub, patt_mark, patt_term, match_flatten, body_flatten (lines 2714-2876)
#   - term_higher + term_lower via unified CEK NbE (lines 709-850)
# Zero mutual recursion, fuel-indexed tail-recursive CEK machines, zero @unsafe.
import Base
import ./Ast.bend as A
import ./Core.bend as C

# ---- Word & Literal Unfolding (lines 1085-1119) ----

def bool_ctr_name(b: Bool) -> List<&2, U32>:
  match b:
    case True{}:
      C.str_to_bytes("True")
    case False{}:
      C.str_to_bytes("False")

def word_to_term_go(d: Nat, +n: U32, +i: U32, acc: C.CTerm) -> C.CTerm:
  match d:
    case 0n:
      acc
    case 1n+d2:
      bit = U32.is_ne(U32.and(U32.shrn(n, U32.to_nat(i)), 1), 0)
      bc : C.CTerm = C.CCtr{bool_ctr_name(bit), Nil{}}
      next : C.CTerm = C.CCtr{C.str_to_bytes("WCon"), Con{bc, Con{acc, Nil{}}}}
      word_to_term_go(d2, n, U32.sub(i, 1), next)

def word_to_term(n: U32) -> C.CTerm:
  word_to_term_go(32n, n, 31, C.CCtr{C.str_to_bytes("WNil"), Nil{}})

def lit_nat_step(is_z: Bool, v: U32) -> C.CTerm:
  match is_z:
    case True{}:
      C.CCtr{C.str_to_bytes("Zero"), Nil{}}
    case False{}:
      C.CCtr{C.str_to_bytes("Succ"), Con{C.CLitNat{U32.sub(v, 1)}, Nil{}}}

def lit_step(t: C.CTerm) -> Maybe<&2, C.CTerm>:
  match t:
    case C.CLitStr{cs}:
      match cs:
        case Nil{}:
          Some{C.CCtr{C.str_to_bytes("SNil"), Nil{}}}
        case Con{c, rest}:
          ch : C.CTerm = C.CCtr{C.str_to_bytes("Chr"), Con{C.CLitU32{c}, Nil{}}}
          Some{C.CCtr{C.str_to_bytes("SCon"), Con{ch, Con{C.CLitStr{rest}, Nil{}}}}}
    case C.CLitU32{v}:
      Some{C.CCtr{C.str_to_bytes("U32"), Con{word_to_term(v), Nil{}}}}
    case C.CLitF32{bits}:
      Some{C.CCtr{C.str_to_bytes("F32"), Con{word_to_term(bits), Nil{}}}}
    case C.CLitNat{+v}:
      Some{lit_nat_step(U32.is_eq(v, 0), v)}
    case _:
      None{}

# ---- Pattern Helpers: patt_term & patt_mark ----

type PTState is Data:
  PTPatt{p: C.CPatt}
  PTArgs{ps: List<&2, C.CPatt>, acc: List<&2, C.CTerm>}
  PTRet{t: C.CTerm}

type PTK is Data:
  PTKCtr{k: List<&2, U32>}
  PTKArg{rest: List<&2, C.CPatt>, acc: List<&2, C.CTerm>}

type PTMach is Data:
  PTRun{st: PTState, ks: List<&2, PTK>}
  PTDone{t: C.CTerm}

def pt_step(st: PTState, ks: List<&2, PTK>) -> PTMach:
  match st:
    case PTPatt{p}:
      match p:
        case C.PV{C.CPVar{k, i, _}}:
          PTRun{PTRet{C.CVar{k, i, False{}, None{}}}, ks}
        case C.PC{k, xs}:
          PTRun{PTArgs{xs, Nil{}}, Con{PTKCtr{k}, ks}}
    case PTArgs{ps, acc}:
      match ps:
        case Nil{}:
          match ks:
            case Con{PTKCtr{k}, rest}:
              PTRun{PTRet{C.CCtr{k, C.rev_cterms(acc, Nil{})}}, rest}
            case _:
              PTDone{C.CEfq{}}
        case Con{p, more}:
          PTRun{PTPatt{p}, Con{PTKArg{more, acc}, ks}}
    case PTRet{t}:
      match ks:
        case Nil{}:
          PTDone{t}
        case Con{PTKArg{more, acc}, rest}:
          PTRun{PTArgs{more, Con{t, acc}}, rest}
        case Con{PTKCtr{_}, _}:
          PTDone{t}

def pt_loop(fuel: Nat, m: PTMach) -> C.CTerm:
  match fuel:
    case 0n:
      C.CEfq{}
    case 1n+f:
      match m:
        case PTDone{t}:
          t
        case PTRun{st, ks}:
          pt_loop(f, pt_step(st, ks))

def patt_term(p: C.CPatt) -> C.CTerm:
  pt_loop(1000000n, PTRun{PTPatt{p}, Nil{}})

def patt_mark_go(rs: List<&2, C.CCase>, q: A.Quan) -> A.Quan:
  match rs:
    case Nil{}:
      q
    case Con{C.CCase{ps, _}, rest}:
      match ps:
        case Con{C.PV{C.CPVar{_, _, pq}}, _}:
          patt_mark_go(rest, C.quant_join(q, pq))
        case _:
          patt_mark_go(rest, q)

def patt_mark(x: C.CPVar, rs: List<&2, C.CCase>) -> A.Quan:
  match x:
    case C.CPVar{_, _, q}:
      patt_mark_go(rs, q)

# ---- Body Substitution: body_sub(b, i, v) (CEK, stack-safe) ----

def sub_scrut_eq(eq: Bool, orig: C.CTerm, v: C.CPatt) -> C.CTerm:
  match eq:
    case True{}:
      patt_term(v)
    case False{}:
      orig

def sub_scrut(e: C.CTerm, +i: U32, v: C.CPatt) -> C.CTerm:
  match e:
    case C.CVar{k, +ei, False{}, None{}}:
      sub_scrut_eq(U32.is_eq(ei, i), C.CVar{k, ei, False{}, None{}}, v)
    case C.CVar{k, +ei, False{}, Some{rv}}:
      sub_scrut_eq(U32.is_eq(ei, i), C.CVar{k, ei, False{}, Some{rv}}, v)
    case C.CVar{k, ei, True{}, rv}:
      C.CVar{k, ei, True{}, rv}
    case other:
      o2 : C.CTerm = other
      C.CSub{i, v, o2}

def map_sub_scrut_go(es: List<&2, C.CTerm>, +i: U32, +v: C.CPatt, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match es:
    case Nil{}:
      C.rev_cterms(acc, Nil{})
    case Con{e, rest}:
      map_sub_scrut_go(rest, i, v, Con{sub_scrut(e, i, v), acc})

type BSState is Data:
  BSBody{b: C.CBody}
  BSRows{rs: List<&2, C.CCase>, acc: List<&2, C.CCase>}
  BSRet{b: C.CBody}

type BSK is Data:
  BSKMatch{es: List<&2, C.CTerm>}
  BSKRow{ps: List<&2, C.CPatt>, rest: List<&2, C.CCase>, acc: List<&2, C.CCase>}
  BSKLocal{ks: List<&2, C.CPatt>, q: A.Quan, vs: List<&2, C.CTerm>}

type BSMach is Data:
  BSRun{st: BSState, ks: List<&2, BSK>}
  BSDone{b: C.CBody}

def bs_step(st: BSState, ks: List<&2, BSK>, +i: U32, +v: C.CPatt) -> BSMach:
  match st:
    case BSBody{b}:
      match b:
        case C.CBMatch{es, rs}:
          es2 = map_sub_scrut_go(es, i, v, Nil{})
          BSRun{BSRows{rs, Nil{}}, Con{BSKMatch{es2}, ks}}
        case C.CBLocal{lks, q, vs, f}:
          vs2 = map_sub_scrut_go(vs, i, v, Nil{})
          BSRun{BSBody{f}, Con{BSKLocal{lks, q, vs2}, ks}}
        case C.CBTerm{t}:
          BSRun{BSRet{C.CBTerm{C.CSub{i, v, t}}}, ks}
    case BSRows{rs, acc}:
      match rs:
        case Nil{}:
          match ks:
            case Con{BSKMatch{es}, rest}:
              BSRun{BSRet{C.CBMatch{es, C.rev_ccases(acc, Nil{})}}, rest}
            case _:
              BSDone{C.CBTerm{C.CEfq{}}}
        case Con{C.CCase{ps, f}, more}:
          BSRun{BSBody{f}, Con{BSKRow{ps, more, acc}, ks}}
    case BSRet{b}:
      match ks:
        case Nil{}:
          BSDone{b}
        case Con{BSKRow{ps, more, acc}, rest}:
          BSRun{BSRows{more, Con{C.CCase{ps, b}, acc}}, rest}
        case Con{BSKLocal{lks, q, vs}, rest}:
          BSRun{BSRet{C.CBLocal{lks, q, vs, b}}, rest}
        case Con{BSKMatch{_}, _}:
          BSDone{b}

def bs_loop(fuel: Nat, m: BSMach, +i: U32, +v: C.CPatt) -> C.CBody:
  match fuel:
    case 0n:
      C.CBTerm{C.CEfq{}}
    case 1n+f:
      match m:
        case BSDone{b}:
          b
        case BSRun{st, ks}:
          bs_loop(f, bs_step(st, ks, i, v), i, v)

def body_sub(b: C.CBody, i: U32, v: C.CPatt) -> C.CBody:
  bs_loop(10000000n, BSRun{BSBody{b}, Nil{}}, i, v)

# ---- Match & Body Flattener (CEK, exact mirror of lines 2739-2876) ----

type PCtrFound is Data:
  PCtrFound{k: List<&2, U32>, xs: List<&2, C.CPatt>}

def find_first_pctr(rs: List<&2, C.CCase>) -> Maybe<&2, PCtrFound>:
  match rs:
    case Nil{}:
      None{}
    case Con{C.CCase{ps, _}, rest}:
      match ps:
        case Con{C.PC{ck, cxs}, _}:
          Some{PCtrFound{ck, cxs}}
        case _:
          find_first_pctr(rest)

type VarFound is Data:
  VarFound{idx: U32, v: C.CPVar}

def find_var_if(rest: List<&2, C.CPVar>, eq: Bool, idx: U32, v: C.CPVar, target: U32) -> Maybe<&2, VarFound>:
  match rest eq:
    case _ True{}:
      Some{VarFound{idx, v}}
    case Nil{} False{}:
      None{}
    case Con{C.CPVar{k, +vi, q}, r2} False{}:
      +t2 = target
      find_var_if(r2, U32.is_eq(vi, t2), U32.add(idx, 1), C.CPVar{k, vi, q}, t2)

def find_var_in_list(vars: List<&2, C.CPVar>, +target: U32) -> Maybe<&2, VarFound>:
  match vars:
    case Nil{}:
      None{}
    case Con{C.CPVar{k, +vi, q}, rest}:
      find_var_if(rest, U32.is_eq(vi, target), 0, C.CPVar{k, vi, q}, target)

def find_scu_var(scu: C.CTerm, vars: List<&2, C.CPVar>) -> Maybe<&2, VarFound>:
  match scu:
    case C.CVar{_, si, False{}, _}:
      find_var_in_list(vars, si)
    case _:
      None{}

def pick_cpvar(eq: Bool, w: C.CPVar, u: C.CPVar) -> C.CPVar:
  match eq:
    case True{}:
      w
    case False{}:
      u

def replace_var_go(vars: List<&2, C.CPVar>, +vi: U32, +w: C.CPVar, acc: List<&2, C.CPVar>) -> List<&2, C.CPVar>:
  match vars:
    case Nil{}:
      C.rev_cpvars(acc, Nil{})
    case Con{C.CPVar{k, +ui, q}, rest}:
      u2 = pick_cpvar(U32.is_eq(ui, vi), w, C.CPVar{k, ui, q})
      replace_var_go(rest, vi, w, Con{u2, acc})

type SplitVars is Data:
  SplitVars{pfx: List<&2, C.CPVar>, sfx: List<&2, C.CPVar>}

type SVSt is Data:
  SVCont{vars: List<&2, C.CPVar>, n: U32, acc: List<&2, C.CPVar>}
  SVDone{sv: SplitVars}

def sv_step(is_z: Bool, vars: List<&2, C.CPVar>, n: U32, acc: List<&2, C.CPVar>) -> SVSt:
  match is_z:
    case True{}:
      SVDone{SplitVars{C.rev_cpvars(acc, Nil{}), vars}}
    case False{}:
      match vars:
        case Nil{}:
          SVDone{SplitVars{C.rev_cpvars(acc, Nil{}), Nil{}}}
        case Con{u, rest}:
          SVCont{rest, U32.sub(n, 1), Con{u, acc}}

def sv_loop(fuel: Nat, st: SVSt) -> SplitVars:
  match fuel:
    case 0n:
      SplitVars{Nil{}, Nil{}}
    case 1n+f:
      match st:
        case SVDone{sv}:
          sv
        case SVCont{vars, +n, acc}:
          sv_loop(f, sv_step(U32.is_eq(n, 0), vars, n, acc))

def split_vars(vars: List<&2, C.CPVar>, n: U32) -> SplitVars:
  sv_loop(100000n, SVCont{vars, n, Nil{}})

def wrap_lams_rev(vars_rev: List<&2, C.CPVar>, body: C.CTerm) -> C.CTerm:
  match vars_rev:
    case Nil{}:
      body
    case Con{C.CPVar{k, i, q}, rest}:
      wrap_lams_rev(rest, C.CLam{k, i, q, body})

def wrap_lams(vars: List<&2, C.CPVar>, body: C.CTerm) -> C.CTerm:
  wrap_lams_rev(C.rev_cpvars(vars, Nil{}), body)

type RowsRes is Data:
  RowsOk{rs: List<&2, C.CCase>}
  RowsErr{msg: String}

def var_col_rows_go(rs: List<&2, C.CCase>, +w: C.CPVar, acc: List<&2, C.CCase>) -> RowsRes:
  match rs:
    case Nil{}:
      RowsOk{C.rev_ccases(acc, Nil{})}
    case Con{C.CCase{ps, f}, rest}:
      match ps:
        case Con{C.PV{C.CPVar{_, p0i, _}}, p_rest}:
          f2 = body_sub(f, p0i, C.PV{w})
          var_col_rows_go(rest, w, Con{C.CCase{p_rest, f2}, acc})
        case _:
          RowsErr{"flatten error: expected variable pattern in var column"}

type FreshVarsOut is Data:
  FreshVarsOut{xs: List<&2, C.CPVar>, frs: U32}

def mk_ctr_vars_go(cxs: List<&2, C.CPatt>, +xq: A.Quan, frs: U32, acc: List<&2, C.CPVar>) -> FreshVarsOut:
  match cxs:
    case Nil{}:
      FreshVarsOut{C.rev_cpvars(acc, Nil{}), frs}
    case Con{q, rest}:
      match q:
        case C.PV{C.CPVar{qk, qi, qq}}:
          mk_ctr_vars_go(rest, xq, frs, Con{C.CPVar{qk, qi, C.quant_join(qq, xq)}, acc})
        case C.PC{_, _}:
          +fi = frs
          nm : List<&2, U32> = Con{95, C.str_to_bytes(C.u32_show(fi))}
          mk_ctr_vars_go(rest, xq, U32.add(fi, 1), Con{C.CPVar{nm, fi, xq}, acc})

def cpvars_to_patts_go(xs: List<&2, C.CPVar>, acc: List<&2, C.CPatt>) -> List<&2, C.CPatt>:
  match xs:
    case Nil{}:
      C.rev_cpatts(acc, Nil{})
    case Con{v, rest}:
      cpvars_to_patts_go(rest, Con{C.PV{v}, acc})

def cpvars_to_terms_go(xs: List<&2, C.CPVar>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match xs:
    case Nil{}:
      C.rev_cterms(acc, Nil{})
    case Con{C.CPVar{k, i, _}, rest}:
      cpvars_to_terms_go(rest, Con{C.CVar{k, i, False{}, None{}}, acc})

def ctr_match_row_if(eq: Bool, pxs: List<&2, C.CPatt>, p_rest: List<&2, C.CPatt>, f: C.CBody, xi: U32, kx: C.CPatt, acc: List<&2, C.CCase>) -> List<&2, C.CCase>:
  match eq:
    case True{}:
      Con{C.CCase{C.app_cpatts(pxs, p_rest), body_sub(f, xi, kx)}, acc}
    case False{}:
      acc

def ctr_match_rows_go(rs: List<&2, C.CCase>, +ck: List<&2, U32>, +x: C.CPVar, +xs_patts: List<&2, C.CPatt>, +kx: C.CPatt, acc: List<&2, C.CCase>) -> List<&2, C.CCase>:
  match rs:
    case Nil{}:
      C.rev_ccases(acc, Nil{})
    case Con{C.CCase{ps, f}, rest}:
      match ps:
        case Con{C.PC{pk, pxs}, p_rest}:
          match x:
            case C.CPVar{xk, +xi, xq}:
              acc2 = ctr_match_row_if(C.u32_list_eq(pk, ck), pxs, p_rest, f, xi, kx, acc)
              ctr_match_rows_go(rest, ck, C.CPVar{xk, xi, xq}, xs_patts, kx, acc2)
        case Con{C.PV{C.CPVar{_, p0i, _}}, p_rest}:
          match x:
            case C.CPVar{xk, +xi, xq}:
              g = body_sub(f, p0i, C.PV{C.CPVar{xk, xi, xq}})
              f2 = body_sub(g, xi, kx)
              ctr_match_rows_go(rest, ck, C.CPVar{xk, xi, xq}, xs_patts, kx, Con{C.CCase{C.app_cpatts(xs_patts, p_rest), f2}, acc})
        case Nil{}:
          ctr_match_rows_go(rest, ck, x, xs_patts, kx, acc)

def ctr_drop_push(keep: Bool, row: C.CCase, acc: List<&2, C.CCase>) -> List<&2, C.CCase>:
  match keep:
    case True{}:
      Con{row, acc}
    case False{}:
      acc

def ctr_drop_rows_go(rs: List<&2, C.CCase>, +ck: List<&2, U32>, acc: List<&2, C.CCase>) -> List<&2, C.CCase>:
  match rs:
    case Nil{}:
      C.rev_ccases(acc, Nil{})
    case Con{C.CCase{ps, f}, rest}:
      match ps:
        case Con{C.PC{+pk, pxs}, p_rest}:
          acc2 = ctr_drop_push(Bool.not(C.u32_list_eq(pk, ck)), C.CCase{Con{C.PC{pk, pxs}, p_rest}, f}, acc)
          ctr_drop_rows_go(rest, ck, acc2)
        case other_ps:
          ctr_drop_rows_go(rest, ck, Con{C.CCase{other_ps, f}, acc})

type UnwrapRes is Data:
  UnwrapOk{body: C.CTerm}
  UnwrapErr{msg: String}

def unwrap_lams(ws: List<&2, C.CPVar>, t: C.CTerm) -> UnwrapRes:
  match ws:
    case Nil{}:
      UnwrapOk{t}
    case Con{_, rest}:
      match t:
        case C.CLam{_, _, _, f}:
          unwrap_lams(rest, f)
        case _:
          UnwrapErr{"flatten error: a match cannot scrutinize a local binder"}

type LocalMeta is Data:
  LocalMeta{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>}

def extract_local_meta(ws: List<&2, C.CPVar>, +bq: A.Quan, aks: List<&2, List<&2, U32>>, aids: List<&2, U32>, aqs: List<&2, A.Quan>) -> LocalMeta:
  match ws:
    case Nil{}:
      LocalMeta{C.rev_names(aks, Nil{}), C.rev_u32(aids, Nil{}), C.rev_quans(aqs, Nil{})}
    case Con{C.CPVar{k, i, q}, rest}:
      extract_local_meta(rest, bq, Con{k, aks}, Con{i, aids}, Con{C.quant_dem(bq, q), aqs})

type PVarListRes is Data:
  PVListOk{ws: List<&2, C.CPVar>}
  PVListErr{msg: String}

def patts_as_pvars(ps: List<&2, C.CPatt>, acc: List<&2, C.CPVar>) -> PVarListRes:
  match ps:
    case Nil{}:
      PVListOk{C.rev_cpvars(acc, Nil{})}
    case Con{C.PV{v}, rest}:
      patts_as_pvars(rest, Con{v, acc})
    case Con{C.PC{_, _}, _}:
      PVListErr{"flatten error: expected variable binder in local"}

type FState is Data:
  FSBody{b: C.CBody, vars: List<&2, C.CPVar>}
  FSMatch{es: List<&2, C.CTerm>, rs: List<&2, C.CCase>, vars: List<&2, C.CPVar>}
  FSRet{t: C.CTerm}

type FK is Data:
  FKLamWrap{vars: List<&2, C.CPVar>}
  FKMatH{ck: List<&2, U32>, es: List<&2, C.CTerm>, ds: List<&2, C.CCase>, vars: List<&2, C.CPVar>}
  FKMatM{ck: List<&2, U32>, pt: C.CTerm}
  FKLocalUnwrap{ws: List<&2, C.CPVar>, q: A.Quan, vs: List<&2, C.CTerm>, outer_vars: List<&2, C.CPVar>}

type FMach is Data:
  FMRun{st: FState, ks: List<&2, FK>, frs: U32}
  FMDone{t: C.CTerm, frs: U32}
  FMErr{msg: String}

def f_var_col_res(rr: RowsRes, es_tail: List<&2, C.CTerm>, vars: List<&2, C.CPVar>, vi: U32, w: C.CPVar, ks: List<&2, FK>, frs: U32) -> FMach:
  match rr:
    case RowsErr{msg}:
      FMErr{msg}
    case RowsOk{rs2}:
      FMRun{FSMatch{es_tail, rs2, replace_var_go(vars, vi, w, Nil{})}, ks, frs}

def f_ctr_head_vars(fvo: FreshVarsOut, +ck: List<&2, U32>, +x2: C.CPVar, +vt2: List<&2, C.CPVar>, es: List<&2, C.CTerm>, es_tail: List<&2, C.CTerm>, +rs2: List<&2, C.CCase>, ks: List<&2, FK>) -> FMach:
  match fvo:
    case FreshVarsOut{+xs, frs2}:
      +xs_patts = cpvars_to_patts_go(xs, Nil{})
      kx : C.CPatt = C.PC{ck, xs_patts}
      ps = ctr_match_rows_go(rs2, ck, x2, xs_patts, kx, Nil{})
      pe = C.app_cterms(cpvars_to_terms_go(xs, Nil{}), es_tail)
      pv = C.app_cpvars(xs, vt2)
      ds = ctr_drop_rows_go(rs2, ck, Nil{})
      FMRun{FSMatch{pe, ps, pv}, Con{FKMatH{ck, es, ds, Con{x2, vt2}}, ks}, frs2}

def f_ctr_head(mc: Maybe<&2, PCtrFound>, +x: C.CPVar, vars_tail: List<&2, C.CPVar>, es: List<&2, C.CTerm>, es_tail: List<&2, C.CTerm>, +rs: List<&2, C.CCase>, ks: List<&2, FK>, frs: U32) -> FMach:
  match mc:
    case None{}:
      FMRun{FSRet{C.CEfq{}}, ks, frs}
    case Some{PCtrFound{ck, cxs}}:
      xq = patt_mark(x, rs)
      f_ctr_head_vars(mk_ctr_vars_go(cxs, xq, frs, Nil{}), ck, x, vars_tail, es, es_tail, rs, ks)

def f_split_jump(sv: SplitVars, es: List<&2, C.CTerm>, rs: List<&2, C.CCase>, ks: List<&2, FK>, frs: U32) -> FMach:
  match sv:
    case SplitVars{pfx, sfx}:
      FMRun{FSMatch{es, rs, sfx}, Con{FKLamWrap{pfx}, ks}, frs}

def f_var_col_apply(v: C.CPVar, +rs2: List<&2, C.CCase>, es_tail: List<&2, C.CTerm>, vars: List<&2, C.CPVar>, ks: List<&2, FK>, frs: U32) -> FMach:
  match v:
    case C.CPVar{+vk, +vi, +vq}:
      +w : C.CPVar = C.CPVar{vk, vi, patt_mark(C.CPVar{vk, vi, vq}, rs2)}
      f_var_col_res(var_col_rows_go(rs2, w, Nil{}), es_tail, vars, vi, w, ks, frs)

def f_match_nonempty_var(mc: Maybe<&2, PCtrFound>, rs: List<&2, C.CCase>, is_z: Bool, idx: U32, v: C.CPVar, x: C.CPVar, vars_tail: List<&2, C.CPVar>, es: List<&2, C.CTerm>, es_tail: List<&2, C.CTerm>, ks: List<&2, FK>, frs: U32) -> FMach:
  match mc:
    case None{}:
      match rs:
        case Nil{}:
          match is_z:
            case True{}:
              FMRun{FSRet{C.CEfq{}}, ks, frs}
            case False{}:
              f_split_jump(split_vars(Con{x, vars_tail}, idx), es, Nil{}, ks, frs)
        case non_empty:
          rs2 : List<&2, C.CCase> = non_empty
          f_var_col_apply(v, rs2, es_tail, Con{x, vars_tail}, ks, frs)
    case Some{pc}:
      match is_z:
        case True{}:
          f_ctr_head(Some{pc}, x, vars_tail, es, es_tail, rs, ks, frs)
        case False{}:
          f_split_jump(split_vars(Con{x, vars_tail}, idx), es, rs, ks, frs)

def f_match_dispatch(mj: Maybe<&2, VarFound>, mc: Maybe<&2, PCtrFound>, x: C.CPVar, vars_tail: List<&2, C.CPVar>, es: List<&2, C.CTerm>, es_tail: List<&2, C.CTerm>, rs: List<&2, C.CCase>, ks: List<&2, FK>, frs: U32) -> FMach:
  match mj:
    case None{}:
      FMRun{FSMatch{es, rs, Nil{}}, Con{FKLamWrap{Con{x, vars_tail}}, ks}, frs}
    case Some{VarFound{+idx, v}}:
      f_match_nonempty_var(mc, rs, U32.is_eq(idx, 0), idx, v, x, vars_tail, es, es_tail, ks, frs)

def f_local_pvars(pr: PVarListRes, q: A.Quan, vs: List<&2, C.CTerm>, f: C.CBody, outer_vars: List<&2, C.CPVar>, ks: List<&2, FK>, frs: U32) -> FMach:
  match pr:
    case PVListErr{msg}:
      FMErr{msg}
    case PVListOk{+ws}:
      FMRun{FSBody{f, ws}, Con{FKLocalUnwrap{ws, q, vs, outer_vars}, ks}, frs}

def f_local_finish(lm: LocalMeta, vs: List<&2, C.CTerm>, g: C.CTerm, outer_vars: List<&2, C.CPVar>, ks: List<&2, FK>, frs: U32) -> FMach:
  match lm:
    case LocalMeta{lks, lids, lqs}:
      x : C.CTerm = C.CLet{lks, lids, lqs, vs, g}
      FMRun{FSRet{wrap_lams(outer_vars, x)}, ks, frs}

def f_local_unwrap_res(ur: UnwrapRes, ws: List<&2, C.CPVar>, q: A.Quan, vs: List<&2, C.CTerm>, outer_vars: List<&2, C.CPVar>, ks: List<&2, FK>, frs: U32) -> FMach:
  match ur:
    case UnwrapErr{msg}:
      FMErr{msg}
    case UnwrapOk{g}:
      f_local_finish(extract_local_meta(ws, q, Nil{}, Nil{}, Nil{}), vs, g, outer_vars, ks, frs)

def f_step(st: FState, ks: List<&2, FK>, frs: U32) -> FMach:
  match st:
    case FSBody{b, vars}:
      match b:
        case C.CBLocal{lks, q, vs, f}:
          match lks vs:
            case Con{C.PC{ck, cxs}, Nil{}} Con{v0, Nil{}}:
              r : C.CCase = C.CCase{Con{C.PC{ck, cxs}, Nil{}}, f}
              FMRun{FSMatch{Con{v0, Nil{}}, Con{r, Nil{}}, vars}, ks, frs}
            case other_ks other_vs:
              f_local_pvars(patts_as_pvars(other_ks, Nil{}), q, other_vs, f, vars, ks, frs)
        case C.CBMatch{es, rs}:
          FMRun{FSMatch{es, rs, vars}, ks, frs}
        case C.CBTerm{t}:
          FMRun{FSRet{wrap_lams(vars, t)}, ks, frs}
    case FSMatch{es, rs, vars}:
      match es:
        case Nil{}:
          match rs:
            case Nil{}:
              FMErr{"flatten error: match has no case row"}
            case Con{C.CCase{_, f}, _}:
              FMRun{FSBody{f, vars}, ks, frs}
        case Con{+scu, +es_tail}:
          match vars:
            case Nil{}:
              FMErr{"flatten error: scrutinee cannot be matched in this position"}
            case Con{+x, +vars_tail}:
              +rs2 : List<&2, C.CCase> = rs
              mj = find_scu_var(scu, Con{x, vars_tail})
              mc = find_first_pctr(rs2)
              f_match_dispatch(mj, mc, x, vars_tail, Con{scu, es_tail}, es_tail, rs2, ks, frs)
    case FSRet{t}:
      match ks:
        case Nil{}:
          FMDone{t, frs}
        case Con{k, rest}:
          match k:
            case FKLamWrap{ws}:
              FMRun{FSRet{wrap_lams(ws, t)}, rest, frs}
            case FKMatH{ck, es, ds, vars}:
              FMRun{FSMatch{es, ds, vars}, Con{FKMatM{ck, t}, rest}, frs}
            case FKMatM{ck, pt}:
              FMRun{FSRet{C.CMat{ck, pt, t}}, rest, frs}
            case FKLocalUnwrap{ws, q, vs, outer_vars}:
              +ws2 = ws
              f_local_unwrap_res(unwrap_lams(ws2, t), ws2, q, vs, outer_vars, rest, frs)

type FlattenRes is Data:
  FlatOk{t: C.CTerm, frs: U32}
  FlatErr{msg: String}

def f_loop(fuel: Nat, m: FMach) -> FlattenRes:
  match fuel:
    case 0n:
      FlatErr{"flatten error: out of fuel"}
    case 1n+f:
      match m:
        case FMDone{t, frs}:
          FlatOk{t, frs}
        case FMErr{msg}:
          FlatErr{msg}
        case FMRun{st, ks, frs}:
          f_loop(f, f_step(st, ks, frs))

def body_flatten(b: C.CBody, vars: List<&2, C.CPVar>, frs: U32) -> FlattenRes:
  f_loop(20000000n, FMRun{FSBody{b, vars}, Nil{}, frs})

# ---- Unified CEK NbE Normalizer: term_lower(term_higher(t), 0) (lines 709-850) ----

type Val is Data:
  VVar{k: List<&2, U32>, lvl: U32}
  VPlusVar{k: List<&2, U32>}
  VRef{k: List<&2, U32>, offload: Bool}
  VLam{k: List<&2, U32>, i: U32, q: A.Quan, f: C.CTerm, env: C.IntTrie<Val>}
  VAll{q: A.Quan, k: List<&2, U32>, i: U32, tyA: Val, tyB: C.CTerm, env: C.IntTrie<Val>}
  VLet{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, Val>, f: C.CTerm, env: C.IntTrie<Val>}
  VTyp{g: Val}
  VQnt{}
  VQua{q: A.Quan}
  VMin{a: Val, b: Val}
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
  VSubThunk{p: C.CPatt, env: C.IntTrie<Val>}

def rev_vals(xs: List<&2, Val>, acc: List<&2, Val>) -> List<&2, Val>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_vals(rest, Con{x, acc})

type LetEnvOut is Data:
  LetEnvOut{env: C.IntTrie<Val>, new_ids: List<&2, U32>, next_d: U32}

def extend_let_env(ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, d: U32, env: C.IntTrie<Val>, acc_ids: List<&2, U32>) -> LetEnvOut:
  match ks ids:
    case Con{k, kr} Con{bi, ir}:
      +d2 = d
      env2 = C.it_set(Val, env, bi, VVar{k, d2})
      extend_let_env(kr, ir, U32.add(d2, 1), env2, Con{d2, acc_ids})
    case _ _:
      LetEnvOut{env, C.rev_u32(acc_ids, Nil{}), d}

type NState is Data:
  NSEval{t: C.CTerm, env: C.IntTrie<Val>}
  NSEvalList{ts: List<&2, C.CTerm>, env: C.IntTrie<Val>, acc: List<&2, Val>}
  NSQuote{v: Val, d: U32}
  NSQuoteList{vs: List<&2, Val>, d: U32, acc: List<&2, C.CTerm>}
  NSRetV{v: Val}
  NSRetT{t: C.CTerm}

type NK is Data:
  # Eval continuations
  NKEListItem{more: List<&2, C.CTerm>, env: C.IntTrie<Val>, acc: List<&2, Val>}
  NKESub{i: U32, f: C.CTerm, env: C.IntTrie<Val>}
  NKELet{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, f: C.CTerm, env: C.IntTrie<Val>}
  NKETyp{}
  NKEMinA{b: C.CTerm, env: C.IntTrie<Val>}
  NKEMinB{va: Val}
  NKEAll{q: A.Quan, k: List<&2, U32>, i: U32, tyB: C.CTerm, env: C.IntTrie<Val>}
  NKEAppF{x: C.CTerm, env: C.IntTrie<Val>}
  NKEAppX{vf: Val}
  NKEADT{k: List<&2, U32>, r: List<&2, List<&2, U32>>}
  NKECtr{k: List<&2, U32>}
  NKEMatH{k: List<&2, U32>, m: C.CTerm, env: C.IntTrie<Val>}
  NKEMatM{k: List<&2, U32>, vh: Val}
  NKEEqlA{b: C.CTerm, T: C.CTerm, env: C.IntTrie<Val>}
  NKEEqlB{va: Val, T: C.CTerm, env: C.IntTrie<Val>}
  NKEEqlT{va: Val, vb: Val}
  NKERwtE{p: C.CTerm, f: C.CTerm, env: C.IntTrie<Val>}
  NKERwtP{ve: Val, f: C.CTerm, env: C.IntTrie<Val>}
  NKERwtF{ve: Val, vp: Val}
  NKEAnnX{T: C.CTerm, env: C.IntTrie<Val>}
  NKEAnnT{vx: Val}
  # Quote continuations
  NKQStart{d: U32}
  NKQListItem{more: List<&2, Val>, d: U32, acc: List<&2, C.CTerm>}
  NKQLetVs{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, f: C.CTerm, env: C.IntTrie<Val>, d: U32}
  NKQLetF{ks: List<&2, List<&2, U32>>, new_ids: List<&2, U32>, qs: List<&2, A.Quan>, ts: List<&2, C.CTerm>}
  NKQTyp{}
  NKQMinA{vb: Val, d: U32}
  NKQMinB{ta: C.CTerm}
  NKQAllA{q: A.Quan, k: List<&2, U32>, bi: U32, tyB: C.CTerm, env: C.IntTrie<Val>, d: U32}
  NKQAllB{q: A.Quan, k: List<&2, U32>, d: U32, ta: C.CTerm}
  NKQLam{k: List<&2, U32>, d: U32, q: A.Quan}
  NKQAppF{vx: Val, d: U32}
  NKQAppX{tf: C.CTerm}
  NKQADT{k: List<&2, U32>, r: List<&2, List<&2, U32>>}
  NKQCtr{k: List<&2, U32>}
  NKQMatH{k: List<&2, U32>, vm: Val, d: U32}
  NKQMatM{k: List<&2, U32>, th: C.CTerm}
  NKQEqlA{vb: Val, vT: Val, d: U32}
  NKQEqlB{ta: C.CTerm, vT: Val, d: U32}
  NKQEqlT{ta: C.CTerm, tb: C.CTerm}
  NKQRwtE{vp: Val, vf: Val, d: U32}
  NKQRwtP{te: C.CTerm, vf: Val, d: U32}
  NKQRwtF{te: C.CTerm, tp: C.CTerm}
  NKQAnnX{vT: Val, d: U32}
  NKQAnnT{tx: C.CTerm}

type NMach is Data:
  NMRun{st: NState, ks: List<&2, NK>}
  NMDone{t: C.CTerm}
  NMErr{msg: String}

def n_eval_ref_if(bare: Bool, k: List<&2, U32>, off: Bool, ks: List<&2, NK>) -> NMach:
  match bare:
    case True{}:
      NMErr{"normalize error: a type is required for bare operator"}
    case False{}:
      NMRun{NSRetV{VRef{k, off}}, ks}

def n_eval_var_lookup(mv: Maybe<&2, Val>, k: List<&2, U32>, ks: List<&2, NK>) -> NMach:
  match mv:
    case Some{VSubThunk{p, tenv}}:
      NMRun{NSEval{patt_term(p), tenv}, ks}
    case Some{v}:
      NMRun{NSRetV{v}, ks}
    case None{}:
      NMRun{NSRetV{VRef{k, False{}}}, ks}

def n_eval_step(t: C.CTerm, +env: C.IntTrie<Val>, ks: List<&2, NK>) -> NMach:
  match t:
    case C.CVar{k, i, is_plus, ref_v}:
      match is_plus:
        case True{}:
          NMRun{NSRetV{VPlusVar{k}}, ks}
        case False{}:
          match ref_v:
            case Some{rv}:
              NMRun{NSEval{rv, env}, ks}
            case None{}:
              n_eval_var_lookup(C.it_get(Val, env, i), k, ks)
    case C.CRef{+k, off}:
      n_eval_ref_if(C.is_bare_op(k), k, off, ks)
    case C.CSub{i, v, f}:
      NMRun{NSEval{f, C.it_set(Val, env, i, VSubThunk{v, env})}, ks}
    case C.CLet{lks, lids, lqs, vs, f}:
      NMRun{NSEvalList{vs, env, Nil{}}, Con{NKELet{lks, lids, lqs, f, env}, ks}}
    case C.CTyp{g}:
      NMRun{NSEval{g, env}, Con{NKETyp{}, ks}}
    case C.CQnt{}:
      NMRun{NSRetV{VQnt{}}, ks}
    case C.CQua{q}:
      NMRun{NSRetV{VQua{q}}, ks}
    case C.CMin{a, b}:
      NMRun{NSEval{a, env}, Con{NKEMinA{b, env}, ks}}
    case C.CAll{q, k, i, tyA, tyB}:
      NMRun{NSEval{tyA, env}, Con{NKEAll{q, k, i, tyB, env}, ks}}
    case C.CLam{k, i, q, f}:
      NMRun{NSRetV{VLam{k, i, q, f, env}}, ks}
    case C.CApp{f, x}:
      NMRun{NSEval{f, env}, Con{NKEAppF{x, env}, ks}}
    case C.CADT{k, xs, r}:
      NMRun{NSEvalList{xs, env, Nil{}}, Con{NKEADT{k, r}, ks}}
    case C.CCtr{k, xs}:
      NMRun{NSEvalList{xs, env, Nil{}}, Con{NKECtr{k}, ks}}
    case C.CLitNat{v}:
      NMRun{NSRetV{VLitNat{v}}, ks}
    case C.CLitU32{v}:
      NMRun{NSRetV{VLitU32{v}}, ks}
    case C.CLitF32{bits}:
      NMRun{NSRetV{VLitF32{bits}}, ks}
    case C.CLitStr{cs}:
      NMRun{NSRetV{VLitStr{cs}}, ks}
    case C.CMat{k, h, m}:
      NMRun{NSEval{h, env}, Con{NKEMatH{k, m, env}, ks}}
    case C.CEfq{}:
      NMRun{NSRetV{VEfq{}}, ks}
    case C.CEql{a, b, T}:
      NMRun{NSEval{a, env}, Con{NKEEqlA{b, T, env}, ks}}
    case C.CRfl{}:
      NMRun{NSRetV{VRfl{}}, ks}
    case C.CRwt{e, p, f}:
      NMRun{NSEval{e, env}, Con{NKERwtE{p, f, env}, ks}}
    case C.CHol{k}:
      NMRun{NSRetV{VHol{k}}, ks}
    case C.CAnn{x, T}:
      NMRun{NSEval{x, env}, Con{NKEAnnX{T, env}, ks}}

def n_quote_step(v: Val, +d: U32, ks: List<&2, NK>) -> NMach:
  match v:
    case VVar{k, lvl}:
      NMRun{NSRetT{C.CVar{k, lvl, False{}, None{}}}, ks}
    case VPlusVar{k}:
      NMRun{NSRetT{C.CVar{k, 0, True{}, None{}}}, ks}
    case VRef{k, off}:
      NMRun{NSRetT{C.CRef{k, off}}, ks}
    case VLam{+k, bi, q, f, env}:
      env2 = C.it_set(Val, env, bi, VVar{k, d})
      NMRun{NSEval{f, env2}, Con{NKQStart{U32.add(d, 1)}, Con{NKQLam{k, d, q}, ks}}}
    case VAll{q, k, bi, tyA, tyB, env}:
      NMRun{NSQuote{tyA, d}, Con{NKQAllA{q, k, bi, tyB, env, d}, ks}}
    case VLet{lks, lids, lqs, vs, f, env}:
      NMRun{NSQuoteList{vs, d, Nil{}}, Con{NKQLetVs{lks, lids, lqs, f, env, d}, ks}}
    case VTyp{g}:
      NMRun{NSQuote{g, d}, Con{NKQTyp{}, ks}}
    case VQnt{}:
      NMRun{NSRetT{C.CQnt{}}, ks}
    case VQua{q}:
      NMRun{NSRetT{C.CQua{q}}, ks}
    case VMin{a, b}:
      NMRun{NSQuote{a, d}, Con{NKQMinA{b, d}, ks}}
    case VApp{f, x}:
      NMRun{NSQuote{f, d}, Con{NKQAppF{x, d}, ks}}
    case VADT{k, xs, r}:
      NMRun{NSQuoteList{xs, d, Nil{}}, Con{NKQADT{k, r}, ks}}
    case VCtr{k, xs}:
      NMRun{NSQuoteList{xs, d, Nil{}}, Con{NKQCtr{k}, ks}}
    case VLitNat{n}:
      NMRun{NSRetT{C.CLitNat{n}}, ks}
    case VLitU32{n}:
      NMRun{NSRetT{C.CLitU32{n}}, ks}
    case VLitF32{bits}:
      NMRun{NSRetT{C.CLitF32{bits}}, ks}
    case VLitStr{cs}:
      NMRun{NSRetT{C.CLitStr{cs}}, ks}
    case VMat{k, h, m}:
      NMRun{NSQuote{h, d}, Con{NKQMatH{k, m, d}, ks}}
    case VEfq{}:
      NMRun{NSRetT{C.CEfq{}}, ks}
    case VEql{a, b, T}:
      NMRun{NSQuote{a, d}, Con{NKQEqlA{b, T, d}, ks}}
    case VRfl{}:
      NMRun{NSRetT{C.CRfl{}}, ks}
    case VRwt{e, p, f}:
      NMRun{NSQuote{e, d}, Con{NKQRwtE{p, f, d}, ks}}
    case VHol{k}:
      NMRun{NSRetT{C.CHol{k}}, ks}
    case VAnn{x, T}:
      NMRun{NSQuote{x, d}, Con{NKQAnnX{T, d}, ks}}
    case VSubThunk{p, tenv}:
      NMRun{NSEval{patt_term(p), tenv}, Con{NKQStart{d}, ks}}

def n_ret_v(v: Val, ks: List<&2, NK>) -> NMach:
  match ks:
    case Nil{}:
      NMErr{"normalize error: unexpected empty continuation on Val"}
    case Con{k, rest}:
      match k:
        case NKQStart{d}:
          NMRun{NSQuote{v, d}, rest}
        case NKEListItem{more, env, acc}:
          NMRun{NSEvalList{more, env, Con{v, acc}}, rest}
        case NKESub{i, f, env}:
          NMRun{NSEval{f, C.it_set(Val, env, i, v)}, rest}
        case NKETyp{}:
          NMRun{NSRetV{VTyp{v}}, rest}
        case NKEMinA{b, env}:
          NMRun{NSEval{b, env}, Con{NKEMinB{v}, rest}}
        case NKEMinB{va}:
          NMRun{NSRetV{VMin{va, v}}, rest}
        case NKEAll{q, nm, i, tyB, env}:
          NMRun{NSRetV{VAll{q, nm, i, v, tyB, env}}, rest}
        case NKEAppF{x, env}:
          NMRun{NSEval{x, env}, Con{NKEAppX{v}, rest}}
        case NKEAppX{vf}:
          match vf:
            case VLam{_, bi, _, body, clos_env}:
              NMRun{NSEval{body, C.it_set(Val, clos_env, bi, v)}, rest}
            case other:
              o2 : Val = other
              NMRun{NSRetV{VApp{o2, v}}, rest}
        case NKEMatH{nm, m, env}:
          NMRun{NSEval{m, env}, Con{NKEMatM{nm, v}, rest}}
        case NKEMatM{nm, vh}:
          NMRun{NSRetV{VMat{nm, vh, v}}, rest}
        case NKEEqlA{b, T, +env}:
          NMRun{NSEval{b, env}, Con{NKEEqlB{v, T, env}, rest}}
        case NKEEqlB{va, T, env}:
          NMRun{NSEval{T, env}, Con{NKEEqlT{va, v}, rest}}
        case NKEEqlT{va, vb}:
          NMRun{NSRetV{VEql{va, vb, v}}, rest}
        case NKERwtE{p, f, +env}:
          NMRun{NSEval{p, env}, Con{NKERwtP{v, f, env}, rest}}
        case NKERwtP{ve, f, env}:
          NMRun{NSEval{f, env}, Con{NKERwtF{ve, v}, rest}}
        case NKERwtF{ve, vp}:
          NMRun{NSRetV{VRwt{ve, vp, v}}, rest}
        case NKEAnnX{T, env}:
          NMRun{NSEval{T, env}, Con{NKEAnnT{v}, rest}}
        case NKEAnnT{vx}:
          NMRun{NSRetV{VAnn{vx, v}}, rest}
        case _:
          NMErr{"normalize error: internal eval continuation mismatch"}

def n_ret_t(t: C.CTerm, ks: List<&2, NK>) -> NMach:
  match ks:
    case Nil{}:
      NMDone{t}
    case Con{k, rest}:
      match k:
        case NKQListItem{more, d, acc}:
          NMRun{NSQuoteList{more, d, Con{t, acc}}, rest}
        case NKQLetF{lks, new_ids, lqs, ts}:
          NMRun{NSRetT{C.CLet{lks, new_ids, lqs, ts, t}}, rest}
        case NKQTyp{}:
          NMRun{NSRetT{C.CTyp{t}}, rest}
        case NKQMinA{vb, d}:
          NMRun{NSQuote{vb, d}, Con{NKQMinB{t}, rest}}
        case NKQMinB{ta}:
          NMRun{NSRetT{C.CMin{ta, t}}, rest}
        case NKQAllA{q, +nm, bi, tyB, env, +d}:
          env2 = C.it_set(Val, env, bi, VVar{nm, d})
          NMRun{NSEval{tyB, env2}, Con{NKQStart{U32.add(d, 1)}, Con{NKQAllB{q, nm, d, t}, rest}}}
        case NKQAllB{q, nm, d, ta}:
          NMRun{NSRetT{C.CAll{q, nm, d, ta, t}}, rest}
        case NKQLam{nm, d, q}:
          NMRun{NSRetT{C.CLam{nm, d, q, t}}, rest}
        case NKQAppF{vx, d}:
          NMRun{NSQuote{vx, d}, Con{NKQAppX{t}, rest}}
        case NKQAppX{tf}:
          NMRun{NSRetT{C.CApp{tf, t}}, rest}
        case NKQMatH{nm, vm, d}:
          NMRun{NSQuote{vm, d}, Con{NKQMatM{nm, t}, rest}}
        case NKQMatM{nm, th}:
          NMRun{NSRetT{C.CMat{nm, th, t}}, rest}
        case NKQEqlA{vb, vT, +d}:
          NMRun{NSQuote{vb, d}, Con{NKQEqlB{t, vT, d}, rest}}
        case NKQEqlB{ta, vT, d}:
          NMRun{NSQuote{vT, d}, Con{NKQEqlT{ta, t}, rest}}
        case NKQEqlT{ta, tb}:
          NMRun{NSRetT{C.CEql{ta, tb, t}}, rest}
        case NKQRwtE{vp, vf, +d}:
          NMRun{NSQuote{vp, d}, Con{NKQRwtP{t, vf, d}, rest}}
        case NKQRwtP{te, vf, d}:
          NMRun{NSQuote{vf, d}, Con{NKQRwtF{te, t}, rest}}
        case NKQRwtF{te, tp}:
          NMRun{NSRetT{C.CRwt{te, tp, t}}, rest}
        case NKQAnnX{vT, d}:
          NMRun{NSQuote{vT, d}, Con{NKQAnnT{t}, rest}}
        case NKQAnnT{tx}:
          NMRun{NSRetT{C.CAnn{tx, t}}, rest}
        case _:
          NMErr{"normalize error: internal quote continuation mismatch"}

def n_eval_list_done(ks: List<&2, NK>, vs: List<&2, Val>) -> NMach:
  match ks:
    case Con{NKELet{lks, lids, lqs, f, lenv}, rest}:
      NMRun{NSRetV{VLet{lks, lids, lqs, vs, f, lenv}}, rest}
    case Con{NKEADT{k, r}, rest}:
      NMRun{NSRetV{VADT{k, vs, r}}, rest}
    case Con{NKECtr{k}, rest}:
      NMRun{NSRetV{VCtr{k, vs}}, rest}
    case _:
      NMErr{"normalize error: internal eval list continuation mismatch"}

def n_quote_let_finish(leo: LetEnvOut, lks: List<&2, List<&2, U32>>, lqs: List<&2, A.Quan>, f: C.CTerm, ts: List<&2, C.CTerm>, rest: List<&2, NK>) -> NMach:
  match leo:
    case LetEnvOut{env2, new_ids, d2}:
      NMRun{NSEval{f, env2}, Con{NKQStart{d2}, Con{NKQLetF{lks, new_ids, lqs, ts}, rest}}}

def n_quote_list_done(ks: List<&2, NK>, ts: List<&2, C.CTerm>) -> NMach:
  match ks:
    case Con{NKQLetVs{+lks, lids, lqs, f, lenv, ld}, rest}:
      n_quote_let_finish(extend_let_env(lks, lids, ld, lenv, Nil{}), lks, lqs, f, ts, rest)
    case Con{NKQADT{k, r}, rest}:
      NMRun{NSRetT{C.CADT{k, ts, r}}, rest}
    case Con{NKQCtr{k}, rest}:
      NMRun{NSRetT{C.CCtr{k, ts}}, rest}
    case _:
      NMErr{"normalize error: internal quote list continuation mismatch"}

def n_step(st: NState, ks: List<&2, NK>) -> NMach:
  match st:
    case NSEval{t, env}:
      n_eval_step(t, env, ks)
    case NSEvalList{ts, +env, acc}:
      match ts:
        case Nil{}:
          n_eval_list_done(ks, rev_vals(acc, Nil{}))
        case Con{t, more}:
          NMRun{NSEval{t, env}, Con{NKEListItem{more, env, acc}, ks}}
    case NSQuote{v, d}:
      n_quote_step(v, d, ks)
    case NSQuoteList{vs, +d, acc}:
      match vs:
        case Nil{}:
          n_quote_list_done(ks, C.rev_cterms(acc, Nil{}))
        case Con{v, more}:
          NMRun{NSQuote{v, d}, Con{NKQListItem{more, d, acc}, ks}}
    case NSRetV{v}:
      n_ret_v(v, ks)
    case NSRetT{t}:
      n_ret_t(t, ks)

type NormRes is Data:
  NormOk{t: C.CTerm}
  NormErr{msg: String}

def n_loop(fuel: Nat, m: NMach) -> NormRes:
  match fuel:
    case 0n:
      NormErr{"normalize error: out of fuel"}
    case 1n+f:
      match m:
        case NMDone{t}:
          NormOk{t}
        case NMErr{msg}:
          NormErr{msg}
        case NMRun{st, ks}:
          n_loop(f, n_step(st, ks))

def normalize(t: C.CTerm) -> NormRes:
  n_loop(20000000n, NMRun{NSEval{t, C.ITEmp{}}, Con{NKQStart{0}, Nil{}}})
