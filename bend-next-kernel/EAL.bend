import Base
import ./Syntax.bend as S

# EAL Live Lambda Contraction + Bellman-Ford Automatic Box Inference
# 1-to-1 mirror of foundations/BendCore/Semantic/EAL.lean (DiffConstraint, solveBoxLevels, boxV, rankV).

type Wt is Data:
  WPos{n: U32}
  WNeg{n: U32}

type DiffC is Data:
  DiffC{src: U32, dst: U32, w: Wt}
def add_wt(+a: U32, w: Wt) -> U32:
  match w:
    case WPos{n}: U32.add(a, n)
    case WNeg{+n}: S.pick_u32(U32.is_ge(a, n), U32.sub(a, n), 0)
def le_wt(+a: U32, w: Wt, +b: U32) -> Bool:
  match w:
    case WPos{n}: U32.is_le(U32.add(a, n), b)
    case WNeg{n}: U32.is_le(a, U32.add(b, n))
def vec_rep(n: Nat, +v: U32) -> List<&2, U32>:
  match n:
    case 0n: Nil{}
    case 1n+k: Con{v, vec_rep(k, v)}
def vec_get(xs: List<&2, U32>, +i: U32) -> U32:
  match xs:
    case Nil{}: 0
    case Con{x, rest}: S.pick_u32(U32.is_zero(i), x, vec_get(rest, U32.sub(i, 1)))
def pick_u32_list(c: Bool, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match c:
    case True{}: a
    case False{}: b
def vec_set_max(xs: List<&2, U32>, +i: U32, +v: U32) -> List<&2, U32>:
  match xs:
    case Nil{}: Nil{}
    case Con{+x, +rest}: pick_u32_list(U32.is_zero(i), Con{S.u32_max(x, v), rest}, Con{x, vec_set_max(rest, U32.sub(i, 1), v)})
def check_one(+d: List<&2, U32>, c: DiffC) -> Bool:
  match c:
    case DiffC{src, dst, w}: le_wt(vec_get(d, src), w, vec_get(d, dst))
def check_all(cs: List<&2, DiffC>, +d: List<&2, U32>) -> Bool:
  match cs:
    case Nil{}: True{}
    case Con{c, rest}: Bool.and(check_one(d, c), check_all(rest, d))
def pick_opt_dc(c: Bool, a: Maybe<&2, DiffC>, b: Maybe<&2, DiffC>) -> Maybe<&2, DiffC>:
  match c:
    case True{}: a
    case False{}: b
def find_violated(cs: List<&2, DiffC>, +d: List<&2, U32>) -> Maybe<&2, DiffC>:
  match cs:
    case Nil{}: None{}
    case Con{+c, rest}: pick_opt_dc(check_one(d, c), find_violated(rest, d), Some{c})
def bf_pass(cs: List<&2, DiffC>, +d: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match cs:
    case Nil{}: acc
    case Con{DiffC{src, dst, w}, rest}:
      cand = add_wt(vec_get(d, src), w)
      bf_pass(rest, d, vec_set_max(acc, dst, cand))

type BFSt is Data:
  BFRun{d: List<&2, U32>, done: Bool}
def bf_step(ok: Bool, cs: List<&2, DiffC>, +d: List<&2, U32>) -> BFSt:
  match ok:
    case True{}: BFRun{d, True{}}
    case False{}: BFRun{bf_pass(cs, d, d), False{}}
def bf_iter(fuel: Nat, +cs: List<&2, DiffC>, st: BFSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      BFRun{d, _} = st
      d
    case 1n+k:
      match st:
        case BFRun{d, True{}}: d
        case BFRun{+d, False{}}: bf_iter(k, cs, bf_step(check_all(cs, d), cs, d))

type SolveRes is Data:
  SolvOk{levels: List<&2, U32>}
  SolvCycle{bad: DiffC}
def finish_solve(mv: Maybe<&2, DiffC>, d: List<&2, U32>) -> SolveRes:
  match mv:
    case None{}: SolvOk{d}
    case Some{c}: SolvCycle{c}
def solve_box_levels(+num_vars: U32, +cs: List<&2, DiffC>) -> SolveRes:
  +n = U32.to_nat(num_vars)
  +d = bf_iter(n, cs, BFRun{vec_rep(n, 0), False{}})
  finish_solve(find_violated(cs, d), d)

# ---- EAL Usage Counter ----
def uses(t: S.Term, +i: U32) -> U32:
  match t:
    case S.TVar{j}: S.pick_u32(U32.is_eq(j, i), 1, 0)
    case S.TIf{c, th, el}: U32.add(uses(c, i), S.u32_max(uses(th, i), uses(el, i)))
    case S.TS{n}: uses(n, i)
    case S.TNatMat{s, z, sc}: U32.add(uses(s, i), S.u32_max(uses(z, i), uses(sc, U32.add(i, 1))))
    case S.TCons{h, tl}: U32.add(uses(h, i), uses(tl, i))
    case S.TListMat{s, n, cl}: U32.add(uses(s, i), S.u32_max(uses(n, i), uses(cl, U32.add(i, 2))))
    case S.TLam{_, b}: uses(b, U32.add(i, 1))
    case S.TApp{f, x}: U32.add(uses(f, i), uses(x, i))
    case S.TPair{a, b}: U32.add(uses(a, i), uses(b, i))
    case S.TFst{x}: uses(x, i)
    case S.TSnd{x}: uses(x, i)
    case S.TAbsurd{x}: uses(x, i)
    case S.TLet{_, v, b}: U32.add(uses(v, i), uses(b, U32.add(i, 1)))
    case S.TSym{p}: uses(p, i)
    case S.TTrans{p, q}: U32.add(uses(p, i), uses(q, i))
    case S.TFunExt{h}: uses(h, i)
    case S.TUa{f, g, s, r}: U32.add(U32.add(uses(f, i), uses(g, i)), U32.add(uses(s, i), uses(r, i)))
    case S.THCast{p, x}: U32.add(uses(p, i), uses(x, i))
    case S.TAp{f, p}: U32.add(uses(f, i), uses(p, i))
    case _: 0

# ---- Difference-Constraint Generation over Unboxed Surface AST ----
def box_v(u: U32) -> U32:
  U32.mul(2, u)
def rank_v(u: U32) -> U32:
  U32.add(U32.mul(2, u), 1)
def ge_diff(u: U32, v: U32, w: Wt) -> DiffC:
  DiffC{v, u, w}
def eq_diff(+u: U32, +v: U32, tl: List<&2, DiffC>) -> List<&2, DiffC>:
  Con{DiffC{u, v, WPos{0}}, Con{DiffC{v, u, WPos{0}}, tl}}
def append_cs(xs: List<&2, DiffC>, ys: List<&2, DiffC>) -> List<&2, DiffC>:
  match xs:
    case Nil{}: ys
    case Con{c, rest}: Con{c, append_cs(rest, ys)}
def env_get(env: List<&2, U32>, +i: U32) -> Maybe<&2, U32>:
  match env:
    case Nil{}: None{}
    case Con{u, rest}: S.pick_opt_u32(U32.is_zero(i), Some{u}, env_get(rest, U32.sub(i, 1)))

type DefSig is Data:
  DefSig{id: U32, param_boxes: List<&2, U32>}
def sig_param_box(sigs: List<&2, DefSig>, +id: U32, +arg_idx: U32) -> U32:
  match sigs:
    case Nil{}: 0
    case Con{DefSig{did, pbs}, rest}: S.pick_u32(U32.is_eq(did, id), vec_get(pbs, arg_idx), sig_param_box(rest, id, arg_idx))

type AppHead is Data:
  AppHead{ref_id: Maybe<&2, U32>, depth: U32}
def app_head_inc(ah: AppHead) -> AppHead:
  match ah:
    case AppHead{mr, d}: AppHead{mr, U32.add(d, 1)}
def app_head(t: S.Term) -> AppHead:
  match t:
    case S.TRef{id}: AppHead{Some{id}, 0}
    case S.TApp{f, _}: app_head_inc(app_head(f))
    case _: AppHead{None{}, 0}
def req_box_for(sigs: List<&2, DefSig>, ah: AppHead) -> U32:
  match ah:
    case AppHead{None{}, _}: 0
    case AppHead{Some{rid}, idx}: sig_param_box(sigs, rid, idx)

type GenOut is Data:
  GenOut{root: U32, next: U32, cs: List<&2, DiffC>}
def go_root(g: GenOut) -> U32:
  match g:
    case GenOut{r, _, _}: r
def go_next(g: GenOut) -> U32:
  match g:
    case GenOut{_, n, _}: n
def go_cs(g: GenOut) -> List<&2, DiffC>:
  match g:
    case GenOut{_, _, cs}: cs
def gen_var_out(m: Maybe<&2, U32>, +next: U32) -> GenOut:
  match m:
    case None{}: GenOut{next, U32.add(next, 1), Nil{}}
    case Some{+uid}:
      c1 = eq_diff(box_v(next), box_v(uid), eq_diff(rank_v(next), rank_v(uid), Nil{}))
      GenOut{next, U32.add(next, 1), c1}
def gen_term(t: S.Term, +sigs: List<&2, DefSig>, +env: List<&2, U32>, +next: U32) -> GenOut:
  match t:
    case S.TVar{i}: gen_var_out(env_get(env, i), next)
    case S.TLam{_, +b}:
      +uid = U32.add(next, 1)
      +gb = gen_term(b, sigs, Con{uid, env}, U32.add(next, 2))
      +br = go_root(gb)
      use_w = S.pick_u32(U32.is_le(uses(b, 0), 1), 0, 1)
      c0 : List<&2, DiffC> = Con{ge_diff(box_v(uid), box_v(next), WPos{use_w}),
            Con{ge_diff(box_v(next), box_v(uid), WNeg{1}),
            Con{ge_diff(box_v(br), box_v(next), WPos{0}),
            Con{ge_diff(rank_v(next), rank_v(uid), WPos{1}),
            Con{ge_diff(rank_v(next), rank_v(br), WPos{1}), go_cs(gb)}}}}}
      GenOut{next, go_next(gb), c0}
    case S.TApp{+fn_t, x}:
      +gf = gen_term(fn_t, sigs, env, U32.add(next, 1))
      +gx = gen_term(x, sigs, env, go_next(gf))
      +fr = go_root(gf)
      +xr = go_root(gx)
      req_box = req_box_for(sigs, app_head(fn_t))
      base_cs = eq_diff(box_v(fr), box_v(next),
                  Con{ge_diff(box_v(xr), box_v(next), WPos{req_box}),
                  Con{ge_diff(rank_v(fr), rank_v(xr), WPos{1}),
                  Con{ge_diff(rank_v(fr), rank_v(next), WPos{1}),
                    append_cs(go_cs(gf), go_cs(gx))}}})
      GenOut{next, go_next(gx), base_cs}
    case S.TPair{a, b}:
      +ga = gen_term(a, sigs, env, U32.add(next, 1))
      +gb = gen_term(b, sigs, env, go_next(ga))
      +ar = go_root(ga)
      +br = go_root(gb)
      cs = eq_diff(box_v(ar), box_v(next),
             eq_diff(box_v(br), box_v(next),
               Con{ge_diff(rank_v(next), rank_v(ar), WPos{0}),
               Con{ge_diff(rank_v(next), rank_v(br), WPos{0}),
                 append_cs(go_cs(ga), go_cs(gb))}}))
      GenOut{next, go_next(gb), cs}
    case S.TCons{h, tl}:
      +gh = gen_term(h, sigs, env, U32.add(next, 1))
      +gt = gen_term(tl, sigs, env, go_next(gh))
      +hr = go_root(gh)
      +tr = go_root(gt)
      cs = eq_diff(box_v(tr), box_v(next),
             Con{ge_diff(box_v(hr), box_v(next), WPos{0}),
             Con{ge_diff(rank_v(next), rank_v(hr), WPos{0}),
             Con{ge_diff(rank_v(next), rank_v(tr), WPos{0}),
               append_cs(go_cs(gh), go_cs(gt))}}})
      GenOut{next, go_next(gt), cs}
    case S.TS{x}:
      +gx = gen_term(x, sigs, env, U32.add(next, 1))
      +xr = go_root(gx)
      GenOut{next, go_next(gx), eq_diff(box_v(xr), box_v(next), Con{ge_diff(rank_v(next), rank_v(xr), WPos{0}), go_cs(gx)})}
    case S.TFst{x}:
      +gx = gen_term(x, sigs, env, U32.add(next, 1))
      +xr = go_root(gx)
      GenOut{next, go_next(gx), eq_diff(box_v(xr), box_v(next), Con{ge_diff(rank_v(xr), rank_v(next), WPos{0}), go_cs(gx)})}
    case S.TSnd{x}:
      +gx = gen_term(x, sigs, env, U32.add(next, 1))
      +xr = go_root(gx)
      GenOut{next, go_next(gx), eq_diff(box_v(xr), box_v(next), Con{ge_diff(rank_v(xr), rank_v(next), WPos{0}), go_cs(gx)})}
    case S.TIf{c, th, el}:
      +gc = gen_term(c, sigs, env, U32.add(next, 1))
      +gt = gen_term(th, sigs, env, go_next(gc))
      +ge = gen_term(el, sigs, env, go_next(gt))
      cs : List<&2, DiffC> = Con{ge_diff(box_v(go_root(gc)), box_v(next), WPos{0}),
            Con{ge_diff(box_v(go_root(gt)), box_v(next), WPos{0}),
            Con{ge_diff(box_v(go_root(ge)), box_v(next), WPos{0}),
              append_cs(go_cs(gc), append_cs(go_cs(gt), go_cs(ge)))}}}
      GenOut{next, go_next(ge), cs}
    case S.TNatMat{s, z, sc}:
      +gs = gen_term(s, sigs, env, U32.add(next, 1))
      +gz = gen_term(z, sigs, env, go_next(gs))
      +kuid = go_next(gz)
      +gb = gen_term(sc, sigs, Con{kuid, env}, U32.add(kuid, 1))
      +sr = go_root(gs)
      cs = eq_diff(box_v(kuid), box_v(sr),
             Con{ge_diff(box_v(sr), box_v(next), WPos{0}),
             Con{ge_diff(box_v(go_root(gz)), box_v(next), WPos{0}),
             Con{ge_diff(box_v(go_root(gb)), box_v(next), WPos{0}),
               append_cs(go_cs(gs), append_cs(go_cs(gz), go_cs(gb)))}}})
      GenOut{next, go_next(gb), cs}
    case S.TListMat{s, n, cl}:
      +gs = gen_term(s, sigs, env, U32.add(next, 1))
      +gn = gen_term(n, sigs, env, go_next(gs))
      +huid = go_next(gn)
      +tuid = U32.add(huid, 1)
      +gb = gen_term(cl, sigs, Con{tuid, Con{huid, env}}, U32.add(huid, 2))
      +sr = go_root(gs)
      cs = eq_diff(box_v(tuid), box_v(sr),
             Con{ge_diff(box_v(huid), box_v(sr), WPos{0}),
             Con{ge_diff(box_v(sr), box_v(next), WPos{0}),
             Con{ge_diff(box_v(go_root(gn)), box_v(next), WPos{0}),
             Con{ge_diff(box_v(go_root(gb)), box_v(next), WPos{0}),
               append_cs(go_cs(gs), append_cs(go_cs(gn), go_cs(gb)))}}}})
      GenOut{next, go_next(gb), cs}
    case S.TLet{_, v, +b}:
      +gv = gen_term(v, sigs, env, U32.add(next, 1))
      +uid = go_next(gv)
      +gb = gen_term(b, sigs, Con{uid, env}, U32.add(uid, 1))
      use_w = S.pick_u32(U32.is_le(uses(b, 0), 1), 0, 1)
      cs = eq_diff(box_v(uid), box_v(go_root(gv)),
             Con{ge_diff(box_v(uid), box_v(next), WPos{use_w}),
             Con{ge_diff(box_v(go_root(gb)), box_v(next), WPos{0}),
               append_cs(go_cs(gv), go_cs(gb))}})
      GenOut{next, go_next(gb), cs}
    case S.TAbsurd{x}: gen_term(x, sigs, env, next)
    case S.TSym{p}: gen_term(p, sigs, env, next)
    case S.TTrans{p, q}:
      +gp = gen_term(p, sigs, env, U32.add(next, 1))
      +gq = gen_term(q, sigs, env, go_next(gp))
      cs : List<&2, DiffC> = Con{ge_diff(box_v(go_root(gp)), box_v(next), WPos{0}),
            Con{ge_diff(box_v(go_root(gq)), box_v(next), WPos{0}), append_cs(go_cs(gp), go_cs(gq))}}
      GenOut{next, go_next(gq), cs}
    case S.TFunExt{h}: gen_term(h, sigs, env, next)
    case S.TUa{fn1, fn2, sv, r}:
      +g1 = gen_term(fn1, sigs, env, U32.add(next, 1))
      +g2 = gen_term(fn2, sigs, env, go_next(g1))
      +g3 = gen_term(sv, sigs, env, go_next(g2))
      +g4 = gen_term(r, sigs, env, go_next(g3))
      GenOut{next, go_next(g4), append_cs(go_cs(g1), append_cs(go_cs(g2), append_cs(go_cs(g3), go_cs(g4))))}
    case S.THCast{p, x}:
      +gp = gen_term(p, sigs, env, U32.add(next, 1))
      +gx = gen_term(x, sigs, env, go_next(gp))
      cs : List<&2, DiffC> = Con{ge_diff(box_v(go_root(gp)), box_v(next), WPos{0}),
            Con{ge_diff(box_v(go_root(gx)), box_v(next), WPos{0}), append_cs(go_cs(gp), go_cs(gx))}}
      GenOut{next, go_next(gx), cs}
    case S.TAp{fn_t, p}:
      +gf = gen_term(fn_t, sigs, env, U32.add(next, 1))
      +gp = gen_term(p, sigs, env, go_next(gf))
      cs : List<&2, DiffC> = Con{ge_diff(box_v(go_root(gf)), box_v(next), WPos{0}),
            Con{ge_diff(box_v(go_root(gp)), box_v(next), WPos{0}), append_cs(go_cs(gf), go_cs(gp))}}
      GenOut{next, go_next(gp), cs}
    case _: GenOut{next, U32.add(next, 1), Nil{}}
def extract_param_boxes(k: Nat, +idx: U32, +base_box: U32, +levels: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n: Nil{}
    case 1n+r:
      +uid = U32.add(U32.mul(2, idx), 1)
      +b = vec_get(levels, box_v(uid))
      delta = S.pick_u32(U32.is_ge(b, base_box), U32.sub(b, base_box), 0)
      Con{delta, extract_param_boxes(r, U32.add(idx, 1), base_box, levels)}
def max_box_go(levels: List<&2, U32>, +idx: U32, +acc: U32) -> U32:
  match levels:
    case Nil{}: acc
    case Con{v, rest}:
      acc2 = S.pick_u32(U32.is_zero(U32.mod(idx, 2)), S.u32_max(acc, v), acc)
      max_box_go(rest, U32.add(idx, 1), acc2)
def fmt_u32_list(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}: ""
    case Con{x, Nil{}}: S.u32_to_str(x)
    case Con{x, rest}: String.concat(Con{S.u32_to_str(x), Con{", ", Con{fmt_u32_list(rest), Nil{}}}})
def count_cs(cs: List<&2, DiffC>) -> U32:
  match cs:
    case Nil{}: 0
    case Con{_, rest}: U32.add(1, count_cs(rest))

type EalDefOut is Data:
  EDOk{sig: DefSig, log: String}
  EDErr{msg: String}
def finish_eal_def(sr: SolveRes, names: List<&2, S.NameEnt>, +id: U32, arity: U32, root: U32, nvars: U32, ncs: U32) -> EalDefOut:
  match sr:
    case SolvCycle{DiffC{src, dst, _}}:
      msg = String.concat(Con{"positive cycle detected in difference constraints for '",
              Con{S.name_of(names, id),
              Con{"' (edge v", Con{S.u32_to_str(src),
              Con{" -> v", Con{S.u32_to_str(dst),
              Con{"; unstratifiable self-application)", Nil{}}}}}}}})
      EDErr{msg}
    case SolvOk{+lvls}:
      +base = vec_get(lvls, box_v(root))
      +pbs = extract_param_boxes(U32.to_nat(arity), 0, base, lvls)
      mb = max_box_go(lvls, 0, 0)
      log = String.concat(Con{"  EAL [", Con{S.name_of(names, id),
              Con{"]: ok (vars=", Con{S.u32_to_str(nvars),
              Con{", cs=", Con{S.u32_to_str(ncs),
              Con{", param_boxes=[", Con{fmt_u32_list(pbs),
              Con{"], max_box=", Con{S.u32_to_str(mb), Con{")", Nil{}}}}}}}}}}}})
      EDOk{DefSig{id, pbs}, log}
def check_eal_def(names: List<&2, S.NameEnt>, sigs: List<&2, DefSig>, d: S.Def) -> EalDefOut:
  match d:
    case S.Def{id, arity, _, body}:
      +g = gen_term(body, sigs, Nil{}, 0)
      +nvars = U32.mul(2, go_next(g))
      +cs = go_cs(g)
      finish_eal_def(solve_box_levels(nvars, cs), names, id, arity, go_root(g), nvars, count_cs(cs))

type EalPassOut is Data:
  EPOk{sigs: List<&2, DefSig>, logs: List<&2, String>}
  EPErr{msg: String}

type EalPassSt is Data:
  EPCont{sigs: List<&2, DefSig>, out_sigs: List<&2, DefSig>, logs: List<&2, String>, rest: List<&2, S.Def>}
  EPStop{res: EalPassOut}
def rev_sigs(xs: List<&2, DefSig>, acc: List<&2, DefSig>) -> List<&2, DefSig>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: rev_sigs(rest, Con{x, acc})
def rev_strs(xs: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: rev_strs(rest, Con{x, acc})
def eal_defs_step(dr: EalDefOut, sigs: List<&2, DefSig>, out_sigs: List<&2, DefSig>, logs: List<&2, String>, rest: List<&2, S.Def>) -> EalPassSt:
  match dr:
    case EDErr{m}: EPStop{EPErr{m}}
    case EDOk{+sig, log}: EPCont{Con{sig, sigs}, Con{sig, out_sigs}, Con{log, logs}, rest}
def eal_defs_loop(fuel: Nat, +names: List<&2, S.NameEnt>, st: EalPassSt) -> EalPassOut:
  match fuel:
    case 0n: EPErr{"eal fuel exhausted"}
    case 1n+f:
      match st:
        case EPStop{res}: res
        case EPCont{_, out_sigs, logs, Nil{}}: EPOk{rev_sigs(out_sigs, Nil{}), rev_strs(logs, Nil{})}
        case EPCont{+sigs, out_sigs, logs, Con{d, rest}}:
          eal_defs_loop(f, names, eal_defs_step(check_eal_def(names, sigs, d), sigs, out_sigs, logs, rest))
def check_eal_defs(names: List<&2, S.NameEnt>, sigs: List<&2, DefSig>, defs: List<&2, S.Def>) -> EalPassOut:
  eal_defs_loop(2000n, names, EPCont{sigs, Nil{}, Nil{}, defs})
def finish_eal_eval(sr: SolveRes, rest_res: Maybe<&2, String>) -> Maybe<&2, String>:
  match sr:
    case SolvCycle{DiffC{src, dst, _}}:
      Some{String.concat(Con{"positive cycle in eval expression (edge v",
             Con{S.u32_to_str(src), Con{" -> v", Con{S.u32_to_str(dst), Con{")", Nil{}}}}}})}
    case SolvOk{_}: rest_res
def check_eal_evals(evals: List<&2, S.Term>, +sigs: List<&2, DefSig>) -> Maybe<&2, String>:
  match evals:
    case Nil{}: None{}
    case Con{e, rest}:
      +g = gen_term(e, sigs, Nil{}, 0)
      finish_eal_eval(solve_box_levels(U32.mul(2, go_next(g)), go_cs(g)), check_eal_evals(rest, sigs))

type EalRes is Data:
  EalOk{logs: List<&2, String>}
  EalErr{msg: String}
def finish_eal_evals(m: Maybe<&2, String>, logs: List<&2, String>) -> EalRes:
  match m:
    case Some{msg}: EalErr{msg}
    case None{}: EalOk{logs}
def finish_eal_pass2(p2: EalPassOut, evals: List<&2, S.Term>) -> EalRes:
  match p2:
    case EPErr{m}: EalErr{m}
    case EPOk{sigs2, logs}: finish_eal_evals(check_eal_evals(evals, sigs2), logs)
def finish_eal_pass1(p1: EalPassOut, names: List<&2, S.NameEnt>, defs: List<&2, S.Def>, evals: List<&2, S.Term>) -> EalRes:
  match p1:
    case EPErr{m}: EalErr{m}
    case EPOk{sigs1, _}: finish_eal_pass2(check_eal_defs(names, sigs1, defs), evals)
def check_eal_prog(p: S.Prog) -> EalRes:
  match p:
    case S.Prog{+defs, evals, +names}: finish_eal_pass1(check_eal_defs(names, Nil{}, defs), names, defs, evals)
