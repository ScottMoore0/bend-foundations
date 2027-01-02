import Base
import ./Syntax.bend as S

# HOTT Structural Equality Engine + Bidirectional Checker + Size-Change Termination (SCT)
# 1-to-1 mirror of:
#   - foundations/BendCore/Semantic/HOTT.lean (HOEq, hcast, definitional FunExt, Univalence, ~Axiom K)
#   - foundations/BendCore/Termination/SCT.lean (Size-Change Graph Closure & Idempotent Strict Loop)

# ============================================================================
# 1. Size-Change Termination (SCT) Engine
# ============================================================================

type Rel is Data:
  REq{}
  RLt{}
def rel_eq(a: Rel, b: Rel) -> Bool:
  match a b:
    case REq{} REq{}: True{}
    case RLt{} RLt{}: True{}
    case _ _: False{}
def rel_comp(a: Rel, b: Rel) -> Rel:
  match a:
    case REq{}: b
    case RLt{}: RLt{}
def rel_join(a: Rel, b: Rel) -> Rel:
  match a:
    case REq{}: b
    case RLt{}: RLt{}

type Arc is Data:
  Arc{src: U32, rel: Rel, dst: U32}

type Edge is Data:
  Edge{src: U32, dst: U32, arcs: List<&2, Arc>}
def arc_eq(a: Arc, b: Arc) -> Bool:
  match a:
    case Arc{s1, r1, d1}:
      match b:
        case Arc{s2, r2, d2}: Bool.and(U32.is_eq(s1, s2), Bool.and(rel_eq(r1, r2), U32.is_eq(d1, d2)))
def arcs_eq(xs: List<&2, Arc>, ys: List<&2, Arc>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Con{a, rs} Con{b, qs}: Bool.and(arc_eq(a, b), arcs_eq(rs, qs))
    case _ _: False{}
def edge_eq(e1: Edge, e2: Edge) -> Bool:
  match e1:
    case Edge{s1, d1, a1}:
      match e2:
        case Edge{s2, d2, a2}: Bool.and(U32.is_eq(s1, s2), Bool.and(U32.is_eq(d1, d2), arcs_eq(a1, a2)))
def pick_arcs(c: Bool, x: List<&2, Arc>, y: List<&2, Arc>) -> List<&2, Arc>:
  match c:
    case True{}: x
    case False{}: y
def pick_edges(c: Bool, x: List<&2, Edge>, y: List<&2, Edge>) -> List<&2, Edge>:
  match c:
    case True{}: x
    case False{}: y
def insert_arc(bs: List<&2, Arc>, +a: Arc) -> List<&2, Arc>:
  match bs:
    case Nil{}: Con{a, Nil{}}
    case Con{Arc{+s2, +r2, +d2}, +rest}:
      match a:
        case Arc{+s1, +r1, +d1}:
          same = Bool.and(U32.is_eq(s1, s2), U32.is_eq(d1, d2))
          lt = Bool.or(U32.is_lt(s1, s2), Bool.and(U32.is_eq(s1, s2), U32.is_lt(d1, d2)))
          pick_arcs(same,
            Con{Arc{s1, rel_join(r1, r2), d1}, rest},
            pick_arcs(lt,
              Con{Arc{s1, r1, d1}, Con{Arc{s2, r2, d2}, rest}},
              Con{Arc{s2, r2, d2}, insert_arc(rest, Arc{s1, r1, d1})}))
def norm_arcs(xs: List<&2, Arc>) -> List<&2, Arc>:
  match xs:
    case Nil{}: Nil{}
    case Con{a, rest}: insert_arc(norm_arcs(rest), a)
def append_arcs(xs: List<&2, Arc>, ys: List<&2, Arc>) -> List<&2, Arc>:
  match xs:
    case Nil{}: ys
    case Con{a, rest}: Con{a, append_arcs(rest, ys)}
def comp_one_arc(bs: List<&2, Arc>, +s1: U32, +r1: Rel, +d1: U32) -> List<&2, Arc>:
  match bs:
    case Nil{}: Nil{}
    case Con{Arc{+s2, +r2, +d2}, rest}:
      +tail = comp_one_arc(rest, s1, r1, d1)
      pick_arcs(U32.is_eq(d1, s2), Con{Arc{s1, rel_comp(r1, r2), d2}, tail}, tail)
def comp_arcs(xs: List<&2, Arc>, +ys: List<&2, Arc>) -> List<&2, Arc>:
  match xs:
    case Nil{}: Nil{}
    case Con{Arc{s1, r1, d1}, rest}: append_arcs(comp_one_arc(ys, s1, r1, d1), comp_arcs(rest, ys))
def edge_comp_if(ok: Bool, s1: U32, d2: U32, a1: List<&2, Arc>, a2: List<&2, Arc>) -> Maybe<&2, Edge>:
  match ok:
    case True{}: Some{Edge{s1, d2, norm_arcs(comp_arcs(a1, a2))}}
    case False{}: None{}
def edge_comp(e1: Edge, e2: Edge) -> Maybe<&2, Edge>:
  match e1:
    case Edge{s1, d1, a1}:
      match e2:
        case Edge{s2, d2, a2}: edge_comp_if(U32.is_eq(d1, s2), s1, d2, a1, a2)
def maybe_edge_eq(m: Maybe<&2, Edge>, e: Edge) -> Bool:
  match m:
    case None{}: False{}
    case Some{e2}: edge_eq(e2, e)
def edge_is_idem(+e: Edge) -> Bool:
  Edge{s, d, _} = e
  Bool.and(U32.is_eq(s, d), maybe_edge_eq(edge_comp(e, e), e))
def arcs_has_strict_loop(xs: List<&2, Arc>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{Arc{s, r, d}, rest}: Bool.or(Bool.and(U32.is_eq(s, d), rel_eq(r, RLt{})), arcs_has_strict_loop(rest))
def edges_has(es: List<&2, Edge>, +e: Edge) -> Bool:
  match es:
    case Nil{}: False{}
    case Con{x, rest}: Bool.or(edge_eq(x, e), edges_has(rest, e))
def append_edges(xs: List<&2, Edge>, ys: List<&2, Edge>) -> List<&2, Edge>:
  match xs:
    case Nil{}: ys
    case Con{e, rest}: Con{e, append_edges(rest, ys)}
def dedup_edges(es: List<&2, Edge>) -> List<&2, Edge>:
  match es:
    case Nil{}: Nil{}
    case Con{+e, rest}:
      +r = dedup_edges(rest)
      pick_edges(edges_has(r, e), r, Con{e, r})

type ClStep is Data:
  ClStep{es: List<&2, Edge>, changed: Bool}
def cl_add_if(has: Bool, e: Edge, acc: List<&2, Edge>, ch: Bool) -> ClStep:
  match has:
    case True{}: ClStep{acc, ch}
    case False{}: ClStep{Con{e, acc}, True{}}
def cl_add_opt(m: Maybe<&2, Edge>, +acc: List<&2, Edge>, ch: Bool) -> ClStep:
  match m:
    case None{}: ClStep{acc, ch}
    case Some{+e3}: cl_add_if(edges_has(acc, e3), e3, acc, ch)
def cl_inner(ys: List<&2, Edge>, +e1: Edge, st: ClStep) -> ClStep:
  match ys:
    case Nil{}: st
    case Con{e2, rest}:
      ClStep{acc, ch} = st
      cl_inner(rest, e1, cl_add_opt(edge_comp(e1, e2), acc, ch))
def cl_outer(xs: List<&2, Edge>, +all: List<&2, Edge>, st: ClStep) -> ClStep:
  match xs:
    case Nil{}: st
    case Con{e1, rest}: cl_outer(rest, all, cl_inner(all, e1, st))
def closure_go(fuel: Nat, st: ClStep) -> List<&2, Edge>:
  match fuel:
    case 0n:
      ClStep{es, _} = st
      es
    case 1n+f:
      match st:
        case ClStep{es, False{}}: es
        case ClStep{+es, True{}}: closure_go(f, cl_outer(es, es, ClStep{es, False{}}))
def find_bad_idem(es: List<&2, Edge>) -> Maybe<&2, U32>:
  match es:
    case Nil{}: None{}
    case Con{+e, rest}:
      Edge{src, _, arcs} = e
      bad = Bool.and(edge_is_idem(e), Bool.not(arcs_has_strict_loop(arcs)))
      S.pick_opt_u32(bad, Some{src}, find_bad_idem(rest))

# ---- SCT Call-Graph Extraction (pure worklist, zero mutual recursion) ----

type PRel is Data:
  PRel{param: U32, rel: Rel}
def pick_opt_prel(c: Bool, a: Maybe<&2, PRel>, b: Maybe<&2, PRel>) -> Maybe<&2, PRel>:
  match c:
    case True{}: a
    case False{}: b
def prel_get(env: List<&2, Maybe<&2, PRel>>, +i: U32) -> Maybe<&2, PRel>:
  match env:
    case Nil{}: None{}
    case Con{m, rest}: pick_opt_prel(U32.is_zero(i), m, prel_get(rest, U32.sub(i, 1)))
def term_prel(env: List<&2, Maybe<&2, PRel>>, t: S.Term) -> Maybe<&2, PRel>:
  match t:
    case S.TVar{i}: prel_get(env, i)
    case _: None{}
def prel_lt(m: Maybe<&2, PRel>) -> Maybe<&2, PRel>:
  match m:
    case None{}: None{}
    case Some{PRel{p, _}}: Some{PRel{p, RLt{}}}

type CallUnroll is Data:
  CallUnroll{head: S.Term, args: List<&2, S.Term>}
def unroll_app_go(t: S.Term, acc: List<&2, S.Term>) -> CallUnroll:
  match t:
    case S.TApp{f, x}: unroll_app_go(f, Con{x, acc})
    case _: CallUnroll{t, acc}
def add_arg_arc(m: Maybe<&2, PRel>, idx: U32, tail: List<&2, Arc>) -> List<&2, Arc>:
  match m:
    case None{}: tail
    case Some{PRel{p, r}}: Con{Arc{p, r, idx}, tail}
def args_to_arcs(args: List<&2, S.Term>, +env: List<&2, Maybe<&2, PRel>>, +idx: U32) -> List<&2, Arc>:
  match args:
    case Nil{}: Nil{}
    case Con{a, rest}: add_arg_arc(term_prel(env, a), idx, args_to_arcs(rest, env, U32.add(idx, 1)))

type ExTask is Data:
  ExTask{env: List<&2, Maybe<&2, PRel>>, t: S.Term}
def push_args(args: List<&2, S.Term>, +env: List<&2, Maybe<&2, PRel>>, work: List<&2, ExTask>) -> List<&2, ExTask>:
  match args:
    case Nil{}: work
    case Con{a, rest}: Con{ExTask{env, a}, push_args(rest, env, work)}

type ExStep is Data:
  ExStep{work: List<&2, ExTask>, acc: List<&2, Edge>}
def step_unrolled(caller: U32, +env: List<&2, Maybe<&2, PRel>>, u: CallUnroll, work: List<&2, ExTask>, acc: List<&2, Edge>) -> ExStep:
  match u:
    case CallUnroll{S.TRef{callee}, +args}:
      e : Edge = Edge{caller, callee, norm_arcs(args_to_arcs(args, env, 0))}
      ExStep{push_args(args, env, work), Con{e, acc}}
    case CallUnroll{hd, args}: ExStep{Con{ExTask{env, hd}, push_args(args, env, work)}, acc}
def extract_step(+caller: U32, +env: List<&2, Maybe<&2, PRel>>, t: S.Term, work: List<&2, ExTask>, acc: List<&2, Edge>) -> ExStep:
  match t:
    case S.TRef{callee}: ExStep{work, Con{Edge{caller, callee, Nil{}}, acc}}
    case S.TApp{fn_t, arg}: step_unrolled(caller, env, unroll_app_go(S.TApp{fn_t, arg}, Nil{}), work, acc)
    case S.TLam{_, b}: ExStep{Con{ExTask{Con{None{}, env}, b}, work}, acc}
    case S.TIf{c, th, el}: ExStep{Con{ExTask{env, c}, Con{ExTask{env, th}, Con{ExTask{env, el}, work}}}, acc}
    case S.TS{x}: ExStep{Con{ExTask{env, x}, work}, acc}
    case S.TNatMat{+s, z, sc}:
      krel = prel_lt(term_prel(env, s))
      ExStep{Con{ExTask{env, s}, Con{ExTask{env, z}, Con{ExTask{Con{krel, env}, sc}, work}}}, acc}
    case S.TCons{h, tl}: ExStep{Con{ExTask{env, h}, Con{ExTask{env, tl}, work}}, acc}
    case S.TListMat{+s, n, cl}:
      +sub = prel_lt(term_prel(env, s))
      ExStep{Con{ExTask{env, s}, Con{ExTask{env, n}, Con{ExTask{Con{sub, Con{sub, env}}, cl}, work}}}, acc}
    case S.TPair{a, b}: ExStep{Con{ExTask{env, a}, Con{ExTask{env, b}, work}}, acc}
    case S.TFst{x}: ExStep{Con{ExTask{env, x}, work}, acc}
    case S.TSnd{x}: ExStep{Con{ExTask{env, x}, work}, acc}
    case S.TAbsurd{x}: ExStep{Con{ExTask{env, x}, work}, acc}
    case S.TLet{_, +v, b}:
      vrel = term_prel(env, v)
      ExStep{Con{ExTask{env, v}, Con{ExTask{Con{vrel, env}, b}, work}}, acc}
    case S.TSym{p}: ExStep{Con{ExTask{env, p}, work}, acc}
    case S.TTrans{p, q}: ExStep{Con{ExTask{env, p}, Con{ExTask{env, q}, work}}, acc}
    case S.TFunExt{h}: ExStep{Con{ExTask{env, h}, work}, acc}
    case S.TUa{fn1, fn2, sv, r}:
      ExStep{Con{ExTask{env, fn1}, Con{ExTask{env, fn2}, Con{ExTask{env, sv}, Con{ExTask{env, r}, work}}}}, acc}
    case S.THCast{p, x}: ExStep{Con{ExTask{env, p}, Con{ExTask{env, x}, work}}, acc}
    case S.TAp{fn_t, p}: ExStep{Con{ExTask{env, fn_t}, Con{ExTask{env, p}, work}}, acc}
    case _: ExStep{work, acc}
def extract_loop(fuel: Nat, +caller: U32, st: ExStep) -> List<&2, Edge>:
  match fuel:
    case 0n:
      ExStep{_, acc} = st
      acc
    case 1n+f:
      match st:
        case ExStep{Nil{}, acc}: acc
        case ExStep{Con{ExTask{env, t}, work}, acc}: extract_loop(f, caller, extract_step(caller, env, t, work, acc))

type Stripped is Data:
  Stripped{env: List<&2, Maybe<&2, PRel>>, body: S.Term}
def strip_def_params(k: Nat, +idx: U32, env: List<&2, Maybe<&2, PRel>>, body: S.Term) -> Stripped:
  match k:
    case 0n: Stripped{env, body}
    case 1n+r:
      match body:
        case S.TLam{_, b}: strip_def_params(r, U32.add(idx, 1), Con{Some{PRel{idx, REq{}}}, env}, b)
        case other: Stripped{env, other}
def extract_def_edges(id: U32, st: Stripped) -> List<&2, Edge>:
  match st:
    case Stripped{env, core}: extract_loop(5000n, id, ExStep{Con{ExTask{env, core}, Nil{}}, Nil{}})
def collect_all_edges(defs: List<&2, S.Def>) -> List<&2, Edge>:
  match defs:
    case Nil{}: Nil{}
    case Con{S.Def{id, arity, _, body}, rest}:
      append_edges(extract_def_edges(id, strip_def_params(U32.to_nat(arity), 0, Nil{}, body)), collect_all_edges(rest))
def report_bad_idem(m: Maybe<&2, U32>, names: List<&2, S.NameEnt>) -> Maybe<&2, String>:
  match m:
    case None{}: None{}
    case Some{bad_id}:
      Some{String.concat(Con{"non-terminating recursion cycle involving '",
             Con{S.name_of(names, bad_id), Con{"' (idempotent self-loop lacks a strictly decreasing parameter)", Nil{}}}})}
def check_sct_prog(p: S.Prog) -> Maybe<&2, String>:
  match p:
    case S.Prog{defs, _, names}:
      base = dedup_edges(collect_all_edges(defs))
      cl = closure_go(200n, ClStep{base, True{}})
      report_bad_idem(find_bad_idem(cl), names)

# ============================================================================
# 2. HOTT WHNF, Computational hcast, Structural Equality HOEq & Full NF
# ============================================================================

type WK is Data:
  WKApp{x: S.Term}
  WKFst{}
  WKSnd{}
  WKIf{th: S.Term, el: S.Term}
  WKNatMat{z: S.Term, sc: S.Term}
  WKListMat{n: S.Term, cl: S.Term}
  WKHCast{x: S.Term}
  WKHCastSym{x: S.Term}
  WKEqTy{a: S.Term, b: S.Term}
  WKEqBoolA{b: S.Term}
  WKEqBoolB{a: Bool}
  WKEqNatA{b: S.Term}
  WKEqNatZ{}
  WKEqNatS{m: S.Term}
  WKEqListA{el: S.Term, b: S.Term}
  WKEqListNil{el: S.Term}
  WKEqListCons{el: S.Term, h1: S.Term, t1: S.Term}

type WSt is Data:
  WRed{t: S.Term, ks: List<&2, WK>}
  WRet{v: S.Term, ks: List<&2, WK>}
def w_unfold(m: Maybe<&2, S.Def>, id: U32, ks: List<&2, WK>) -> WSt:
  match m:
    case None{}: WRet{S.TRef{id}, ks}
    case Some{S.Def{_, _, _, body}}: WRed{body, ks}
def bool_eq(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}: b
    case False{}: Bool.not(b)
def w_ret_step(k: WK, v: S.Term, ks: List<&2, WK>) -> WSt:
  match k:
    case WKApp{x}:
      match v:
        case S.TLam{_, b}: WRed{S.inst1(b, x), ks}
        case S.TFunExt{h}: WRed{S.TApp{h, x}, ks}
        case fn2: WRet{S.TApp{fn2, x}, ks}
    case WKFst{}:
      match v:
        case S.TPair{a, _}: WRed{a, ks}
        case p2: WRet{S.TFst{p2}, ks}
    case WKSnd{}:
      match v:
        case S.TPair{_, b}: WRed{b, ks}
        case p2: WRet{S.TSnd{p2}, ks}
    case WKIf{th, el}:
      match v:
        case S.TBoolV{True{}}: WRed{th, ks}
        case S.TBoolV{False{}}: WRed{el, ks}
        case c2: WRet{S.TIf{c2, th, el}, ks}
    case WKNatMat{z, sc}:
      match v:
        case S.TZ{}: WRed{z, ks}
        case S.TS{m}: WRed{S.inst1(sc, m), ks}
        case s2: WRet{S.TNatMat{s2, z, sc}, ks}
    case WKListMat{n, cl}:
      match v:
        case S.TNil{}: WRed{n, ks}
        case S.TCons{h, tl}: WRed{S.inst2(cl, h, tl), ks}
        case s2: WRet{S.TListMat{s2, n, cl}, ks}
    case WKHCast{x}:
      match v:
        case S.TUa{to_fn, _, _, _}: WRed{S.TApp{to_fn, x}, ks}
        case S.TRefl{}: WRed{x, ks}
        case S.TTrans{p1, p2}: WRed{S.THCast{p2, S.THCast{p1, x}}, ks}
        case S.TSym{q}: WRed{q, Con{WKHCastSym{x}, ks}}
        case p2: WRet{S.THCast{p2, x}, ks}
    case WKHCastSym{x}:
      match v:
        case S.TUa{_, inv_fn, _, _}: WRed{S.TApp{inv_fn, x}, ks}
        case S.TRefl{}: WRed{x, ks}
        case S.TSym{r}: WRed{S.THCast{r, x}, ks}
        case S.TTrans{q1, q2}: WRed{S.THCast{S.TSym{q1}, S.THCast{S.TSym{q2}, x}}, ks}
        case q2: WRet{S.THCast{S.TSym{q2}, x}, ks}
    case WKEqTy{+a, +b}:
      match v:
        case S.TEmpty{}: WRet{S.TEmpty{}, ks}
        case S.TUnit{}: WRet{S.TUnit{}, ks}
        case S.TBool{}: WRed{a, Con{WKEqBoolA{b}, ks}}
        case S.TNat{}: WRed{a, Con{WKEqNatA{b}, ks}}
        case S.TList{el}: WRed{a, Con{WKEqListA{el, b}, ks}}
        case S.TPi{dom, cod}:
          WRet{S.TPi{dom, S.TEq{cod, S.TApp{S.shift(a, 1, 0), S.TVar{0}}, S.TApp{S.shift(b, 1, 0), S.TVar{0}}}}, ks}
        case S.TSig{+dom, +cod}:
          fst_eq : S.Term = S.TEq{dom, S.TFst{a}, S.TFst{b}}
          snd_ty = S.inst1(S.shift(cod, 1, 1), S.shift(S.TFst{b}, 1, 0))
          tr_a : S.Term = S.THCast{S.TAp{S.TLam{Some{dom}, cod}, S.TVar{0}}, S.shift(S.TSnd{a}, 1, 0)}
          WRet{S.TSig{fst_eq, S.TEq{snd_ty, tr_a, S.shift(S.TSnd{b}, 1, 0)}}, ks}
        case S.TEq{S.TUniv{}, dom, cod}:
          WRet{S.TPi{dom, S.TEq{S.shift(cod, 1, 0), S.THCast{S.shift(a, 1, 0), S.TVar{0}}, S.THCast{S.shift(b, 1, 0), S.TVar{0}}}}, ks}
        case ty2: WRet{S.TEq{ty2, a, b}, ks}
    case WKEqBoolA{b}:
      match v:
        case S.TBoolV{ba}: WRed{b, Con{WKEqBoolB{ba}, ks}}
        case a2: WRet{S.TEq{S.TBool{}, a2, b}, ks}
    case WKEqBoolB{ba}:
      match v:
        case S.TBoolV{bb}: WRet{S.pick_term(bool_eq(ba, bb), S.TUnit{}, S.TEmpty{}), ks}
        case b2: WRet{S.TEq{S.TBool{}, S.TBoolV{ba}, b2}, ks}
    case WKEqNatA{b}:
      match v:
        case S.TZ{}: WRed{b, Con{WKEqNatZ{}, ks}}
        case S.TS{m}: WRed{b, Con{WKEqNatS{m}, ks}}
        case a2: WRet{S.TEq{S.TNat{}, a2, b}, ks}
    case WKEqNatZ{}:
      match v:
        case S.TZ{}: WRet{S.TUnit{}, ks}
        case S.TS{_}: WRet{S.TEmpty{}, ks}
        case b2: WRet{S.TEq{S.TNat{}, S.TZ{}, b2}, ks}
    case WKEqNatS{m}:
      match v:
        case S.TZ{}: WRet{S.TEmpty{}, ks}
        case S.TS{n}: WRed{S.TEq{S.TNat{}, m, n}, ks}
        case b2: WRet{S.TEq{S.TNat{}, S.TS{m}, b2}, ks}
    case WKEqListA{el, b}:
      match v:
        case S.TNil{}: WRed{b, Con{WKEqListNil{el}, ks}}
        case S.TCons{h1, t1}: WRed{b, Con{WKEqListCons{el, h1, t1}, ks}}
        case a2: WRet{S.TEq{S.TList{el}, a2, b}, ks}
    case WKEqListNil{el}:
      match v:
        case S.TNil{}: WRet{S.TUnit{}, ks}
        case S.TCons{_, _}: WRet{S.TEmpty{}, ks}
        case b2: WRet{S.TEq{S.TList{el}, S.TNil{}, b2}, ks}
    case WKEqListCons{+el, h1, t1}:
      match v:
        case S.TNil{}: WRet{S.TEmpty{}, ks}
        case S.TCons{h2, t2}: WRet{S.TSig{S.TEq{el, h1, h2}, S.shift(S.TEq{S.TList{el}, t1, t2}, 1, 0)}, ks}
        case b2: WRet{S.TEq{S.TList{el}, S.TCons{h1, t1}, b2}, ks}
def whnf_loop(fuel: Nat, +defs: List<&2, S.Def>, st: WSt) -> S.Term:
  match fuel:
    case 0n:
      match st:
        case WRed{t, _}: t
        case WRet{v, _}: v
    case 1n+f:
      match st:
        case WRet{v, Nil{}}: v
        case WRet{v, Con{k, ks}}: whnf_loop(f, defs, w_ret_step(k, v, ks))
        case WRed{t, ks}:
          match t:
            case S.TRef{+id}: whnf_loop(f, defs, w_unfold(S.find_def(defs, id), id, ks))
            case S.TLet{_, v, b}: whnf_loop(f, defs, WRed{S.inst1(b, v), ks})
            case S.TApp{fn_t, x}: whnf_loop(f, defs, WRed{fn_t, Con{WKApp{x}, ks}})
            case S.TFst{p}: whnf_loop(f, defs, WRed{p, Con{WKFst{}, ks}})
            case S.TSnd{+p}: whnf_loop(f, defs, WRed{p, Con{WKSnd{}, ks}})
            case S.TIf{c, th, el}: whnf_loop(f, defs, WRed{c, Con{WKIf{th, el}, ks}})
            case S.TNatMat{s, z, sc}: whnf_loop(f, defs, WRed{s, Con{WKNatMat{z, sc}, ks}})
            case S.TListMat{s, n, cl}: whnf_loop(f, defs, WRed{s, Con{WKListMat{n, cl}, ks}})
            case S.THCast{p, x}: whnf_loop(f, defs, WRed{p, Con{WKHCast{x}, ks}})
            case S.TEq{ty, a, b}: whnf_loop(f, defs, WRed{ty, Con{WKEqTy{a, b}, ks}})
            case other: whnf_loop(f, defs, WRet{other, ks})
def whnf(defs: List<&2, S.Def>, t: S.Term) -> S.Term:
  whnf_loop(50000n, defs, WRed{t, Nil{}})

type NFK is Data:
  NFKS{}
  NFKConsH{tl: S.Term}
  NFKConsT{h: S.Term}
  NFKPairA{b: S.Term}
  NFKPairB{a: S.Term}
  NFKLam{ma: Maybe<&2, S.Term>}
  NFKAppF{x: S.Term}
  NFKAppX{fn_t: S.Term}
  NFKList{}

type NFSt is Data:
  NFGo{t: S.Term, ks: List<&2, NFK>}
  NFRet{v: S.Term, ks: List<&2, NFK>}
def nf_whnf_step(w: S.Term, ks: List<&2, NFK>) -> NFSt:
  match w:
    case S.TS{n}: NFGo{n, Con{NFKS{}, ks}}
    case S.TCons{h, tl}: NFGo{h, Con{NFKConsH{tl}, ks}}
    case S.TPair{a, b}: NFGo{a, Con{NFKPairA{b}, ks}}
    case S.TLam{ma, b}: NFGo{b, Con{NFKLam{ma}, ks}}
    case S.TApp{fn_t, x}: NFGo{fn_t, Con{NFKAppF{x}, ks}}
    case S.TList{a}: NFGo{a, Con{NFKList{}, ks}}
    case other: NFRet{other, ks}
def nf_ret_step(v: S.Term, k: NFK, ks: List<&2, NFK>) -> NFSt:
  match k:
    case NFKS{}: NFRet{S.TS{v}, ks}
    case NFKConsH{tl}: NFGo{tl, Con{NFKConsT{v}, ks}}
    case NFKConsT{h}: NFRet{S.TCons{h, v}, ks}
    case NFKPairA{b}: NFGo{b, Con{NFKPairB{v}, ks}}
    case NFKPairB{a}: NFRet{S.TPair{a, v}, ks}
    case NFKLam{ma}: NFRet{S.TLam{ma, v}, ks}
    case NFKAppF{x}: NFGo{x, Con{NFKAppX{v}, ks}}
    case NFKAppX{fn_t}: NFRet{S.TApp{fn_t, v}, ks}
    case NFKList{}: NFRet{S.TList{v}, ks}
def nf_loop(fuel: Nat, +defs: List<&2, S.Def>, st: NFSt) -> S.Term:
  match fuel:
    case 0n:
      match st:
        case NFGo{t, _}: t
        case NFRet{v, _}: v
    case 1n+f:
      match st:
        case NFRet{v, Nil{}}: v
        case NFRet{v, Con{k, ks}}: nf_loop(f, defs, nf_ret_step(v, k, ks))
        case NFGo{t, ks}: nf_loop(f, defs, nf_whnf_step(whnf(defs, t), ks))
def nf(fuel: Nat, defs: List<&2, S.Def>, t: S.Term) -> S.Term:
  nf_loop(fuel, defs, NFGo{t, Nil{}})

# ---- Definitional Conversion (worklist, zero mutual recursion) ----

type CmpPair is Data:
  CmpPair{a: S.Term, b: S.Term}

type CmpSt is Data:
  CmpRun{qs: List<&2, CmpPair>}
  CmpNo{}
def cmp_eq_u32(eq: Bool, rest: List<&2, CmpPair>) -> CmpSt:
  match eq:
    case True{}: CmpRun{rest}
    case False{}: CmpNo{}
def cmp_step_whnf(+wa: S.Term, +wb: S.Term, rest: List<&2, CmpPair>) -> CmpSt:
  match wa wb:
    case S.TVar{i} S.TVar{j}: cmp_eq_u32(U32.is_eq(i, j), rest)
    case S.TRef{i} S.TRef{j}: cmp_eq_u32(U32.is_eq(i, j), rest)
    case S.TUniv{} S.TUniv{}: CmpRun{rest}
    case S.TEmpty{} S.TEmpty{}: CmpRun{rest}
    case S.TUnit{} S.TUnit{}: CmpRun{rest}
    case S.TUnitV{} S.TUnitV{}: CmpRun{rest}
    case S.TBool{} S.TBool{}: CmpRun{rest}
    case S.TBoolV{b1} S.TBoolV{b2}: cmp_eq_u32(bool_eq(b1, b2), rest)
    case S.TNat{} S.TNat{}: CmpRun{rest}
    case S.TZ{} S.TZ{}: CmpRun{rest}
    case S.TS{n1} S.TS{n2}: CmpRun{Con{CmpPair{n1, n2}, rest}}
    case S.TList{a1} S.TList{a2}: CmpRun{Con{CmpPair{a1, a2}, rest}}
    case S.TNil{} S.TNil{}: CmpRun{rest}
    case S.TCons{h1, t1} S.TCons{h2, t2}: CmpRun{Con{CmpPair{h1, h2}, Con{CmpPair{t1, t2}, rest}}}
    case S.TPi{a1, b1} S.TPi{a2, b2}: CmpRun{Con{CmpPair{a1, a2}, Con{CmpPair{b1, b2}, rest}}}
    case S.TLam{_, b1} S.TLam{_, b2}: CmpRun{Con{CmpPair{b1, b2}, rest}}
    case S.TLam{_, b1} _: CmpRun{Con{CmpPair{b1, S.TApp{S.shift(wb, 1, 0), S.TVar{0}}}, rest}}
    case _ S.TLam{_, b2}: CmpRun{Con{CmpPair{S.TApp{S.shift(wa, 1, 0), S.TVar{0}}, b2}, rest}}
    case S.TSig{a1, b1} S.TSig{a2, b2}: CmpRun{Con{CmpPair{a1, a2}, Con{CmpPair{b1, b2}, rest}}}
    case S.TPair{a1, b1} S.TPair{a2, b2}: CmpRun{Con{CmpPair{a1, a2}, Con{CmpPair{b1, b2}, rest}}}
    case S.TApp{f1, x1} S.TApp{f2, x2}: CmpRun{Con{CmpPair{f1, f2}, Con{CmpPair{x1, x2}, rest}}}
    case S.TFst{x1} S.TFst{x2}: CmpRun{Con{CmpPair{x1, x2}, rest}}
    case S.TSnd{x1} S.TSnd{x2}: CmpRun{Con{CmpPair{x1, x2}, rest}}
    case S.TIf{c1, t1, e1} S.TIf{c2, t2, e2}: CmpRun{Con{CmpPair{c1, c2}, Con{CmpPair{t1, t2}, Con{CmpPair{e1, e2}, rest}}}}
    case S.TNatMat{s1, z1, sc1} S.TNatMat{s2, z2, sc2}: CmpRun{Con{CmpPair{s1, s2}, Con{CmpPair{z1, z2}, Con{CmpPair{sc1, sc2}, rest}}}}
    case S.TListMat{s1, n1, c1} S.TListMat{s2, n2, c2}: CmpRun{Con{CmpPair{s1, s2}, Con{CmpPair{n1, n2}, Con{CmpPair{c1, c2}, rest}}}}
    case S.TEq{ty1, a1, b1} S.TEq{ty2, a2, b2}: CmpRun{Con{CmpPair{ty1, ty2}, Con{CmpPair{a1, a2}, Con{CmpPair{b1, b2}, rest}}}}
    case S.TRefl{} S.TRefl{}: CmpRun{rest}
    case S.TRefl{} S.TUa{to2, _, _, _}: CmpRun{Con{CmpPair{S.TVar{0}, S.TApp{S.shift(to2, 1, 0), S.TVar{0}}}, rest}}
    case S.TUa{to1, _, _, _} S.TRefl{}: CmpRun{Con{CmpPair{S.TApp{S.shift(to1, 1, 0), S.TVar{0}}, S.TVar{0}}, rest}}
    case S.TUa{to1, _, _, _} S.TUa{to2, _, _, _}: CmpRun{Con{CmpPair{to1, to2}, rest}}
    case S.THCast{p1, x1} S.THCast{p2, x2}: CmpRun{Con{CmpPair{p1, p2}, Con{CmpPair{x1, x2}, rest}}}
    case S.TSym{p1} S.TSym{p2}: CmpRun{Con{CmpPair{p1, p2}, rest}}
    case S.TTrans{p1, q1} S.TTrans{p2, q2}: CmpRun{Con{CmpPair{p1, p2}, Con{CmpPair{q1, q2}, rest}}}
    case S.TFunExt{h1} S.TFunExt{h2}: CmpRun{Con{CmpPair{h1, h2}, rest}}
    case S.TFunExt{h1} _: CmpRun{Con{CmpPair{h1, wb}, rest}}
    case S.TAp{f1, p1} S.TAp{f2, p2}: CmpRun{Con{CmpPair{f1, f2}, Con{CmpPair{p1, p2}, rest}}}
    case _ _: CmpNo{}
def conv_loop(fuel: Nat, +defs: List<&2, S.Def>, st: CmpSt) -> Bool:
  match fuel:
    case 0n: False{}
    case 1n+f:
      match st:
        case CmpNo{}: False{}
        case CmpRun{Nil{}}: True{}
        case CmpRun{Con{CmpPair{a, b}, rest}}: conv_loop(f, defs, cmp_step_whnf(whnf(defs, a), whnf(defs, b), rest))
def conv(defs: List<&2, S.Def>, a: S.Term, b: S.Term) -> Bool:
  conv_loop(5000n, defs, CmpRun{Con{CmpPair{a, b}, Nil{}}})

# ============================================================================
# 3. Bidirectional HOTT Type Checker (CEK machine, zero mutual recursion)
# ============================================================================
def pick_opt_term(c: Bool, a: Maybe<&2, S.Term>, b: Maybe<&2, S.Term>) -> Maybe<&2, S.Term>:
  match c:
    case True{}: a
    case False{}: b
def ctx_get(ctx: List<&2, S.Term>, +i: U32) -> Maybe<&2, S.Term>:
  match ctx:
    case Nil{}: None{}
    case Con{ty, rest}: pick_opt_term(U32.is_zero(i), Some{ty}, ctx_get(rest, U32.sub(i, 1)))

type CSt is Data:
  CSInfer{ctx: List<&2, S.Term>, t: S.Term}
  CSCheck{ctx: List<&2, S.Term>, t: S.Term, exp: S.Term}
  CSRet{ty: S.Term}

type CK is Data:
  CKSeq{st: CSt}
  CKRet{ty: S.Term}
  CKFit{exp: S.Term}
  CKCons{ctx: List<&2, S.Term>, tl: S.Term}
  CKLamInf{dom: S.Term}
  CKApp{ctx: List<&2, S.Term>, x: S.Term}
  CKPairA{ctx: List<&2, S.Term>, b: S.Term}
  CKPairB{ta: S.Term}
  CKFst{}
  CKSnd{p: S.Term}
  CKIfInf{ctx: List<&2, S.Term>, el: S.Term}
  CKNatMatInf{ctx: List<&2, S.Term>, sc: S.Term}
  CKListMatInf{ctx: List<&2, S.Term>, n: S.Term, cl: S.Term}
  CKListMatN{ctx: List<&2, S.Term>, el_ty: S.Term, cl: S.Term}
  CKListMatChk{ctx: List<&2, S.Term>, n: S.Term, cl: S.Term, exp: S.Term}
  CKLetInf{ctx: List<&2, S.Term>, b: S.Term}
  CKLetRet{}
  CKLetChk{ctx: List<&2, S.Term>, b: S.Term, exp: S.Term}
  CKSym{}
  CKTrans1{ctx: List<&2, S.Term>, q: S.Term}
  CKTrans2{pt: S.Term}
  CKHCast{ctx: List<&2, S.Term>, x: S.Term}
  CKAp1{ctx: List<&2, S.Term>, fn_t: S.Term, p: S.Term}
  CKAp2{fn_t: S.Term, dom: S.Term, cod: S.Term}

type CMach is Data:
  CMRun{st: CSt, ks: List<&2, CK>}
  CMErr{msg: String}
def c_infer_var(m: Maybe<&2, S.Term>, i: U32, ks: List<&2, CK>) -> CMach:
  match m:
    case None{}: CMErr{"unbound local variable"}
    case Some{ty}: CMRun{CSRet{S.shift(ty, U32.add(i, 1), 0)}, ks}
def c_infer_ref(m: Maybe<&2, S.Def>, names: List<&2, S.NameEnt>, id: U32, ks: List<&2, CK>) -> CMach:
  match m:
    case None{}: CMErr{String.append("unknown def: ", S.name_of(names, id))}
    case Some{S.Def{_, _, ty, _}}: CMRun{CSRet{ty}, ks}
def c_step_infer(names: List<&2, S.NameEnt>, defs: List<&2, S.Def>, +ctx: List<&2, S.Term>, t: S.Term, ks: List<&2, CK>) -> CMach:
  match t:
    case S.TVar{+i}: c_infer_var(ctx_get(ctx, i), i, ks)
    case S.TRef{+id}: c_infer_ref(S.find_def(defs, id), names, id, ks)
    case S.TUniv{}: CMRun{CSRet{S.TUniv{}}, ks}
    case S.TEmpty{}: CMRun{CSRet{S.TUniv{}}, ks}
    case S.TUnit{}: CMRun{CSRet{S.TUniv{}}, ks}
    case S.TUnitV{}: CMRun{CSRet{S.TUnit{}}, ks}
    case S.TBool{}: CMRun{CSRet{S.TUniv{}}, ks}
    case S.TBoolV{_}: CMRun{CSRet{S.TBool{}}, ks}
    case S.TNat{}: CMRun{CSRet{S.TUniv{}}, ks}
    case S.TZ{}: CMRun{CSRet{S.TNat{}}, ks}
    case S.TS{n}: CMRun{CSCheck{ctx, n, S.TNat{}}, Con{CKRet{S.TNat{}}, ks}}
    case S.TList{a}: CMRun{CSCheck{ctx, a, S.TUniv{}}, Con{CKRet{S.TUniv{}}, ks}}
    case S.TCons{h, tl}: CMRun{CSInfer{ctx, h}, Con{CKCons{ctx, tl}, ks}}
    case S.TPi{+a, b}: CMRun{CSCheck{ctx, a, S.TUniv{}}, Con{CKSeq{CSCheck{Con{a, ctx}, b, S.TUniv{}}}, Con{CKRet{S.TUniv{}}, ks}}}
    case S.TSig{+a, b}: CMRun{CSCheck{ctx, a, S.TUniv{}}, Con{CKSeq{CSCheck{Con{a, ctx}, b, S.TUniv{}}}, Con{CKRet{S.TUniv{}}, ks}}}
    case S.TLam{Some{+a}, b}: CMRun{CSCheck{ctx, a, S.TUniv{}}, Con{CKSeq{CSInfer{Con{a, ctx}, b}}, Con{CKLamInf{a}, ks}}}
    case S.TApp{fn_t, x}: CMRun{CSInfer{ctx, fn_t}, Con{CKApp{ctx, x}, ks}}
    case S.TPair{a, b}: CMRun{CSInfer{ctx, a}, Con{CKPairA{ctx, b}, ks}}
    case S.TFst{p}: CMRun{CSInfer{ctx, p}, Con{CKFst{}, ks}}
    case S.TSnd{+p}: CMRun{CSInfer{ctx, p}, Con{CKSnd{p}, ks}}
    case S.TIf{c, th, el}: CMRun{CSCheck{ctx, c, S.TBool{}}, Con{CKSeq{CSInfer{ctx, th}}, Con{CKIfInf{ctx, el}, ks}}}
    case S.TNatMat{s, z, sc}: CMRun{CSCheck{ctx, s, S.TNat{}}, Con{CKSeq{CSInfer{ctx, z}}, Con{CKNatMatInf{ctx, sc}, ks}}}
    case S.TListMat{s, n, cl}: CMRun{CSInfer{ctx, s}, Con{CKListMatInf{ctx, n, cl}, ks}}
    case S.TLet{Some{+ty}, v, b}:
      CMRun{CSCheck{ctx, ty, S.TUniv{}}, Con{CKSeq{CSCheck{ctx, v, ty}}, Con{CKSeq{CSInfer{Con{ty, ctx}, b}}, Con{CKLetRet{}, ks}}}}
    case S.TLet{None{}, v, b}: CMRun{CSInfer{ctx, v}, Con{CKLetInf{ctx, b}, ks}}
    case S.TEq{+ty, a, b}:
      CMRun{CSCheck{ctx, ty, S.TUniv{}}, Con{CKSeq{CSCheck{ctx, a, ty}}, Con{CKSeq{CSCheck{ctx, b, ty}}, Con{CKRet{S.TUniv{}}, ks}}}}
    case S.TSym{p}: CMRun{CSInfer{ctx, p}, Con{CKSym{}, ks}}
    case S.TTrans{p, q}: CMRun{CSInfer{ctx, p}, Con{CKTrans1{ctx, q}, ks}}
    case S.THCast{p, x}: CMRun{CSInfer{ctx, p}, Con{CKHCast{ctx, x}, ks}}
    case S.TAp{+fn_t, p}: CMRun{CSInfer{ctx, fn_t}, Con{CKAp1{ctx, fn_t, p}, ks}}
    case _: CMErr{"cannot infer type (needs annotation)"}
def c_chk_lam(ctx: List<&2, S.Term>, b: S.Term, wexp: S.Term, ks: List<&2, CK>) -> CMach:
  match wexp:
    case S.TPi{dom, cod}: CMRun{CSCheck{Con{dom, ctx}, b, cod}, ks}
    case _: CMErr{"lambda expected Pi / function type"}
def c_chk_nil(exp: S.Term, wexp: S.Term, ks: List<&2, CK>) -> CMach:
  match wexp:
    case S.TList{_}: CMRun{CSRet{exp}, ks}
    case _: CMErr{"Nil expected List type"}
def c_chk_cons(+ctx: List<&2, S.Term>, h: S.Term, tl: S.Term, wexp: S.Term, ks: List<&2, CK>) -> CMach:
  match wexp:
    case S.TList{+el_ty}: CMRun{CSCheck{ctx, h, el_ty}, Con{CKSeq{CSCheck{ctx, tl, S.TList{el_ty}}}, ks}}
    case _: CMErr{"Cons expected List type"}
def c_chk_pair(+ctx: List<&2, S.Term>, +a: S.Term, b: S.Term, wexp: S.Term, ks: List<&2, CK>) -> CMach:
  match wexp:
    case S.TSig{dom, cod}: CMRun{CSCheck{ctx, a, dom}, Con{CKSeq{CSCheck{ctx, b, S.inst1(cod, a)}}, ks}}
    case _: CMErr{"pair expected Sigma type"}
def c_chk_funext(ctx: List<&2, S.Term>, h: S.Term, wexp: S.Term, ks: List<&2, CK>) -> CMach:
  match wexp:
    case S.TPi{dom, cod}: CMRun{CSCheck{ctx, h, S.TPi{dom, cod}}, ks}
    case _: CMErr{"funext expected equality of functions Eq(A -> B, f, g)"}
def c_chk_ua(+ctx: List<&2, S.Term>, +fn1: S.Term, +fn2: S.Term, sv: S.Term, r: S.Term, wexp: S.Term, ks: List<&2, CK>) -> CMach:
  match wexp:
    case S.TEq{S.TUniv{}, +dom, +cod}:
      sect_ty : S.Term = S.TPi{dom, S.TEq{S.shift(dom, 1, 0), S.TApp{S.shift(fn2, 1, 0), S.TApp{S.shift(fn1, 1, 0), S.TVar{0}}}, S.TVar{0}}}
      retr_ty : S.Term = S.TPi{cod, S.TEq{S.shift(cod, 1, 0), S.TApp{S.shift(fn1, 1, 0), S.TApp{S.shift(fn2, 1, 0), S.TVar{0}}}, S.TVar{0}}}
      CMRun{CSCheck{ctx, fn1, S.TPi{dom, S.shift(cod, 1, 0)}},
        Con{CKSeq{CSCheck{ctx, fn2, S.TPi{cod, S.shift(dom, 1, 0)}}},
          Con{CKSeq{CSCheck{ctx, sv, sect_ty}},
            Con{CKSeq{CSCheck{ctx, r, retr_ty}}, ks}}}}
    case _: CMErr{"ua expected Eq(Univ, A, B)"}
def c_refl_err(+names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, wty: S.Term, +a: S.Term, +b: S.Term) -> CMach:
  match wty:
    case S.TEq{S.TUniv{}, _, _}:
      va = S.pp_term(names, nf(200n, defs, S.THCast{a, S.TBoolV{True{}}}))
      vb = S.pp_term(names, nf(200n, defs, S.THCast{b, S.TBoolV{True{}}}))
      CMErr{String.concat(Con{"Axiom-K rejected: distinct universe paths (",
              Con{S.pp_term(names, a), Con{" != ", Con{S.pp_term(names, b),
              Con{"; hcast(_, True) witnesses ", Con{va, Con{" != ", Con{vb, Con{")", Nil{}}}}}}}}}})}
    case _:
      CMErr{String.concat(Con{"refl mismatch: ", Con{S.pp_term(names, nf(200n, defs, a)),
              Con{" != ", Con{S.pp_term(names, nf(200n, defs, b)), Nil{}}}}})}
def c_refl_cmp(ok: Bool, names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, ty: S.Term, a: S.Term, b: S.Term, exp: S.Term, ks: List<&2, CK>) -> CMach:
  match ok:
    case True{}: CMRun{CSRet{exp}, ks}
    case False{}: c_refl_err(names, defs, whnf(defs, ty), a, b)
def c_refl_whnf(names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, exp: S.Term, wexp: S.Term, ks: List<&2, CK>) -> CMach:
  match wexp:
    case S.TUnit{}: CMRun{CSRet{exp}, ks}
    case S.TEq{ty, +a, +b}: c_refl_cmp(conv(defs, a, b), names, defs, ty, a, b, exp, ks)
    case _: CMErr{"refl expected Eq or Unit type"}
def c_chk_refl(names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, +exp: S.Term, ks: List<&2, CK>) -> CMach:
  match exp:
    case S.TEq{ty, +a, +b}: c_refl_cmp(conv(defs, a, b), names, defs, ty, a, b, exp, ks)
    case _: c_refl_whnf(names, defs, exp, whnf(defs, exp), ks)
def refine_bool(c: S.Term, bval: Bool, exp: S.Term) -> S.Term:
  match c:
    case S.TVar{k}: S.subst_keep(exp, k, S.TBoolV{bval})
    case _: exp
def refine_nat_z(s: S.Term, exp: S.Term) -> S.Term:
  match s:
    case S.TVar{k}: S.subst_keep(exp, k, S.TZ{})
    case _: exp
def refine_nat_s(s: S.Term, exp: S.Term) -> S.Term:
  match s:
    case S.TVar{k}: S.subst_keep(S.shift(exp, 1, 0), U32.add(k, 1), S.TS{S.TVar{0}})
    case _: S.shift(exp, 1, 0)
def c_step_check(names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, +ctx: List<&2, S.Term>, t: S.Term, +exp: S.Term, ks: List<&2, CK>) -> CMach:
  match t:
    case S.TLam{_, b}: c_chk_lam(ctx, b, whnf(defs, exp), ks)
    case S.TNil{}: c_chk_nil(exp, whnf(defs, exp), ks)
    case S.TCons{h, tl}: c_chk_cons(ctx, h, tl, whnf(defs, exp), ks)
    case S.TPair{a, b}: c_chk_pair(ctx, a, b, whnf(defs, exp), ks)
    case S.TAbsurd{e}: CMRun{CSCheck{ctx, e, S.TEmpty{}}, Con{CKRet{exp}, ks}}
    case S.TIf{+c, th, el}:
      CMRun{CSCheck{ctx, c, S.TBool{}},
        Con{CKSeq{CSCheck{ctx, th, refine_bool(c, True{}, exp)}},
          Con{CKSeq{CSCheck{ctx, el, refine_bool(c, False{}, exp)}}, ks}}}
    case S.TNatMat{+s, z, sc}:
      CMRun{CSCheck{ctx, s, S.TNat{}},
        Con{CKSeq{CSCheck{ctx, z, refine_nat_z(s, exp)}},
          Con{CKSeq{CSCheck{Con{S.TNat{}, ctx}, sc, refine_nat_s(s, exp)}}, ks}}}
    case S.TListMat{s, n, cl}: CMRun{CSInfer{ctx, s}, Con{CKListMatChk{ctx, n, cl, exp}, ks}}
    case S.TLet{Some{+ty}, v, b}:
      CMRun{CSCheck{ctx, ty, S.TUniv{}},
        Con{CKSeq{CSCheck{ctx, v, ty}},
          Con{CKSeq{CSCheck{Con{ty, ctx}, b, S.shift(exp, 1, 0)}}, ks}}}
    case S.TLet{None{}, v, b}: CMRun{CSInfer{ctx, v}, Con{CKLetChk{ctx, b, exp}, ks}}
    case S.TRefl{}: c_chk_refl(names, defs, exp, ks)
    case S.TFunExt{h}: c_chk_funext(ctx, h, whnf(defs, exp), ks)
    case S.TUa{fn1, fn2, sv, r}: c_chk_ua(ctx, fn1, fn2, sv, r, whnf(defs, exp), ks)
    case other: CMRun{CSInfer{ctx, other}, Con{CKFit{exp}, ks}}
def c_fit_res(ok: Bool, +names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, got: S.Term, +exp: S.Term, ks: List<&2, CK>) -> CMach:
  match ok:
    case True{}: CMRun{CSRet{exp}, ks}
    case False{}:
      CMErr{String.concat(Con{"type mismatch: expected ",
              Con{S.pp_term(names, whnf(defs, exp)),
              Con{", got ", Con{S.pp_term(names, whnf(defs, got)), Nil{}}}}})}
def c_ret_app(ctx: List<&2, S.Term>, +x: S.Term, wfn: S.Term, ks: List<&2, CK>) -> CMach:
  match wfn:
    case S.TPi{dom, cod}: CMRun{CSCheck{ctx, x, dom}, Con{CKRet{S.inst1(cod, x)}, ks}}
    case _: CMErr{"application head does not have function type"}
def c_ret_fst(wp: S.Term, ks: List<&2, CK>) -> CMach:
  match wp:
    case S.TSig{a, _}: CMRun{CSRet{a}, ks}
    case _: CMErr{"fst expected Sigma type"}
def c_ret_snd(p: S.Term, wp: S.Term, ks: List<&2, CK>) -> CMach:
  match wp:
    case S.TSig{_, b}: CMRun{CSRet{S.inst1(b, S.TFst{p})}, ks}
    case _: CMErr{"snd expected Sigma type"}
def c_ret_lmat_inf(+ctx: List<&2, S.Term>, n: S.Term, cl: S.Term, ws: S.Term, ks: List<&2, CK>) -> CMach:
  match ws:
    case S.TList{el_ty}: CMRun{CSInfer{ctx, n}, Con{CKListMatN{ctx, el_ty, cl}, ks}}
    case _: CMErr{"list match scrutinee does not have List type"}
def c_ret_lmat_chk(+ctx: List<&2, S.Term>, n: S.Term, cl: S.Term, +exp: S.Term, ws: S.Term, ks: List<&2, CK>) -> CMach:
  match ws:
    case S.TList{+el_ty}:
      CMRun{CSCheck{ctx, n, exp}, Con{CKSeq{CSCheck{Con{S.TList{el_ty}, Con{el_ty, ctx}}, cl, S.shift(exp, 2, 0)}}, ks}}
    case _: CMErr{"list match scrutinee does not have List type"}
def c_ret_sym_w(wp: S.Term, ks: List<&2, CK>) -> CMach:
  match wp:
    case S.TEq{ty, a, b}: CMRun{CSRet{S.TEq{ty, b, a}}, ks}
    case _: CMErr{"sym expected an Eq type"}
def c_ret_sym(defs: List<&2, S.Def>, pt: S.Term, ks: List<&2, CK>) -> CMach:
  match pt:
    case S.TEq{ty, a, b}: CMRun{CSRet{S.TEq{ty, b, a}}, ks}
    case other: c_ret_sym_w(whnf(defs, other), ks)
def c_trans_ok(ok: Bool, ty: S.Term, a: S.Term, c: S.Term, ks: List<&2, CK>) -> CMach:
  match ok:
    case True{}: CMRun{CSRet{S.TEq{ty, a, c}}, ks}
    case False{}: CMErr{"trans endpoint or type mismatch"}
def c_ret_trans(+defs: List<&2, S.Def>, pt: S.Term, qt: S.Term, ks: List<&2, CK>) -> CMach:
  match pt:
    case S.TEq{+ty1, a, b1}:
      match qt:
        case S.TEq{ty2, b2, c}: c_trans_ok(Bool.and(conv(defs, ty1, ty2), conv(defs, b1, b2)), ty1, a, c, ks)
        case _: CMErr{"trans second arg expected Eq type"}
    case _: CMErr{"trans first arg expected Eq type"}
def c_ret_hcast(ctx: List<&2, S.Term>, x: S.Term, wp: S.Term, ks: List<&2, CK>) -> CMach:
  match wp:
    case S.TEq{S.TUniv{}, dom, cod}: CMRun{CSCheck{ctx, x, dom}, Con{CKRet{cod}, ks}}
    case _: CMErr{"hcast expected path in Eq(Univ, A, B)"}
def c_ret_ap1(ctx: List<&2, S.Term>, fn_t: S.Term, p: S.Term, wfn: S.Term, ks: List<&2, CK>) -> CMach:
  match wfn:
    case S.TPi{dom, cod}: CMRun{CSInfer{ctx, p}, Con{CKAp2{fn_t, dom, cod}, ks}}
    case _: CMErr{"ap expected function"}
def c_ap_ok(ok: Bool, res: S.Term, ks: List<&2, CK>) -> CMach:
  match ok:
    case True{}: CMRun{CSRet{res}, ks}
    case False{}: CMErr{"ap domain mismatch"}
def c_ret_ap2(defs: List<&2, S.Def>, +fn_t: S.Term, dom: S.Term, cod: S.Term, pt: S.Term, ks: List<&2, CK>) -> CMach:
  match pt:
    case S.TEq{ty, +a, b}: c_ap_ok(conv(defs, dom, ty), S.TEq{S.inst1(cod, a), S.TApp{fn_t, a}, S.TApp{fn_t, b}}, ks)
    case _: CMErr{"ap expected Eq proof"}
def c_step_ret(names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, +got: S.Term, k: CK, ks: List<&2, CK>) -> CMach:
  match k:
    case CKSeq{st}: CMRun{st, ks}
    case CKRet{ty}: CMRun{CSRet{ty}, ks}
    case CKFit{+exp}: c_fit_res(conv(defs, got, exp), names, defs, got, exp, ks)
    case CKCons{ctx, tl}: CMRun{CSCheck{ctx, tl, S.TList{got}}, Con{CKRet{S.TList{got}}, ks}}
    case CKLamInf{dom}: CMRun{CSRet{S.TPi{dom, got}}, ks}
    case CKApp{ctx, x}: c_ret_app(ctx, x, whnf(defs, got), ks)
    case CKPairA{ctx, b}: CMRun{CSInfer{ctx, b}, Con{CKPairB{got}, ks}}
    case CKPairB{ta}: CMRun{CSRet{S.TSig{ta, S.shift(got, 1, 0)}}, ks}
    case CKFst{}: c_ret_fst(whnf(defs, got), ks)
    case CKSnd{p}: c_ret_snd(p, whnf(defs, got), ks)
    case CKIfInf{ctx, el}: CMRun{CSCheck{ctx, el, got}, Con{CKRet{got}, ks}}
    case CKNatMatInf{ctx, sc}: CMRun{CSCheck{Con{S.TNat{}, ctx}, sc, S.shift(got, 1, 0)}, Con{CKRet{got}, ks}}
    case CKListMatInf{ctx, n, cl}: c_ret_lmat_inf(ctx, n, cl, whnf(defs, got), ks)
    case CKListMatN{ctx, +el_ty, cl}: CMRun{CSCheck{Con{S.TList{el_ty}, Con{el_ty, ctx}}, cl, S.shift(got, 2, 0)}, Con{CKRet{got}, ks}}
    case CKListMatChk{ctx, n, cl, exp}: c_ret_lmat_chk(ctx, n, cl, exp, whnf(defs, got), ks)
    case CKLetInf{ctx, b}: CMRun{CSInfer{Con{got, ctx}, b}, Con{CKLetRet{}, ks}}
    case CKLetRet{}: CMRun{CSRet{S.inst1(got, S.TUnitV{})}, ks}
    case CKLetChk{ctx, b, exp}: CMRun{CSCheck{Con{got, ctx}, b, S.shift(exp, 1, 0)}, ks}
    case CKSym{}: c_ret_sym(defs, got, ks)
    case CKTrans1{ctx, q}: CMRun{CSInfer{ctx, q}, Con{CKTrans2{got}, ks}}
    case CKTrans2{pt}: c_ret_trans(defs, pt, got, ks)
    case CKHCast{ctx, x}: c_ret_hcast(ctx, x, whnf(defs, got), ks)
    case CKAp1{ctx, fn_t, p}: c_ret_ap1(ctx, fn_t, p, whnf(defs, got), ks)
    case CKAp2{fn_t, dom, cod}: c_ret_ap2(defs, fn_t, dom, cod, got, ks)
def chk_loop(fuel: Nat, +names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, m: CMach) -> Maybe<&2, String>:
  match fuel:
    case 0n: Some{"typechecker fuel exhausted"}
    case 1n+f:
      match m:
        case CMErr{msg}: Some{msg}
        case CMRun{CSRet{_}, Nil{}}: None{}
        case CMRun{CSRet{got}, Con{k, ks}}: chk_loop(f, names, defs, c_step_ret(names, defs, got, k, ks))
        case CMRun{CSInfer{ctx, t}, ks}: chk_loop(f, names, defs, c_step_infer(names, defs, ctx, t, ks))
        case CMRun{CSCheck{ctx, t, exp}, ks}: chk_loop(f, names, defs, c_step_check(names, defs, ctx, t, exp, ks))
def chk_def_after(res: Maybe<&2, String>, names: List<&2, S.NameEnt>, id: U32, next: Maybe<&2, String>) -> Maybe<&2, String>:
  match res:
    case Some{m}: Some{String.concat(Con{"in '", Con{S.name_of(names, id), Con{"': ", Con{m, Nil{}}}}})}
    case None{}: next
def check_hott_defs(ds: List<&2, S.Def>, +names: List<&2, S.NameEnt>, +all_defs: List<&2, S.Def>) -> Maybe<&2, String>:
  match ds:
    case Nil{}: None{}
    case Con{S.Def{+id, _, +ty, body}, rest}:
      st : CMach = CMRun{CSCheck{Nil{}, ty, S.TUniv{}}, Con{CKSeq{CSCheck{Nil{}, body, ty}}, Nil{}}}
      chk_def_after(chk_loop(50000n, names, all_defs, st), names, id, check_hott_defs(rest, names, all_defs))
def chk_eval_after(res: Maybe<&2, String>, next: Maybe<&2, String>) -> Maybe<&2, String>:
  match res:
    case Some{m}: Some{String.append("in eval: ", m)}
    case None{}: next
def check_hott_evals(es: List<&2, S.Term>, +names: List<&2, S.NameEnt>, +all_defs: List<&2, S.Def>) -> Maybe<&2, String>:
  match es:
    case Nil{}: None{}
    case Con{e, rest}:
      st : CMach = CMRun{CSInfer{Nil{}, e}, Nil{}}
      chk_eval_after(chk_loop(50000n, names, all_defs, st), check_hott_evals(rest, names, all_defs))
def comb_hott(r1: Maybe<&2, String>, r2: Maybe<&2, String>) -> Maybe<&2, String>:
  match r1:
    case Some{m}: Some{m}
    case None{}: r2
def check_hott_prog(p: S.Prog) -> Maybe<&2, String>:
  match p:
    case S.Prog{+defs, evals, +names}: comb_hott(check_hott_defs(defs, names, defs), check_hott_evals(evals, names, defs))
