# BendCore Size-Change Termination (Lee-Jones-Ben-Amram 2001) in Pure Bend 2
# Exact 1-to-1 mirror of foundations/BendCore/Termination/SCT.lean + LexGuard.lean.
# Supports arbitrary mutual recursion, non-left-to-right descent (#770), and arg permutations.
import Base
import ./BttSyntax.bend as S

# ---- Size-Change Graph Algebra ----

type Rel is Data:
  REq{}
  RLt{}

def rel_eq(a: Rel, b: Rel) -> Bool:
  match a:
    case REq{}:
      match b:
        case REq{}:
          True{}
        case RLt{}:
          False{}
    case RLt{}:
      match b:
        case REq{}:
          False{}
        case RLt{}:
          True{}

def rel_comp(a: Rel, b: Rel) -> Rel:
  match a:
    case REq{}:
      b
    case RLt{}:
      RLt{}

def rel_join(a: Rel, b: Rel) -> Rel:
  match a:
    case REq{}:
      b
    case RLt{}:
      RLt{}

type Arc is Data:
  Arc{src: U32, rel: Rel, dst: U32}

type Edge is Data:
  Edge{src: U32, dst: U32, arcs: List<&2, Arc>}

def arc_eq(a: Arc, b: Arc) -> Bool:
  match a:
    case Arc{s1, r1, d1}:
      match b:
        case Arc{s2, r2, d2}:
          Bool.and(U32.is_eq(s1, s2), Bool.and(rel_eq(r1, r2), U32.is_eq(d1, d2)))

def arcs_eq(xs: List<&2, Arc>, ys: List<&2, Arc>) -> Bool:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          True{}
        case Con{_, _}:
          False{}
    case Con{a, rs}:
      match ys:
        case Nil{}:
          False{}
        case Con{b, qs}:
          Bool.and(arc_eq(a, b), arcs_eq(rs, qs))

def edge_eq(e1: Edge, e2: Edge) -> Bool:
  match e1:
    case Edge{s1, d1, a1}:
      match e2:
        case Edge{s2, d2, a2}:
          Bool.and(U32.is_eq(s1, s2), Bool.and(U32.is_eq(d1, d2), arcs_eq(a1, a2)))

def arc_lt_key(+s1: U32, +d1: U32, +s2: U32, +d2: U32) -> Bool:
  Bool.or(U32.is_lt(s1, s2), Bool.and(U32.is_eq(s1, s2), U32.is_lt(d1, d2)))

def pick_arcs(c: Bool, x: List<&2, Arc>, y: List<&2, Arc>) -> List<&2, Arc>:
  match c:
    case True{}:
      x
    case False{}:
      y

def insert_arc_go(bs: List<&2, Arc>, +a: Arc) -> List<&2, Arc>:
  match bs:
    case Nil{}:
      Con{a, Nil{}}
    case Con{Arc{+s2, +r2, +d2}, +rest}:
      match a:
        case Arc{+s1, +r1, +d1}:
          same = Bool.and(U32.is_eq(s1, s2), U32.is_eq(d1, d2))
          lt = arc_lt_key(s1, d1, s2, d2)
          pick_arcs(same,
            Con{Arc{s1, rel_join(r1, r2), d1}, rest},
            pick_arcs(lt,
              Con{Arc{s1, r1, d1}, Con{Arc{s2, r2, d2}, rest}},
              Con{Arc{s2, r2, d2}, insert_arc_go(rest, Arc{s1, r1, d1})}))

def norm_arcs(xs: List<&2, Arc>) -> List<&2, Arc>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      insert_arc_go(norm_arcs(rest), a)

def edge_norm(e: Edge) -> Edge:
  match e:
    case Edge{s, d, arcs}:
      Edge{s, d, norm_arcs(arcs)}

def append_arcs(xs: List<&2, Arc>, ys: List<&2, Arc>) -> List<&2, Arc>:
  match xs:
    case Nil{}:
      ys
    case Con{a, rest}:
      Con{a, append_arcs(rest, ys)}

def comp_one_arc(bs: List<&2, Arc>, +s1: U32, +r1: Rel, +d1: U32) -> List<&2, Arc>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Arc{+s2, +r2, +d2}, rest}:
      +tail = comp_one_arc(rest, s1, r1, d1)
      pick_arcs(U32.is_eq(d1, s2), Con{Arc{s1, rel_comp(r1, r2), d2}, tail}, tail)

def comp_arcs(xs: List<&2, Arc>, +ys: List<&2, Arc>) -> List<&2, Arc>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Arc{s1, r1, d1}, rest}:
      append_arcs(comp_one_arc(ys, s1, r1, d1), comp_arcs(rest, ys))

def edge_comp_if(ok: Bool, s1: U32, d2: U32, a1: List<&2, Arc>, a2: List<&2, Arc>) -> Maybe<&2, Edge>:
  match ok:
    case True{}:
      Some{Edge{s1, d2, norm_arcs(comp_arcs(a1, a2))}}
    case False{}:
      None{}

def edge_comp(e1: Edge, e2: Edge) -> Maybe<&2, Edge>:
  match e1:
    case Edge{s1, d1, a1}:
      match e2:
        case Edge{s2, d2, a2}:
          edge_comp_if(U32.is_eq(d1, s2), s1, d2, a1, a2)

def maybe_edge_eq(m: Maybe<&2, Edge>, e: Edge) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{e2}:
      edge_eq(e2, e)

def edge_is_idem(+e: Edge) -> Bool:
  Edge{s, d, _} = e
  Bool.and(U32.is_eq(s, d), maybe_edge_eq(edge_comp(e, e), e))

def arcs_has_strict_loop(xs: List<&2, Arc>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Arc{s, r, d}, rest}:
      Bool.or(Bool.and(U32.is_eq(s, d), rel_eq(r, RLt{})), arcs_has_strict_loop(rest))

def edge_has_strict_loop(e: Edge) -> Bool:
  match e:
    case Edge{_, _, arcs}:
      arcs_has_strict_loop(arcs)

def edges_has_go(es: List<&2, Edge>, found: Bool, +e: Edge) -> Bool:
  match es:
    case Nil{}:
      found
    case Con{x, rest}:
      match found:
        case True{}:
          True{}
        case False{}:
          edges_has_go(rest, edge_eq(x, e), e)

def edges_has(es: List<&2, Edge>, e: Edge) -> Bool:
  edges_has_go(es, False{}, e)

def pick_edges(c: Bool, x: List<&2, Edge>, y: List<&2, Edge>) -> List<&2, Edge>:
  match c:
    case True{}:
      x
    case False{}:
      y

def dedup_edges(es: List<&2, Edge>) -> List<&2, Edge>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+e, rest}:
      +r = dedup_edges(rest)
      pick_edges(edges_has(r, e), r, Con{e, r})

def norm_edges(es: List<&2, Edge>) -> List<&2, Edge>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Con{edge_norm(e), norm_edges(rest)}

def append_edges(xs: List<&2, Edge>, ys: List<&2, Edge>) -> List<&2, Edge>:
  match xs:
    case Nil{}:
      ys
    case Con{e, rest}:
      Con{e, append_edges(rest, ys)}

type ClStep is Data:
  ClStep{es: List<&2, Edge>, changed: Bool}

def cl_add_if(has: Bool, e: Edge, acc: List<&2, Edge>, ch: Bool) -> ClStep:
  match has:
    case True{}:
      ClStep{acc, ch}
    case False{}:
      ClStep{Con{e, acc}, True{}}

def cl_add_opt(m: Maybe<&2, Edge>, +acc: List<&2, Edge>, ch: Bool) -> ClStep:
  match m:
    case None{}:
      ClStep{acc, ch}
    case Some{+e3}:
      cl_add_if(edges_has(acc, e3), e3, acc, ch)

def cl_inner(ys: List<&2, Edge>, +e1: Edge, st: ClStep) -> ClStep:
  match ys:
    case Nil{}:
      st
    case Con{e2, rest}:
      ClStep{acc, ch} = st
      cl_inner(rest, e1, cl_add_opt(edge_comp(e1, e2), acc, ch))

def cl_outer(xs: List<&2, Edge>, +all: List<&2, Edge>, st: ClStep) -> ClStep:
  match xs:
    case Nil{}:
      st
    case Con{e1, rest}:
      cl_outer(rest, all, cl_inner(all, e1, st))

def closure_go(fuel: Nat, st: ClStep) -> List<&2, Edge>:
  match fuel:
    case 0n:
      ClStep{es, _} = st
      es
    case 1n+f:
      match st:
        case ClStep{es, False{}}:
          es
        case ClStep{+es, True{}}:
          closure_go(f, cl_outer(es, es, ClStep{es, False{}}))

def all_in(sub: List<&2, Edge>, +sup: List<&2, Edge>) -> Bool:
  match sub:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Bool.and(edges_has(sup, e), all_in(rest, sup))

def comp_in_cl(m: Maybe<&2, Edge>, cl: List<&2, Edge>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{e3}:
      edges_has(cl, e3)

def closed_inner(ys: List<&2, Edge>, +e1: Edge, +cl: List<&2, Edge>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{e2, rest}:
      Bool.and(comp_in_cl(edge_comp(e1, e2), cl), closed_inner(rest, e1, cl))

def closed_outer(xs: List<&2, Edge>, +cl: List<&2, Edge>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{e1, rest}:
      Bool.and(closed_inner(cl, e1, cl), closed_outer(rest, cl))

def is_closed(base: List<&2, Edge>, +cl: List<&2, Edge>) -> Bool:
  Bool.and(all_in(base, cl), closed_outer(cl, cl))

def all_idem_safe(cl: List<&2, Edge>) -> Bool:
  match cl:
    case Nil{}:
      True{}
    case Con{+e, rest}:
      Bool.and(Bool.or(Bool.not(edge_is_idem(e)), edge_has_strict_loop(e)), all_idem_safe(rest))

def prune_step_comb(keep: Bool, e: Edge, r: ClStep) -> ClStep:
  match keep:
    case True{}:
      match r:
        case ClStep{es, ch}:
          ClStep{Con{e, es}, ch}
    case False{}:
      match r:
        case ClStep{es, _}:
          ClStep{es, True{}}

def edges_has_in_go(es: List<&2, Edge>, found: Bool, +v: U32) -> Bool:
  match es:
    case Nil{}:
      found
    case Con{Edge{_, dst, _}, rest}:
      match found:
        case True{}:
          True{}
        case False{}:
          edges_has_in_go(rest, U32.is_eq(dst, v), v)

def edges_has_in(es: List<&2, Edge>, v: U32) -> Bool:
  edges_has_in_go(es, False{}, v)

def edges_has_out_go(es: List<&2, Edge>, found: Bool, +v: U32) -> Bool:
  match es:
    case Nil{}:
      found
    case Con{Edge{src, _, _}, rest}:
      match found:
        case True{}:
          True{}
        case False{}:
          edges_has_out_go(rest, U32.is_eq(src, v), v)

def edges_has_out(es: List<&2, Edge>, v: U32) -> Bool:
  edges_has_out_go(es, False{}, v)

def prune_step(es: List<&2, Edge>, +all: List<&2, Edge>) -> ClStep:
  match es:
    case Nil{}:
      ClStep{Nil{}, False{}}
    case Con{Edge{+s, +d, a}, rest}:
      +keep = Bool.and(edges_has_in(all, s), edges_has_out(all, d))
      prune_step_comb(keep, Edge{s, d, a}, prune_step(rest, all))

def prune_go(fuel: Nat, st: ClStep) -> List<&2, Edge>:
  match fuel:
    case 0n:
      match st:
        case ClStep{es, _}:
          es
    case 1n+f:
      match st:
        case ClStep{es, False{}}:
          es
        case ClStep{+es, True{}}:
          prune_go(f, prune_step(es, es))

def check_edges(base: List<&2, Edge>) -> Bool:
  +nb0 = dedup_edges(norm_edges(base))
  +nb = prune_go(512n, ClStep{nb0, True{}})
  +cl = closure_go(10000n, ClStep{nb, True{}})
  Bool.and(is_closed(nb, cl), all_idem_safe(cl))

# ---- Affine Live & Case-Tree Checks ----

def is_some_u32(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def affine_go(t: S.Term, +is_tree: Bool, +bk: S.Book) -> Bool:
  match t:
    case S.TRef{k}:
      is_some_u32(S.book_index(bk, k))
    case S.TAnn{x, _}:
      affine_go(x, False{}, bk)
    case S.TLet{q, v, +f}:
      match q:
        case S.Q0{}:
          Bool.and(U32.is_eq(S.term_uses(f, 0), 0), affine_go(f, False{}, bk))
        case S.Q1{}:
          Bool.and(U32.is_le(S.term_uses(f, 0), 1), Bool.and(affine_go(v, False{}, bk), affine_go(f, False{}, bk)))
        case S.Q2{}:
          Bool.and(affine_go(v, False{}, bk), affine_go(f, False{}, bk))
    case S.TLam{q, +f}:
      Bool.and(S.q_allows(q, S.term_uses(f, 0)), affine_go(f, is_tree, bk))
    case S.TApp{q, +f, x}:
      match q:
        case S.Q0{}:
          match x:
            case S.TVar{_}:
              match is_tree:
                case True{}:
                  affine_go(f, S.term_head_takes(f), bk)
                case False{}:
                  affine_go(f, False{}, bk)
            case _:
              affine_go(f, False{}, bk)
        case _:
          match x:
            case S.TVar{_}:
              match is_tree:
                case True{}:
                  affine_go(f, S.term_head_takes(f), bk)
                case False{}:
                  affine_go(f, False{}, bk)
            case x2:
              Bool.and(affine_go(f, False{}, bk), affine_go(x2, False{}, bk))
    case S.TTup{q, a, b}:
      match q:
        case S.Q0{}:
          affine_go(b, False{}, bk)
        case _:
          Bool.and(affine_go(a, False{}, bk), affine_go(b, False{}, bk))
    case S.TPrj{h}:
      affine_go(h, is_tree, bk)
    case S.TMat{_, h, m}:
      Bool.and(affine_go(h, is_tree, bk), affine_go(m, is_tree, bk))
    case S.TEfq{}:
      True{}
    case S.TRwt{e, _, f}:
      Bool.and(affine_go(e, False{}, bk), affine_go(f, False{}, bk))
    case S.TMin{a, b}:
      Bool.and(affine_go(a, False{}, bk), affine_go(b, False{}, bk))
    case _:
      True{}

def affine_tree(t: S.Term, bk: S.Book) -> Bool:
  affine_go(t, True{}, bk)

def term_size(t: S.Term) -> U32:
  match t:
    case S.TAnn{x, _}:
      U32.add(term_size(x), 1)
    case S.TLet{q, v, f}:
      match q:
        case S.Q0{}:
          U32.add(term_size(f), 1)
        case _:
          U32.add(term_size(v), U32.add(term_size(f), 1))
    case S.TLam{_, f}:
      U32.add(term_size(f), 1)
    case S.TApp{q, f, x}:
      match q:
        case S.Q0{}:
          U32.add(term_size(f), 1)
        case _:
          U32.add(term_size(f), U32.add(term_size(x), 1))
    case S.TTup{q, a, b}:
      match q:
        case S.Q0{}:
          U32.add(term_size(b), 1)
        case _:
          U32.add(term_size(a), U32.add(term_size(b), 1))
    case S.TPrj{h}:
      U32.add(term_size(h), 1)
    case S.TMat{_, h, m}:
      U32.add(term_size(h), U32.add(term_size(m), 1))
    case S.TRwt{e, _, f}:
      U32.add(term_size(e), U32.add(term_size(f), 1))
    case _:
      1

# ---- Guard, Pat, and CEK Pat.cmp (exact mirror of LexGuard.lean) ----

type TagVal is Data:
  TagVal{col: U32, path: List<&2, Bool>}

type Hit is Data:
  Hit{col: U32, path: List<&2, Bool>, lab: U32}

type Guard is Data:
  Guard{bk: S.Book, self: U32, cols: List<&2, Bool>, tags: List<&2, Maybe<&2, TagVal>>, hits: List<&2, Hit>}

type Pat is Data:
  PHole{}
  PPair{a: Pat, b: Pat}

type Ord is Data:
  OLt{}
  OEq{}
  OGt{}

def ord_then(a: Ord, b: Ord) -> Ord:
  match a:
    case OLt{}:
      OLt{}
    case OEq{}:
      b
    case OGt{}:
      OGt{}

def ord_is_gt(o: Ord) -> Bool:
  match o:
    case OGt{}:
      True{}
    case _:
      False{}

def bool_eq(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

def path_eq(xs: List<&2, Bool>, ys: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          True{}
        case Con{_, _}:
          False{}
    case Con{a, rs}:
      match ys:
        case Nil{}:
          False{}
        case Con{b, qs}:
          Bool.and(bool_eq(a, b), path_eq(rs, qs))

def rev_path_acc(xs: List<&2, Bool>, acc: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      acc
    case Con{b, rest}:
      rev_path_acc(rest, Con{b, acc})

def pat_ins(pi: List<&2, Bool>, p: Pat) -> Pat:
  match pi:
    case Nil{}:
      p
    case Con{b, rest}:
      match b:
        case True{}:
          match p:
            case PHole{}:
              PPair{PHole{}, pat_ins(rest, PHole{})}
            case PPair{x, y}:
              PPair{x, pat_ins(rest, y)}
        case False{}:
          match p:
            case PHole{}:
              PPair{pat_ins(rest, PHole{}), PHole{}}
            case PPair{x, y}:
              PPair{pat_ins(rest, x), y}

def pick_pat(c: Bool, a: Pat, b: Pat) -> Pat:
  match c:
    case True{}:
      a
    case False{}:
      b

def pat_fold_tags(tags: List<&2, Maybe<&2, TagVal>>, +j: U32, p: Pat) -> Pat:
  match tags:
    case Nil{}:
      p
    case Con{None{}, rest}:
      pat_fold_tags(rest, j, p)
    case Con{Some{TagVal{c, pi}}, rest}:
      +p2 = p
      pat_fold_tags(rest, j, pick_pat(U32.is_eq(c, j), pat_ins(rev_path_acc(pi, Nil{}), p2), p2))

def pat_fold_hits(hits: List<&2, Hit>, +j: U32, p: Pat) -> Pat:
  match hits:
    case Nil{}:
      p
    case Con{Hit{c, pi, _}, rest}:
      +p2 = p
      pat_fold_hits(rest, j, pick_pat(U32.is_eq(c, j), pat_ins(rev_path_acc(pi, Nil{}), p2), p2))

def guard_pat(g: Guard, +j: U32) -> Pat:
  match g:
    case Guard{_, _, _, tags, hits}:
      pat_fold_hits(hits, j, pat_fold_tags(tags, j, PHole{}))

def tags_get_nat(tags: List<&2, Maybe<&2, TagVal>>, i: Nat) -> Maybe<&2, TagVal>:
  match tags:
    case Nil{}:
      None{}
    case Con{t, rest}:
      match i:
        case 0n:
          t
        case 1n+p:
          tags_get_nat(rest, p)

def tag_matches(m: Maybe<&2, TagVal>, j: U32, pi: List<&2, Bool>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{TagVal{c, p}}:
      Bool.and(U32.is_eq(c, j), path_eq(p, pi))

def hits_has(hits: List<&2, Hit>, +j: U32, +pi: List<&2, Bool>, +k: U32) -> Bool:
  match hits:
    case Nil{}:
      False{}
    case Con{Hit{c, p, lab}, rest}:
      Bool.or(Bool.and(U32.is_eq(c, j), Bool.and(path_eq(p, pi), U32.is_eq(lab, k))), hits_has(rest, j, pi, k))

def guard_at(g: Guard, j: U32, pi: List<&2, Bool>, t: S.Term) -> Bool:
  match g:
    case Guard{_, _, _, tags, hits}:
      match t:
        case S.TVar{v}:
          tag_matches(tags_get_nat(tags, U32.to_nat(v)), j, pi)
        case S.TLab{k}:
          hits_has(hits, j, pi, k)
        case _:
          False{}

def pat_size(p: Pat) -> Nat:
  match p:
    case PHole{}:
      1n
    case PPair{a, b}:
      1n+Nat.add(pat_size(a), pat_size(b))

# Unified CEK machine for Pat.cmp / Pat.fields / Pat.visit (exact mirror of LexGuard.lean)

type ExcOrd is Data:
  EOk{o: Ord}
  EErr{bad: List<&2, Bool>}

type PatVal is Data:
  PVOrd{o: Ord}
  PVExc{e: ExcOrd}
  PVBool{b: Bool}

type PatState is Data:
  PSCmp{p: Pat, pi: List<&2, Bool>, x: S.Term}
  PSFields{p: Pat, pi: List<&2, Bool>, x: S.Term}
  PSVisit{bad: List<&2, Bool>, q: Pat, rho: List<&2, Bool>, x: S.Term}
  PSRet{v: PatVal}

type PatK is Data:
  PKCmpFields{p: Pat, pi: List<&2, Bool>, x: S.Term}
  PKCmpVisit{}
  PKFieldsHead{b: Pat, pi: List<&2, Bool>, y: S.Term}
  PKFieldsTail{o: Ord}
  PKVisitCmp{bad: List<&2, Bool>, b: Pat, rho: List<&2, Bool>, x: S.Term}

type PatMach is Data:
  PMRun{st: PatState, ks: List<&2, PatK>}
  PMDone{o: Ord}

def pat_fields_dead(hit: Bool, b: Pat, pi: List<&2, Bool>, y: S.Term, ks: List<&2, PatK>) -> PatMach:
  match hit:
    case True{}:
      PMRun{PSFields{b, Con{True{}, pi}, y}, Con{PKFieldsTail{OEq{}}, ks}}
    case False{}:
      PMRun{PSRet{PVExc{EErr{Con{False{}, pi}}}}, ks}

def pat_fields_live(is_live: Bool, g: Guard, j: U32, a: Pat, b: Pat, +pi: List<&2, Bool>, hx: S.Term, hy: S.Term, ks: List<&2, PatK>) -> PatMach:
  match is_live:
    case True{}:
      PMRun{PSCmp{a, Con{False{}, pi}, hx}, Con{PKFieldsHead{b, pi, hy}, ks}}
    case False{}:
      pat_fields_dead(guard_at(g, j, Con{False{}, pi}, hx), b, pi, hy, ks)

def pat_fields_at(hit: Bool, g: Guard, j: U32, p: Pat, +pi: List<&2, Bool>, x: S.Term, ks: List<&2, PatK>) -> PatMach:
  match hit:
    case True{}:
      PMRun{PSRet{PVExc{EOk{OEq{}}}}, ks}
    case False{}:
      match p:
        case PHole{}:
          PMRun{PSRet{PVExc{EErr{pi}}}, ks}
        case PPair{a, b}:
          match x:
            case S.TTup{q, hx, hy}:
              pat_fields_live(S.q_live(q), g, j, a, b, pi, hx, hy, ks)
            case _:
              PMRun{PSRet{PVExc{EErr{pi}}}, ks}

def pat_visit_if(skip: Bool, bad: List<&2, Bool>, a: Pat, b: Pat, +rho: List<&2, Bool>, x: S.Term, ks: List<&2, PatK>) -> PatMach:
  match skip:
    case True{}:
      PMRun{PSVisit{bad, b, Con{True{}, rho}, x}, ks}
    case False{}:
      +x2 = x
      PMRun{PSCmp{a, Con{False{}, rho}, x2}, Con{PKVisitCmp{bad, b, rho, x2}, ks}}

def pat_cmp_err(p: Pat, pi: List<&2, Bool>, x: S.Term, bad: List<&2, Bool>, rest: List<&2, PatK>) -> PatMach:
  match p:
    case PHole{}:
      PMRun{PSRet{PVOrd{OGt{}}}, rest}
    case PPair{_, b}:
      PMRun{PSVisit{bad, b, Con{True{}, pi}, x}, Con{PKCmpVisit{}, rest}}

def pat_step_ret(ks: List<&2, PatK>, v: PatVal) -> PatMach:
  match ks:
    case Nil{}:
      match v:
        case PVOrd{o}:
          PMDone{o}
        case _:
          PMDone{OGt{}}
    case Con{k, rest}:
      match k:
        case PKCmpFields{p, pi, x}:
          match v:
            case PVExc{EOk{o}}:
              PMRun{PSRet{PVOrd{o}}, rest}
            case PVExc{EErr{bad}}:
              pat_cmp_err(p, pi, x, bad, rest)
            case _:
              PMDone{OGt{}}
        case PKCmpVisit{}:
          match v:
            case PVBool{True{}}:
              PMRun{PSRet{PVOrd{OLt{}}}, rest}
            case _:
              PMRun{PSRet{PVOrd{OGt{}}}, rest}
        case PKFieldsHead{b, pi, y}:
          match v:
            case PVOrd{OGt{}}:
              PMRun{PSRet{PVExc{EErr{Con{False{}, pi}}}}, rest}
            case PVOrd{o}:
              PMRun{PSFields{b, Con{True{}, pi}, y}, Con{PKFieldsTail{o}, rest}}
            case _:
              PMDone{OGt{}}
        case PKFieldsTail{o}:
          match v:
            case PVExc{EOk{o2}}:
              PMRun{PSRet{PVExc{EOk{ord_then(o, o2)}}}, rest}
            case PVExc{EErr{bad}}:
              PMRun{PSRet{PVExc{EErr{bad}}}, rest}
            case _:
              PMDone{OGt{}}
        case PKVisitCmp{bad, b, rho, x}:
          match v:
            case PVOrd{OGt{}}:
              PMRun{PSVisit{bad, b, Con{True{}, rho}, x}, rest}
            case _:
              PMRun{PSRet{PVBool{True{}}}, rest}

def pat_step(g: Guard, j: U32, st: PatState, ks: List<&2, PatK>) -> PatMach:
  match st:
    case PSCmp{+p, +pi, +x}:
      PMRun{PSFields{p, pi, x}, Con{PKCmpFields{p, pi, x}, ks}}
    case PSFields{p, +pi, +x}:
      +g2 = g
      +j2 = j
      pat_fields_at(guard_at(g2, j2, pi, x), g2, j2, p, pi, x, ks)
    case PSVisit{+bad, q, +rho, x}:
      match q:
        case PHole{}:
          PMRun{PSRet{PVBool{False{}}}, ks}
        case PPair{a, b}:
          pat_visit_if(path_eq(bad, Con{False{}, rho}), bad, a, b, rho, x, ks)
    case PSRet{v}:
      pat_step_ret(ks, v)

def pat_go(fuel: Nat, +g: Guard, +j: U32, mach: PatMach) -> Ord:
  match fuel:
    case 0n:
      OGt{}
    case 1n+f:
      match mach:
        case PMDone{o}:
          o
        case PMRun{st, ks}:
          pat_go(f, g, j, pat_step(g, j, st, ks))

def pat_cmp(g: Guard, j: U32, +p: Pat, x: S.Term) -> Ord:
  sz = pat_size(p)
  fuel = Nat.add(Nat.mul(sz, 16n), 64n)
  pat_go(fuel, g, j, PMRun{PSCmp{p, Nil{}, x}, Nil{}})

# ---- Edge Extraction from Case Trees ----

def cols_len(cs: List<&2, Bool>) -> U32:
  match cs:
    case Nil{}:
      0
    case Con{_, rest}:
      U32.add(1, cols_len(rest))

def cols_append_one(cs: List<&2, Bool>, l: Bool) -> List<&2, Bool>:
  match cs:
    case Nil{}:
      Con{l, Nil{}}
    case Con{c, rest}:
      Con{c, cols_append_one(rest, l)}

type NextRes is Data:
  NextRes{tag: Maybe<&2, TagVal>, g: Guard, ps: List<&2, Maybe<&2, TagVal>>}

def guard_next(ps: List<&2, Maybe<&2, TagVal>>, g: Guard, l: Bool) -> NextRes:
  match ps:
    case Con{p, rest}:
      NextRes{p, g, rest}
    case Nil{}:
      match g:
        case Guard{bk, +self, +cols, tags, hits}:
          n = cols_len(cols)
          NextRes{Some{TagVal{n, Nil{}}}, Guard{bk, self, cols_append_one(cols, l), tags, hits}, Nil{}}

def guard_bind(g: Guard, o: Maybe<&2, TagVal>) -> Guard:
  match g:
    case Guard{bk, self, cols, tags, hits}:
      Guard{bk, self, cols, Con{o, tags}, hits}

def tag_step(t: Maybe<&2, TagVal>, bit: Bool) -> Maybe<&2, TagVal>:
  match t:
    case None{}:
      None{}
    case Some{TagVal{j, pi}}:
      Some{TagVal{j, Con{bit, pi}}}

def guard_add_hit(p: Maybe<&2, TagVal>, g: Guard, k: U32) -> Guard:
  match p:
    case None{}:
      g
    case Some{TagVal{j, pi}}:
      match g:
        case Guard{bk, self, cols, tags, hits}:
          Guard{bk, self, cols, tags, Con{Hit{j, pi, k}, hits}}

def guard_tag_of(g: Guard, v: U32) -> Maybe<&2, TagVal>:
  match g:
    case Guard{_, _, _, tags, _}:
      tags_get_nat(tags, U32.to_nat(v))

def ord_to_arcs(o: Ord, a: U32, b: U32, tail: List<&2, Arc>) -> List<&2, Arc>:
  match o:
    case OLt{}:
      Con{Arc{a, RLt{}, b}, tail}
    case OEq{}:
      Con{Arc{a, REq{}, b}, tail}
    case OGt{}:
      tail

def call_arcs_arg_if(ok: Bool, g: Guard, +a: U32, pat: Pat, x: S.Term, +b: U32, tail: List<&2, Arc>) -> List<&2, Arc>:
  match ok:
    case True{}:
      ord_to_arcs(pat_cmp(g, a, pat, x), a, b, tail)
    case False{}:
      tail

def call_arcs_ys(ys: List<&2, S.Arg>, +g: Guard, +a: U32, +pat: Pat, +max_dst: U32, +b: U32) -> List<&2, Arc>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{S.Arg{q, y}, rest}:
      tail = call_arcs_ys(rest, g, a, pat, max_dst, U32.add(b, 1))
      call_arcs_arg_if(Bool.and(S.q_live(q), U32.is_lt(b, max_dst)), g, a, pat, y, b, tail)

def call_arcs_cols(cols: List<&2, Bool>, +g: Guard, +max_dst: U32, +ys: List<&2, S.Arg>, +a: U32) -> List<&2, Arc>:
  match cols:
    case Nil{}:
      Nil{}
    case Con{live, rest}:
      match live:
        case True{}:
          append_arcs(call_arcs_ys(ys, g, a, guard_pat(g, a), max_dst, 0), call_arcs_cols(rest, g, max_dst, ys, U32.add(a, 1)))
        case False{}:
          call_arcs_cols(rest, g, max_dst, ys, U32.add(a, 1))

# ---- O(1) 12-bit U32Set for linear-time O(E) acyclic-core pruning ----

type U32Set is Data:
  USEmpty{}
  USLeaf{xs: List<&2, U32>}
  USNode{l: U32Set, r: U32Set}

def us_pick(z: Bool, l: U32Set, r: U32Set) -> U32Set:
  match z:
    case True{}:
      l
    case False{}:
      r

def us_has_go(depth: Nat, s: U32Set, +k: U32, +rem: U32) -> Bool:
  match depth:
    case 0n:
      match s:
        case USLeaf{xs}:
          S.u32_list_has(xs, k)
        case _:
          False{}
    case 1n+d:
      match s:
        case USEmpty{}:
          False{}
        case USLeaf{xs}:
          S.u32_list_has(xs, k)
        case USNode{l, r}:
          us_has_go(d, us_pick(U32.is_eq(U32.and(rem, 1), 0), l, r), k, U32.shr(rem))

def us_has(s: U32Set, +k: U32) -> Bool:
  us_has_go(12n, s, k, k)

type USZip is Data:
  UZL{r: U32Set}
  UZR{l: U32Set}

def us_unzip(zs: List<&2, USZip>, s: U32Set) -> U32Set:
  match zs:
    case Nil{}:
      s
    case Con{UZL{r}, rest}:
      us_unzip(rest, USNode{s, r})
    case Con{UZR{l}, rest}:
      us_unzip(rest, USNode{l, s})

type USDown is Data:
  USDown{sub: U32Set, z: USZip}

def us_down(z: Bool, l: U32Set, r: U32Set) -> USDown:
  match z:
    case True{}:
      USDown{l, UZL{r}}
    case False{}:
      USDown{r, UZR{l}}

def us_dsub(d: USDown) -> U32Set:
  match d:
    case USDown{s, _}:
      s

def us_dz(d: USDown) -> USZip:
  match d:
    case USDown{_, z}:
      z

def us_leaf_add(has: Bool, k: U32, xs: List<&2, U32>) -> List<&2, U32>:
  match has:
    case True{}:
      xs
    case False{}:
      Con{k, xs}

def us_add_go(depth: Nat, s: U32Set, +k: U32, +rem: U32, zs: List<&2, USZip>) -> U32Set:
  match depth:
    case 0n:
      match s:
        case USLeaf{+xs}:
          us_unzip(zs, USLeaf{us_leaf_add(S.u32_list_has(xs, k), k, xs)})
        case _:
          us_unzip(zs, USLeaf{Con{k, Nil{}}})
    case 1n+d:
      match s:
        case USNode{l, r}:
          +dn = us_down(U32.is_eq(U32.and(rem, 1), 0), l, r)
          us_add_go(d, us_dsub(dn), k, U32.shr(rem), Con{us_dz(dn), zs})
        case _:
          +dn = us_down(U32.is_eq(U32.and(rem, 1), 0), USEmpty{}, USEmpty{})
          us_add_go(d, us_dsub(dn), k, U32.shr(rem), Con{us_dz(dn), zs})

def us_add(s: U32Set, +k: U32) -> U32Set:
  us_add_go(12n, s, k, k, Nil{})

type BareEdge is Data:
  BareEdge{src: U32, dst: U32}

type BarePrune is Data:
  BarePrune{es: List<&2, BareEdge>, changed: Bool}

def bare_ins_in(es: List<&2, BareEdge>, acc: U32Set) -> U32Set:
  match es:
    case Nil{}:
      acc
    case Con{BareEdge{_, d}, rest}:
      bare_ins_in(rest, us_add(acc, d))

def bare_ins_out(es: List<&2, BareEdge>, acc: U32Set) -> U32Set:
  match es:
    case Nil{}:
      acc
    case Con{BareEdge{s, _}, rest}:
      bare_ins_out(rest, us_add(acc, s))

def bare_prune_comb(keep: Bool, e: BareEdge, r: BarePrune) -> BarePrune:
  match keep:
    case True{}:
      match r:
        case BarePrune{es, ch}:
          BarePrune{Con{e, es}, ch}
    case False{}:
      match r:
        case BarePrune{es, _}:
          BarePrune{es, True{}}

def bare_prune_step(es: List<&2, BareEdge>, +ins: U32Set, +outs: U32Set) -> BarePrune:
  match es:
    case Nil{}:
      BarePrune{Nil{}, False{}}
    case Con{BareEdge{+s, +d}, rest}:
      keep = Bool.and(us_has(ins, s), us_has(outs, d))
      bare_prune_comb(keep, BareEdge{s, d}, bare_prune_step(rest, ins, outs))

def bare_prune_go(fuel: Nat, st: BarePrune) -> List<&2, BareEdge>:
  match fuel:
    case 0n:
      match st:
        case BarePrune{es, _}:
          es
    case 1n+f:
      match st:
        case BarePrune{es, False{}}:
          es
        case BarePrune{+es, True{}}:
          ins = bare_ins_in(es, USEmpty{})
          outs = bare_ins_out(es, USEmpty{})
          bare_prune_go(f, bare_prune_step(es, ins, outs))

def bare_add_ref(m: Maybe<&2, U32>, self: U32, acc: List<&2, BareEdge>) -> List<&2, BareEdge>:
  match m:
    case None{}:
      acc
    case Some{j}:
      Con{BareEdge{self, j}, acc}

# Pass 1: O(N) bare call-graph extraction (skips Q0 subterms, zero pat_cmp, zero term_size, accumulator-passing!)
def bare_refs(t: S.Term, +bk: S.Book, +self: U32, acc: List<&2, BareEdge>) -> List<&2, BareEdge>:
  match t:
    case S.TRef{k}:
      bare_add_ref(S.book_index(bk, k), self, acc)
    case S.TAnn{x, _}:
      bare_refs(x, bk, self, acc)
    case S.TLet{q, v, f}:
      match q:
        case S.Q0{}:
          bare_refs(f, bk, self, acc)
        case _:
          bare_refs(v, bk, self, bare_refs(f, bk, self, acc))
    case S.TLam{_, f}:
      bare_refs(f, bk, self, acc)
    case S.TApp{q, f, x}:
      match q:
        case S.Q0{}:
          bare_refs(f, bk, self, acc)
        case _:
          bare_refs(f, bk, self, bare_refs(x, bk, self, acc))
    case S.TTup{q, a, b}:
      match q:
        case S.Q0{}:
          bare_refs(b, bk, self, acc)
        case _:
          bare_refs(a, bk, self, bare_refs(b, bk, self, acc))
    case S.TPrj{h}:
      bare_refs(h, bk, self, acc)
    case S.TMat{_, h, m}:
      bare_refs(h, bk, self, bare_refs(m, bk, self, acc))
    case S.TRwt{e, _, f}:
      bare_refs(e, bk, self, bare_refs(f, bk, self, acc))
    case S.TMin{a, b}:
      bare_refs(a, bk, self, bare_refs(b, bk, self, acc))
    case _:
      acc

def bare_book_go(ds: List<&2, S.Def>, +bk: S.Book, +i: U32, acc: List<&2, BareEdge>) -> List<&2, BareEdge>:
  match ds:
    case Nil{}:
      acc
    case Con{S.Def{_, _, v, _}, rest}:
      bare_book_go(rest, bk, U32.add(i, 1), bare_refs(v, bk, i, acc))

def cyclic_nodes_of(+bk: S.Book) -> U32Set:
  all_e = bare_book_go(S.book_defs(bk), bk, 0, Nil{})
  cyc_e = bare_prune_go(512n, BarePrune{all_e, True{}})
  bare_ins_out(cyc_e, USEmpty{})

def call_edge_if(keep: Bool, self: U32, j: U32, cols: List<&2, Bool>, g: Guard, dv: S.Term, ys: List<&2, S.Arg>) -> List<&2, Edge>:
  match keep:
    case True{}:
      Con{edge_norm(Edge{self, j, call_arcs_cols(cols, g, term_size(dv), ys, 0)}), Nil{}}
    case False{}:
      Nil{}

def call_edge_lookup(m: Maybe<&2, S.IDef>, g: Guard, ys: List<&2, S.Arg>, cyc: U32Set) -> List<&2, Edge>:
  match m:
    case None{}:
      Nil{}
    case Some{S.IDef{+j, S.Def{_, _, dv, _}}}:
      match g:
        case Guard{bk, +self, +cols, tags, hits}:
          call_edge_if(us_has(cyc, j), self, j, cols, Guard{bk, self, cols, tags, hits}, dv, ys)

def call_edge_h(p: S.Term & List<&2, S.Arg>, g: Guard, cyc: U32Set) -> List<&2, Edge>:
  (h, ys) = p
  match h:
    case S.TRef{k}:
      match g:
        case Guard{+bk, self, cols, tags, hits}:
          call_edge_lookup(S.book_get_idef(bk, k), Guard{bk, self, cols, tags, hits}, ys, cyc)
    case _:
      Nil{}

def call_edge(g: Guard, t: S.Term, cyc: U32Set) -> List<&2, Edge>:
  call_edge_h(S.term_unspine(t, Nil{}), g, cyc)

def extract_live_if(cond: Bool, g: Guard, t: S.Term, cyc: U32Set) -> List<&2, Edge>:
  match cond:
    case True{}:
      call_edge(g, t, cyc)
    case False{}:
      Nil{}

def ext_node_here(is_node: Bool, top: Bool, g: Guard, q: S.Quan, f: S.Term, v: U32, cyc: U32Set) -> List<&2, Edge>:
  match is_node:
    case True{}:
      Nil{}
    case False{}:
      extract_live_if(top, g, S.TApp{q, f, S.TVar{v}}, cyc)

def ext_node_ps(is_node: Bool, g: Guard, v: U32, ps: List<&2, Maybe<&2, TagVal>>) -> List<&2, Maybe<&2, TagVal>>:
  match is_node:
    case True{}:
      Con{guard_tag_of(g, v), ps}
    case False{}:
      Nil{}

def next_tag(nr: NextRes) -> Maybe<&2, TagVal>:
  match nr:
    case NextRes{p, _, _}:
      p

def next_guard(nr: NextRes) -> Guard:
  match nr:
    case NextRes{_, g, _}:
      g

def next_ps(nr: NextRes) -> List<&2, Maybe<&2, TagVal>>:
  match nr:
    case NextRes{_, _, ps}:
      ps

def extract_go(t: S.Term, is_tree: Bool, +g: Guard, ps: List<&2, Maybe<&2, TagVal>>, top: Bool, +cyc: U32Set) -> List<&2, Edge>:
  match t:
    case S.TLam{q, f}:
      match is_tree:
        case True{}:
          +nr = guard_next(ps, g, S.q_live(q))
          extract_go(f, True{}, guard_bind(next_guard(nr), next_tag(nr)), next_ps(nr), True{}, cyc)
        case False{}:
          extract_go(f, False{}, guard_bind(g, None{}), Nil{}, True{}, cyc)
    case S.TPrj{h}:
      match is_tree:
        case True{}:
          +nr = guard_next(ps, g, True{})
          +p = next_tag(nr)
          extract_go(h, True{}, next_guard(nr), Con{tag_step(p, False{}), Con{tag_step(p, True{}), next_ps(nr)}}, True{}, cyc)
        case False{}:
          extract_go(h, False{}, g, Nil{}, True{}, cyc)
    case S.TMat{k, h, m}:
      match is_tree:
        case True{}:
          +nr = guard_next(ps, g, True{})
          +p = next_tag(nr)
          +g2 = next_guard(nr)
          +ps2 = next_ps(nr)
          eh = extract_go(h, True{}, guard_add_hit(p, g2, k), ps2, True{}, cyc)
          em = extract_go(m, True{}, g2, Con{p, ps2}, True{}, cyc)
          append_edges(eh, em)
        case False{}:
          append_edges(extract_go(h, False{}, g, Nil{}, True{}, cyc), extract_go(m, False{}, g, Nil{}, True{}, cyc))
    case S.TEfq{}:
      Nil{}
    case S.TApp{+q, +f, x}:
      match q:
        case S.Q0{}:
          match x:
            case S.TVar{+v}:
              match is_tree:
                case True{}:
                  +is_node = S.term_head_takes(f)
                  here = ext_node_here(is_node, True{}, g, S.Q0{}, f, v, cyc)
                  rest = extract_go(f, is_node, g, ext_node_ps(is_node, g, v, ps), False{}, cyc)
                  append_edges(here, rest)
                case False{}:
                  here = extract_live_if(top, g, S.TApp{S.Q0{}, f, S.TVar{v}}, cyc)
                  append_edges(here, extract_go(f, False{}, g, Nil{}, False{}, cyc))
            case x2:
              here = extract_live_if(top, g, S.TApp{S.Q0{}, f, x2}, cyc)
              append_edges(here, extract_go(f, False{}, g, Nil{}, False{}, cyc))
        case q2:
          match x:
            case S.TVar{+v}:
              match is_tree:
                case True{}:
                  +is_node = S.term_head_takes(f)
                  here = ext_node_here(is_node, True{}, g, q2, f, v, cyc)
                  rest = extract_go(f, is_node, g, ext_node_ps(is_node, g, v, ps), False{}, cyc)
                  append_edges(here, rest)
                case False{}:
                  here = extract_live_if(top, g, S.TApp{q2, f, S.TVar{v}}, cyc)
                  append_edges(here, extract_go(f, False{}, g, Nil{}, False{}, cyc))
            case x2:
              +x3 = x2
              here = extract_live_if(top, g, S.TApp{q2, f, x3}, cyc)
              ef = extract_go(f, False{}, g, Nil{}, False{}, cyc)
              append_edges(here, append_edges(ef, extract_go(x3, False{}, g, Nil{}, True{}, cyc)))
    case S.TRef{k}:
      extract_live_if(top, g, S.TRef{k}, cyc)
    case S.TAnn{x, _}:
      extract_go(x, False{}, g, Nil{}, True{}, cyc)
    case S.TLet{q, v, f}:
      match q:
        case S.Q0{}:
          extract_go(f, False{}, guard_bind(g, None{}), Nil{}, True{}, cyc)
        case _:
          append_edges(extract_go(v, False{}, g, Nil{}, True{}, cyc), extract_go(f, False{}, guard_bind(g, None{}), Nil{}, True{}, cyc))
    case S.TTup{q, a, b}:
      match q:
        case S.Q0{}:
          extract_go(b, False{}, g, Nil{}, True{}, cyc)
        case _:
          append_edges(extract_go(a, False{}, g, Nil{}, True{}, cyc), extract_go(b, False{}, g, Nil{}, True{}, cyc))
    case S.TRwt{e, _, f}:
      append_edges(extract_go(e, False{}, g, Nil{}, True{}, cyc), extract_go(f, False{}, g, Nil{}, True{}, cyc))
    case S.TMin{a, b}:
      append_edges(extract_go(a, False{}, g, Nil{}, True{}, cyc), extract_go(b, False{}, g, Nil{}, True{}, cyc))
    case _:
      Nil{}

def book_def_edges(keep: Bool, v: S.Term, bk: S.Book, i: U32, cyc: U32Set) -> List<&2, Edge>:
  match keep:
    case True{}:
      extract_go(v, True{}, Guard{bk, i, Nil{}, Nil{}, Nil{}}, Nil{}, True{}, cyc)
    case False{}:
      Nil{}

def book_edges_from(ds: List<&2, S.Def>, +bk: S.Book, +i: U32, +cyc: U32Set) -> List<&2, Edge>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{S.Def{_, _, v, _}, rest}:
      es = book_def_edges(us_has(cyc, i), v, bk, i, cyc)
      append_edges(es, book_edges_from(rest, bk, U32.add(i, 1), cyc))

# ---- Exact Per-SCC Decomposition (Sound Lee-Jones-Ben-Amram SCT) ----
# Every closed walk v -> ... -> v lies entirely inside a single SCC.
# Dropping cross-SCC edges preserves all self-loops in E+ identically while
# avoiding O(|E|^3) cross-SCC closure blowup on multi-module books.

type ReachStep is Data:
  ReachStep{vis: U32Set, changed: Bool}

def reach_add_if(cond: Bool, dst: U32, st: ReachStep) -> ReachStep:
  match cond:
    case True{}:
      match st:
        case ReachStep{vis, _}:
          ReachStep{us_add(vis, dst), True{}}
    case False{}:
      st

def reach_fwd_pass(es: List<&2, Edge>, st: ReachStep) -> ReachStep:
  match es:
    case Nil{}:
      st
    case Con{Edge{src, +dst, _}, rest}:
      match st:
        case ReachStep{+vis, ch}:
          add = Bool.and(us_has(vis, src), Bool.not(us_has(vis, dst)))
          reach_fwd_pass(rest, reach_add_if(add, dst, ReachStep{vis, ch}))

def reach_bwd_pass(es: List<&2, Edge>, st: ReachStep) -> ReachStep:
  match es:
    case Nil{}:
      st
    case Con{Edge{+src, dst, _}, rest}:
      match st:
        case ReachStep{+vis, ch}:
          add = Bool.and(us_has(vis, dst), Bool.not(us_has(vis, src)))
          reach_bwd_pass(rest, reach_add_if(add, src, ReachStep{vis, ch}))

def reach_fwd_go(fuel: Nat, +es: List<&2, Edge>, st: ReachStep) -> Maybe<&2, U32Set>:
  match fuel:
    case 0n:
      match st:
        case ReachStep{vis, False{}}:
          Some{vis}
        case ReachStep{_, True{}}:
          None{}
    case 1n+f:
      match st:
        case ReachStep{vis, False{}}:
          Some{vis}
        case ReachStep{vis, True{}}:
          reach_fwd_go(f, es, reach_fwd_pass(es, ReachStep{vis, False{}}))

def reach_bwd_go(fuel: Nat, +es: List<&2, Edge>, st: ReachStep) -> Maybe<&2, U32Set>:
  match fuel:
    case 0n:
      match st:
        case ReachStep{vis, False{}}:
          Some{vis}
        case ReachStep{_, True{}}:
          None{}
    case 1n+f:
      match st:
        case ReachStep{vis, False{}}:
          Some{vis}
        case ReachStep{vis, True{}}:
          reach_bwd_go(f, es, reach_bwd_pass(es, ReachStep{vis, False{}}))

def in_scc(v: U32, fwd: U32Set, bwd: U32Set) -> Bool:
  +v2 = v
  Bool.and(us_has(fwd, v2), us_has(bwd, v2))

def cons_edge_if(keep: Bool, e: Edge, acc: List<&2, Edge>) -> List<&2, Edge>:
  match keep:
    case True{}:
      Con{e, acc}
    case False{}:
      acc

def scc_intra(es: List<&2, Edge>, +fwd: U32Set, +bwd: U32Set, acc: List<&2, Edge>) -> List<&2, Edge>:
  match es:
    case Nil{}:
      acc
    case Con{Edge{+s, +d, a}, rest}:
      keep = Bool.and(in_scc(s, fwd, bwd), in_scc(d, fwd, bwd))
      scc_intra(rest, fwd, bwd, cons_edge_if(keep, Edge{s, d, a}, acc))

def scc_rest(es: List<&2, Edge>, +fwd: U32Set, +bwd: U32Set, acc: List<&2, Edge>) -> List<&2, Edge>:
  match es:
    case Nil{}:
      acc
    case Con{Edge{+s, +d, a}, rest}:
      keep = Bool.and(Bool.not(in_scc(s, fwd, bwd)), Bool.not(in_scc(d, fwd, bwd)))
      scc_rest(rest, fwd, bwd, cons_edge_if(keep, Edge{s, d, a}, acc))

def check_edges_one(nb: List<&2, Edge>) -> Bool:
  match nb:
    case Nil{}:
      True{}
    case non_empty:
      +nb2 = non_empty
      +cl = closure_go(10000n, ClStep{nb2, True{}})
      Bool.and(is_closed(nb2, cl), all_idem_safe(cl))

type SccStep is Data:
  SccNext{ok: Bool, rest: List<&2, Edge>}
  SccDone{ok: Bool}

def scc_step_sets(mf: Maybe<&2, U32Set>, mb: Maybe<&2, U32Set>, +es: List<&2, Edge>) -> SccStep:
  match mf mb:
    case Some{+fwd} Some{+bwd}:
      intra = scc_intra(es, fwd, bwd, Nil{})
      rest = scc_rest(es, fwd, bwd, Nil{})
      SccNext{check_edges_one(intra), rest}
    case _ _:
      SccDone{check_edges(es)}

def scc_step_one(+es: List<&2, Edge>, +u: U32) -> SccStep:
  +init = us_add(USEmpty{}, u)
  mf = reach_fwd_go(4096n, es, ReachStep{init, True{}})
  mb = reach_bwd_go(4096n, es, ReachStep{init, True{}})
  scc_step_sets(mf, mb, es)

def scc_check_go(fuel: Nat, st: SccStep) -> Bool:
  match fuel:
    case 0n:
      match st:
        case SccDone{ok}:
          ok
        case SccNext{ok, Nil{}}:
          ok
        case SccNext{_, Con{_, _}}:
          False{}
    case 1n+f:
      match st:
        case SccDone{ok}:
          ok
        case SccNext{False{}, _}:
          False{}
        case SccNext{True{}, Nil{}}:
          True{}
        case SccNext{True{}, Con{Edge{+u, d, a}, rest}}:
          scc_check_go(f, scc_step_one(Con{Edge{u, d, a}, rest}, u))

def check_edges_scc(base: List<&2, Edge>) -> Bool:
  nb = dedup_edges(norm_edges(base))
  scc_check_go(10000n, SccNext{True{}, nb})

def sct_check_cyc(cyc: U32Set, +bk: S.Book) -> Bool:
  match cyc:
    case USEmpty{}:
      True{}
    case non_empty:
      check_edges_scc(book_edges_from(S.book_defs(bk), bk, 0, non_empty))

def sct_check_edges(+bk: S.Book) -> Bool:
  sct_check_cyc(cyclic_nodes_of(bk), bk)
