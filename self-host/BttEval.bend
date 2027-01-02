# BendCore Evaluator, Conversion (with fast syntactic/rigid short-circuits), Qge, and Fits (Pure Bend 2)
# Exact 1-to-1 mirror of foundations/BendCore/Eval.lean using a single tail-recursive CEK machine
# (zero mutual recursion, O(1) fuel accounting, compiles to flat C loops in BendRT).
import Base
import ./BttSyntax.bend as S

def FUEL_EV() -> Nat:
  400000000n

def FUEL_CMP() -> Nat:
  100000000n

# ---- CEK Evaluator (wnf / run / fire / val unified) ----

type EvStep is Data:
  EvStep{t: S.Term, e: List<&2, S.Term>, xs: List<&2, S.Arg>}

type EvVal is Data:
  VTerm{t: S.Term}
  VOptTerm{m: Maybe<&2, S.Term>}
  VOptStep{m: Maybe<&2, EvStep>}

type EvState is Data:
  SWnf{cl: Bool, t: S.Term, xs: List<&2, S.Arg>}
  SRun{cl: Bool, t: S.Term, e: List<&2, S.Term>, xs: List<&2, S.Arg>}
  SFire{cl: Bool, t: S.Term, e: List<&2, S.Term>, xs: List<&2, S.Arg>}
  SVal{cl: Bool, q: S.Quan, t: S.Term}
  SRet{v: EvVal}

type EvK is Data:
  KLet{cl: Bool, f: S.Term, xs: List<&2, S.Arg>}
  KRwt{cl: Bool, P: S.Term, f: S.Term, xs: List<&2, S.Arg>}
  KMinL{cl: Bool, b: S.Term, xs: List<&2, S.Arg>}
  KMinR{a: S.Term, xs: List<&2, S.Arg>}
  KRef{cl: Bool, k: U32, xs: List<&2, S.Arg>}
  KWnfFire{cl: Bool, t: S.Term, xs: List<&2, S.Arg>}
  KRunFire{cl: Bool, t: S.Term, e: List<&2, S.Term>, xs: List<&2, S.Arg>}
  KFireLam{f: S.Term, e: List<&2, S.Term>, xs: List<&2, S.Arg>}
  KFirePrj{h: S.Term, e: List<&2, S.Term>, q: S.Quan, xs: List<&2, S.Arg>}
  KFireMat{k: U32, h: S.Term, m: S.Term, e: List<&2, S.Term>, q: S.Quan, xs: List<&2, S.Arg>}
  KValWnf{}
  KValTupL{q: S.Quan, b: S.Term}
  KValTupR{q: S.Quan, a: S.Term}

type EvMachine is Data:
  EMRun{st: EvState, ks: List<&2, EvK>}
  EMDone{t: S.Term}

type EvOut is Data:
  EvOut{t: S.Term, ok: Bool}

def ev_ref_step(+cl: Bool, k: U32, +xs: List<&2, S.Arg>, ks: List<&2, EvK>, m: Maybe<&2, S.Def>) -> EvMachine:
  match m:
    case Some{S.Def{_, _, v, False{}}}:
      EMRun{SRun{cl, v, Nil{}, xs}, Con{KRef{cl, k, xs}, ks}}
    case _:
      EMRun{SRet{VTerm{S.term_spine(S.TRef{k}, xs)}}, ks}

def ev_step_wnf(bk: S.Book, +cl: Bool, t: S.Term, xs: List<&2, S.Arg>, ks: List<&2, EvK>) -> EvMachine:
  match t:
    case S.TAnn{x, _}:
      EMRun{SWnf{cl, x, xs}, ks}
    case S.TLet{q, v, f}:
      EMRun{SVal{cl, q, v}, Con{KLet{cl, f, xs}, ks}}
    case S.TApp{q, f, x}:
      EMRun{SWnf{cl, f, Con{S.Arg{q, x}, xs}}, ks}
    case S.TRwt{e, P, f}:
      EMRun{SWnf{cl, e, Nil{}}, Con{KRwt{cl, P, f, xs}, ks}}
    case S.TMin{a, b}:
      EMRun{SWnf{cl, a, Nil{}}, Con{KMinL{cl, b, xs}, ks}}
    case S.TRef{+k}:
      ev_ref_step(cl, k, xs, ks, S.book_get(bk, k))
    case other:
      +t2 = other
      +xs2 = xs
      EMRun{SFire{cl, t2, Nil{}, xs2}, Con{KWnfFire{cl, t2, xs2}, ks}}

def ev_fire_app_node(is_node: Bool, q: S.Quan, f: S.Term, v: U32, e: List<&2, S.Term>, xs: List<&2, S.Arg>, ks: List<&2, EvK>) -> EvMachine:
  match is_node:
    case True{}:
      +ev = e
      EMRun{SRet{VOptStep{Some{EvStep{f, ev, Con{S.Arg{q, S.env_sub_var(ev, v)}, xs}}}}}, ks}
    case False{}:
      EMRun{SRet{VOptStep{None{}}}, ks}

def ev_step_fire(cl: Bool, t: S.Term, e: List<&2, S.Term>, xs: List<&2, S.Arg>, ks: List<&2, EvK>) -> EvMachine:
  match t:
    case S.TApp{q, f, S.TVar{v}}:
      +f2 = f
      ev_fire_app_node(S.term_head_takes(f2), q, f2, v, e, xs, ks)
    case S.TLam{q, f}:
      match xs:
        case Con{S.Arg{_, x}, xs2}:
          EMRun{SVal{cl, q, x}, Con{KFireLam{f, e, xs2}, ks}}
        case Nil{}:
          EMRun{SRet{VOptStep{None{}}}, ks}
    case S.TPrj{h}:
      match xs:
        case Con{S.Arg{q, x}, xs2}:
          EMRun{SWnf{cl, x, Nil{}}, Con{KFirePrj{h, e, q, xs2}, ks}}
        case Nil{}:
          EMRun{SRet{VOptStep{None{}}}, ks}
    case S.TMat{k, h, m}:
      match xs:
        case Con{S.Arg{q, x}, xs2}:
          EMRun{SWnf{cl, x, Nil{}}, Con{KFireMat{k, h, m, e, q, xs2}, ks}}
        case Nil{}:
          EMRun{SRet{VOptStep{None{}}}, ks}
    case _:
      EMRun{SRet{VOptStep{None{}}}, ks}

def ev_step_val(cl: Bool, q: S.Quan, t: S.Term, ks: List<&2, EvK>) -> EvMachine:
  match cl:
    case True{}:
      match q:
        case S.Q2{}:
          EMRun{SWnf{True{}, t, Nil{}}, Con{KValWnf{}, ks}}
        case _:
          EMRun{SRet{VTerm{t}}, ks}
    case False{}:
      EMRun{SRet{VTerm{t}}, ks}

def ev_run_none(takes: Bool, t: S.Term, e: List<&2, S.Term>, xs: List<&2, S.Arg>, ks: List<&2, EvK>) -> EvMachine:
  match takes:
    case True{}:
      EMRun{SRet{VOptTerm{None{}}}, ks}
    case False{}:
      EMRun{SRet{VOptTerm{Some{S.term_spine(S.sub_env(e, t), xs)}}}, ks}

def ev_mat_lab(eq: Bool, h: S.Term, m: S.Term, e: List<&2, S.Term>, q: S.Quan, j: U32, xs: List<&2, S.Arg>, ks: List<&2, EvK>) -> EvMachine:
  match eq:
    case True{}:
      EMRun{SRet{VOptStep{Some{EvStep{h, e, xs}}}}, ks}
    case False{}:
      EMRun{SRet{VOptStep{Some{EvStep{m, e, Con{S.Arg{q, S.TLab{j}}, xs}}}}}, ks}

def ev_step_ret(ks: List<&2, EvK>, v: EvVal) -> EvMachine:
  match ks:
    case Nil{}:
      match v:
        case VTerm{t}:
          EMDone{t}
        case _:
          EMDone{S.TEfq{}}
    case Con{k, rest}:
      match k:
        case KLet{cl, f, xs}:
          match v:
            case VTerm{vt}:
              EMRun{SWnf{cl, S.term_inst(f, vt), xs}, rest}
            case _:
              EMDone{S.TEfq{}}
        case KRwt{cl, P, f, xs}:
          match v:
            case VTerm{S.TRfl{}}:
              EMRun{SWnf{cl, f, xs}, rest}
            case VTerm{e2}:
              EMRun{SRet{VTerm{S.term_spine(S.TRwt{e2, P, f}, xs)}}, rest}
            case _:
              EMDone{S.TEfq{}}
        case KMinL{cl, b, xs}:
          match v:
            case VTerm{a2}:
              EMRun{SWnf{cl, b, Nil{}}, Con{KMinR{a2, xs}, rest}}
            case _:
              EMDone{S.TEfq{}}
        case KMinR{a2, xs}:
          match v:
            case VTerm{b2}:
              EMRun{SRet{VTerm{S.term_spine(S.qmin(a2, b2), xs)}}, rest}
            case _:
              EMDone{S.TEfq{}}
        case KRef{cl, name, xs}:
          match v:
            case VOptTerm{Some{t2}}:
              EMRun{SWnf{cl, t2, Nil{}}, rest}
            case _:
              EMRun{SRet{VTerm{S.term_spine(S.TRef{name}, xs)}}, rest}
        case KWnfFire{cl, orig_t, orig_xs}:
          match v:
            case VOptStep{Some{EvStep{t2, e2, xs2}}}:
              EMRun{SWnf{cl, S.sub_env(e2, t2), xs2}, rest}
            case _:
              EMRun{SRet{VTerm{S.term_spine(orig_t, orig_xs)}}, rest}
        case KRunFire{cl, orig_t, orig_e, orig_xs}:
          match v:
            case VOptStep{Some{EvStep{t2, e2, xs2}}}:
              EMRun{SRun{cl, t2, e2, xs2}, rest}
            case _:
              +ot = orig_t
              ev_run_none(S.term_takes(ot), ot, orig_e, orig_xs, rest)
        case KFireLam{f, e, xs}:
          match v:
            case VTerm{x2}:
              EMRun{SRet{VOptStep{Some{EvStep{f, Con{x2, e}, xs}}}}, rest}
            case _:
              EMDone{S.TEfq{}}
        case KFirePrj{h, e, q, xs}:
          match v:
            case VTerm{S.TTup{r, a, b}}:
              +qq = q
              EMRun{SRet{VOptStep{Some{EvStep{h, e, Con{S.Arg{S.q_fld(r, qq), a}, Con{S.Arg{qq, b}, xs}}}}}}, rest}
            case _:
              EMRun{SRet{VOptStep{None{}}}, rest}
        case KFireMat{mk, h, m, e, q, xs}:
          match v:
            case VTerm{S.TLab{+j}}:
              ev_mat_lab(U32.is_eq(j, mk), h, m, e, q, j, xs, rest)
            case _:
              EMRun{SRet{VOptStep{None{}}}, rest}
        case KValWnf{}:
          match v:
            case VTerm{S.TTup{+q, a, b}}:
              EMRun{SVal{True{}, S.q_fld(q, S.Q2{}), a}, Con{KValTupL{q, b}, rest}}
            case VTerm{other}:
              EMRun{SRet{VTerm{other}}, rest}
            case _:
              EMDone{S.TEfq{}}
        case KValTupL{q, b}:
          match v:
            case VTerm{a2}:
              EMRun{SVal{True{}, S.Q2{}, b}, Con{KValTupR{q, a2}, rest}}
            case _:
              EMDone{S.TEfq{}}
        case KValTupR{q, a2}:
          match v:
            case VTerm{b2}:
              EMRun{SRet{VTerm{S.TTup{q, a2, b2}}}, rest}
            case _:
              EMDone{S.TEfq{}}

def ev_step(bk: S.Book, st: EvState, ks: List<&2, EvK>) -> EvMachine:
  match st:
    case SWnf{cl, t, xs}:
      ev_step_wnf(bk, cl, t, xs, ks)
    case SRun{+cl, t, e, xs}:
      +t2 = t
      +e2 = e
      +xs2 = xs
      ev_step_fire(cl, t2, e2, xs2, Con{KRunFire{cl, t2, e2, xs2}, ks})
    case SFire{cl, t, e, xs}:
      ev_step_fire(cl, t, e, xs, ks)
    case SVal{cl, q, t}:
      ev_step_val(cl, q, t, ks)
    case SRet{v}:
      ev_step_ret(ks, v)

def ev_go(fuel: Nat, +bk: S.Book, mach: EvMachine, +fallback: S.Term) -> EvOut:
  match fuel:
    case 0n:
      EvOut{fallback, False{}}
    case 1n+f:
      match mach:
        case EMDone{t}:
          EvOut{t, True{}}
        case EMRun{st, ks}:
          ev_go(f, bk, ev_step(bk, st, ks), fallback)

def term_wnf(bk: S.Book, cl: Bool, +t: S.Term) -> EvOut:
  ev_go(FUEL_EV(), bk, EMRun{SWnf{cl, t, Nil{}}, Nil{}}, t)

def ev_out_term(o: EvOut) -> S.Term:
  match o:
    case EvOut{res, _}:
      res

def ctx_wnf(bk: S.Book, +c: List<&2, S.CtxEntry>, t: S.Term) -> S.Term:
  ev_out_term(term_wnf(bk, S.ctx_empty(c), S.ctx_zeta(c, t)))

# ---- Structural parts & Conversion ----

type TermPair is Data:
  TermPair{cl: Bool, a: S.Term, b: S.Term}

def pick_parts(c: Bool, ps: List<&2, TermPair>) -> Maybe<&2, List<&2, TermPair>>:
  match c:
    case True{}:
      Some{ps}
    case False{}:
      None{}

def term_parts(cl: Bool, a: S.Term, b: S.Term) -> Maybe<&2, List<&2, TermPair>>:
  match a:
    case S.TAll{q, A, B}:
      match b:
        case S.TAll{p, C, D}:
          pick_parts(S.q_eq(q, p), Con{TermPair{False{}, A, C}, Con{TermPair{False{}, B, D}, Nil{}}})
        case _:
          None{}
    case S.TLam{q, f}:
      match b:
        case S.TLam{p, g}:
          pick_parts(S.q_eq(S.q_lin(q), S.q_lin(p)), Con{TermPair{False{}, f, g}, Nil{}})
        case _:
          None{}
    case S.TApp{q, f, x}:
      match b:
        case S.TApp{p, g, y}:
          +c = cl
          pick_parts(S.q_eq(q, p), Con{TermPair{c, f, g}, Con{TermPair{c, x, y}, Nil{}}})
        case _:
          None{}
    case S.TSig{q, A, B}:
      match b:
        case S.TSig{p, C, D}:
          pick_parts(S.q_eq(q, p), Con{TermPair{False{}, A, C}, Con{TermPair{False{}, B, D}, Nil{}}})
        case _:
          None{}
    case S.TTup{q, x, y}:
      match b:
        case S.TTup{p, u, v}:
          +c = cl
          pick_parts(S.q_eq(q, p), Con{TermPair{c, x, u}, Con{TermPair{c, y, v}, Nil{}}})
        case _:
          None{}
    case S.TPrj{h}:
      match b:
        case S.TPrj{g}:
          Some{Con{TermPair{cl, h, g}, Nil{}}}
        case _:
          None{}
    case S.TTyp{q}:
      match b:
        case S.TTyp{p}:
          Some{Con{TermPair{cl, q, p}, Nil{}}}
        case _:
          None{}
    case S.TMin{x, y}:
      match b:
        case S.TMin{u, v}:
          +c = cl
          Some{Con{TermPair{c, x, u}, Con{TermPair{c, y, v}, Nil{}}}}
        case _:
          None{}
    case S.TMat{k, h, m}:
      match b:
        case S.TMat{j, g, n}:
          +c = cl
          pick_parts(U32.is_eq(k, j), Con{TermPair{c, h, g}, Con{TermPair{c, m, n}, Nil{}}})
        case _:
          None{}
    case S.TEql{x, y, T}:
      match b:
        case S.TEql{u, v, U}:
          +c = cl
          Some{Con{TermPair{c, x, u}, Con{TermPair{c, y, v}, Con{TermPair{c, T, U}, Nil{}}}}}
        case _:
          None{}
    case S.TRwt{e, P, f}:
      match b:
        case S.TRwt{d, Q, g}:
          +c = cl
          Some{Con{TermPair{c, e, d}, Con{TermPair{c, P, Q}, Con{TermPair{c, f, g}, Nil{}}}}}
        case _:
          None{}
    case other_a:
      pick_parts(S.term_eq(other_a, b), Nil{})

# ---- Sound Proven-Pair Memoized Conversion (eliminates #993 exponential DAG blowups) ----

def term_fp1(t: S.Term) -> U32:
  match t:
    case S.TVar{i}:
      U32.add(1000, i)
    case S.TRef{k}:
      U32.add(2000, k)
    case S.TAnn{_, _}:
      3
    case S.TLet{_, _, _}:
      4
    case S.TTyp{_}:
      5
    case S.TMin{_, _}:
      6
    case S.TAll{_, _, _}:
      7
    case S.TLam{_, _}:
      8
    case S.TApp{_, _, _}:
      9
    case S.TSig{_, _, _}:
      10
    case S.TTup{_, _, _}:
      11
    case S.TPrj{_}:
      12
    case S.TEnu{_}:
      13
    case S.TLab{k}:
      U32.add(3000, k)
    case S.TMat{k, _, _}:
      U32.add(4000, k)
    case S.TEfq{}:
      16
    case S.TEql{_, _, _}:
      17
    case S.TRfl{}:
      18
    case S.TRwt{_, _, _}:
      19

def term_fp(t: S.Term) -> U32:
  match t:
    case S.TApp{_, f, x}:
      U32.add(U32.mul(term_fp1(f), 31), term_fp1(x))
    case S.TTup{_, a, b}:
      U32.add(U32.mul(term_fp1(a), 37), term_fp1(b))
    case other:
      term_fp1(other)

def pair_hash(a: S.Term, b: S.Term) -> U32:
  U32.add(U32.mul(term_fp(a), 65599), term_fp(b))

type ConvItem is Data:
  CICheck{cl: Bool, a: S.Term, b: S.Term}
  CIMark{cl: Bool, h: U32, a: S.Term, b: S.Term}

type CacheEntry is Data:
  CacheEntry{cl: Bool, h: U32, a: S.Term, b: S.Term}

def push_pairs(ps: List<&2, TermPair>, rest: List<&2, ConvItem>) -> List<&2, ConvItem>:
  match ps:
    case Nil{}:
      rest
    case Con{TermPair{cl, a, b}, tail}:
      Con{CICheck{cl, a, b}, push_pairs(tail, rest)}

def cache_eq_b(ok_a: Bool, eb: S.Term, b: S.Term) -> Bool:
  match ok_a:
    case True{}:
      S.term_eq(eb, b)
    case False{}:
      False{}

def cache_eq_ab(ok_h: Bool, ea: S.Term, eb: S.Term, a: S.Term, b: S.Term) -> Bool:
  match ok_h:
    case True{}:
      cache_eq_b(S.term_eq(ea, a), eb, b)
    case False{}:
      False{}

def cache_cl_ok(ecl: Bool, cl: Bool) -> Bool:
  match ecl:
    case False{}:
      True{}
    case True{}:
      cl

def cache_hit_go(xs: List<&2, CacheEntry>, found: Bool, +cl: Bool, +h: U32, +a: S.Term, +b: S.Term) -> Bool:
  match xs:
    case Nil{}:
      found
    case Con{CacheEntry{ecl, eh, ea, eb}, rest}:
      match found:
        case True{}:
          True{}
        case False{}:
          ok_meta = Bool.and(U32.is_eq(eh, h), cache_cl_ok(ecl, cl))
          cache_hit_go(rest, cache_eq_ab(ok_meta, ea, eb, a, b), cl, h, a, b)

def cache_hit(xs: List<&2, CacheEntry>, cl: Bool, h: U32, a: S.Term, b: S.Term) -> Bool:
  cache_hit_go(xs, False{}, cl, h, a, b)

type CmpOut is Data:
  CmpOut{ok: Bool, ok_fuel: Bool}

type ConvSt is Data:
  CWork{w: List<&2, ConvItem>, seen: List<&2, CacheEntry>}
  CDone{ok: Bool, ok_fuel: Bool}

def conv_after_parts(cl: Bool, h: U32, a: S.Term, b: S.Term, m: Maybe<&2, List<&2, TermPair>>, rest: List<&2, ConvItem>, seen: List<&2, CacheEntry>) -> ConvSt:
  match m:
    case None{}:
      CDone{False{}, True{}}
    case Some{Nil{}}:
      CWork{rest, seen}
    case Some{Con{TermPair{c1, x1, y1}, Nil{}}}:
      CWork{Con{CICheck{c1, x1, y1}, rest}, seen}
    case Some{ps}:
      CWork{push_pairs(ps, Con{CIMark{cl, h, a, b}, rest}), seen}

def conv_after_wnf(+cl: Bool, h: U32, a: S.Term, b: S.Term, oa: EvOut, ob: EvOut, rest: List<&2, ConvItem>, seen: List<&2, CacheEntry>) -> ConvSt:
  match oa:
    case EvOut{_, False{}}:
      CDone{False{}, False{}}
    case EvOut{a1, True{}}:
      match ob:
        case EvOut{_, False{}}:
          CDone{False{}, False{}}
        case EvOut{b1, True{}}:
          conv_after_parts(cl, h, a, b, term_parts(cl, a1, b1), rest, seen)

def conv_step_cache(hit: Bool, +bk: S.Book, +cl: Bool, h: U32, +a: S.Term, +b: S.Term, rest: List<&2, ConvItem>, seen: List<&2, CacheEntry>) -> ConvSt:
  match hit:
    case True{}:
      CWork{rest, seen}
    case False{}:
      conv_after_wnf(cl, h, a, b, term_wnf(bk, cl, a), term_wnf(bk, cl, b), rest, seen)

def conv_step_eq(eq: Bool, +bk: S.Book, +cl: Bool, +a: S.Term, +b: S.Term, rest: List<&2, ConvItem>, +seen: List<&2, CacheEntry>) -> ConvSt:
  match eq:
    case True{}:
      CWork{rest, seen}
    case False{}:
      +h = pair_hash(a, b)
      conv_step_cache(cache_hit(seen, cl, h, a, b), bk, cl, h, a, b, rest, seen)

def conv_step(bk: S.Book, w: List<&2, ConvItem>, seen: List<&2, CacheEntry>) -> ConvSt:
  match w:
    case Nil{}:
      CDone{True{}, True{}}
    case Con{CICheck{cl, +a, +b}, rest}:
      conv_step_eq(S.term_eq(a, b), bk, cl, a, b, rest, seen)
    case Con{CIMark{cl, h, a, b}, rest}:
      CWork{rest, Con{CacheEntry{cl, h, a, b}, seen}}

def conv_go(fuel: Nat, +bk: S.Book, st: ConvSt) -> CmpOut:
  match fuel:
    case 0n:
      CmpOut{False{}, False{}}
    case 1n+f:
      match st:
        case CDone{ok, ok_fuel}:
          CmpOut{ok, ok_fuel}
        case CWork{w, seen}:
          conv_go(f, bk, conv_step(bk, w, seen))

def term_conv(bk: S.Book, cl: Bool, a: S.Term, b: S.Term) -> CmpOut:
  conv_go(FUEL_CMP(), bk, CWork{Con{CICheck{cl, a, b}, Nil{}}, Nil{}})

# ---- Quantity order qge (AND/OR continuation stack, zero mutual recursion) ----

type QK is Data:
  QKAnd{g: S.Term, h: S.Term}
  QKOr{g: S.Term, h: S.Term}

type QSt is Data:
  QEval{g: S.Term, h: S.Term, ks: List<&2, QK>}
  QRet{ok: Bool, ok_fuel: Bool, ks: List<&2, QK>}

def is_lab_id(t: S.Term, k: U32) -> Bool:
  match t:
    case S.TLab{j}:
      U32.is_eq(j, k)
    case _:
      False{}

def qge_from_cmp(r: CmpOut, ks: List<&2, QK>) -> QSt:
  match r:
    case CmpOut{ok, okf}:
      QRet{ok, okf, ks}

def qge_leaf_if(triv: Bool, bk: S.Book, cl: Bool, g: S.Term, h: S.Term, ks: List<&2, QK>) -> QSt:
  match triv:
    case True{}:
      QRet{True{}, True{}, ks}
    case False{}:
      qge_from_cmp(term_conv(bk, cl, g, h), ks)

def qge_leaf(bk: S.Book, cl: Bool, +g: S.Term, +h: S.Term, ks: List<&2, QK>) -> QSt:
  triv = Bool.or(is_lab_id(g, 2), Bool.or(is_lab_id(h, 0), is_lab_id(h, 1)))
  qge_leaf_if(triv, bk, cl, g, h, ks)

def qge_pair(bk: S.Book, cl: Bool, g1: S.Term, h1: S.Term, ks: List<&2, QK>) -> QSt:
  match g1:
    case S.TMin{a, b}:
      +hh = h1
      QEval{a, hh, Con{QKAnd{b, hh}, ks}}
    case g2:
      match h1:
        case S.TMin{a, b}:
          +gg = g2
          QEval{gg, a, Con{QKOr{gg, b}, ks}}
        case h2:
          qge_leaf(bk, cl, g2, h2, ks)

def qge_after_wnf(bk: S.Book, cl: Bool, og: EvOut, oh: EvOut, ks: List<&2, QK>) -> QSt:
  match og:
    case EvOut{_, False{}}:
      QRet{False{}, False{}, Nil{}}
    case EvOut{g1, True{}}:
      match oh:
        case EvOut{_, False{}}:
          QRet{False{}, False{}, Nil{}}
        case EvOut{h1, True{}}:
          qge_pair(bk, cl, g1, h1, ks)

def qge_ret_step(ks: List<&2, QK>, ok: Bool) -> QSt:
  match ks:
    case Nil{}:
      QRet{ok, True{}, Nil{}}
    case Con{QKAnd{g2, h2}, rest}:
      match ok:
        case True{}:
          QEval{g2, h2, rest}
        case False{}:
          QRet{False{}, True{}, rest}
    case Con{QKOr{g2, h2}, rest}:
      match ok:
        case True{}:
          QRet{True{}, True{}, rest}
        case False{}:
          QEval{g2, h2, rest}

def qge_go(fuel: Nat, +bk: S.Book, +cl: Bool, st: QSt) -> CmpOut:
  match fuel:
    case 0n:
      CmpOut{False{}, False{}}
    case 1n+f:
      match st:
        case QRet{ok, False{}, _}:
          CmpOut{ok, False{}}
        case QRet{ok, True{}, Nil{}}:
          CmpOut{ok, True{}}
        case QRet{ok, True{}, ks}:
          qge_go(f, bk, cl, qge_ret_step(ks, ok))
        case QEval{g, h, ks}:
          qge_go(f, bk, cl, qge_after_wnf(bk, cl, term_wnf(bk, cl, g), term_wnf(bk, cl, h), ks))

def term_qge(bk: S.Book, cl: Bool, g: S.Term, h: S.Term) -> CmpOut:
  qge_go(FUEL_CMP(), bk, cl, QEval{g, h, Nil{}})

# ---- Subtyping fits ----

type FitsSt is Data:
  FWork{w: List<&2, TermPair>}
  FDone{ok: Bool, ok_fuel: Bool}

def fits_from_cmp(r: CmpOut, rest: List<&2, TermPair>) -> FitsSt:
  match r:
    case CmpOut{True{}, _}:
      FWork{rest}
    case CmpOut{False{}, okf}:
      FDone{False{}, okf}

def fits_from_bool(ok: Bool, rest: List<&2, TermPair>) -> FitsSt:
  match ok:
    case True{}:
      FWork{rest}
    case False{}:
      FDone{False{}, True{}}

def fits_all_step(eq: Bool, cl: Bool, A: S.Term, B: S.Term, C: S.Term, D: S.Term, rest: List<&2, TermPair>) -> FitsSt:
  match eq:
    case True{}:
      FWork{Con{TermPair{cl, C, A}, Con{TermPair{False{}, B, D}, rest}}}
    case False{}:
      FDone{False{}, True{}}

def fits_pair(bk: S.Book, cl: Bool, u1: S.Term, t1: S.Term, rest: List<&2, TermPair>) -> FitsSt:
  match u1:
    case S.TTyp{g}:
      match t1:
        case S.TTyp{h}:
          fits_from_cmp(term_qge(bk, cl, g, h), rest)
        case t2:
          fits_from_cmp(term_conv(bk, cl, S.TTyp{g}, t2), rest)
    case S.TEnu{ks}:
      match t1:
        case S.TEnu{js}:
          fits_from_bool(S.u32_list_sub(ks, js), rest)
        case t2:
          fits_from_cmp(term_conv(bk, cl, S.TEnu{ks}, t2), rest)
    case S.TAll{q, A, B}:
      match t1:
        case S.TAll{p, C, D}:
          fits_all_step(S.q_eq(q, p), cl, A, B, C, D, rest)
        case t2:
          fits_from_cmp(term_conv(bk, cl, S.TAll{q, A, B}, t2), rest)
    case u2:
      fits_from_cmp(term_conv(bk, cl, u2, t1), rest)

def fits_after_wnf(bk: S.Book, cl: Bool, ou: EvOut, ot: EvOut, rest: List<&2, TermPair>) -> FitsSt:
  match ou:
    case EvOut{_, False{}}:
      FDone{False{}, False{}}
    case EvOut{u1, True{}}:
      match ot:
        case EvOut{_, False{}}:
          FDone{False{}, False{}}
        case EvOut{t1, True{}}:
          fits_pair(bk, cl, u1, t1, rest)

def fits_step_eq(eq: Bool, +bk: S.Book, +cl: Bool, u: S.Term, t: S.Term, rest: List<&2, TermPair>) -> FitsSt:
  match eq:
    case True{}:
      FWork{rest}
    case False{}:
      fits_after_wnf(bk, cl, term_wnf(bk, cl, u), term_wnf(bk, cl, t), rest)

def fits_step(bk: S.Book, w: List<&2, TermPair>) -> FitsSt:
  match w:
    case Nil{}:
      FDone{True{}, True{}}
    case Con{TermPair{cl, +u, +t}, rest}:
      fits_step_eq(S.term_eq(u, t), bk, cl, u, t, rest)

def fits_go(fuel: Nat, +bk: S.Book, st: FitsSt) -> CmpOut:
  match fuel:
    case 0n:
      CmpOut{False{}, False{}}
    case 1n+f:
      match st:
        case FDone{ok, okf}:
          CmpOut{ok, okf}
        case FWork{w}:
          fits_go(f, bk, fits_step(bk, w))

def term_fits(bk: S.Book, cl: Bool, u: S.Term, t: S.Term) -> CmpOut:
  fits_go(FUEL_CMP(), bk, FWork{Con{TermPair{cl, u, t}, Nil{}}})

# ---- Rigid-first pass (unfolds nothing first, then bk) ----

def rigid_conv_fb(r: CmpOut, bk: S.Book, cl: Bool, a: S.Term, b: S.Term) -> CmpOut:
  match r:
    case CmpOut{True{}, okf}:
      CmpOut{True{}, okf}
    case CmpOut{False{}, _}:
      term_conv(bk, cl, a, b)

def rigid_conv(bk: S.Book, +cl: Bool, +a: S.Term, +b: S.Term) -> CmpOut:
  rigid_conv_fb(term_conv(S.book_nil(), cl, a, b), bk, cl, a, b)

def rigid_fits_fb(r: CmpOut, bk: S.Book, cl: Bool, u: S.Term, t: S.Term) -> CmpOut:
  match r:
    case CmpOut{True{}, okf}:
      CmpOut{True{}, okf}
    case CmpOut{False{}, _}:
      term_fits(bk, cl, u, t)

def rigid_fits(bk: S.Book, +cl: Bool, +u: S.Term, +t: S.Term) -> CmpOut:
  rigid_fits_fb(term_fits(S.book_nil(), cl, u, t), bk, cl, u, t)
