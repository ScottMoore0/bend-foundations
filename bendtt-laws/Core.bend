import Base

# Data-level dependent pair/existential helpers so HasType lives in Data
def DPair(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def DExists(-A: Data, -B: @-x: A -> Data) -> Data:
  Sigma<&2, &2, A, B>

# ============================================================================
# 1. Minimal BendTT Core: Types, Terms, Values, Affinity, Weight, Typing
# ============================================================================

type Ty is Data:
  TEmpty{}
  TUnit{}
  TBit{}
  TPair{fst: Ty, snd: Ty}
  TFun{dom: Ty, cod: Ty}
  TEq{lhs: Ty, rhs: Ty}

type Term is Data:
  Var{ix: Nat}
  MkUnit{}
  B0{}
  B1{}
  If{cond: Term, t0: Term, t1: Term}
  MkPair{fst: Term, snd: Term}
  LetPair{scrut: Term, body: Term}
  Lam{dom: Ty, body: Term}
  Apply{fun: Term, arg: Term}
  Rfl{}
  Rwt{proof: Term, body: Term}

def pred_nat(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def triple(+n: Nat) -> Nat:
  Nat.add(n, Nat.add(n, n))

def is_val(t: Term) -> Bool:
  match t:
    case Var{_}: False{}
    case MkUnit{}: True{}
    case B0{}: True{}
    case B1{}: True{}
    case If{_, _, _}: False{}
    case MkPair{a, b}: Bool.and(is_val(a), is_val(b))
    case LetPair{_, _}: False{}
    case Lam{_, _}: True{}
    case Apply{_, _}: False{}
    case Rfl{}: True{}
    case Rwt{_, _}: False{}

def subst_cmp(c: Cmp, +i: Nat, v: Term) -> Term:
  match c:
    case LT{}: Var{i}
    case EQ{}: v
    case GT{}: Var{pred_nat(i)}

def subst(t: Term, +k: Nat, +v: Term) -> Term:
  match t:
    case Var{+i}: subst_cmp(Nat.cmp(i, k), i, v)
    case MkUnit{}: MkUnit{}
    case B0{}: B0{}
    case B1{}: B1{}
    case If{c, t0, t1}: If{subst(c, k, v), subst(t0, k, v), subst(t1, k, v)}
    case MkPair{a, b}: MkPair{subst(a, k, v), subst(b, k, v)}
    case LetPair{s, b}: LetPair{subst(s, k, v), subst(b, 2n+k, v)}
    case Lam{d, b}: Lam{d, subst(b, 1n+k, v)}
    case Apply{f, x}: Apply{subst(f, k, v), subst(x, k, v)}
    case Rfl{}: Rfl{}
    case Rwt{e, b}: Rwt{subst(e, k, v), subst(b, k, v)}

def bool_to_nat(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

# Variable occurrence count (with branch-sharing max on If, matching Bend's affinity)
def uses(t: Term, +k: Nat) -> Nat:
  match t:
    case Var{i}: bool_to_nat(Nat.is_eq(i, k))
    case MkUnit{}: 0n
    case B0{}: 0n
    case B1{}: 0n
    case If{c, t0, t1}: Nat.add(uses(c, k), Nat.max(uses(t0, k), uses(t1, k)))
    case MkPair{a, b}: Nat.add(uses(a, k), uses(b, k))
    case LetPair{s, b}: Nat.add(uses(s, k), uses(b, 2n+k))
    case Lam{_, b}: uses(b, 1n+k)
    case Apply{f, x}: Nat.add(uses(f, k), uses(x, k))
    case Rfl{}: 0n
    case Rwt{e, b}: Nat.add(uses(e, k), uses(b, k))

# Affine/liveness check: every binder uses its variable(s) at most once per branch
def live(t: Term) -> Bool:
  match t:
    case Var{_}: True{}
    case MkUnit{}: True{}
    case B0{}: True{}
    case B1{}: True{}
    case If{c, t0, t1}: Bool.and(live(c), Bool.and(live(t0), live(t1)))
    case MkPair{a, b}: Bool.and(live(a), live(b))
    case LetPair{s, +b}:
      Bool.and(live(s), Bool.and(live(b), Bool.and(Nat.is_le(uses(b, 0n), 1n), Nat.is_le(uses(b, 1n), 1n))))
    case Lam{_, +b}:
      Bool.and(live(b), Nat.is_le(uses(b, 0n), 1n))
    case Apply{f, x}: Bool.and(live(f), live(x))
    case Rfl{}: True{}
    case Rwt{e, b}: Bool.and(live(e), live(b))

# Syntactic termination measure (strictly decreases on every affine small step)
def weight(t: Term) -> Nat:
  match t:
    case Var{_}: 1n
    case MkUnit{}: 1n
    case B0{}: 1n
    case B1{}: 1n
    case If{c, t0, t1}: 1n+Nat.add(weight(c), Nat.max(weight(t0), weight(t1)))
    case MkPair{a, b}: 1n+Nat.add(weight(a), weight(b))
    case LetPair{s, b}: 1n+Nat.add(weight(s), weight(b))
    case Lam{_, b}: 1n+weight(b)
    case Apply{f, x}: 1n+Nat.add(weight(f), weight(x))
    case Rfl{}: 1n
    case Rwt{e, b}: 1n+Nat.add(weight(e), weight(b))

# Declarative typing judgment in Data (structural on t)
def HasType_go(t: Term, +ctx: List<&2, Ty>, +ty: Ty) -> Data:
  match t:
    case Var{ix}:
      {List.get(&2, Ty, ctx, ix) == Some{ty} : Maybe<&2, Ty>}
    case MkUnit{}:
      {ty == TUnit{} : Ty}
    case B0{}:
      {ty == TBit{} : Ty}
    case B1{}:
      {ty == TBit{} : Ty}
    case If{c, t0, t1}:
      DPair(HasType_go(c, ctx, TBit{}), DPair(HasType_go(t0, ctx, ty), HasType_go(t1, ctx, ty)))
    case MkPair{a, b}:
      match ty:
        case TPair{ta, tb}:
          DPair(HasType_go(a, ctx, ta), HasType_go(b, ctx, tb))
        case _:
          Empty
    case LetPair{s, b}:
      DExists(Ty, ta => DExists(Ty, tb => DPair(HasType_go(s, ctx, TPair{ta, tb}), HasType_go(b, ta <> tb <> ctx, ty))))
    case Lam{dom, b}:
      match ty:
        case TFun{a, cod}:
          DPair({dom == a : Ty}, HasType_go(b, dom <> ctx, cod))
        case _:
          Empty
    case Apply{f, x}:
      DExists(Ty, dom => DPair(HasType_go(f, ctx, TFun{dom, ty}), HasType_go(x, ctx, dom)))
    case Rfl{}:
      match ty:
        case TEq{a, b}:
          {a == b : Ty}
        case _:
          Empty
    case Rwt{e, b}:
      DExists(Ty, a => DPair(HasType_go(e, ctx, TEq{a, ty}), HasType_go(b, ctx, a)))

def HasType(ctx: List<&2, Ty>, t: Term, ty: Ty) -> Data:
  HasType_go(t, ctx, ty)

# ============================================================================
# 2. Small-Step Semantics, Multi-Step Derivations, Halts, Reference Interpreter
# ============================================================================

def step_if(sc: Maybe<&2, Term>, c: Term, t0: Term, t1: Term) -> Maybe<&2, Term>:
  match sc:
    case Some{c2}: Some{If{c2, t0, t1}}
    case None{}:
      match c:
        case B0{}: Some{t0}
        case B1{}: Some{t1}
        case _: None{}

def step_pair_r(va: Bool, sb: Maybe<&2, Term>, a: Term) -> Maybe<&2, Term>:
  match va:
    case False{}: None{}
    case True{}:
      match sb:
        case Some{b2}: Some{MkPair{a, b2}}
        case None{}: None{}

def step_pair(sa: Maybe<&2, Term>, va: Bool, sb: Maybe<&2, Term>, a: Term, b: Term) -> Maybe<&2, Term>:
  match sa:
    case Some{a2}: Some{MkPair{a2, b}}
    case None{}: step_pair_r(va, sb, a)

def step_letpair_v(vv: Bool, v1: Term, v2: Term, b: Term) -> Maybe<&2, Term>:
  match vv:
    case True{}: Some{subst(subst(b, 0n, v1), 0n, v2)}
    case False{}: None{}

def step_letpair(ss: Maybe<&2, Term>, s: Term, b: Term) -> Maybe<&2, Term>:
  match ss:
    case Some{s2}: Some{LetPair{s2, b}}
    case None{}:
      match s:
        case MkPair{+v1, +v2}: step_letpair_v(Bool.and(is_val(v1), is_val(v2)), v1, v2, b)
        case _: None{}

def step_app_beta(vx: Bool, f: Term, x: Term) -> Maybe<&2, Term>:
  match vx:
    case False{}: None{}
    case True{}:
      match f:
        case Lam{_, b}: Some{subst(b, 0n, x)}
        case _: None{}

def step_app_x(vf: Bool, sx: Maybe<&2, Term>, vx: Bool, f: Term, x: Term) -> Maybe<&2, Term>:
  match vf:
    case False{}: None{}
    case True{}:
      match sx:
        case Some{x2}: Some{Apply{f, x2}}
        case None{}: step_app_beta(vx, f, x)

def step_app(sf: Maybe<&2, Term>, vf: Bool, sx: Maybe<&2, Term>, vx: Bool, f: Term, x: Term) -> Maybe<&2, Term>:
  match sf:
    case Some{f2}: Some{Apply{f2, x}}
    case None{}: step_app_x(vf, sx, vx, f, x)

def step_rwt(se: Maybe<&2, Term>, e: Term, b: Term) -> Maybe<&2, Term>:
  match se:
    case Some{e2}: Some{Rwt{e2, b}}
    case None{}:
      match e:
        case Rfl{}: Some{b}
        case _: None{}

def step(t: Term) -> Maybe<&2, Term>:
  match t:
    case Var{_}: None{}
    case MkUnit{}: None{}
    case B0{}: None{}
    case B1{}: None{}
    case Rfl{}: None{}
    case Lam{_, _}: None{}
    case If{+c, t0, t1}: step_if(step(c), c, t0, t1)
    case MkPair{+a, +b}: step_pair(step(a), is_val(a), step(b), a, b)
    case LetPair{+s, b}: step_letpair(step(s), s, b)
    case Apply{+f, +x}: step_app(step(f), is_val(f), step(x), is_val(x), f, x)
    case Rwt{+e, b}: step_rwt(step(e), e, b)

type Steps<-t: Term, -v: Term, -n: Nat> is Data:
  Steps.Done{eq: {t == v : Term}, eq_n: {n == 0n : Nat}}
  Steps.More{mid: Term, m: Nat, eq_n: {n == 1n+m : Nat},
             s: {step(t) == Some{mid} : Maybe<&2, Term>},
             rest: Steps<mid, v, m>}

type Halts<-t: Term> is Data:
  Halts.Mk{val: Term, n: Nat, steps: Steps<t, val, n>, is_v: {is_val(val) == True{} : Bool}}

def eval_or(v: Bool, t: Term, fallback: Maybe<&2, Term>) -> Maybe<&2, Term>:
  match v:
    case True{}: Some{t}
    case False{}: fallback

def eval_n(fuel: Nat, +t: Term) -> Maybe<&2, Term>:
  match fuel:
    case 0n: eval_or(is_val(t), t, None{})
    case 1n+k: eval_or(is_val(t), t, Maybe.bind(&2, Term, Term, step(t), u => eval_n(k, u)))

def eval(+t: Term) -> Maybe<&2, Term>:
  eval_n(weight(t), t)

# ============================================================================
# 3. BendRT Flat Stackless Compiler & Worklist Machine
# ============================================================================

type Code is Data:
  CVar{ix: Nat}
  CUnit{}
  CB0{}
  CB1{}
  CRfl{}
  CLam{dom: Ty, body: Code}
  CCutIf{cond: Code, t0: Code, t1: Code}
  CCutPair{fst: Code, snd: Code}
  CCutLetPair{scrut: Code, body: Code}
  CCutApp{fun: Code, arg: Code}
  CCutRwt{proof: Code, body: Code}

def compile(t: Term) -> Code:
  match t:
    case Var{i}: CVar{i}
    case MkUnit{}: CUnit{}
    case B0{}: CB0{}
    case B1{}: CB1{}
    case Rfl{}: CRfl{}
    case Lam{d, b}: CLam{d, compile(b)}
    case If{c, t0, t1}: CCutIf{compile(c), compile(t0), compile(t1)}
    case MkPair{a, b}: CCutPair{compile(a), compile(b)}
    case LetPair{s, b}: CCutLetPair{compile(s), compile(b)}
    case Apply{f, x}: CCutApp{compile(f), compile(x)}
    case Rwt{e, b}: CCutRwt{compile(e), compile(b)}

def decompile(c: Code) -> Term:
  match c:
    case CVar{i}: Var{i}
    case CUnit{}: MkUnit{}
    case CB0{}: B0{}
    case CB1{}: B1{}
    case CRfl{}: Rfl{}
    case CLam{d, b}: Lam{d, decompile(b)}
    case CCutIf{cond, t0, t1}: If{decompile(cond), decompile(t0), decompile(t1)}
    case CCutPair{a, b}: MkPair{decompile(a), decompile(b)}
    case CCutLetPair{s, b}: LetPair{decompile(s), decompile(b)}
    case CCutApp{f, x}: Apply{decompile(f), decompile(x)}
    case CCutRwt{e, b}: Rwt{decompile(e), decompile(b)}

def csubst_cmp(c: Cmp, +i: Nat, v: Code) -> Code:
  match c:
    case LT{}: CVar{i}
    case EQ{}: v
    case GT{}: CVar{pred_nat(i)}

def csubst(c: Code, +k: Nat, +v: Code) -> Code:
  match c:
    case CVar{+i}: csubst_cmp(Nat.cmp(i, k), i, v)
    case CUnit{}: CUnit{}
    case CB0{}: CB0{}
    case CB1{}: CB1{}
    case CRfl{}: CRfl{}
    case CLam{d, b}: CLam{d, csubst(b, 1n+k, v)}
    case CCutIf{cond, t0, t1}: CCutIf{csubst(cond, k, v), csubst(t0, k, v), csubst(t1, k, v)}
    case CCutPair{a, b}: CCutPair{csubst(a, k, v), csubst(b, k, v)}
    case CCutLetPair{s, b}: CCutLetPair{csubst(s, k, v), csubst(b, 2n+k, v)}
    case CCutApp{f, x}: CCutApp{csubst(f, k, v), csubst(x, k, v)}
    case CCutRwt{e, b}: CCutRwt{csubst(e, k, v), csubst(b, k, v)}

def cweight(c: Code) -> Nat:
  match c:
    case CVar{_}: 1n
    case CUnit{}: 1n
    case CB0{}: 1n
    case CB1{}: 1n
    case CRfl{}: 1n
    case CLam{_, b}: 1n+cweight(b)
    case CCutIf{cond, t0, t1}: 1n+Nat.add(cweight(cond), Nat.max(cweight(t0), cweight(t1)))
    case CCutPair{a, b}: 1n+Nat.add(cweight(a), cweight(b))
    case CCutLetPair{s, b}: 1n+Nat.add(cweight(s), cweight(b))
    case CCutApp{f, x}: 1n+Nat.add(cweight(f), cweight(x))
    case CCutRwt{e, b}: 1n+Nat.add(cweight(e), cweight(b))

type Frame is Data:
  FIf{t0: Code, t1: Code}
  FPairL{snd: Code}
  FPairR{fst: Code}
  FLetPair{body: Code}
  FAppL{arg: Code}
  FAppR{fun: Code}
  FRwt{body: Code}

type MachineState is Data:
  MEval{code: Code, ks: List<&2, Frame>}
  MRet{val: Code, ks: List<&2, Frame>}
  MDone{val: Code}

def mstep_ret(ks: List<&2, Frame>, v: Code) -> Maybe<&2, MachineState>:
  match ks:
    case Nil{}: Some{MDone{v}}
    case f <> rest:
      match f:
        case FIf{t0, t1}:
          match v:
            case CB0{}: Some{MEval{t0, rest}}
            case CB1{}: Some{MEval{t1, rest}}
            case _: None{}
        case FPairL{b}: Some{MEval{b, FPairR{v} <> rest}}
        case FPairR{v1}: Some{MRet{CCutPair{v1, v}, rest}}
        case FLetPair{b}:
          match v:
            case CCutPair{v1, v2}: Some{MEval{csubst(csubst(b, 0n, v1), 0n, v2), rest}}
            case _: None{}
        case FAppL{x}: Some{MEval{x, FAppR{v} <> rest}}
        case FAppR{vf}:
          match vf:
            case CLam{_, b}: Some{MEval{csubst(b, 0n, v), rest}}
            case _: None{}
        case FRwt{b}:
          match v:
            case CRfl{}: Some{MEval{b, rest}}
            case _: None{}

# Single O(1) flat stackless transition (Cut / Tail / Return)
def mstep(st: MachineState) -> Maybe<&2, MachineState>:
  match st:
    case MDone{_}: None{}
    case MEval{c, ks}:
      match c:
        case CVar{_}: None{}
        case CUnit{}: Some{MRet{CUnit{}, ks}}
        case CB0{}: Some{MRet{CB0{}, ks}}
        case CB1{}: Some{MRet{CB1{}, ks}}
        case CRfl{}: Some{MRet{CRfl{}, ks}}
        case CLam{d, b}: Some{MRet{CLam{d, b}, ks}}
        case CCutIf{cond, t0, t1}: Some{MEval{cond, FIf{t0, t1} <> ks}}
        case CCutPair{a, b}: Some{MEval{a, FPairL{b} <> ks}}
        case CCutLetPair{s, b}: Some{MEval{s, FLetPair{b} <> ks}}
        case CCutApp{f, x}: Some{MEval{f, FAppL{x} <> ks}}
        case CCutRwt{e, b}: Some{MEval{e, FRwt{b} <> ks}}
    case MRet{v, ks}: mstep_ret(ks, v)

def mrun_n(fuel: Nat, st: MachineState) -> Maybe<&2, Term>:
  match fuel st:
    case _ MDone{v}: Some{decompile(v)}
    case 0n _: None{}
    case 1n+k st: Maybe.bind(&2, MachineState, Term, mstep(st), st2 => mrun_n(k, st2))

def mrun(+c: Code) -> Maybe<&2, Term>:
  +w = cweight(c)
  mrun_n(Nat.mul(1n+w, 1n+triple(w)), MEval{c, Nil{}})
