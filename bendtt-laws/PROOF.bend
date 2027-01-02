import Base
import ./Core.bend as Core
import ./LAWS.bend as Laws

# ============================================================================
# 1. Elementary Bool, Nat, Cmp, Maybe, Ty Lemmas
# ============================================================================

def is_true_ty(b: Bool) -> Data:
  match b:
    case True{}: Unit
    case False{}: Empty

def bool_clash(e: {True{} == False{} : Bool}) -> Empty:
  %e : is_true_ty(_)
  Unit{}

def bool_clash_l(e: {False{} == True{} : Bool}) -> Empty:
  bool_clash(Equal.sym(Bool, False{}, True{}, e))

def bool_and_l(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool}, bool_clash_l(e))

def bool_and_r(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: e
    case False{}: Empty.absurd({b == True{} : Bool}, bool_clash_l(e))

def bool_and_intro(-a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  eb

def is_none_ty(-A: Data, m: Maybe<&2, A>) -> Data:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def none_some_clash(-A: Data, -x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %e : is_none_ty(A, _)
  Unit{}

def some_none_clash(-A: Data, -x: A, e: {Some{x} == None{} : Maybe<&2, A>}) -> Empty:
  none_some_clash(A, x, Equal.sym(Maybe<&2, A>, Some{x}, None{}, e))

def maybe_val(-A: Data, +d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}: d
    case Some{x}: x

def some_inj(-A: Data, +x: A, +y: A, e: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => maybe_val(A, x, m), Some{x}, Some{y}, e)

def ty_tag(t: Core.Ty) -> Nat:
  match t:
    case Core.TEmpty{}: 0n
    case Core.TUnit{}: 1n
    case Core.TBit{}: 2n
    case Core.TPair{_, _}: 3n
    case Core.TFun{_, _}: 4n
    case Core.TEq{_, _}: 5n

def is_zero_ty(n: Nat) -> Data:
  match n:
    case 0n: Unit
    case 1n+_: Empty

def nat_zero_succ(-n: Nat, e: {0n == 1n+n : Nat}) -> Empty:
  %e : is_zero_ty(_)
  Unit{}

def nat_succ_inj(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, Core.pred_nat, 1n+a, 1n+b, e)

def cmp_is_eq_ty(c: Cmp) -> Data:
  match c:
    case EQ{}: Unit
    case LT{}: Empty
    case GT{}: Empty

def cmp_eq_lt(e: {EQ{} == LT{} : Cmp}) -> Empty:
  %e : cmp_is_eq_ty(_)
  Unit{}

def cmp_eq_gt(e: {EQ{} == GT{} : Cmp}) -> Empty:
  %e : cmp_is_eq_ty(_)
  Unit{}

def cmp_is_lt_ty(c: Cmp) -> Data:
  match c:
    case LT{}: Unit
    case EQ{}: Empty
    case GT{}: Empty

def cmp_lt_gt(e: {LT{} == GT{} : Cmp}) -> Empty:
  %e : cmp_is_lt_ty(_)
  Unit{}

def nat_add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %nat_add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def nat_add_succ(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %nat_add_succ(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

def nat_add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat, Nat.add(b, 0n), b, nat_add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), nat_add_succ(b, p)) : {1n+Nat.add(p, b) == _ : Nat}
      %nat_add_comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def nat_add_assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      %nat_add_assoc(p, b, c) : {1n+Nat.add(Nat.add(p, b), c) == 1n+_ : Nat}
      {==}

def add_eq(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e1: {a == b : Nat}, e2: {c == d : Nat}) -> {Nat.add(a, c) == Nat.add(b, d) : Nat}:
  %e1 : {Nat.add(a, c) == Nat.add(_, d) : Nat}
  %e2 : {Nat.add(a, c) == Nat.add(a, _) : Nat}
  {==}

def max_eq(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e1: {a == b : Nat}, e2: {c == d : Nat}) -> {Nat.max(a, c) == Nat.max(b, d) : Nat}:
  %e1 : {Nat.max(a, c) == Nat.max(_, d) : Nat}
  %e2 : {Nat.max(a, c) == Nat.max(a, _) : Nat}
  {==}

def le_zero_l(b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  match b:
    case 0n: {==}
    case 1n+_: {==}

def le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: le_refl(p)

def le_zero_r(a: Nat, e: {Nat.is_le(a, 0n) == True{} : Bool}) -> {a == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Empty.absurd({1n+p == 0n : Nat}, bool_clash_l(e))

def le_trans(a: Nat, b: Nat, c: Nat, e1: {Nat.is_le(a, b) == True{} : Bool}, e2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ _: le_zero_l(c)
    case 1n+ap 0n _: Empty.absurd({Nat.is_le(1n+ap, c) == True{} : Bool}, bool_clash_l(e1))
    case 1n+ap 1n+bp 0n: Empty.absurd({False{} == True{} : Bool}, bool_clash_l(e2))
    case 1n+ap 1n+bp 1n+cp: le_trans(ap, bp, cp, e1, e2)

def le_succ_r(a: Nat, b: Nat, e: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: Empty.absurd({Nat.is_le(1n+ap, 1n) == True{} : Bool}, bool_clash_l(e))
    case 1n+ap 1n+bp: le_succ_r(ap, bp, e)

def le_add_r(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n: le_zero_l(b)
    case 1n+p: le_add_r(p, b)

def le_add_l(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), nat_add_comm(a, b)) : {Nat.is_le(b, _) == True{} : Bool}
  le_add_r(b, a)

def le_add_mono_r(a: Nat, +b: Nat, +c: Nat, e: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n: e
    case 1n+p: le_add_mono_r(p, b, c, e)

def le_add_mono_l(+a: Nat, +b: Nat, +c: Nat, e: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  %nat_add_comm(c, a) : {Nat.is_le(_, Nat.add(b, c)) == True{} : Bool}
  %nat_add_comm(c, b) : {Nat.is_le(Nat.add(c, a), _) == True{} : Bool}
  le_add_mono_r(c, a, b, e)

def le_add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, e1: {Nat.is_le(a, b) == True{} : Bool}, e2: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  le_trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), le_add_mono_l(a, b, c, e1), le_add_mono_r(b, c, d, e2))

def le_max_l(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _: le_zero_l(b)
    case 1n+ap 0n: le_refl(ap)
    case 1n+ap 1n+bp: le_max_l(ap, bp)

def le_max_r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _: le_refl(b)
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: le_max_r(ap, bp)

def le_max_lub(+a: Nat, +b: Nat, +c: Nat, e1: {Nat.is_le(a, c) == True{} : Bool}, e2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b c:
    case 0n _ _: e2
    case 1n+ap 0n _: e1
    case 1n+ap 1n+bp 0n: Empty.absurd({False{} == True{} : Bool}, bool_clash_l(e1))
    case 1n+ap 1n+bp 1n+cp: le_max_lub(ap, bp, cp, e1, e2)

def lt_iff_succ_le(a: Nat, b: Nat) -> {Nat.is_lt(a, b) == Nat.is_le(1n+a, b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: Equal.sym(Bool, Nat.is_le(0n, bp), True{}, le_zero_l(bp))
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: lt_iff_succ_le(ap, bp)

def lt_to_succ_le(+a: Nat, +b: Nat, e: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  %lt_iff_succ_le(a, b) : {_ == True{} : Bool}
  e

def succ_le_to_lt(+a: Nat, +b: Nat, e: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(a, b), Nat.is_le(1n+a, b), lt_iff_succ_le(a, b)) : {_ == True{} : Bool}
  e

def lt_add_l(+a: Nat, +b: Nat, +c: Nat, e: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  succ_le_to_lt(Nat.add(a, c), Nat.add(b, c), le_add_mono_l(1n+a, b, c, lt_to_succ_le(a, b, e)))

def lt_add_r(+a: Nat, +b: Nat, +c: Nat, e: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Nat.add(a, c)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), nat_add_comm(a, b)) : {Nat.is_lt(_, Nat.add(a, c)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(a, c), Nat.add(c, a), nat_add_comm(a, c)) : {Nat.is_lt(Nat.add(b, a), _) == True{} : Bool}
  lt_add_l(b, c, a, e)

def lt_le_trans(+a: Nat, +b: Nat, +c: Nat, e1: {Nat.is_lt(a, b) == True{} : Bool}, e2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  succ_le_to_lt(a, c, le_trans(1n+a, b, c, lt_to_succ_le(a, b, e1), e2))

def add_zero_l(a: Nat, -b: Nat, e: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Empty.absurd({1n+p == 0n : Nat}, nat_zero_succ(Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, e)))

def add_zero_r(a: Nat, -b: Nat, e: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a:
    case 0n: e
    case 1n+p: Empty.absurd({b == 0n : Nat}, nat_zero_succ(Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, e)))

def max_zero_l(+a: Nat, +b: Nat, e: {Nat.max(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: Empty.absurd({1n+ap == 0n : Nat}, nat_zero_succ(ap, Equal.sym(Nat, 1n+ap, 0n, e)))
    case 1n+ap 1n+bp: Empty.absurd({1n+ap == 0n : Nat}, nat_zero_succ(Nat.max(ap, bp), Equal.sym(Nat, 1n+Nat.max(ap, bp), 0n, e)))

def max_zero_r(+a: Nat, +b: Nat, e: {Nat.max(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a b:
    case 0n _: e
    case 1n+ap 0n: {==}
    case 1n+ap 1n+bp: Empty.absurd({1n+bp == 0n : Nat}, nat_zero_succ(Nat.max(ap, bp), Equal.sym(Nat, 1n+Nat.max(ap, bp), 0n, e)))

def le_1_add_cases(+a: Nat, +b: Nat, +e: {Nat.is_le(Nat.add(a, b), 1n) == True{} : Bool}) ->
  Either<&2, &2, Core.DPair({a == 0n : Nat}, {Nat.is_le(b, 1n) == True{} : Bool}),
                 Core.DPair({Nat.is_le(a, 1n) == True{} : Bool}, {b == 0n : Nat})>:
  match a:
    case 0n: Inl{Tuple{{==}, e}}
    case 1n+ap:
      Inr{Tuple{
        le_trans(1n+ap, 1n+Nat.add(ap, b), 1n, le_add_r(ap, b), e),
        add_zero_r(ap, b, le_zero_r(Nat.add(ap, b), e))}}

def le_1_max_l(+a: Nat, +b: Nat, e: {Nat.is_le(Nat.max(a, b), 1n) == True{} : Bool}) -> {Nat.is_le(a, 1n) == True{} : Bool}:
  le_trans(a, Nat.max(a, b), 1n, le_max_l(a, b), e)

def le_1_max_r(+a: Nat, +b: Nat, e: {Nat.is_le(Nat.max(a, b), 1n) == True{} : Bool}) -> {Nat.is_le(b, 1n) == True{} : Bool}:
  le_trans(b, Nat.max(a, b), 1n, le_max_r(a, b), e)

def weight_pos(t: Core.Term) -> {Nat.is_le(1n, Core.weight(t)) == True{} : Bool}:
  match t:
    case Core.Var{_}: {==}
    case Core.MkUnit{}: {==}
    case Core.B0{}: {==}
    case Core.B1{}: {==}
    case Core.If{c, t0, t1}: le_zero_l(Nat.add(Core.weight(c), Nat.max(Core.weight(t0), Core.weight(t1))))
    case Core.MkPair{a, b}: le_zero_l(Nat.add(Core.weight(a), Core.weight(b)))
    case Core.LetPair{s, b}: le_zero_l(Nat.add(Core.weight(s), Core.weight(b)))
    case Core.Lam{_, b}: le_zero_l(Core.weight(b))
    case Core.Apply{f, x}: le_zero_l(Nat.add(Core.weight(f), Core.weight(x)))
    case Core.Rfl{}: {==}
    case Core.Rwt{e, b}: le_zero_l(Nat.add(Core.weight(e), Core.weight(b)))

def cast_has_type(-ctx: List<&2, Core.Ty>, -t: Core.Term, -a: Core.Ty, -b: Core.Ty,
  eq: {a == b : Core.Ty}, h: Core.HasType(ctx, t, a)) -> Core.HasType(ctx, t, b):
  %eq : Core.HasType(ctx, t, _)
  h

def add_swap_mid(+a: Nat, +b: Nat, +c: Nat) -> {Nat.is_le(Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(a, c), b)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), nat_add_assoc(a, b, c)) : {Nat.is_le(_, Nat.add(Nat.add(a, c), b)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), nat_add_assoc(a, c, b)) : {Nat.is_le(Nat.add(a, Nat.add(b, c)), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(b, c), Nat.add(c, b), nat_add_comm(b, c)) : {Nat.is_le(Nat.add(a, _), Nat.add(a, Nat.add(c, b))) == True{} : Bool}
  le_refl(Nat.add(a, Nat.add(c, b)))

# ============================================================================
# 2. Context Lookup, Weakening, Closedness, and Substitution Typing
# ============================================================================

def get_append_left(pre: List<&2, Core.Ty>, +post: List<&2, Core.Ty>, ix: Nat, +ty: Core.Ty,
  e: {List.get(&2, Core.Ty, pre, ix) == Some{ty} : Maybe<&2, Core.Ty>})
  -> {List.get(&2, Core.Ty, List.append(&2, Core.Ty, pre, post), ix) == Some{ty} : Maybe<&2, Core.Ty>}:
  match pre ix:
    case Nil{} _: Empty.absurd({List.get(&2, Core.Ty, post, ix) == Some{ty} : Maybe<&2, Core.Ty>}, none_some_clash(Core.Ty, ty, e))
    case h <> t 0n: e
    case h <> t 1n+p: get_append_left(t, post, p, ty, e)

def weaken_append(t: Core.Term, +pre: List<&2, Core.Ty>, +post: List<&2, Core.Ty>, +ty: Core.Ty,
  ht: Core.HasType(pre, t, ty)) -> Core.HasType(List.append(&2, Core.Ty, pre, post), t, ty):
  match t:
    case Core.Var{ix}: get_append_left(pre, post, ix, ty, ht)
    case Core.MkUnit{}: ht
    case Core.B0{}: ht
    case Core.B1{}: ht
    case Core.If{c, t0, t1}:
      match ht:
        case Tuple{hc, Tuple{h0, h1}}:
          Tuple{weaken_append(c, pre, post, Core.TBit{}, hc),
            Tuple{weaken_append(t0, pre, post, ty, h0), weaken_append(t1, pre, post, ty, h1)}}
    case Core.MkPair{a, b}:
      match ty:
        case Core.TPair{ta, tb}:
          match ht:
            case Tuple{ha, hb}:
              Tuple{weaken_append(a, pre, post, ta, ha), weaken_append(b, pre, post, tb, hb)}
        case Core.TEmpty{}: ht
        case Core.TUnit{}: ht
        case Core.TBit{}: ht
        case Core.TFun{_, _}: ht
        case Core.TEq{_, _}: ht
    case Core.LetPair{s, b}:
      match ht:
        case Tuple{+ta, Tuple{+tb, Tuple{hs, hb}}}:
          Tuple{ta, Tuple{tb, Tuple{weaken_append(s, pre, post, Core.TPair{ta, tb}, hs),
            weaken_append(b, ta <> tb <> pre, post, ty, hb)}}}
    case Core.Lam{dom, b}:
      match ty:
        case Core.TFun{a, cod}:
          match ht:
            case Tuple{eq, hb}:
              Tuple{eq, weaken_append(b, dom <> pre, post, cod, hb)}
        case Core.TEmpty{}: ht
        case Core.TUnit{}: ht
        case Core.TBit{}: ht
        case Core.TPair{_, _}: ht
        case Core.TEq{_, _}: ht
    case Core.Apply{f, x}:
      match ht:
        case Tuple{+dom, Tuple{hf, hx}}:
          Tuple{dom, Tuple{weaken_append(f, pre, post, Core.TFun{dom, ty}, hf),
            weaken_append(x, pre, post, dom, hx)}}
    case Core.Rfl{}:
      match ty:
        case Core.TEq{_, _}: ht
        case Core.TEmpty{}: ht
        case Core.TUnit{}: ht
        case Core.TBit{}: ht
        case Core.TPair{_, _}: ht
        case Core.TFun{_, _}: ht
    case Core.Rwt{e, b}:
      match ht:
        case Tuple{+a, Tuple{he, hb}}:
          Tuple{a, Tuple{weaken_append(e, pre, post, Core.TEq{a, ty}, he),
            weaken_append(b, pre, post, a, hb)}}

def get_ge_len(ctx: List<&2, Core.Ty>, k: Nat, le: {Nat.is_le(List.length(&2, Core.Ty, ctx), k) == True{} : Bool})
  -> {List.get(&2, Core.Ty, ctx, k) == None{} : Maybe<&2, Core.Ty>}:
  match ctx k:
    case Nil{} _: {==}
    case h <> t 0n: Empty.absurd({Some{h} == None{} : Maybe<&2, Core.Ty>}, bool_clash_l(le))
    case h <> t 1n+kp: get_ge_len(t, kp, le)

def cmp_eq_implies_eq(a: Nat, b: Nat, e: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: Empty.absurd({0n == 1n+bp : Nat}, bool_clash_l(e))
    case 1n+ap 0n: Empty.absurd({1n+ap == 0n : Nat}, bool_clash_l(e))
    case 1n+ap 1n+bp:
      %cmp_eq_implies_eq(ap, bp, e) : {1n+ap == 1n+_ : Nat}
      {==}

def bool_to_nat_if_false(b: Bool, nf: {b == True{} : Bool} -> Empty) -> {Core.bool_to_nat(b) == 0n : Nat}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({1n == 0n : Nat}, nf({==}))

def closed_uses_zero_var(+ctx: List<&2, Core.Ty>, +ix: Nat, +k: Nat, +ty: Core.Ty,
  ht: {List.get(&2, Core.Ty, ctx, ix) == Some{ty} : Maybe<&2, Core.Ty>},
  le: {Nat.is_le(List.length(&2, Core.Ty, ctx), k) == True{} : Bool})
  -> {Core.bool_to_nat(Nat.is_eq(ix, k)) == 0n : Nat}:
  bool_to_nat_if_false(Nat.is_eq(ix, k),
    eq_b =>
      none_some_clash(Core.Ty, ty,
        Equal.trans(Maybe<&2, Core.Ty>, None{}, List.get(&2, Core.Ty, ctx, ix), Some{ty},
          Equal.sym(Maybe<&2, Core.Ty>, List.get(&2, Core.Ty, ctx, ix), None{},
            Equal.trans(Maybe<&2, Core.Ty>, List.get(&2, Core.Ty, ctx, ix), List.get(&2, Core.Ty, ctx, k), None{},
              Equal.cong(Nat, Maybe<&2, Core.Ty>, n => List.get(&2, Core.Ty, ctx, n), ix, k, cmp_eq_implies_eq(ix, k, eq_b)),
              get_ge_len(ctx, k, le))),
          ht)))

def closed_uses_zero(t: Core.Term, +ctx: List<&2, Core.Ty>, +ty: Core.Ty, +k: Nat,
  ht: Core.HasType(ctx, t, ty),
  +le: {Nat.is_le(List.length(&2, Core.Ty, ctx), k) == True{} : Bool})
  -> {Core.uses(t, k) == 0n : Nat}:
  match t:
    case Core.Var{ix}: closed_uses_zero_var(ctx, ix, k, ty, ht, le)
    case Core.MkUnit{}: {==}
    case Core.B0{}: {==}
    case Core.B1{}: {==}
    case Core.If{+c, +t0, +t1}:
      match ht:
        case Tuple{hc, Tuple{h0, h1}}:
          %Equal.sym(Nat, Core.uses(c, k), 0n, closed_uses_zero(c, ctx, Core.TBit{}, k, hc, le)) : {Nat.add(_, Nat.max(Core.uses(t0, k), Core.uses(t1, k))) == 0n : Nat}
          %Equal.sym(Nat, Core.uses(t0, k), 0n, closed_uses_zero(t0, ctx, ty, k, h0, le)) : {Nat.max(_, Core.uses(t1, k)) == 0n : Nat}
          %Equal.sym(Nat, Core.uses(t1, k), 0n, closed_uses_zero(t1, ctx, ty, k, h1, le)) : {Nat.max(0n, _) == 0n : Nat}
          {==}
    case Core.MkPair{+a, +b}:
      match ty:
        case Core.TPair{ta, tb}:
          match ht:
            case Tuple{ha, hb}:
              %Equal.sym(Nat, Core.uses(a, k), 0n, closed_uses_zero(a, ctx, ta, k, ha, le)) : {Nat.add(_, Core.uses(b, k)) == 0n : Nat}
              %Equal.sym(Nat, Core.uses(b, k), 0n, closed_uses_zero(b, ctx, tb, k, hb, le)) : {Nat.add(0n, _) == 0n : Nat}
              {==}
        case Core.TEmpty{}: Empty.absurd({Core.uses(Core.MkPair{a, b}, k) == 0n : Nat}, ht)
        case Core.TUnit{}: Empty.absurd({Core.uses(Core.MkPair{a, b}, k) == 0n : Nat}, ht)
        case Core.TBit{}: Empty.absurd({Core.uses(Core.MkPair{a, b}, k) == 0n : Nat}, ht)
        case Core.TFun{_, _}: Empty.absurd({Core.uses(Core.MkPair{a, b}, k) == 0n : Nat}, ht)
        case Core.TEq{_, _}: Empty.absurd({Core.uses(Core.MkPair{a, b}, k) == 0n : Nat}, ht)
    case Core.LetPair{+s, +b}:
      match ht:
        case Tuple{+ta, Tuple{+tb, Tuple{hs, hb}}}:
          %Equal.sym(Nat, Core.uses(s, k), 0n, closed_uses_zero(s, ctx, Core.TPair{ta, tb}, k, hs, le)) : {Nat.add(_, Core.uses(b, 2n+k)) == 0n : Nat}
          %Equal.sym(Nat, Core.uses(b, 2n+k), 0n, closed_uses_zero(b, ta <> tb <> ctx, ty, 2n+k, hb, le)) : {Nat.add(0n, _) == 0n : Nat}
          {==}
    case Core.Lam{dom, b}:
      match ty:
        case Core.TFun{a, cod}:
          match ht:
            case Tuple{_, hb}:
              closed_uses_zero(b, dom <> ctx, cod, 1n+k, hb, le)
        case Core.TEmpty{}: Empty.absurd({Core.uses(Core.Lam{dom, b}, k) == 0n : Nat}, ht)
        case Core.TUnit{}: Empty.absurd({Core.uses(Core.Lam{dom, b}, k) == 0n : Nat}, ht)
        case Core.TBit{}: Empty.absurd({Core.uses(Core.Lam{dom, b}, k) == 0n : Nat}, ht)
        case Core.TPair{_, _}: Empty.absurd({Core.uses(Core.Lam{dom, b}, k) == 0n : Nat}, ht)
        case Core.TEq{_, _}: Empty.absurd({Core.uses(Core.Lam{dom, b}, k) == 0n : Nat}, ht)
    case Core.Apply{+f, +x}:
      match ht:
        case Tuple{+dom, Tuple{hf, hx}}:
          %Equal.sym(Nat, Core.uses(f, k), 0n, closed_uses_zero(f, ctx, Core.TFun{dom, ty}, k, hf, le)) : {Nat.add(_, Core.uses(x, k)) == 0n : Nat}
          %Equal.sym(Nat, Core.uses(x, k), 0n, closed_uses_zero(x, ctx, dom, k, hx, le)) : {Nat.add(0n, _) == 0n : Nat}
          {==}
    case Core.Rfl{}: {==}
    case Core.Rwt{+e, +b}:
      match ht:
        case Tuple{+a, Tuple{he, hb}}:
          %Equal.sym(Nat, Core.uses(e, k), 0n, closed_uses_zero(e, ctx, Core.TEq{a, ty}, k, he, le)) : {Nat.add(_, Core.uses(b, k)) == 0n : Nat}
          %Equal.sym(Nat, Core.uses(b, k), 0n, closed_uses_zero(b, ctx, a, k, hb, le)) : {Nat.add(0n, _) == 0n : Nat}
          {==}

def subst_var_lt(pre: List<&2, Core.Ty>, +dom: Core.Ty, +post: List<&2, Core.Ty>, ix: Nat, +ty: Core.Ty,
  ec: {Nat.cmp(ix, List.length(&2, Core.Ty, pre)) == LT{} : Cmp},
  ht: {List.get(&2, Core.Ty, List.append(&2, Core.Ty, pre, dom <> post), ix) == Some{ty} : Maybe<&2, Core.Ty>})
  -> {List.get(&2, Core.Ty, List.append(&2, Core.Ty, pre, post), ix) == Some{ty} : Maybe<&2, Core.Ty>}:
  match pre ix:
    case Nil{} 0n: Empty.absurd({List.get(&2, Core.Ty, post, 0n) == Some{ty} : Maybe<&2, Core.Ty>}, cmp_eq_lt(ec))
    case Nil{} 1n+p: Empty.absurd({List.get(&2, Core.Ty, post, 1n+p) == Some{ty} : Maybe<&2, Core.Ty>}, cmp_lt_gt(Equal.sym(Cmp, GT{}, LT{}, ec)))
    case h <> t 0n: ht
    case h <> t 1n+p: subst_var_lt(t, dom, post, p, ty, ec, ht)

def subst_var_eq(pre: List<&2, Core.Ty>, +dom: Core.Ty, +post: List<&2, Core.Ty>, ix: Nat, +ty: Core.Ty,
  ec: {Nat.cmp(ix, List.length(&2, Core.Ty, pre)) == EQ{} : Cmp},
  ht: {List.get(&2, Core.Ty, List.append(&2, Core.Ty, pre, dom <> post), ix) == Some{ty} : Maybe<&2, Core.Ty>})
  -> {dom == ty : Core.Ty}:
  match pre ix:
    case Nil{} 0n: some_inj(Core.Ty, dom, ty, ht)
    case Nil{} 1n+p: Empty.absurd({dom == ty : Core.Ty}, cmp_eq_gt(Equal.sym(Cmp, GT{}, EQ{}, ec)))
    case h <> t 0n: Empty.absurd({dom == ty : Core.Ty}, cmp_eq_lt(Equal.sym(Cmp, LT{}, EQ{}, ec)))
    case h <> t 1n+p: subst_var_eq(t, dom, post, p, ty, ec, ht)

def cmp_zero_gt(n: Nat, ec: {Nat.cmp(0n, n) == GT{} : Cmp}) -> Empty:
  match n:
    case 0n: cmp_eq_gt(ec)
    case 1n+_: cmp_lt_gt(ec)

def subst_var_gt(pre: List<&2, Core.Ty>, +dom: Core.Ty, +post: List<&2, Core.Ty>, p: Nat, +ty: Core.Ty,
  ec: {Nat.cmp(p, List.length(&2, Core.Ty, pre)) == GT{} : Cmp},
  ht: {List.get(&2, Core.Ty, List.append(&2, Core.Ty, pre, dom <> post), p) == Some{ty} : Maybe<&2, Core.Ty>})
  -> {List.get(&2, Core.Ty, List.append(&2, Core.Ty, pre, post), Core.pred_nat(p)) == Some{ty} : Maybe<&2, Core.Ty>}:
  match pre p:
    case Nil{} 0n: Empty.absurd({List.get(&2, Core.Ty, post, 0n) == Some{ty} : Maybe<&2, Core.Ty>}, cmp_eq_gt(ec))
    case Nil{} 1n+q: ht
    case h <> t 0n: Empty.absurd({Some{h} == Some{ty} : Maybe<&2, Core.Ty>}, cmp_lt_gt(ec))
    case h <> t 1n+0n: Empty.absurd({Some{h} == Some{ty} : Maybe<&2, Core.Ty>}, cmp_zero_gt(List.length(&2, Core.Ty, t), ec))
    case h <> t 2n+r: subst_var_gt(t, dom, post, 1n+r, ty, ec, ht)

def subst_var_ty_go(c: Cmp, +pre: List<&2, Core.Ty>, +dom: Core.Ty, +post: List<&2, Core.Ty>, +ix: Nat, +v: Core.Term, +ty: Core.Ty,
  ec: {Nat.cmp(ix, List.length(&2, Core.Ty, pre)) == c : Cmp},
  ht: {List.get(&2, Core.Ty, List.append(&2, Core.Ty, pre, dom <> post), ix) == Some{ty} : Maybe<&2, Core.Ty>},
  hv: Core.HasType(Nil{}, v, dom))
  -> Core.HasType(List.append(&2, Core.Ty, pre, post), Core.subst_cmp(c, ix, v), ty):
  match c:
    case LT{}: subst_var_lt(pre, dom, post, ix, ty, ec, ht)
    case EQ{}:
      cast_has_type(List.append(&2, Core.Ty, pre, post), v, dom, ty,
        subst_var_eq(pre, dom, post, ix, ty, ec, ht),
        weaken_append(v, Nil{}, List.append(&2, Core.Ty, pre, post), dom, hv))
    case GT{}: subst_var_gt(pre, dom, post, ix, ty, ec, ht)

def subst_has_type(t: Core.Term, +pre: List<&2, Core.Ty>, +dom: Core.Ty, +post: List<&2, Core.Ty>,
  +v: Core.Term, +ty: Core.Ty,
  ht: Core.HasType(List.append(&2, Core.Ty, pre, dom <> post), t, ty),
  +hv: Core.HasType(Nil{}, v, dom))
  -> Core.HasType(List.append(&2, Core.Ty, pre, post), Core.subst(t, List.length(&2, Core.Ty, pre), v), ty):
  match t:
    case Core.Var{+ix}:
      subst_var_ty_go(Nat.cmp(ix, List.length(&2, Core.Ty, pre)), pre, dom, post, ix, v, ty, {==}, ht, hv)
    case Core.MkUnit{}: ht
    case Core.B0{}: ht
    case Core.B1{}: ht
    case Core.If{c, t0, t1}:
      match ht:
        case Tuple{hc, Tuple{h0, h1}}:
          Tuple{subst_has_type(c, pre, dom, post, v, Core.TBit{}, hc, hv),
            Tuple{subst_has_type(t0, pre, dom, post, v, ty, h0, hv),
                  subst_has_type(t1, pre, dom, post, v, ty, h1, hv)}}
    case Core.MkPair{a, b}:
      match ty:
        case Core.TPair{ta, tb}:
          match ht:
            case Tuple{ha, hb}:
              Tuple{subst_has_type(a, pre, dom, post, v, ta, ha, hv),
                    subst_has_type(b, pre, dom, post, v, tb, hb, hv)}
        case Core.TEmpty{}: ht
        case Core.TUnit{}: ht
        case Core.TBit{}: ht
        case Core.TFun{_, _}: ht
        case Core.TEq{_, _}: ht
    case Core.LetPair{s, b}:
      match ht:
        case Tuple{+ta, Tuple{+tb, Tuple{hs, hb}}}:
          Tuple{ta, Tuple{tb, Tuple{
            subst_has_type(s, pre, dom, post, v, Core.TPair{ta, tb}, hs, hv),
            subst_has_type(b, ta <> tb <> pre, dom, post, v, ty, hb, hv)}}}
    case Core.Lam{d, b}:
      match ty:
        case Core.TFun{a, cod}:
          match ht:
            case Tuple{eq, hb}:
              Tuple{eq, subst_has_type(b, d <> pre, dom, post, v, cod, hb, hv)}
        case Core.TEmpty{}: ht
        case Core.TUnit{}: ht
        case Core.TBit{}: ht
        case Core.TPair{_, _}: ht
        case Core.TEq{_, _}: ht
    case Core.Apply{f, x}:
      match ht:
        case Tuple{+da, Tuple{hf, hx}}:
          Tuple{da, Tuple{
            subst_has_type(f, pre, dom, post, v, Core.TFun{da, ty}, hf, hv),
            subst_has_type(x, pre, dom, post, v, da, hx, hv)}}
    case Core.Rfl{}:
      match ty:
        case Core.TEq{_, _}: ht
        case Core.TEmpty{}: ht
        case Core.TUnit{}: ht
        case Core.TBit{}: ht
        case Core.TPair{_, _}: ht
        case Core.TFun{_, _}: ht
    case Core.Rwt{e, b}:
      match ht:
        case Tuple{+a, Tuple{he, hb}}:
          Tuple{a, Tuple{
            subst_has_type(e, pre, dom, post, v, Core.TEq{a, ty}, he, hv),
            subst_has_type(b, pre, dom, post, v, a, hb, hv)}}

# ============================================================================
# 3. Affinity (uses/live) and Strict Measure Decrease on Every Small Step
# ============================================================================

def bump_cmp(c: Cmp, +j: Nat) -> Nat:
  match c:
    case LT{}: j
    case EQ{}: 1n+j
    case GT{}: 1n+j

def bump(+k: Nat, +j: Nat) -> Nat:
  bump_cmp(Nat.cmp(j, k), j)

def bump_succ_go(c: Cmp, +j: Nat) -> {bump_cmp(c, 1n+j) == 1n+bump_cmp(c, j) : Nat}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def bump_succ(+k: Nat, +j: Nat) -> {bump(1n+k, 1n+j) == 1n+bump(k, j) : Nat}:
  bump_succ_go(Nat.cmp(j, k), j)

def uses_subst_var_lt(i: Nat, k: Nat, j: Nat, e_ik: {Nat.cmp(i, k) == LT{} : Cmp})
  -> {Nat.is_eq(i, j) == Nat.is_eq(i, bump(k, j)) : Bool}:
  match i k j:
    case 0n 0n _: Empty.absurd({Nat.is_eq(0n, j) == Nat.is_eq(0n, bump(0n, j)) : Bool}, cmp_eq_lt(e_ik))
    case 0n 1n+kp 0n: {==}
    case 0n 1n++kp 1n++jp:
      %Equal.sym(Nat, bump(1n+kp, 1n+jp), 1n+bump(kp, jp), bump_succ(kp, jp)) : {False{} == Nat.is_eq(0n, _) : Bool}
      {==}
    case 1n+ip 0n _: Empty.absurd({Nat.is_eq(1n+ip, j) == Nat.is_eq(1n+ip, bump(0n, j)) : Bool}, cmp_lt_gt(Equal.sym(Cmp, GT{}, LT{}, e_ik)))
    case 1n+ip 1n+kp 0n: {==}
    case 1n++ip 1n++kp 1n++jp:
      %Equal.sym(Nat, bump(1n+kp, 1n+jp), 1n+bump(kp, jp), bump_succ(kp, jp)) : {Nat.is_eq(ip, jp) == Nat.is_eq(1n+ip, _) : Bool}
      uses_subst_var_lt(ip, kp, jp, e_ik)

def uses_subst_var_eq(i: Nat, k: Nat, j: Nat, e_ik: {Nat.cmp(i, k) == EQ{} : Cmp})
  -> {Nat.is_eq(i, bump(k, j)) == False{} : Bool}:
  match i k j:
    case 0n 0n 0n: {==}
    case 0n 0n 1n+jp: {==}
    case 0n 1n+kp _: Empty.absurd({Nat.is_eq(0n, bump(1n+kp, j)) == False{} : Bool}, cmp_eq_lt(Equal.sym(Cmp, LT{}, EQ{}, e_ik)))
    case 1n+ip 0n _: Empty.absurd({Nat.is_eq(1n+ip, bump(0n, j)) == False{} : Bool}, cmp_eq_gt(Equal.sym(Cmp, GT{}, EQ{}, e_ik)))
    case 1n+ip 1n+kp 0n: {==}
    case 1n++ip 1n++kp 1n++jp:
      %Equal.sym(Nat, bump(1n+kp, 1n+jp), 1n+bump(kp, jp), bump_succ(kp, jp)) : {Nat.is_eq(1n+ip, _) == False{} : Bool}
      uses_subst_var_eq(ip, kp, jp, e_ik)

def uses_subst_var_gt(i: Nat, k: Nat, j: Nat, e_ik: {Nat.cmp(i, k) == GT{} : Cmp})
  -> {Nat.is_eq(Core.pred_nat(i), j) == Nat.is_eq(i, bump(k, j)) : Bool}:
  match i k j:
    case 0n 0n _: Empty.absurd({Nat.is_eq(0n, j) == Nat.is_eq(0n, bump(0n, j)) : Bool}, cmp_eq_gt(e_ik))
    case 0n 1n+kp _: Empty.absurd({Nat.is_eq(0n, j) == Nat.is_eq(0n, bump(1n+kp, j)) : Bool}, cmp_lt_gt(e_ik))
    case 1n+ip 0n 0n: {==}
    case 1n+ip 0n 1n+jp: {==}
    case 1n+0n 1n+kp _: Empty.absurd({Nat.is_eq(0n, j) == Nat.is_eq(1n, bump(1n+kp, j)) : Bool}, cmp_zero_gt(kp, e_ik))
    case 2n+r 1n+kp 0n: {==}
    case 2n++r 1n++kp 1n++jp:
      %Equal.sym(Nat, bump(1n+kp, 1n+jp), 1n+bump(kp, jp), bump_succ(kp, jp)) : {Nat.is_eq(1n+r, 1n+jp) == Nat.is_eq(2n+r, _) : Bool}
      uses_subst_var_gt(1n+r, kp, jp, e_ik)

def uses_subst_var_go(c: Cmp, +i: Nat, +k: Nat, +j: Nat, +v: Core.Term, +tv: Core.Ty,
  ec: {Nat.cmp(i, k) == c : Cmp},
  hv: Core.HasType(Nil{}, v, tv))
  -> {Core.uses(Core.subst_cmp(c, i, v), j) == Core.bool_to_nat(Nat.is_eq(i, bump(k, j))) : Nat}:
  match c:
    case LT{}:
      Equal.cong(Bool, Nat, Core.bool_to_nat, Nat.is_eq(i, j), Nat.is_eq(i, bump(k, j)), uses_subst_var_lt(i, k, j, ec))
    case EQ{}:
      %Equal.sym(Bool, Nat.is_eq(i, bump(k, j)), False{}, uses_subst_var_eq(i, k, j, ec)) : {Core.uses(v, j) == Core.bool_to_nat(_) : Nat}
      closed_uses_zero(v, Nil{}, tv, j, hv, le_zero_l(j))
    case GT{}:
      Equal.cong(Bool, Nat, Core.bool_to_nat, Nat.is_eq(Core.pred_nat(i), j), Nat.is_eq(i, bump(k, j)), uses_subst_var_gt(i, k, j, ec))

def uses_subst(t: Core.Term, +k: Nat, +j: Nat, +v: Core.Term, +tv: Core.Ty,
  +hv: Core.HasType(Nil{}, v, tv))
  -> {Core.uses(Core.subst(t, k, v), j) == Core.uses(t, bump(k, j)) : Nat}:
  match t:
    case Core.Var{+i}: uses_subst_var_go(Nat.cmp(i, k), i, k, j, v, tv, {==}, hv)
    case Core.MkUnit{}: {==}
    case Core.B0{}: {==}
    case Core.B1{}: {==}
    case Core.If{+c, +t0, +t1}:
      add_eq(Core.uses(Core.subst(c, k, v), j), Core.uses(c, bump(k, j)),
             Nat.max(Core.uses(Core.subst(t0, k, v), j), Core.uses(Core.subst(t1, k, v), j)),
             Nat.max(Core.uses(t0, bump(k, j)), Core.uses(t1, bump(k, j))),
             uses_subst(c, k, j, v, tv, hv),
             max_eq(Core.uses(Core.subst(t0, k, v), j), Core.uses(t0, bump(k, j)),
                    Core.uses(Core.subst(t1, k, v), j), Core.uses(t1, bump(k, j)),
                    uses_subst(t0, k, j, v, tv, hv), uses_subst(t1, k, j, v, tv, hv)))
    case Core.MkPair{+a, +b}:
      add_eq(Core.uses(Core.subst(a, k, v), j), Core.uses(a, bump(k, j)),
             Core.uses(Core.subst(b, k, v), j), Core.uses(b, bump(k, j)),
             uses_subst(a, k, j, v, tv, hv), uses_subst(b, k, j, v, tv, hv))
    case Core.LetPair{+s, +b}:
      add_eq(Core.uses(Core.subst(s, k, v), j), Core.uses(s, bump(k, j)),
             Core.uses(Core.subst(b, 2n+k, v), 2n+j), Core.uses(b, 2n+bump(k, j)),
             uses_subst(s, k, j, v, tv, hv),
             Equal.trans(Nat, Core.uses(Core.subst(b, 2n+k, v), 2n+j), Core.uses(b, bump(2n+k, 2n+j)), Core.uses(b, 2n+bump(k, j)),
               uses_subst(b, 2n+k, 2n+j, v, tv, hv),
               Equal.cong(Nat, Nat, m => Core.uses(b, m), bump(2n+k, 2n+j), 2n+bump(k, j),
                 Equal.trans(Nat, bump(2n+k, 2n+j), 1n+bump(1n+k, 1n+j), 2n+bump(k, j),
                   bump_succ(1n+k, 1n+j),
                   Equal.cong(Nat, Nat, n => 1n+n, bump(1n+k, 1n+j), 1n+bump(k, j), bump_succ(k, j))))))
    case Core.Lam{_, +b}:
      Equal.trans(Nat, Core.uses(Core.subst(b, 1n+k, v), 1n+j), Core.uses(b, bump(1n+k, 1n+j)), Core.uses(b, 1n+bump(k, j)),
        uses_subst(b, 1n+k, 1n+j, v, tv, hv),
        Equal.cong(Nat, Nat, m => Core.uses(b, m), bump(1n+k, 1n+j), 1n+bump(k, j), bump_succ(k, j)))
    case Core.Apply{+f, +x}:
      add_eq(Core.uses(Core.subst(f, k, v), j), Core.uses(f, bump(k, j)),
             Core.uses(Core.subst(x, k, v), j), Core.uses(x, bump(k, j)),
             uses_subst(f, k, j, v, tv, hv), uses_subst(x, k, j, v, tv, hv))
    case Core.Rfl{}: {==}
    case Core.Rwt{+e, +b}:
      add_eq(Core.uses(Core.subst(e, k, v), j), Core.uses(e, bump(k, j)),
             Core.uses(Core.subst(b, k, v), j), Core.uses(b, bump(k, j)),
             uses_subst(e, k, j, v, tv, hv), uses_subst(b, k, j, v, tv, hv))

def live_subst_var(c: Cmp, +i: Nat, +v: Core.Term, lv: {Core.live(v) == True{} : Bool})
  -> {Core.live(Core.subst_cmp(c, i, v)) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: lv
    case GT{}: {==}

def live_subst(t: Core.Term, +k: Nat, +v: Core.Term, +tv: Core.Ty,
  +lt: {Core.live(t) == True{} : Bool},
  +lv: {Core.live(v) == True{} : Bool},
  +hv: Core.HasType(Nil{}, v, tv))
  -> {Core.live(Core.subst(t, k, v)) == True{} : Bool}:
  match t:
    case Core.Var{+i}: live_subst_var(Nat.cmp(i, k), i, v, lv)
    case Core.MkUnit{}: {==}
    case Core.B0{}: {==}
    case Core.B1{}: {==}
    case Core.If{+c, +t0, +t1}:
      +lc = bool_and_l(Core.live(c), Bool.and(Core.live(t0), Core.live(t1)), lt)
      +l01 = bool_and_r(Core.live(c), Bool.and(Core.live(t0), Core.live(t1)), lt)
      +l0 = bool_and_l(Core.live(t0), Core.live(t1), l01)
      +l1 = bool_and_r(Core.live(t0), Core.live(t1), l01)
      bool_and_intro(Core.live(Core.subst(c, k, v)), Bool.and(Core.live(Core.subst(t0, k, v)), Core.live(Core.subst(t1, k, v))),
        live_subst(c, k, v, tv, lc, lv, hv),
        bool_and_intro(Core.live(Core.subst(t0, k, v)), Core.live(Core.subst(t1, k, v)),
          live_subst(t0, k, v, tv, l0, lv, hv), live_subst(t1, k, v, tv, l1, lv, hv)))
    case Core.MkPair{+a, +b}:
      +la = bool_and_l(Core.live(a), Core.live(b), lt)
      +lb = bool_and_r(Core.live(a), Core.live(b), lt)
      bool_and_intro(Core.live(Core.subst(a, k, v)), Core.live(Core.subst(b, k, v)),
        live_subst(a, k, v, tv, la, lv, hv), live_subst(b, k, v, tv, lb, lv, hv))
    case Core.LetPair{+s, +b}:
      +ls = bool_and_l(Core.live(s), Bool.and(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n))), lt)
      +r1 = bool_and_r(Core.live(s), Bool.and(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n))), lt)
      +lb = bool_and_l(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n)), r1)
      +r2 = bool_and_r(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n)), r1)
      +u0 = bool_and_l(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n), r2)
      +u1 = bool_and_r(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n), r2)
      +eu0 = uses_subst(b, 2n+k, 0n, v, tv, hv)
      +eu1 = uses_subst(b, 2n+k, 1n, v, tv, hv)
      +nu0 = Equal.trans(Bool, Nat.is_le(Core.uses(Core.subst(b, 2n+k, v), 0n), 1n), Nat.is_le(Core.uses(b, 0n), 1n), True{},
               Equal.cong(Nat, Bool, n => Nat.is_le(n, 1n), Core.uses(Core.subst(b, 2n+k, v), 0n), Core.uses(b, 0n), eu0), u0)
      +nu1 = Equal.trans(Bool, Nat.is_le(Core.uses(Core.subst(b, 2n+k, v), 1n), 1n), Nat.is_le(Core.uses(b, 1n), 1n), True{},
               Equal.cong(Nat, Bool, n => Nat.is_le(n, 1n), Core.uses(Core.subst(b, 2n+k, v), 1n), Core.uses(b, 1n), eu1), u1)
      bool_and_intro(Core.live(Core.subst(s, k, v)),
        Bool.and(Core.live(Core.subst(b, 2n+k, v)), Bool.and(Nat.is_le(Core.uses(Core.subst(b, 2n+k, v), 0n), 1n), Nat.is_le(Core.uses(Core.subst(b, 2n+k, v), 1n), 1n))),
        live_subst(s, k, v, tv, ls, lv, hv),
        bool_and_intro(Core.live(Core.subst(b, 2n+k, v)),
          Bool.and(Nat.is_le(Core.uses(Core.subst(b, 2n+k, v), 0n), 1n), Nat.is_le(Core.uses(Core.subst(b, 2n+k, v), 1n), 1n)),
          live_subst(b, 2n+k, v, tv, lb, lv, hv),
          bool_and_intro(Nat.is_le(Core.uses(Core.subst(b, 2n+k, v), 0n), 1n), Nat.is_le(Core.uses(Core.subst(b, 2n+k, v), 1n), 1n), nu0, nu1)))
    case Core.Lam{_, +b}:
      +lb = bool_and_l(Core.live(b), Nat.is_le(Core.uses(b, 0n), 1n), lt)
      +u0 = bool_and_r(Core.live(b), Nat.is_le(Core.uses(b, 0n), 1n), lt)
      +eu0 = uses_subst(b, 1n+k, 0n, v, tv, hv)
      +nu0 = Equal.trans(Bool, Nat.is_le(Core.uses(Core.subst(b, 1n+k, v), 0n), 1n), Nat.is_le(Core.uses(b, 0n), 1n), True{},
               Equal.cong(Nat, Bool, n => Nat.is_le(n, 1n), Core.uses(Core.subst(b, 1n+k, v), 0n), Core.uses(b, 0n), eu0), u0)
      bool_and_intro(Core.live(Core.subst(b, 1n+k, v)), Nat.is_le(Core.uses(Core.subst(b, 1n+k, v), 0n), 1n),
        live_subst(b, 1n+k, v, tv, lb, lv, hv), nu0)
    case Core.Apply{+f, +x}:
      +lf = bool_and_l(Core.live(f), Core.live(x), lt)
      +lx = bool_and_r(Core.live(f), Core.live(x), lt)
      bool_and_intro(Core.live(Core.subst(f, k, v)), Core.live(Core.subst(x, k, v)),
        live_subst(f, k, v, tv, lf, lv, hv), live_subst(x, k, v, tv, lx, lv, hv))
    case Core.Rfl{}: {==}
    case Core.Rwt{+e, +b}:
      +le = bool_and_l(Core.live(e), Core.live(b), lt)
      +lb = bool_and_r(Core.live(e), Core.live(b), lt)
      bool_and_intro(Core.live(Core.subst(e, k, v)), Core.live(Core.subst(b, k, v)),
        live_subst(e, k, v, tv, le, lv, hv), live_subst(b, k, v, tv, lb, lv, hv))

def weight_subst_unused_var(c: Cmp, +i: Nat, +k: Nat, +v: Core.Term,
  ec: {Nat.cmp(i, k) == c : Cmp},
  u0: {Core.bool_to_nat(Nat.is_eq(i, k)) == 0n : Nat})
  -> {Core.weight(Core.subst_cmp(c, i, v)) == 1n : Nat}:
  match c:
    case LT{}: {==}
    case EQ{}:
      +eq1 = Equal.trans(Nat, 1n, Core.bool_to_nat(Cmp.is_eq(Nat.cmp(i, k))), 0n,
               Equal.sym(Nat, Core.bool_to_nat(Cmp.is_eq(Nat.cmp(i, k))), 1n,
                 Equal.cong(Cmp, Nat, x => Core.bool_to_nat(Cmp.is_eq(x)), Nat.cmp(i, k), EQ{}, ec)),
               u0)
      Empty.absurd({Core.weight(v) == 1n : Nat}, nat_zero_succ(0n, Equal.sym(Nat, 1n, 0n, eq1)))
    case GT{}: {==}

def weight_subst_unused(t: Core.Term, +k: Nat, +v: Core.Term,
  +u0: {Core.uses(t, k) == 0n : Nat})
  -> {Core.weight(Core.subst(t, k, v)) == Core.weight(t) : Nat}:
  match t:
    case Core.Var{+i}: weight_subst_unused_var(Nat.cmp(i, k), i, k, v, {==}, u0)
    case Core.MkUnit{}: {==}
    case Core.B0{}: {==}
    case Core.B1{}: {==}
    case Core.If{+c, +t0, +t1}:
      +uc = add_zero_l(Core.uses(c, k), Nat.max(Core.uses(t0, k), Core.uses(t1, k)), u0)
      +um = add_zero_r(Core.uses(c, k), Nat.max(Core.uses(t0, k), Core.uses(t1, k)), u0)
      +u_t0 = max_zero_l(Core.uses(t0, k), Core.uses(t1, k), um)
      +u_t1 = max_zero_r(Core.uses(t0, k), Core.uses(t1, k), um)
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.weight(Core.subst(c, k, v)), Nat.max(Core.weight(Core.subst(t0, k, v)), Core.weight(Core.subst(t1, k, v)))),
        Nat.add(Core.weight(c), Nat.max(Core.weight(t0), Core.weight(t1))),
        add_eq(Core.weight(Core.subst(c, k, v)), Core.weight(c),
               Nat.max(Core.weight(Core.subst(t0, k, v)), Core.weight(Core.subst(t1, k, v))),
               Nat.max(Core.weight(t0), Core.weight(t1)),
               weight_subst_unused(c, k, v, uc),
               max_eq(Core.weight(Core.subst(t0, k, v)), Core.weight(t0),
                      Core.weight(Core.subst(t1, k, v)), Core.weight(t1),
                      weight_subst_unused(t0, k, v, u_t0), weight_subst_unused(t1, k, v, u_t1))))
    case Core.MkPair{+a, +b}:
      +ua = add_zero_l(Core.uses(a, k), Core.uses(b, k), u0)
      +ub = add_zero_r(Core.uses(a, k), Core.uses(b, k), u0)
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.weight(Core.subst(a, k, v)), Core.weight(Core.subst(b, k, v))),
        Nat.add(Core.weight(a), Core.weight(b)),
        add_eq(Core.weight(Core.subst(a, k, v)), Core.weight(a),
               Core.weight(Core.subst(b, k, v)), Core.weight(b),
               weight_subst_unused(a, k, v, ua), weight_subst_unused(b, k, v, ub)))
    case Core.LetPair{+s, +b}:
      +us = add_zero_l(Core.uses(s, k), Core.uses(b, 2n+k), u0)
      +ub = add_zero_r(Core.uses(s, k), Core.uses(b, 2n+k), u0)
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.weight(Core.subst(s, k, v)), Core.weight(Core.subst(b, 2n+k, v))),
        Nat.add(Core.weight(s), Core.weight(b)),
        add_eq(Core.weight(Core.subst(s, k, v)), Core.weight(s),
               Core.weight(Core.subst(b, 2n+k, v)), Core.weight(b),
               weight_subst_unused(s, k, v, us), weight_subst_unused(b, 2n+k, v, ub)))
    case Core.Lam{_, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, Core.weight(Core.subst(b, 1n+k, v)), Core.weight(b),
        weight_subst_unused(b, 1n+k, v, u0))
    case Core.Apply{+f, +x}:
      +uf = add_zero_l(Core.uses(f, k), Core.uses(x, k), u0)
      +ux = add_zero_r(Core.uses(f, k), Core.uses(x, k), u0)
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.weight(Core.subst(f, k, v)), Core.weight(Core.subst(x, k, v))),
        Nat.add(Core.weight(f), Core.weight(x)),
        add_eq(Core.weight(Core.subst(f, k, v)), Core.weight(f),
               Core.weight(Core.subst(x, k, v)), Core.weight(x),
               weight_subst_unused(f, k, v, uf), weight_subst_unused(x, k, v, ux)))
    case Core.Rfl{}: {==}
    case Core.Rwt{+e, +b}:
      +ue = add_zero_l(Core.uses(e, k), Core.uses(b, k), u0)
      +ub = add_zero_r(Core.uses(e, k), Core.uses(b, k), u0)
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.weight(Core.subst(e, k, v)), Core.weight(Core.subst(b, k, v))),
        Nat.add(Core.weight(e), Core.weight(b)),
        add_eq(Core.weight(Core.subst(e, k, v)), Core.weight(e),
               Core.weight(Core.subst(b, k, v)), Core.weight(b),
               weight_subst_unused(e, k, v, ue), weight_subst_unused(b, k, v, ub)))

def weight_subst_affine_var(c: Cmp, +i: Nat, +v: Core.Term)
  -> {Nat.is_le(Core.weight(Core.subst_cmp(c, i, v)), 1n+Core.weight(v)) == True{} : Bool}:
  match c:
    case LT{}: le_zero_l(Core.weight(v))
    case EQ{}: le_succ_r(Core.weight(v), Core.weight(v), le_refl(Core.weight(v)))
    case GT{}: le_zero_l(Core.weight(v))

def bin_weight_affine_l(+wa: Nat, +wb: Nat, +wa2: Nat, +wb2: Nat, +wv: Nat,
  ea: {wa2 == wa : Nat}, lb: {Nat.is_le(wb2, Nat.add(wb, wv)) == True{} : Bool})
  -> {Nat.is_le(Nat.add(wa2, wb2), Nat.add(Nat.add(wa, wb), wv)) == True{} : Bool}:
  %Equal.sym(Nat, wa2, wa, ea) : {Nat.is_le(Nat.add(_, wb2), Nat.add(Nat.add(wa, wb), wv)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(wa, wb), wv), Nat.add(wa, Nat.add(wb, wv)), nat_add_assoc(wa, wb, wv)) : {Nat.is_le(Nat.add(wa, wb2), _) == True{} : Bool}
  le_add_mono_r(wa, wb2, Nat.add(wb, wv), lb)

def bin_weight_affine_r(+wa: Nat, +wb: Nat, +wa2: Nat, +wb2: Nat, +wv: Nat,
  la: {Nat.is_le(wa2, Nat.add(wa, wv)) == True{} : Bool}, eb: {wb2 == wb : Nat})
  -> {Nat.is_le(Nat.add(wa2, wb2), Nat.add(Nat.add(wa, wb), wv)) == True{} : Bool}:
  %Equal.sym(Nat, wb2, wb, eb) : {Nat.is_le(Nat.add(wa2, _), Nat.add(Nat.add(wa, wb), wv)) == True{} : Bool}
  le_trans(Nat.add(wa2, wb), Nat.add(Nat.add(wa, wv), wb), Nat.add(Nat.add(wa, wb), wv),
    le_add_mono_l(wa2, Nat.add(wa, wv), wb, la),
    add_swap_mid(wa, wv, wb))

def weight_bin_dispatch(+ua: Nat, +ub: Nat, +wa: Nat, +wb: Nat, +wa2: Nat, +wb2: Nat, +wv: Nat,
  sp: Either<&2, &2, Core.DPair({ua == 0n : Nat}, {Nat.is_le(ub, 1n) == True{} : Bool}),
                     Core.DPair({Nat.is_le(ua, 1n) == True{} : Bool}, {ub == 0n : Nat})>,
  fa0: {ua == 0n : Nat} -> {wa2 == wa : Nat},
  fb0: {ub == 0n : Nat} -> {wb2 == wb : Nat},
  fa1: {Nat.is_le(ua, 1n) == True{} : Bool} -> {Nat.is_le(wa2, Nat.add(wa, wv)) == True{} : Bool},
  fb1: {Nat.is_le(ub, 1n) == True{} : Bool} -> {Nat.is_le(wb2, Nat.add(wb, wv)) == True{} : Bool})
  -> {Nat.is_le(Nat.add(wa2, wb2), Nat.add(Nat.add(wa, wb), wv)) == True{} : Bool}:
  match sp:
    case Inl{Tuple{ea, lb}}: bin_weight_affine_l(wa, wb, wa2, wb2, wv, fa0(ea), fb1(lb))
    case Inr{Tuple{la, eb}}: bin_weight_affine_r(wa, wb, wa2, wb2, wv, fa1(la), fb0(eb))

def weight_subst_affine(t: Core.Term, +k: Nat, +v: Core.Term,
  u1: {Nat.is_le(Core.uses(t, k), 1n) == True{} : Bool})
  -> {Nat.is_le(Core.weight(Core.subst(t, k, v)), Nat.add(Core.weight(t), Core.weight(v))) == True{} : Bool}:
  match t:
    case Core.Var{+i}: weight_subst_affine_var(Nat.cmp(i, k), i, v)
    case Core.MkUnit{}: le_zero_l(Core.weight(v))
    case Core.B0{}: le_zero_l(Core.weight(v))
    case Core.B1{}: le_zero_l(Core.weight(v))
    case Core.If{+c, +t0, +t1}:
      weight_bin_dispatch(Core.uses(c, k), Nat.max(Core.uses(t0, k), Core.uses(t1, k)),
        Core.weight(c), Nat.max(Core.weight(t0), Core.weight(t1)),
        Core.weight(Core.subst(c, k, v)), Nat.max(Core.weight(Core.subst(t0, k, v)), Core.weight(Core.subst(t1, k, v))),
        Core.weight(v),
        le_1_add_cases(Core.uses(c, k), Nat.max(Core.uses(t0, k), Core.uses(t1, k)), u1),
        uc0 => weight_subst_unused(c, k, v, uc0),
        +um0 => max_eq(Core.weight(Core.subst(t0, k, v)), Core.weight(t0), Core.weight(Core.subst(t1, k, v)), Core.weight(t1),
                 weight_subst_unused(t0, k, v, max_zero_l(Core.uses(t0, k), Core.uses(t1, k), um0)),
                 weight_subst_unused(t1, k, v, max_zero_r(Core.uses(t0, k), Core.uses(t1, k), um0))),
        uc1 => weight_subst_affine(c, k, v, uc1),
        +um1 => le_max_lub(Core.weight(Core.subst(t0, k, v)), Core.weight(Core.subst(t1, k, v)),
                 Nat.add(Nat.max(Core.weight(t0), Core.weight(t1)), Core.weight(v)),
                 le_trans(Core.weight(Core.subst(t0, k, v)), Nat.add(Core.weight(t0), Core.weight(v)),
                   Nat.add(Nat.max(Core.weight(t0), Core.weight(t1)), Core.weight(v)),
                   weight_subst_affine(t0, k, v, le_1_max_l(Core.uses(t0, k), Core.uses(t1, k), um1)),
                   le_add_mono_l(Core.weight(t0), Nat.max(Core.weight(t0), Core.weight(t1)), Core.weight(v), le_max_l(Core.weight(t0), Core.weight(t1)))),
                 le_trans(Core.weight(Core.subst(t1, k, v)), Nat.add(Core.weight(t1), Core.weight(v)),
                   Nat.add(Nat.max(Core.weight(t0), Core.weight(t1)), Core.weight(v)),
                   weight_subst_affine(t1, k, v, le_1_max_r(Core.uses(t0, k), Core.uses(t1, k), um1)),
                   le_add_mono_l(Core.weight(t1), Nat.max(Core.weight(t0), Core.weight(t1)), Core.weight(v), le_max_r(Core.weight(t0), Core.weight(t1))))))
    case Core.MkPair{+a, +b}:
      weight_bin_dispatch(Core.uses(a, k), Core.uses(b, k),
        Core.weight(a), Core.weight(b), Core.weight(Core.subst(a, k, v)), Core.weight(Core.subst(b, k, v)), Core.weight(v),
        le_1_add_cases(Core.uses(a, k), Core.uses(b, k), u1),
        ua0 => weight_subst_unused(a, k, v, ua0), ub0 => weight_subst_unused(b, k, v, ub0),
        ua1 => weight_subst_affine(a, k, v, ua1), ub1 => weight_subst_affine(b, k, v, ub1))
    case Core.LetPair{+s, +b}:
      weight_bin_dispatch(Core.uses(s, k), Core.uses(b, 2n+k),
        Core.weight(s), Core.weight(b), Core.weight(Core.subst(s, k, v)), Core.weight(Core.subst(b, 2n+k, v)), Core.weight(v),
        le_1_add_cases(Core.uses(s, k), Core.uses(b, 2n+k), u1),
        us0 => weight_subst_unused(s, k, v, us0), ub0 => weight_subst_unused(b, 2n+k, v, ub0),
        us1 => weight_subst_affine(s, k, v, us1), ub1 => weight_subst_affine(b, 2n+k, v, ub1))
    case Core.Lam{_, b}:
      weight_subst_affine(b, 1n+k, v, u1)
    case Core.Apply{+f, +x}:
      weight_bin_dispatch(Core.uses(f, k), Core.uses(x, k),
        Core.weight(f), Core.weight(x), Core.weight(Core.subst(f, k, v)), Core.weight(Core.subst(x, k, v)), Core.weight(v),
        le_1_add_cases(Core.uses(f, k), Core.uses(x, k), u1),
        uf0 => weight_subst_unused(f, k, v, uf0), ux0 => weight_subst_unused(x, k, v, ux0),
        uf1 => weight_subst_affine(f, k, v, uf1), ux1 => weight_subst_affine(x, k, v, ux1))
    case Core.Rfl{}: le_zero_l(Core.weight(v))
    case Core.Rwt{+e, +b}:
      weight_bin_dispatch(Core.uses(e, k), Core.uses(b, k),
        Core.weight(e), Core.weight(b), Core.weight(Core.subst(e, k, v)), Core.weight(Core.subst(b, k, v)), Core.weight(v),
        le_1_add_cases(Core.uses(e, k), Core.uses(b, k), u1),
        ue0 => weight_subst_unused(e, k, v, ue0), ub0 => weight_subst_unused(b, k, v, ub0),
        ue1 => weight_subst_affine(e, k, v, ue1), ub1 => weight_subst_affine(b, k, v, ub1))

# ============================================================================
# 4. Canonical Forms, Progress, Preservation, Step-Weight-Lt, Step-Live
# ============================================================================

def val_no_step(v: Core.Term, +isv: {Core.is_val(v) == True{} : Bool}) -> {Core.step(v) == None{} : Maybe<&2, Core.Term>}:
  match v:
    case Core.Var{_}: Empty.absurd({None{} == None{} : Maybe<&2, Core.Term>}, bool_clash_l(isv))
    case Core.MkUnit{}: {==}
    case Core.B0{}: {==}
    case Core.B1{}: {==}
    case Core.If{_, _, _}: Empty.absurd({Core.step(v) == None{} : Maybe<&2, Core.Term>}, bool_clash_l(isv))
    case Core.MkPair{+a, +b}:
      +va = bool_and_l(Core.is_val(a), Core.is_val(b), isv)
      +vb = bool_and_r(Core.is_val(a), Core.is_val(b), isv)
      %Equal.sym(Maybe<&2, Core.Term>, Core.step(a), None{}, val_no_step(a, va)) : {Core.step_pair(_, Core.is_val(a), Core.step(b), a, b) == None{} : Maybe<&2, Core.Term>}
      %Equal.sym(Bool, Core.is_val(a), True{}, va) : {Core.step_pair_r(_, Core.step(b), a) == None{} : Maybe<&2, Core.Term>}
      %Equal.sym(Maybe<&2, Core.Term>, Core.step(b), None{}, val_no_step(b, vb)) : {Core.step_pair_r(True{}, _, a) == None{} : Maybe<&2, Core.Term>}
      {==}
    case Core.LetPair{_, _}: Empty.absurd({Core.step(v) == None{} : Maybe<&2, Core.Term>}, bool_clash_l(isv))
    case Core.Lam{_, _}: {==}
    case Core.Apply{_, _}: Empty.absurd({Core.step(v) == None{} : Maybe<&2, Core.Term>}, bool_clash_l(isv))
    case Core.Rfl{}: {==}
    case Core.Rwt{_, _}: Empty.absurd({Core.step(v) == None{} : Maybe<&2, Core.Term>}, bool_clash_l(isv))

def ty_clash_empty_unit(e: {Core.TEmpty{} == Core.TUnit{} : Core.Ty}) -> Empty:
  nat_zero_succ(0n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TEmpty{}, Core.TUnit{}, e))

def ty_clash_empty_bit(e: {Core.TEmpty{} == Core.TBit{} : Core.Ty}) -> Empty:
  nat_zero_succ(1n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TEmpty{}, Core.TBit{}, e))

def ty_clash_bit_unit(e: {Core.TBit{} == Core.TUnit{} : Core.Ty}) -> Empty:
  nat_zero_succ(0n, Equal.sym(Nat, 1n, 0n, nat_succ_inj(1n, 0n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TBit{}, Core.TUnit{}, e))))

def ty_clash_pair_unit(-a: Core.Ty, -b: Core.Ty, e: {Core.TPair{a, b} == Core.TUnit{} : Core.Ty}) -> Empty:
  nat_zero_succ(1n, Equal.sym(Nat, 2n, 0n, nat_succ_inj(2n, 0n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TPair{a, b}, Core.TUnit{}, e))))

def ty_clash_pair_bit(-a: Core.Ty, -b: Core.Ty, e: {Core.TPair{a, b} == Core.TBit{} : Core.Ty}) -> Empty:
  nat_zero_succ(0n, Equal.sym(Nat, 1n, 0n, nat_succ_inj(1n, 0n, nat_succ_inj(2n, 1n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TPair{a, b}, Core.TBit{}, e)))))

def ty_clash_fun_unit(-a: Core.Ty, -b: Core.Ty, e: {Core.TFun{a, b} == Core.TUnit{} : Core.Ty}) -> Empty:
  nat_zero_succ(2n, Equal.sym(Nat, 3n, 0n, nat_succ_inj(3n, 0n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TFun{a, b}, Core.TUnit{}, e))))

def ty_clash_fun_bit(-a: Core.Ty, -b: Core.Ty, e: {Core.TFun{a, b} == Core.TBit{} : Core.Ty}) -> Empty:
  nat_zero_succ(1n, Equal.sym(Nat, 2n, 0n, nat_succ_inj(2n, 0n, nat_succ_inj(3n, 1n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TFun{a, b}, Core.TBit{}, e)))))

def ty_clash_eq_unit(-a: Core.Ty, -b: Core.Ty, e: {Core.TEq{a, b} == Core.TUnit{} : Core.Ty}) -> Empty:
  nat_zero_succ(3n, Equal.sym(Nat, 4n, 0n, nat_succ_inj(4n, 0n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TEq{a, b}, Core.TUnit{}, e))))

def ty_clash_eq_bit(-a: Core.Ty, -b: Core.Ty, e: {Core.TEq{a, b} == Core.TBit{} : Core.Ty}) -> Empty:
  nat_zero_succ(2n, Equal.sym(Nat, 3n, 0n, nat_succ_inj(3n, 0n, nat_succ_inj(4n, 1n, Equal.cong(Core.Ty, Nat, ty_tag, Core.TEq{a, b}, Core.TBit{}, e)))))

# Canonical Forms
def canonical_empty(v: Core.Term, ht: Core.HasType(Nil{}, v, Core.TEmpty{}), isv: {Core.is_val(v) == True{} : Bool}) -> Empty:
  match v:
    case Core.Var{_}: bool_clash_l(isv)
    case Core.MkUnit{}: ty_clash_empty_unit(ht)
    case Core.B0{}: ty_clash_empty_bit(ht)
    case Core.B1{}: ty_clash_empty_bit(ht)
    case Core.If{_, _, _}: bool_clash_l(isv)
    case Core.MkPair{_, _}: ht
    case Core.LetPair{_, _}: bool_clash_l(isv)
    case Core.Lam{_, _}: ht
    case Core.Apply{_, _}: bool_clash_l(isv)
    case Core.Rfl{}: ht
    case Core.Rwt{_, _}: bool_clash_l(isv)

def canonical_bit(v: Core.Term, ht: Core.HasType(Nil{}, v, Core.TBit{}), isv: {Core.is_val(v) == True{} : Bool})
  -> Either<&2, &2, {v == Core.B0{} : Core.Term}, {v == Core.B1{} : Core.Term}>:
  match v:
    case Core.Var{_}: Empty.absurd(Either<&2, &2, {v == Core.B0{} : Core.Term}, {v == Core.B1{} : Core.Term}>, bool_clash_l(isv))
    case Core.MkUnit{}: Empty.absurd(Either<&2, &2, {Core.MkUnit{} == Core.B0{} : Core.Term}, {Core.MkUnit{} == Core.B1{} : Core.Term}>, ty_clash_bit_unit(ht))
    case Core.B0{}: Inl{{==}}
    case Core.B1{}: Inr{{==}}
    case Core.If{_, _, _}: Empty.absurd(Either<&2, &2, {v == Core.B0{} : Core.Term}, {v == Core.B1{} : Core.Term}>, bool_clash_l(isv))
    case Core.MkPair{_, _}: Empty.absurd(Either<&2, &2, {v == Core.B0{} : Core.Term}, {v == Core.B1{} : Core.Term}>, ht)
    case Core.LetPair{_, _}: Empty.absurd(Either<&2, &2, {v == Core.B0{} : Core.Term}, {v == Core.B1{} : Core.Term}>, bool_clash_l(isv))
    case Core.Lam{_, _}: Empty.absurd(Either<&2, &2, {v == Core.B0{} : Core.Term}, {v == Core.B1{} : Core.Term}>, ht)
    case Core.Apply{_, _}: Empty.absurd(Either<&2, &2, {v == Core.B0{} : Core.Term}, {v == Core.B1{} : Core.Term}>, bool_clash_l(isv))
    case Core.Rfl{}: Empty.absurd(Either<&2, &2, {Core.Rfl{} == Core.B0{} : Core.Term}, {Core.Rfl{} == Core.B1{} : Core.Term}>, ht)
    case Core.Rwt{_, _}: Empty.absurd(Either<&2, &2, {v == Core.B0{} : Core.Term}, {v == Core.B1{} : Core.Term}>, bool_clash_l(isv))

def canonical_pair(v: Core.Term, +ta: Core.Ty, +tb: Core.Ty, ht: Core.HasType(Nil{}, v, Core.TPair{ta, tb}), +isv: {Core.is_val(v) == True{} : Bool})
  -> Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({v == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))):
  match v:
    case Core.MkPair{+a, +b}:
      Tuple{a, Tuple{b, Tuple{{==}, Tuple{bool_and_l(Core.is_val(a), Core.is_val(b), isv), bool_and_r(Core.is_val(a), Core.is_val(b), isv)}}}}
    case Core.MkUnit{}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.MkUnit{} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), ty_clash_pair_unit(ta, tb, ht))
    case Core.B0{}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.B0{} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), ty_clash_pair_bit(ta, tb, ht))
    case Core.B1{}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.B1{} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), ty_clash_pair_bit(ta, tb, ht))
    case Core.Lam{d, b}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.Lam{d, b} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), ht)
    case Core.Rfl{}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.Rfl{} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), ht)
    case Core.Var{i}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.Var{i} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), bool_clash_l(isv))
    case Core.If{c, t0, t1}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.If{c, t0, t1} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), bool_clash_l(isv))
    case Core.LetPair{s, b}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.LetPair{s, b} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), bool_clash_l(isv))
    case Core.Apply{f, x}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.Apply{f, x} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), bool_clash_l(isv))
    case Core.Rwt{e, b}: Empty.absurd(Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({Core.Rwt{e, b} == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))), bool_clash_l(isv))

def canonical_fun(v: Core.Term, +dom: Core.Ty, +cod: Core.Ty, ht: Core.HasType(Nil{}, v, Core.TFun{dom, cod}), isv: {Core.is_val(v) == True{} : Bool})
  -> Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {v == Core.Lam{d, b} : Core.Term})):
  match v:
    case Core.Lam{d, b}: Tuple{d, Tuple{b, {==}}}
    case Core.MkUnit{}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.MkUnit{} == Core.Lam{d, b} : Core.Term})), ty_clash_fun_unit(dom, cod, ht))
    case Core.B0{}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.B0{} == Core.Lam{d, b} : Core.Term})), ty_clash_fun_bit(dom, cod, ht))
    case Core.B1{}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.B1{} == Core.Lam{d, b} : Core.Term})), ty_clash_fun_bit(dom, cod, ht))
    case Core.MkPair{a, b}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b0 => {Core.MkPair{a, b} == Core.Lam{d, b0} : Core.Term})), ht)
    case Core.Rfl{}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.Rfl{} == Core.Lam{d, b} : Core.Term})), ht)
    case Core.Var{i}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.Var{i} == Core.Lam{d, b} : Core.Term})), bool_clash_l(isv))
    case Core.If{c, t0, t1}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.If{c, t0, t1} == Core.Lam{d, b} : Core.Term})), bool_clash_l(isv))
    case Core.LetPair{s, b0}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.LetPair{s, b0} == Core.Lam{d, b} : Core.Term})), bool_clash_l(isv))
    case Core.Apply{f, x}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.Apply{f, x} == Core.Lam{d, b} : Core.Term})), bool_clash_l(isv))
    case Core.Rwt{e, b0}: Empty.absurd(Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {Core.Rwt{e, b0} == Core.Lam{d, b} : Core.Term})), bool_clash_l(isv))

def canonical_eq(v: Core.Term, +a: Core.Ty, +b: Core.Ty, ht: Core.HasType(Nil{}, v, Core.TEq{a, b}), isv: {Core.is_val(v) == True{} : Bool})
  -> Core.DPair({v == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}):
  match v:
    case Core.Rfl{}: Tuple{{==}, ht}
    case Core.MkUnit{}: Empty.absurd(Core.DPair({Core.MkUnit{} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), ty_clash_eq_unit(a, b, ht))
    case Core.B0{}: Empty.absurd(Core.DPair({Core.B0{} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), ty_clash_eq_bit(a, b, ht))
    case Core.B1{}: Empty.absurd(Core.DPair({Core.B1{} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), ty_clash_eq_bit(a, b, ht))
    case Core.MkPair{x, y}: Empty.absurd(Core.DPair({Core.MkPair{x, y} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), ht)
    case Core.Lam{d, bd}: Empty.absurd(Core.DPair({Core.Lam{d, bd} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), ht)
    case Core.Var{i}: Empty.absurd(Core.DPair({Core.Var{i} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), bool_clash_l(isv))
    case Core.If{c, t0, t1}: Empty.absurd(Core.DPair({Core.If{c, t0, t1} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), bool_clash_l(isv))
    case Core.LetPair{s, bd}: Empty.absurd(Core.DPair({Core.LetPair{s, bd} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), bool_clash_l(isv))
    case Core.Apply{f, x}: Empty.absurd(Core.DPair({Core.Apply{f, x} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), bool_clash_l(isv))
    case Core.Rwt{e, bd}: Empty.absurd(Core.DPair({Core.Rwt{e, bd} == Core.Rfl{} : Core.Term}, {a == b : Core.Ty}), bool_clash_l(isv))

# Progress
def StepOf(-t: Core.Term, -u: Core.Term) -> Data:
  {Core.step(t) == Some{u} : Maybe<&2, Core.Term>}

def Prog(-t: Core.Term) -> Data:
  Either<&2, &2, {Core.is_val(t) == True{} : Bool}, Core.DExists(Core.Term, StepOf(t))>

def prog_if_val(+c: Core.Term, +t0: Core.Term, +t1: Core.Term,
  nsc: {Core.step(c) == None{} : Maybe<&2, Core.Term>},
  cb: Either<&2, &2, {c == Core.B0{} : Core.Term}, {c == Core.B1{} : Core.Term}>)
  -> Prog(Core.If{c, t0, t1}):
  match cb:
    case Inl{eb0}:
      Inr{Tuple{t0,
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(c), None{}, nsc) : {Core.step_if(_, c, t0, t1) == Some{t0} : Maybe<&2, Core.Term>}
        %Equal.sym(Core.Term, c, Core.B0{}, eb0) : {Core.step_if(None{}, _, t0, t1) == Some{t0} : Maybe<&2, Core.Term>}
        {==}}}
    case Inr{eb1}:
      Inr{Tuple{t1,
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(c), None{}, nsc) : {Core.step_if(_, c, t0, t1) == Some{t1} : Maybe<&2, Core.Term>}
        %Equal.sym(Core.Term, c, Core.B1{}, eb1) : {Core.step_if(None{}, _, t0, t1) == Some{t1} : Maybe<&2, Core.Term>}
        {==}}}

def prog_if(+c: Core.Term, +t0: Core.Term, +t1: Core.Term, hc: Core.HasType(Nil{}, c, Core.TBit{}), pc: Prog(c)) -> Prog(Core.If{c, t0, t1}):
  match pc:
    case Inr{Tuple{c2, sc}}:
      Inr{Tuple{Core.If{c2, t0, t1},
        Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, s => Core.step_if(s, c, t0, t1), Core.step(c), Some{c2}, sc)}}
    case Inl{+vc}: prog_if_val(c, t0, t1, val_no_step(c, vc), canonical_bit(c, hc, vc))

def prog_pair_b(+a: Core.Term, +b: Core.Term, va: {Core.is_val(a) == True{} : Bool}, nsa: {Core.step(a) == None{} : Maybe<&2, Core.Term>}, pb: Prog(b))
  -> Prog(Core.MkPair{a, b}):
  match pb:
    case Inl{vb}: Inl{bool_and_intro(Core.is_val(a), Core.is_val(b), va, vb)}
    case Inr{Tuple{b2, sb}}:
      Inr{Tuple{Core.MkPair{a, b2},
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(a), None{}, nsa) : {Core.step_pair(_, Core.is_val(a), Core.step(b), a, b) == Some{Core.MkPair{a, b2}} : Maybe<&2, Core.Term>}
        %Equal.sym(Bool, Core.is_val(a), True{}, va) : {Core.step_pair_r(_, Core.step(b), a) == Some{Core.MkPair{a, b2}} : Maybe<&2, Core.Term>}
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(b), Some{b2}, sb) : {Core.step_pair_r(True{}, _, a) == Some{Core.MkPair{a, b2}} : Maybe<&2, Core.Term>}
        {==}}}

def prog_pair(+a: Core.Term, +b: Core.Term, pa: Prog(a), pb: Prog(b)) -> Prog(Core.MkPair{a, b}):
  match pa:
    case Inr{Tuple{a2, sa}}:
      Inr{Tuple{Core.MkPair{a2, b},
        Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, s => Core.step_pair(s, Core.is_val(a), Core.step(b), a, b), Core.step(a), Some{a2}, sa)}}
    case Inl{+va}: prog_pair_b(a, b, va, val_no_step(a, va), pb)

def prog_letpair_val(+s: Core.Term, +b: Core.Term, nss: {Core.step(s) == None{} : Maybe<&2, Core.Term>},
  cp: Core.DExists(Core.Term, v1 => Core.DExists(Core.Term, v2 => Core.DPair({s == Core.MkPair{v1, v2} : Core.Term}, Core.DPair({Core.is_val(v1) == True{} : Bool}, {Core.is_val(v2) == True{} : Bool})))))
  -> Prog(Core.LetPair{s, b}):
  match cp:
    case Tuple{+v1, Tuple{+v2, Tuple{ep, Tuple{vv1, vv2}}}}:
      +vv = bool_and_intro(Core.is_val(v1), Core.is_val(v2), vv1, vv2)
      Inr{Tuple{Core.subst(Core.subst(b, 0n, v1), 0n, v2),
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(s), None{}, nss) : {Core.step_letpair(_, s, b) == Some{Core.subst(Core.subst(b, 0n, v1), 0n, v2)} : Maybe<&2, Core.Term>}
        %Equal.sym(Core.Term, s, Core.MkPair{v1, v2}, ep) : {Core.step_letpair(None{}, _, b) == Some{Core.subst(Core.subst(b, 0n, v1), 0n, v2)} : Maybe<&2, Core.Term>}
        %Equal.sym(Bool, Bool.and(Core.is_val(v1), Core.is_val(v2)), True{}, vv) : {Core.step_letpair_v(_, v1, v2, b) == Some{Core.subst(Core.subst(b, 0n, v1), 0n, v2)} : Maybe<&2, Core.Term>}
        {==}}}

def prog_letpair(+s: Core.Term, +b: Core.Term, +ta: Core.Ty, +tb: Core.Ty, hs: Core.HasType(Nil{}, s, Core.TPair{ta, tb}), ps: Prog(s))
  -> Prog(Core.LetPair{s, b}):
  match ps:
    case Inr{Tuple{s2, ss}}:
      Inr{Tuple{Core.LetPair{s2, b},
        Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, m => Core.step_letpair(m, s, b), Core.step(s), Some{s2}, ss)}}
    case Inl{+vs}: prog_letpair_val(s, b, val_no_step(s, vs), canonical_pair(s, ta, tb, hs, vs))

def prog_app_beta(+f: Core.Term, +x: Core.Term,
  +vf: {Core.is_val(f) == True{} : Bool}, nsf: {Core.step(f) == None{} : Maybe<&2, Core.Term>},
  vx: {Core.is_val(x) == True{} : Bool}, nsx: {Core.step(x) == None{} : Maybe<&2, Core.Term>},
  cf: Core.DExists(Core.Ty, d => Core.DExists(Core.Term, b => {f == Core.Lam{d, b} : Core.Term})))
  -> Prog(Core.Apply{f, x}):
  match cf:
    case Tuple{d, Tuple{+b, ef}}:
      Inr{Tuple{Core.subst(b, 0n, x),
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(f), None{}, nsf) : {Core.step_app(_, Core.is_val(f), Core.step(x), Core.is_val(x), f, x) == Some{Core.subst(b, 0n, x)} : Maybe<&2, Core.Term>}
        %Equal.sym(Bool, Core.is_val(f), True{}, vf) : {Core.step_app_x(_, Core.step(x), Core.is_val(x), f, x) == Some{Core.subst(b, 0n, x)} : Maybe<&2, Core.Term>}
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(x), None{}, nsx) : {Core.step_app_x(True{}, _, Core.is_val(x), f, x) == Some{Core.subst(b, 0n, x)} : Maybe<&2, Core.Term>}
        %Equal.sym(Bool, Core.is_val(x), True{}, vx) : {Core.step_app_beta(_, f, x) == Some{Core.subst(b, 0n, x)} : Maybe<&2, Core.Term>}
        %Equal.sym(Core.Term, f, Core.Lam{d, b}, ef) : {Core.step_app_beta(True{}, _, x) == Some{Core.subst(b, 0n, x)} : Maybe<&2, Core.Term>}
        {==}}}

def prog_app_x(+f: Core.Term, +x: Core.Term, +dom: Core.Ty, +ty: Core.Ty,
  hf: Core.HasType(Nil{}, f, Core.TFun{dom, ty}),
  +vf: {Core.is_val(f) == True{} : Bool}, nsf: {Core.step(f) == None{} : Maybe<&2, Core.Term>},
  px: Prog(x)) -> Prog(Core.Apply{f, x}):
  match px:
    case Inr{Tuple{x2, sx}}:
      Inr{Tuple{Core.Apply{f, x2},
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(f), None{}, nsf) : {Core.step_app(_, Core.is_val(f), Core.step(x), Core.is_val(x), f, x) == Some{Core.Apply{f, x2}} : Maybe<&2, Core.Term>}
        %Equal.sym(Bool, Core.is_val(f), True{}, vf) : {Core.step_app_x(_, Core.step(x), Core.is_val(x), f, x) == Some{Core.Apply{f, x2}} : Maybe<&2, Core.Term>}
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(x), Some{x2}, sx) : {Core.step_app_x(True{}, _, Core.is_val(x), f, x) == Some{Core.Apply{f, x2}} : Maybe<&2, Core.Term>}
        {==}}}
    case Inl{+vx}: prog_app_beta(f, x, vf, nsf, vx, val_no_step(x, vx), canonical_fun(f, dom, ty, hf, vf))

def prog_app(+f: Core.Term, +x: Core.Term, +dom: Core.Ty, +ty: Core.Ty,
  hf: Core.HasType(Nil{}, f, Core.TFun{dom, ty}), pf: Prog(f), px: Prog(x)) -> Prog(Core.Apply{f, x}):
  match pf:
    case Inr{Tuple{f2, sf}}:
      Inr{Tuple{Core.Apply{f2, x},
        Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, m => Core.step_app(m, Core.is_val(f), Core.step(x), Core.is_val(x), f, x), Core.step(f), Some{f2}, sf)}}
    case Inl{+vf}: prog_app_x(f, x, dom, ty, hf, vf, val_no_step(f, vf), px)

def prog_rwt_val(+e: Core.Term, +b: Core.Term, +a: Core.Ty, +ty: Core.Ty,
  nse: {Core.step(e) == None{} : Maybe<&2, Core.Term>},
  ce: Core.DPair({e == Core.Rfl{} : Core.Term}, {a == ty : Core.Ty}))
  -> Prog(Core.Rwt{e, b}):
  match ce:
    case Tuple{er, _}:
      Inr{Tuple{b,
        %Equal.sym(Maybe<&2, Core.Term>, Core.step(e), None{}, nse) : {Core.step_rwt(_, e, b) == Some{b} : Maybe<&2, Core.Term>}
        %Equal.sym(Core.Term, e, Core.Rfl{}, er) : {Core.step_rwt(None{}, _, b) == Some{b} : Maybe<&2, Core.Term>}
        {==}}}

def prog_rwt(+e: Core.Term, +b: Core.Term, +a: Core.Ty, +ty: Core.Ty,
  he: Core.HasType(Nil{}, e, Core.TEq{a, ty}), pe: Prog(e)) -> Prog(Core.Rwt{e, b}):
  match pe:
    case Inr{Tuple{e2, se}}:
      Inr{Tuple{Core.Rwt{e2, b},
        Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, m => Core.step_rwt(m, e, b), Core.step(e), Some{e2}, se)}}
    case Inl{+ve}: prog_rwt_val(e, b, a, ty, val_no_step(e, ve), canonical_eq(e, a, ty, he, ve))

def progress(t: Core.Term, +ty: Core.Ty, ht: Core.HasType(Nil{}, t, ty)) -> Prog(t):
  match t:
    case Core.Var{ix}: Empty.absurd(Prog(Core.Var{ix}), none_some_clash(Core.Ty, ty, ht))
    case Core.MkUnit{}: Inl{{==}}
    case Core.B0{}: Inl{{==}}
    case Core.B1{}: Inl{{==}}
    case Core.Rfl{}: Inl{{==}}
    case Core.Lam{_, _}: Inl{{==}}
    case Core.If{+c, +t0, +t1}:
      match ht:
        case Tuple{+hc, _}: prog_if(c, t0, t1, hc, progress(c, Core.TBit{}, hc))
    case Core.MkPair{+a, +b}:
      match ty:
        case Core.TPair{ta, tb}:
          match ht:
            case Tuple{ha, hb}: prog_pair(a, b, progress(a, ta, ha), progress(b, tb, hb))
        case Core.TEmpty{}: Empty.absurd(Prog(Core.MkPair{a, b}), ht)
        case Core.TUnit{}: Empty.absurd(Prog(Core.MkPair{a, b}), ht)
        case Core.TBit{}: Empty.absurd(Prog(Core.MkPair{a, b}), ht)
        case Core.TFun{_, _}: Empty.absurd(Prog(Core.MkPair{a, b}), ht)
        case Core.TEq{_, _}: Empty.absurd(Prog(Core.MkPair{a, b}), ht)
    case Core.LetPair{+s, +b}:
      match ht:
        case Tuple{+ta, Tuple{+tb, Tuple{+hs, _}}}: prog_letpair(s, b, ta, tb, hs, progress(s, Core.TPair{ta, tb}, hs))
    case Core.Apply{+f, +x}:
      match ht:
        case Tuple{+dom, Tuple{+hf, hx}}: prog_app(f, x, dom, ty, hf, progress(f, Core.TFun{dom, ty}, hf), progress(x, dom, hx))
    case Core.Rwt{+e, +b}:
      match ht:
        case Tuple{+a, Tuple{+he, _}}: prog_rwt(e, b, a, ty, he, progress(e, Core.TEq{a, ty}, he))

# Preservation, Step-Weight-Lt, and Step-Live (unified step invariant!)
def StepInv(+t: Core.Term, +u: Core.Term, +ty: Core.Ty) -> Data:
  Core.DPair(Core.HasType(Nil{}, u, ty),
    Core.DPair({Nat.is_lt(Core.weight(u), Core.weight(t)) == True{} : Bool},
               {Core.live(u) == True{} : Bool}))

def step_inv_if_cong(+c: Core.Term, +c2: Core.Term, +t0: Core.Term, +t1: Core.Term, +ty: Core.Ty,
  h0: Core.HasType(Nil{}, t0, ty), h1: Core.HasType(Nil{}, t1, ty),
  l0: {Core.live(t0) == True{} : Bool}, l1: {Core.live(t1) == True{} : Bool},
  inv: StepInv(c, c2, Core.TBit{})) -> StepInv(Core.If{c, t0, t1}, Core.If{c2, t0, t1}, ty):
  match inv:
    case Tuple{hc2, Tuple{ltc, lc2}}:
      Tuple{Tuple{hc2, Tuple{h0, h1}},
        Tuple{lt_add_l(Core.weight(c2), Core.weight(c), Nat.max(Core.weight(t0), Core.weight(t1)), ltc),
              bool_and_intro(Core.live(c2), Bool.and(Core.live(t0), Core.live(t1)), lc2, bool_and_intro(Core.live(t0), Core.live(t1), l0, l1))}}

def step_inv_if(sc: Maybe<&2, Core.Term>, +c: Core.Term, +t0: Core.Term, +t1: Core.Term, +u: Core.Term, +ty: Core.Ty,
  esc: {Core.step(c) == sc : Maybe<&2, Core.Term>},
  st: {Core.step_if(sc, c, t0, t1) == Some{u} : Maybe<&2, Core.Term>},
  h0: Core.HasType(Nil{}, t0, ty), h1: Core.HasType(Nil{}, t1, ty),
  l0: {Core.live(t0) == True{} : Bool}, l1: {Core.live(t1) == True{} : Bool},
  ihc: @+c2: Core.Term -> {Core.step(c) == Some{c2} : Maybe<&2, Core.Term>} -> StepInv(c, c2, Core.TBit{}))
  -> StepInv(Core.If{c, t0, t1}, u, ty):
  match sc:
    case Some{+c2}:
      %some_inj(Core.Term, Core.If{c2, t0, t1}, u, st) : StepInv(Core.If{c, t0, t1}, _, ty)
      step_inv_if_cong(c, c2, t0, t1, ty, h0, h1, l0, l1, ihc(c2, esc))
    case None{}:
      match c:
        case Core.B0{}:
          %some_inj(Core.Term, t0, u, st) : StepInv(Core.If{Core.B0{}, t0, t1}, _, ty)
          Tuple{h0, Tuple{succ_le_to_lt(Core.weight(t0), 1n+Nat.add(1n, Nat.max(Core.weight(t0), Core.weight(t1))),
            le_succ_r(Core.weight(t0), Nat.max(Core.weight(t0), Core.weight(t1)), le_max_l(Core.weight(t0), Core.weight(t1)))), l0}}
        case Core.B1{}:
          %some_inj(Core.Term, t1, u, st) : StepInv(Core.If{Core.B1{}, t0, t1}, _, ty)
          Tuple{h1, Tuple{succ_le_to_lt(Core.weight(t1), 1n+Nat.add(1n, Nat.max(Core.weight(t0), Core.weight(t1))),
            le_succ_r(Core.weight(t1), Nat.max(Core.weight(t0), Core.weight(t1)), le_max_r(Core.weight(t0), Core.weight(t1)))), l1}}
        case Core.Var{i}: Empty.absurd(StepInv(Core.If{Core.Var{i}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.MkUnit{}: Empty.absurd(StepInv(Core.If{Core.MkUnit{}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.If{a, b, d}: Empty.absurd(StepInv(Core.If{Core.If{a, b, d}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.MkPair{a, b}: Empty.absurd(StepInv(Core.If{Core.MkPair{a, b}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.LetPair{a, b}: Empty.absurd(StepInv(Core.If{Core.LetPair{a, b}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Lam{a, b}: Empty.absurd(StepInv(Core.If{Core.Lam{a, b}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Apply{a, b}: Empty.absurd(StepInv(Core.If{Core.Apply{a, b}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Rfl{}: Empty.absurd(StepInv(Core.If{Core.Rfl{}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Rwt{a, b}: Empty.absurd(StepInv(Core.If{Core.Rwt{a, b}, t0, t1}, u, ty), none_some_clash(Core.Term, u, st))

def step_inv_pair_r_cong(+a: Core.Term, +b: Core.Term, +b2: Core.Term, +ta: Core.Ty, +tb: Core.Ty,
  ha: Core.HasType(Nil{}, a, ta), la: {Core.live(a) == True{} : Bool},
  inv: StepInv(b, b2, tb)) -> StepInv(Core.MkPair{a, b}, Core.MkPair{a, b2}, Core.TPair{ta, tb}):
  match inv:
    case Tuple{hb2, Tuple{ltb, lb2}}:
      Tuple{Tuple{ha, hb2},
        Tuple{lt_add_r(Core.weight(a), Core.weight(b2), Core.weight(b), ltb),
              bool_and_intro(Core.live(a), Core.live(b2), la, lb2)}}

def step_inv_pair_r(va: Bool, sb: Maybe<&2, Core.Term>, +a: Core.Term, +b: Core.Term, +u: Core.Term, +ta: Core.Ty, +tb: Core.Ty,
  esb: {Core.step(b) == sb : Maybe<&2, Core.Term>},
  st: {Core.step_pair_r(va, sb, a) == Some{u} : Maybe<&2, Core.Term>},
  ha: Core.HasType(Nil{}, a, ta), la: {Core.live(a) == True{} : Bool},
  ihb: @+b2: Core.Term -> {Core.step(b) == Some{b2} : Maybe<&2, Core.Term>} -> StepInv(b, b2, tb))
  -> StepInv(Core.MkPair{a, b}, u, Core.TPair{ta, tb}):
  match va sb:
    case False{} _: Empty.absurd(StepInv(Core.MkPair{a, b}, u, Core.TPair{ta, tb}), none_some_clash(Core.Term, u, st))
    case True{} None{}: Empty.absurd(StepInv(Core.MkPair{a, b}, u, Core.TPair{ta, tb}), none_some_clash(Core.Term, u, st))
    case True{} Some{+b2}:
      %some_inj(Core.Term, Core.MkPair{a, b2}, u, st) : StepInv(Core.MkPair{a, b}, _, Core.TPair{ta, tb})
      step_inv_pair_r_cong(a, b, b2, ta, tb, ha, la, ihb(b2, esb))

def step_inv_pair_l_cong(+a: Core.Term, +a2: Core.Term, +b: Core.Term, +ta: Core.Ty, +tb: Core.Ty,
  hb: Core.HasType(Nil{}, b, tb), lb: {Core.live(b) == True{} : Bool},
  inv: StepInv(a, a2, ta)) -> StepInv(Core.MkPair{a, b}, Core.MkPair{a2, b}, Core.TPair{ta, tb}):
  match inv:
    case Tuple{ha2, Tuple{lta, la2}}:
      Tuple{Tuple{ha2, hb},
        Tuple{lt_add_l(Core.weight(a2), Core.weight(a), Core.weight(b), lta),
              bool_and_intro(Core.live(a2), Core.live(b), la2, lb)}}

def step_inv_pair(sa: Maybe<&2, Core.Term>, va: Bool, sb: Maybe<&2, Core.Term>, +a: Core.Term, +b: Core.Term, +u: Core.Term, +ta: Core.Ty, +tb: Core.Ty,
  esa: {Core.step(a) == sa : Maybe<&2, Core.Term>},
  esb: {Core.step(b) == sb : Maybe<&2, Core.Term>},
  st: {Core.step_pair(sa, va, sb, a, b) == Some{u} : Maybe<&2, Core.Term>},
  ha: Core.HasType(Nil{}, a, ta), hb: Core.HasType(Nil{}, b, tb),
  la: {Core.live(a) == True{} : Bool}, lb: {Core.live(b) == True{} : Bool},
  iha: @+a2: Core.Term -> {Core.step(a) == Some{a2} : Maybe<&2, Core.Term>} -> StepInv(a, a2, ta),
  ihb: @+b2: Core.Term -> {Core.step(b) == Some{b2} : Maybe<&2, Core.Term>} -> StepInv(b, b2, tb))
  -> StepInv(Core.MkPair{a, b}, u, Core.TPair{ta, tb}):
  match sa:
    case Some{+a2}:
      %some_inj(Core.Term, Core.MkPair{a2, b}, u, st) : StepInv(Core.MkPair{a, b}, _, Core.TPair{ta, tb})
      step_inv_pair_l_cong(a, a2, b, ta, tb, hb, lb, iha(a2, esa))
    case None{}: step_inv_pair_r(va, sb, a, b, u, ta, tb, esb, st, ha, la, ihb)

def step_inv_letpair_v(vv: Bool, +v1: Core.Term, +v2: Core.Term, +b: Core.Term, +u: Core.Term, +ta: Core.Ty, +tb: Core.Ty, +ty: Core.Ty,
  st: {Core.step_letpair_v(vv, v1, v2, b) == Some{u} : Maybe<&2, Core.Term>},
  +hv1: Core.HasType(Nil{}, v1, ta), +hv2: Core.HasType(Nil{}, v2, tb),
  hb: Core.HasType(ta <> tb <> Nil{}, b, ty),
  lv1: {Core.live(v1) == True{} : Bool}, lv2: {Core.live(v2) == True{} : Bool},
  lb: {Core.live(b) == True{} : Bool},
  u0: {Nat.is_le(Core.uses(b, 0n), 1n) == True{} : Bool},
  u1: {Nat.is_le(Core.uses(b, 1n), 1n) == True{} : Bool})
  -> StepInv(Core.LetPair{Core.MkPair{v1, v2}, b}, u, ty):
  match vv:
    case False{}: Empty.absurd(StepInv(Core.LetPair{Core.MkPair{v1, v2}, b}, u, ty), none_some_clash(Core.Term, u, st))
    case True{}:
      %some_inj(Core.Term, Core.subst(Core.subst(b, 0n, v1), 0n, v2), u, st) : StepInv(Core.LetPair{Core.MkPair{v1, v2}, b}, _, ty)
      +b1 = Core.subst(b, 0n, v1)
      +hb1 = subst_has_type(b, Nil{}, ta, tb <> Nil{}, v1, ty, hb, hv1)
      +hb2 = subst_has_type(b1, Nil{}, tb, Nil{}, v2, ty, hb1, hv2)
      +lb1 = live_subst(b, 0n, v1, ta, lb, lv1, hv1)
      +lb2 = live_subst(b1, 0n, v2, tb, lb1, lv2, hv2)
      +u1_b1 = Equal.trans(Bool, Nat.is_le(Core.uses(b1, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n), True{},
                 Equal.cong(Nat, Bool, n => Nat.is_le(n, 1n), Core.uses(b1, 0n), Core.uses(b, 1n), uses_subst(b, 0n, 0n, v1, ta, hv1)), u1)
      +w1 = weight_subst_affine(b, 0n, v1, u0)
      +w2 = weight_subst_affine(b1, 0n, v2, u1_b1)
      +w12 = le_trans(Core.weight(Core.subst(b1, 0n, v2)), Nat.add(Core.weight(b1), Core.weight(v2)),
               Nat.add(Nat.add(Core.weight(b), Core.weight(v1)), Core.weight(v2)),
               w2, le_add_mono_l(Core.weight(b1), Nat.add(Core.weight(b), Core.weight(v1)), Core.weight(v2), w1))
      +w_rearr = Equal.trans(Nat, Nat.add(Nat.add(Core.weight(b), Core.weight(v1)), Core.weight(v2)),
                   Nat.add(Core.weight(b), Nat.add(Core.weight(v1), Core.weight(v2))),
                   Nat.add(Nat.add(Core.weight(v1), Core.weight(v2)), Core.weight(b)),
                   nat_add_assoc(Core.weight(b), Core.weight(v1), Core.weight(v2)),
                   nat_add_comm(Core.weight(b), Nat.add(Core.weight(v1), Core.weight(v2))))
      +w_le = Equal.trans(Bool, Nat.is_le(Core.weight(Core.subst(b1, 0n, v2)), Nat.add(Nat.add(Core.weight(v1), Core.weight(v2)), Core.weight(b))),
                Nat.is_le(Core.weight(Core.subst(b1, 0n, v2)), Nat.add(Nat.add(Core.weight(b), Core.weight(v1)), Core.weight(v2))), True{},
                Equal.sym(Bool,
                  Nat.is_le(Core.weight(Core.subst(b1, 0n, v2)), Nat.add(Nat.add(Core.weight(b), Core.weight(v1)), Core.weight(v2))),
                  Nat.is_le(Core.weight(Core.subst(b1, 0n, v2)), Nat.add(Nat.add(Core.weight(v1), Core.weight(v2)), Core.weight(b))),
                  Equal.cong(Nat, Bool, n => Nat.is_le(Core.weight(Core.subst(b1, 0n, v2)), n),
                    Nat.add(Nat.add(Core.weight(b), Core.weight(v1)), Core.weight(v2)),
                    Nat.add(Nat.add(Core.weight(v1), Core.weight(v2)), Core.weight(b)), w_rearr)),
                w12)
      Tuple{hb2, Tuple{succ_le_to_lt(Core.weight(Core.subst(b1, 0n, v2)), 2n+Nat.add(Nat.add(Core.weight(v1), Core.weight(v2)), Core.weight(b)),
        le_succ_r(Core.weight(Core.subst(b1, 0n, v2)), Nat.add(Nat.add(Core.weight(v1), Core.weight(v2)), Core.weight(b)), w_le)), lb2}}

def step_inv_letpair_cong(+s: Core.Term, +s2: Core.Term, +b: Core.Term, +ta: Core.Ty, +tb: Core.Ty, +ty: Core.Ty,
  hb: Core.HasType(ta <> tb <> Nil{}, b, ty), lb: {Core.live(b) == True{} : Bool},
  u0: {Nat.is_le(Core.uses(b, 0n), 1n) == True{} : Bool},
  u1: {Nat.is_le(Core.uses(b, 1n), 1n) == True{} : Bool},
  inv: StepInv(s, s2, Core.TPair{ta, tb})) -> StepInv(Core.LetPair{s, b}, Core.LetPair{s2, b}, ty):
  match inv:
    case Tuple{hs2, Tuple{lts, ls2}}:
      Tuple{Tuple{ta, Tuple{tb, Tuple{hs2, hb}}},
        Tuple{lt_add_l(Core.weight(s2), Core.weight(s), Core.weight(b), lts),
              bool_and_intro(Core.live(s2), Bool.and(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n))),
                ls2, bool_and_intro(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n)),
                  lb, bool_and_intro(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n), u0, u1)))}}

def step_inv_letpair(ss: Maybe<&2, Core.Term>, +s: Core.Term, +b: Core.Term, +u: Core.Term, +ta: Core.Ty, +tb: Core.Ty, +ty: Core.Ty,
  ess: {Core.step(s) == ss : Maybe<&2, Core.Term>},
  st: {Core.step_letpair(ss, s, b) == Some{u} : Maybe<&2, Core.Term>},
  hs: Core.HasType(Nil{}, s, Core.TPair{ta, tb}),
  hb: Core.HasType(ta <> tb <> Nil{}, b, ty),
  +ls: {Core.live(s) == True{} : Bool},
  lb: {Core.live(b) == True{} : Bool},
  u0: {Nat.is_le(Core.uses(b, 0n), 1n) == True{} : Bool},
  u1: {Nat.is_le(Core.uses(b, 1n), 1n) == True{} : Bool},
  ihs: @+s2: Core.Term -> {Core.step(s) == Some{s2} : Maybe<&2, Core.Term>} -> StepInv(s, s2, Core.TPair{ta, tb}))
  -> StepInv(Core.LetPair{s, b}, u, ty):
  match ss:
    case Some{+s2}:
      %some_inj(Core.Term, Core.LetPair{s2, b}, u, st) : StepInv(Core.LetPair{s, b}, _, ty)
      step_inv_letpair_cong(s, s2, b, ta, tb, ty, hb, lb, u0, u1, ihs(s2, ess))
    case None{}:
      match s:
        case Core.MkPair{+v1, +v2}:
          match hs:
            case Tuple{hv1, hv2}:
              step_inv_letpair_v(Bool.and(Core.is_val(v1), Core.is_val(v2)), v1, v2, b, u, ta, tb, ty, st,
                hv1, hv2, hb, bool_and_l(Core.live(v1), Core.live(v2), ls), bool_and_r(Core.live(v1), Core.live(v2), ls), lb, u0, u1)
        case Core.Var{i}: Empty.absurd(StepInv(Core.LetPair{Core.Var{i}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.MkUnit{}: Empty.absurd(StepInv(Core.LetPair{Core.MkUnit{}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.B0{}: Empty.absurd(StepInv(Core.LetPair{Core.B0{}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.B1{}: Empty.absurd(StepInv(Core.LetPair{Core.B1{}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.If{c, t0, t1}: Empty.absurd(StepInv(Core.LetPair{Core.If{c, t0, t1}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.LetPair{s0, b0}: Empty.absurd(StepInv(Core.LetPair{Core.LetPair{s0, b0}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Lam{d, b0}: Empty.absurd(StepInv(Core.LetPair{Core.Lam{d, b0}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Apply{f, x}: Empty.absurd(StepInv(Core.LetPair{Core.Apply{f, x}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Rfl{}: Empty.absurd(StepInv(Core.LetPair{Core.Rfl{}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Rwt{e, b0}: Empty.absurd(StepInv(Core.LetPair{Core.Rwt{e, b0}, b}, u, ty), none_some_clash(Core.Term, u, st))

def step_inv_app_beta(vx: Bool, +f: Core.Term, +x: Core.Term, +u: Core.Term, +dom: Core.Ty, +ty: Core.Ty,
  st: {Core.step_app_beta(vx, f, x) == Some{u} : Maybe<&2, Core.Term>},
  hf: Core.HasType(Nil{}, f, Core.TFun{dom, ty}),
  +hx: Core.HasType(Nil{}, x, dom),
  +lf: {Core.live(f) == True{} : Bool},
  lx: {Core.live(x) == True{} : Bool})
  -> StepInv(Core.Apply{f, x}, u, ty):
  match vx f:
    case False{} _: Empty.absurd(StepInv(Core.Apply{f, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.Lam{d, +b}:
      match hf:
        case Tuple{eq_d, hb}:
          %some_inj(Core.Term, Core.subst(b, 0n, x), u, st) : StepInv(Core.Apply{Core.Lam{d, b}, x}, _, ty)
          +hx2 = cast_has_type(Nil{}, x, dom, d, Equal.sym(Core.Ty, d, dom, eq_d), hx)
          +hb2 = subst_has_type(b, Nil{}, d, Nil{}, x, ty, hb, hx2)
          +lb = bool_and_l(Core.live(b), Nat.is_le(Core.uses(b, 0n), 1n), lf)
          +u0 = bool_and_r(Core.live(b), Nat.is_le(Core.uses(b, 0n), 1n), lf)
          +lb2 = live_subst(b, 0n, x, dom, lb, lx, hx)
          +wb = weight_subst_affine(b, 0n, x, u0)
          Tuple{hb2, Tuple{succ_le_to_lt(Core.weight(Core.subst(b, 0n, x)), 2n+Nat.add(Core.weight(b), Core.weight(x)),
            le_succ_r(Core.weight(Core.subst(b, 0n, x)), Nat.add(Core.weight(b), Core.weight(x)), wb)), lb2}}
    case True{} Core.Var{i}: Empty.absurd(StepInv(Core.Apply{Core.Var{i}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.MkUnit{}: Empty.absurd(StepInv(Core.Apply{Core.MkUnit{}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.B0{}: Empty.absurd(StepInv(Core.Apply{Core.B0{}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.B1{}: Empty.absurd(StepInv(Core.Apply{Core.B1{}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.If{c, t0, t1}: Empty.absurd(StepInv(Core.Apply{Core.If{c, t0, t1}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.MkPair{a, b}: Empty.absurd(StepInv(Core.Apply{Core.MkPair{a, b}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.LetPair{s, b}: Empty.absurd(StepInv(Core.Apply{Core.LetPair{s, b}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.Apply{f0, x0}: Empty.absurd(StepInv(Core.Apply{Core.Apply{f0, x0}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.Rfl{}: Empty.absurd(StepInv(Core.Apply{Core.Rfl{}, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Core.Rwt{e, b}: Empty.absurd(StepInv(Core.Apply{Core.Rwt{e, b}, x}, u, ty), none_some_clash(Core.Term, u, st))

def step_inv_app_x_cong(+f: Core.Term, +x: Core.Term, +x2: Core.Term, +dom: Core.Ty, +ty: Core.Ty,
  hf: Core.HasType(Nil{}, f, Core.TFun{dom, ty}), lf: {Core.live(f) == True{} : Bool},
  inv: StepInv(x, x2, dom)) -> StepInv(Core.Apply{f, x}, Core.Apply{f, x2}, ty):
  match inv:
    case Tuple{hx2, Tuple{ltx, lx2}}:
      Tuple{Tuple{dom, Tuple{hf, hx2}},
        Tuple{lt_add_r(Core.weight(f), Core.weight(x2), Core.weight(x), ltx),
              bool_and_intro(Core.live(f), Core.live(x2), lf, lx2)}}

def step_inv_app_x(vf: Bool, sx: Maybe<&2, Core.Term>, vx: Bool, +f: Core.Term, +x: Core.Term, +u: Core.Term, +dom: Core.Ty, +ty: Core.Ty,
  esx: {Core.step(x) == sx : Maybe<&2, Core.Term>},
  st: {Core.step_app_x(vf, sx, vx, f, x) == Some{u} : Maybe<&2, Core.Term>},
  hf: Core.HasType(Nil{}, f, Core.TFun{dom, ty}), hx: Core.HasType(Nil{}, x, dom),
  lf: {Core.live(f) == True{} : Bool}, lx: {Core.live(x) == True{} : Bool},
  ihx: @+x2: Core.Term -> {Core.step(x) == Some{x2} : Maybe<&2, Core.Term>} -> StepInv(x, x2, dom))
  -> StepInv(Core.Apply{f, x}, u, ty):
  match vf sx:
    case False{} _: Empty.absurd(StepInv(Core.Apply{f, x}, u, ty), none_some_clash(Core.Term, u, st))
    case True{} Some{+x2}:
      %some_inj(Core.Term, Core.Apply{f, x2}, u, st) : StepInv(Core.Apply{f, x}, _, ty)
      step_inv_app_x_cong(f, x, x2, dom, ty, hf, lf, ihx(x2, esx))
    case True{} None{}: step_inv_app_beta(vx, f, x, u, dom, ty, st, hf, hx, lf, lx)

def step_inv_app_f_cong(+f: Core.Term, +f2: Core.Term, +x: Core.Term, +dom: Core.Ty, +ty: Core.Ty,
  hx: Core.HasType(Nil{}, x, dom), lx: {Core.live(x) == True{} : Bool},
  inv: StepInv(f, f2, Core.TFun{dom, ty})) -> StepInv(Core.Apply{f, x}, Core.Apply{f2, x}, ty):
  match inv:
    case Tuple{hf2, Tuple{ltf, lf2}}:
      Tuple{Tuple{dom, Tuple{hf2, hx}},
        Tuple{lt_add_l(Core.weight(f2), Core.weight(f), Core.weight(x), ltf),
              bool_and_intro(Core.live(f2), Core.live(x), lf2, lx)}}

def step_inv_app(sf: Maybe<&2, Core.Term>, vf: Bool, sx: Maybe<&2, Core.Term>, vx: Bool, +f: Core.Term, +x: Core.Term, +u: Core.Term, +dom: Core.Ty, +ty: Core.Ty,
  esf: {Core.step(f) == sf : Maybe<&2, Core.Term>},
  esx: {Core.step(x) == sx : Maybe<&2, Core.Term>},
  st: {Core.step_app(sf, vf, sx, vx, f, x) == Some{u} : Maybe<&2, Core.Term>},
  hf: Core.HasType(Nil{}, f, Core.TFun{dom, ty}), hx: Core.HasType(Nil{}, x, dom),
  lf: {Core.live(f) == True{} : Bool}, lx: {Core.live(x) == True{} : Bool},
  ihf: @+f2: Core.Term -> {Core.step(f) == Some{f2} : Maybe<&2, Core.Term>} -> StepInv(f, f2, Core.TFun{dom, ty}),
  ihx: @+x2: Core.Term -> {Core.step(x) == Some{x2} : Maybe<&2, Core.Term>} -> StepInv(x, x2, dom))
  -> StepInv(Core.Apply{f, x}, u, ty):
  match sf:
    case Some{+f2}:
      %some_inj(Core.Term, Core.Apply{f2, x}, u, st) : StepInv(Core.Apply{f, x}, _, ty)
      step_inv_app_f_cong(f, f2, x, dom, ty, hx, lx, ihf(f2, esf))
    case None{}: step_inv_app_x(vf, sx, vx, f, x, u, dom, ty, esx, st, hf, hx, lf, lx, ihx)

def step_inv_rwt_cong(+e: Core.Term, +e2: Core.Term, +b: Core.Term, +a: Core.Ty, +ty: Core.Ty,
  hb: Core.HasType(Nil{}, b, a), lb: {Core.live(b) == True{} : Bool},
  inv: StepInv(e, e2, Core.TEq{a, ty})) -> StepInv(Core.Rwt{e, b}, Core.Rwt{e2, b}, ty):
  match inv:
    case Tuple{he2, Tuple{lte, le2}}:
      Tuple{Tuple{a, Tuple{he2, hb}},
        Tuple{lt_add_l(Core.weight(e2), Core.weight(e), Core.weight(b), lte),
              bool_and_intro(Core.live(e2), Core.live(b), le2, lb)}}

def step_inv_rwt(se: Maybe<&2, Core.Term>, +e: Core.Term, +b: Core.Term, +u: Core.Term, +a: Core.Ty, +ty: Core.Ty,
  ese: {Core.step(e) == se : Maybe<&2, Core.Term>},
  st: {Core.step_rwt(se, e, b) == Some{u} : Maybe<&2, Core.Term>},
  he: Core.HasType(Nil{}, e, Core.TEq{a, ty}),
  hb: Core.HasType(Nil{}, b, a),
  lb: {Core.live(b) == True{} : Bool},
  ihe: @+e2: Core.Term -> {Core.step(e) == Some{e2} : Maybe<&2, Core.Term>} -> StepInv(e, e2, Core.TEq{a, ty}))
  -> StepInv(Core.Rwt{e, b}, u, ty):
  match se:
    case Some{+e2}:
      %some_inj(Core.Term, Core.Rwt{e2, b}, u, st) : StepInv(Core.Rwt{e, b}, _, ty)
      step_inv_rwt_cong(e, e2, b, a, ty, hb, lb, ihe(e2, ese))
    case None{}:
      match e:
        case Core.Rfl{}:
          %some_inj(Core.Term, b, u, st) : StepInv(Core.Rwt{Core.Rfl{}, b}, _, ty)
          Tuple{cast_has_type(Nil{}, b, a, ty, he, hb),
            Tuple{succ_le_to_lt(Core.weight(b), 2n+Core.weight(b), le_succ_r(Core.weight(b), Core.weight(b), le_refl(Core.weight(b)))), lb}}
        case Core.Var{i}: Empty.absurd(StepInv(Core.Rwt{Core.Var{i}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.MkUnit{}: Empty.absurd(StepInv(Core.Rwt{Core.MkUnit{}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.B0{}: Empty.absurd(StepInv(Core.Rwt{Core.B0{}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.B1{}: Empty.absurd(StepInv(Core.Rwt{Core.B1{}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.If{c, t0, t1}: Empty.absurd(StepInv(Core.Rwt{Core.If{c, t0, t1}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.MkPair{x, y}: Empty.absurd(StepInv(Core.Rwt{Core.MkPair{x, y}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.LetPair{s, b0}: Empty.absurd(StepInv(Core.Rwt{Core.LetPair{s, b0}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Lam{d, b0}: Empty.absurd(StepInv(Core.Rwt{Core.Lam{d, b0}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Apply{f, x}: Empty.absurd(StepInv(Core.Rwt{Core.Apply{f, x}, b}, u, ty), none_some_clash(Core.Term, u, st))
        case Core.Rwt{e0, b0}: Empty.absurd(StepInv(Core.Rwt{Core.Rwt{e0, b0}, b}, u, ty), none_some_clash(Core.Term, u, st))

def step_inv(t: Core.Term, +u: Core.Term, +ty: Core.Ty,
  ht: Core.HasType(Nil{}, t, ty),
  +lv: {Core.live(t) == True{} : Bool},
  st: {Core.step(t) == Some{u} : Maybe<&2, Core.Term>})
  -> StepInv(t, u, ty):
  match t:
    case Core.Var{_}: Empty.absurd(StepInv(t, u, ty), none_some_clash(Core.Term, u, st))
    case Core.MkUnit{}: Empty.absurd(StepInv(t, u, ty), none_some_clash(Core.Term, u, st))
    case Core.B0{}: Empty.absurd(StepInv(t, u, ty), none_some_clash(Core.Term, u, st))
    case Core.B1{}: Empty.absurd(StepInv(t, u, ty), none_some_clash(Core.Term, u, st))
    case Core.Rfl{}: Empty.absurd(StepInv(t, u, ty), none_some_clash(Core.Term, u, st))
    case Core.Lam{_, _}: Empty.absurd(StepInv(t, u, ty), none_some_clash(Core.Term, u, st))
    case Core.If{+c, +t0, +t1}:
      match ht:
        case Tuple{hc, Tuple{h0, h1}}:
          +lc = bool_and_l(Core.live(c), Bool.and(Core.live(t0), Core.live(t1)), lv)
          +l01 = bool_and_r(Core.live(c), Bool.and(Core.live(t0), Core.live(t1)), lv)
          step_inv_if(Core.step(c), c, t0, t1, u, ty, {==}, st, h0, h1,
            bool_and_l(Core.live(t0), Core.live(t1), l01), bool_and_r(Core.live(t0), Core.live(t1), l01),
            c2 => sc => step_inv(c, c2, Core.TBit{}, hc, lc, sc))
    case Core.MkPair{+a, +b}:
      match ty:
        case Core.TPair{ta, tb}:
          match ht:
            case Tuple{+ha, +hb}:
              +la = bool_and_l(Core.live(a), Core.live(b), lv)
              +lb = bool_and_r(Core.live(a), Core.live(b), lv)
              step_inv_pair(Core.step(a), Core.is_val(a), Core.step(b), a, b, u, ta, tb, {==}, {==}, st, ha, hb, la, lb,
                a2 => sa => step_inv(a, a2, ta, ha, la, sa),
                b2 => sb => step_inv(b, b2, tb, hb, lb, sb))
        case Core.TEmpty{}: Empty.absurd(StepInv(Core.MkPair{a, b}, u, Core.TEmpty{}), ht)
        case Core.TUnit{}: Empty.absurd(StepInv(Core.MkPair{a, b}, u, Core.TUnit{}), ht)
        case Core.TBit{}: Empty.absurd(StepInv(Core.MkPair{a, b}, u, Core.TBit{}), ht)
        case Core.TFun{ta, tb}: Empty.absurd(StepInv(Core.MkPair{a, b}, u, Core.TFun{ta, tb}), ht)
        case Core.TEq{ta, tb}: Empty.absurd(StepInv(Core.MkPair{a, b}, u, Core.TEq{ta, tb}), ht)
    case Core.LetPair{+s, +b}:
      match ht:
        case Tuple{+ta, Tuple{+tb, Tuple{+hs, hb}}}:
          +ls = bool_and_l(Core.live(s), Bool.and(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n))), lv)
          +r1 = bool_and_r(Core.live(s), Bool.and(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n))), lv)
          +lb = bool_and_l(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n)), r1)
          +r2 = bool_and_r(Core.live(b), Bool.and(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n)), r1)
          +u0 = bool_and_l(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n), r2)
          +u1 = bool_and_r(Nat.is_le(Core.uses(b, 0n), 1n), Nat.is_le(Core.uses(b, 1n), 1n), r2)
          step_inv_letpair(Core.step(s), s, b, u, ta, tb, ty, {==}, st, hs, hb, ls, lb, u0, u1,
            s2 => ss => step_inv(s, s2, Core.TPair{ta, tb}, hs, ls, ss))
    case Core.Apply{+f, +x}:
      match ht:
        case Tuple{+dom, Tuple{+hf, +hx}}:
          +lf = bool_and_l(Core.live(f), Core.live(x), lv)
          +lx = bool_and_r(Core.live(f), Core.live(x), lv)
          step_inv_app(Core.step(f), Core.is_val(f), Core.step(x), Core.is_val(x), f, x, u, dom, ty, {==}, {==}, st, hf, hx, lf, lx,
            f2 => sf => step_inv(f, f2, Core.TFun{dom, ty}, hf, lf, sf),
            x2 => sx => step_inv(x, x2, dom, hx, lx, sx))
    case Core.Rwt{+e, +b}:
      match ht:
        case Tuple{+a, Tuple{+he, hb}}:
          +le = bool_and_l(Core.live(e), Core.live(b), lv)
          +lb = bool_and_r(Core.live(e), Core.live(b), lv)
          step_inv_rwt(Core.step(e), e, b, u, a, ty, {==}, st, he, hb, lb,
            e2 => se => step_inv(e, e2, Core.TEq{a, ty}, he, le, se))

# Multi-step preservation
def pres_more(+t: Core.Term, +mid: Core.Term, +v: Core.Term, +m: Nat, +ty: Core.Ty,
  inv: StepInv(t, mid, ty),
  ih: Core.HasType(Nil{}, mid, ty) -> {Core.live(mid) == True{} : Bool} -> Core.HasType(Nil{}, v, ty))
  -> Core.HasType(Nil{}, v, ty):
  match inv:
    case Tuple{hm, Tuple{_, lm}}: ih(hm, lm)

def cast_steps_n(-t: Core.Term, -v: Core.Term, -a: Nat, -b: Nat, eq: {a == b : Nat}, s: Core.Steps<t, v, a>) -> Core.Steps<t, v, b>:
  %eq : Core.Steps<t, v, _>
  s

def preservation_steps(n: Nat, +t: Core.Term, +v: Core.Term, steps: Core.Steps<t, v, n>, +ty: Core.Ty,
  ht: Core.HasType(Nil{}, t, ty),
  lv: {Core.live(t) == True{} : Bool})
  -> Core.HasType(Nil{}, v, ty):
  match n steps:
    case 0n Core.Steps.Done{eq, _}:
      %eq : Core.HasType(Nil{}, _, ty)
      ht
    case 0n Core.Steps.More{_, m, eq_n, _, _}:
      Empty.absurd(Core.HasType(Nil{}, v, ty), nat_zero_succ(m, eq_n))
    case 1n+np Core.Steps.Done{_, eq_n}:
      Empty.absurd(Core.HasType(Nil{}, v, ty), nat_zero_succ(np, Equal.sym(Nat, 1n+np, 0n, eq_n)))
    case 1n++np Core.Steps.More{+mid, +m, eq_n, s, rest}:
      pres_more(t, mid, v, np, ty, step_inv(t, mid, ty, ht, lv, s),
        hm => lm => preservation_steps(np, mid, v, cast_steps_n(mid, v, m, np, Equal.sym(Nat, np, m, nat_succ_inj(np, m, eq_n)), rest), ty, hm, lm))

# ============================================================================
# LAW 1 (Termination) & LAW 2 (Consistency)
# ============================================================================

def halts_prepend(+t: Core.Term, +u: Core.Term, st: {Core.step(t) == Some{u} : Maybe<&2, Core.Term>}, h: Core.Halts<u>) -> Core.Halts<t>:
  match h:
    case Core.Halts.Mk{val, +m, rest, isv}:
      Core.Halts.Mk{val, 1n+m, Core.Steps.More{u, m, {==}, st, rest}, isv}

def term_wf_step(+kp: Nat, +t: Core.Term, +u: Core.Term, +ty: Core.Ty,
  bound: {Nat.is_le(Core.weight(t), 1n+kp) == True{} : Bool},
  st: {Core.step(t) == Some{u} : Maybe<&2, Core.Term>},
  inv: StepInv(t, u, ty),
  rec: @+u0: Core.Term -> {Nat.is_le(Core.weight(u0), kp) == True{} : Bool} -> Core.HasType(Nil{}, u0, ty) -> {Core.live(u0) == True{} : Bool} -> Core.Halts<u0>)
  -> Core.Halts<t>:
  match inv:
    case Tuple{hu, Tuple{ltu, lu}}:
      halts_prepend(t, u, st,
        rec(u, lt_to_succ_le(Core.weight(u), 1n+kp, lt_le_trans(Core.weight(u), Core.weight(t), 1n+kp, ltu, bound)), hu, lu))

def term_wf_prog(+kp: Nat, +t: Core.Term, +ty: Core.Ty,
  bound: {Nat.is_le(Core.weight(t), 1n+kp) == True{} : Bool},
  ht: Core.HasType(Nil{}, t, ty),
  lv: {Core.live(t) == True{} : Bool},
  p: Prog(t),
  rec: @+u0: Core.Term -> {Nat.is_le(Core.weight(u0), kp) == True{} : Bool} -> Core.HasType(Nil{}, u0, ty) -> {Core.live(u0) == True{} : Bool} -> Core.Halts<u0>)
  -> Core.Halts<t>:
  match p:
    case Inl{isv}: Core.Halts.Mk{t, 0n, Core.Steps.Done{{==}, {==}}, isv}
    case Inr{Tuple{+u, +st}}:
      term_wf_step(kp, t, u, ty, bound, st, step_inv(t, u, ty, ht, lv, st), rec)

def term_wf(k: Nat, +t: Core.Term, +ty: Core.Ty,
  bound: {Nat.is_le(Core.weight(t), k) == True{} : Bool},
  +ht: Core.HasType(Nil{}, t, ty),
  lv: {Core.live(t) == True{} : Bool})
  -> Core.Halts<t>:
  match k:
    case 0n:
      Empty.absurd(Core.Halts<t>, bool_clash_l(le_trans(1n, Core.weight(t), 0n, weight_pos(t), bound)))
    case 1n++kp:
      term_wf_prog(kp, t, ty, bound, ht, lv, progress(t, ty, ht),
        u => b => hu => lu => term_wf(kp, u, ty, b, hu, lu))

def Laws.law_1_termination(t, ty, ht, lv):
  term_wf(Core.weight(t), t, ty, le_refl(Core.weight(t)), ht, lv)

def consistency_from_halts(+t: Core.Term, ht: Core.HasType(Nil{}, t, Core.TEmpty{}), lv: {Core.live(t) == True{} : Bool}, h: Core.Halts<t>) -> Empty:
  match h:
    case Core.Halts.Mk{+v, n, steps, isv}:
      canonical_empty(v, preservation_steps(n, t, v, steps, Core.TEmpty{}, ht, lv), isv)

def Laws.law_2_consistency(t, ht, lv):
  consistency_from_halts(t, ht, lv, Laws.law_1_termination(t, Core.TEmpty{}, ht, lv))

# ============================================================================
# 5. BendRT Flat Stackless Machine Simulation & LAW 3 (Compiler Correctness)
# ============================================================================

def decompile_compile(t: Core.Term) -> {Core.decompile(Core.compile(t)) == t : Core.Term}:
  match t:
    case Core.Var{_}: {==}
    case Core.MkUnit{}: {==}
    case Core.B0{}: {==}
    case Core.B1{}: {==}
    case Core.Rfl{}: {==}
    case Core.Lam{d, b}:
      %decompile_compile(b) : {Core.Lam{d, Core.decompile(Core.compile(b))} == Core.Lam{d, _} : Core.Term}
      {==}
    case Core.If{c, t0, t1}:
      %decompile_compile(c) : {Core.If{Core.decompile(Core.compile(c)), Core.decompile(Core.compile(t0)), Core.decompile(Core.compile(t1))} == Core.If{_, t0, t1} : Core.Term}
      %decompile_compile(t0) : {Core.If{Core.decompile(Core.compile(c)), Core.decompile(Core.compile(t0)), Core.decompile(Core.compile(t1))} == Core.If{Core.decompile(Core.compile(c)), _, t1} : Core.Term}
      %decompile_compile(t1) : {Core.If{Core.decompile(Core.compile(c)), Core.decompile(Core.compile(t0)), Core.decompile(Core.compile(t1))} == Core.If{Core.decompile(Core.compile(c)), Core.decompile(Core.compile(t0)), _} : Core.Term}
      {==}
    case Core.MkPair{a, b}:
      %decompile_compile(a) : {Core.MkPair{Core.decompile(Core.compile(a)), Core.decompile(Core.compile(b))} == Core.MkPair{_, b} : Core.Term}
      %decompile_compile(b) : {Core.MkPair{Core.decompile(Core.compile(a)), Core.decompile(Core.compile(b))} == Core.MkPair{Core.decompile(Core.compile(a)), _} : Core.Term}
      {==}
    case Core.LetPair{s, b}:
      %decompile_compile(s) : {Core.LetPair{Core.decompile(Core.compile(s)), Core.decompile(Core.compile(b))} == Core.LetPair{_, b} : Core.Term}
      %decompile_compile(b) : {Core.LetPair{Core.decompile(Core.compile(s)), Core.decompile(Core.compile(b))} == Core.LetPair{Core.decompile(Core.compile(s)), _} : Core.Term}
      {==}
    case Core.Apply{f, x}:
      %decompile_compile(f) : {Core.Apply{Core.decompile(Core.compile(f)), Core.decompile(Core.compile(x))} == Core.Apply{_, x} : Core.Term}
      %decompile_compile(x) : {Core.Apply{Core.decompile(Core.compile(f)), Core.decompile(Core.compile(x))} == Core.Apply{Core.decompile(Core.compile(f)), _} : Core.Term}
      {==}
    case Core.Rwt{e, b}:
      %decompile_compile(e) : {Core.Rwt{Core.decompile(Core.compile(e)), Core.decompile(Core.compile(b))} == Core.Rwt{_, b} : Core.Term}
      %decompile_compile(b) : {Core.Rwt{Core.decompile(Core.compile(e)), Core.decompile(Core.compile(b))} == Core.Rwt{Core.decompile(Core.compile(e)), _} : Core.Term}
      {==}

def cweight_compile(t: Core.Term) -> {Core.cweight(Core.compile(t)) == Core.weight(t) : Nat}:
  match t:
    case Core.Var{_}: {==}
    case Core.MkUnit{}: {==}
    case Core.B0{}: {==}
    case Core.B1{}: {==}
    case Core.Rfl{}: {==}
    case Core.Lam{_, b}:
      Equal.cong(Nat, Nat, n => 1n+n, Core.cweight(Core.compile(b)), Core.weight(b), cweight_compile(b))
    case Core.If{c, t0, t1}:
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.cweight(Core.compile(c)), Nat.max(Core.cweight(Core.compile(t0)), Core.cweight(Core.compile(t1)))),
        Nat.add(Core.weight(c), Nat.max(Core.weight(t0), Core.weight(t1))),
        add_eq(Core.cweight(Core.compile(c)), Core.weight(c),
               Nat.max(Core.cweight(Core.compile(t0)), Core.cweight(Core.compile(t1))),
               Nat.max(Core.weight(t0), Core.weight(t1)),
               cweight_compile(c),
               max_eq(Core.cweight(Core.compile(t0)), Core.weight(t0),
                      Core.cweight(Core.compile(t1)), Core.weight(t1),
                      cweight_compile(t0), cweight_compile(t1))))
    case Core.MkPair{a, b}:
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.cweight(Core.compile(a)), Core.cweight(Core.compile(b))),
        Nat.add(Core.weight(a), Core.weight(b)),
        add_eq(Core.cweight(Core.compile(a)), Core.weight(a), Core.cweight(Core.compile(b)), Core.weight(b),
               cweight_compile(a), cweight_compile(b)))
    case Core.LetPair{s, b}:
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.cweight(Core.compile(s)), Core.cweight(Core.compile(b))),
        Nat.add(Core.weight(s), Core.weight(b)),
        add_eq(Core.cweight(Core.compile(s)), Core.weight(s), Core.cweight(Core.compile(b)), Core.weight(b),
               cweight_compile(s), cweight_compile(b)))
    case Core.Apply{f, x}:
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.cweight(Core.compile(f)), Core.cweight(Core.compile(x))),
        Nat.add(Core.weight(f), Core.weight(x)),
        add_eq(Core.cweight(Core.compile(f)), Core.weight(f), Core.cweight(Core.compile(x)), Core.weight(x),
               cweight_compile(f), cweight_compile(x)))
    case Core.Rwt{e, b}:
      Equal.cong(Nat, Nat, n => 1n+n,
        Nat.add(Core.cweight(Core.compile(e)), Core.cweight(Core.compile(b))),
        Nat.add(Core.weight(e), Core.weight(b)),
        add_eq(Core.cweight(Core.compile(e)), Core.weight(e), Core.cweight(Core.compile(b)), Core.weight(b),
               cweight_compile(e), cweight_compile(b)))

def decompile_csubst_cmp(cm: Cmp, +i: Nat, +v: Core.Code)
  -> {Core.decompile(Core.csubst_cmp(cm, i, v)) == Core.subst_cmp(cm, i, Core.decompile(v)) : Core.Term}:
  match cm:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def decompile_csubst(c: Core.Code, +k: Nat, +v: Core.Code)
  -> {Core.decompile(Core.csubst(c, k, v)) == Core.subst(Core.decompile(c), k, Core.decompile(v)) : Core.Term}:
  match c:
    case Core.CVar{+i}: decompile_csubst_cmp(Nat.cmp(i, k), i, v)
    case Core.CUnit{}: {==}
    case Core.CB0{}: {==}
    case Core.CB1{}: {==}
    case Core.CRfl{}: {==}
    case Core.CLam{d, b}:
      %decompile_csubst(b, 1n+k, v) : {Core.Lam{d, Core.decompile(Core.csubst(b, 1n+k, v))} == Core.Lam{d, _} : Core.Term}
      {==}
    case Core.CCutIf{cond, t0, t1}:
      %decompile_csubst(cond, k, v) : {Core.If{Core.decompile(Core.csubst(cond, k, v)), Core.decompile(Core.csubst(t0, k, v)), Core.decompile(Core.csubst(t1, k, v))} == Core.If{_, Core.subst(Core.decompile(t0), k, Core.decompile(v)), Core.subst(Core.decompile(t1), k, Core.decompile(v))} : Core.Term}
      %decompile_csubst(t0, k, v) : {Core.If{Core.decompile(Core.csubst(cond, k, v)), Core.decompile(Core.csubst(t0, k, v)), Core.decompile(Core.csubst(t1, k, v))} == Core.If{Core.decompile(Core.csubst(cond, k, v)), _, Core.subst(Core.decompile(t1), k, Core.decompile(v))} : Core.Term}
      %decompile_csubst(t1, k, v) : {Core.If{Core.decompile(Core.csubst(cond, k, v)), Core.decompile(Core.csubst(t0, k, v)), Core.decompile(Core.csubst(t1, k, v))} == Core.If{Core.decompile(Core.csubst(cond, k, v)), Core.decompile(Core.csubst(t0, k, v)), _} : Core.Term}
      {==}
    case Core.CCutPair{a, b}:
      %decompile_csubst(a, k, v) : {Core.MkPair{Core.decompile(Core.csubst(a, k, v)), Core.decompile(Core.csubst(b, k, v))} == Core.MkPair{_, Core.subst(Core.decompile(b), k, Core.decompile(v))} : Core.Term}
      %decompile_csubst(b, k, v) : {Core.MkPair{Core.decompile(Core.csubst(a, k, v)), Core.decompile(Core.csubst(b, k, v))} == Core.MkPair{Core.decompile(Core.csubst(a, k, v)), _} : Core.Term}
      {==}
    case Core.CCutLetPair{s, b}:
      %decompile_csubst(s, k, v) : {Core.LetPair{Core.decompile(Core.csubst(s, k, v)), Core.decompile(Core.csubst(b, 2n+k, v))} == Core.LetPair{_, Core.subst(Core.decompile(b), 2n+k, Core.decompile(v))} : Core.Term}
      %decompile_csubst(b, 2n+k, v) : {Core.LetPair{Core.decompile(Core.csubst(s, k, v)), Core.decompile(Core.csubst(b, 2n+k, v))} == Core.LetPair{Core.decompile(Core.csubst(s, k, v)), _} : Core.Term}
      {==}
    case Core.CCutApp{f, x}:
      %decompile_csubst(f, k, v) : {Core.Apply{Core.decompile(Core.csubst(f, k, v)), Core.decompile(Core.csubst(x, k, v))} == Core.Apply{_, Core.subst(Core.decompile(x), k, Core.decompile(v))} : Core.Term}
      %decompile_csubst(x, k, v) : {Core.Apply{Core.decompile(Core.csubst(f, k, v)), Core.decompile(Core.csubst(x, k, v))} == Core.Apply{Core.decompile(Core.csubst(f, k, v)), _} : Core.Term}
      {==}
    case Core.CCutRwt{e, b}:
      %decompile_csubst(e, k, v) : {Core.Rwt{Core.decompile(Core.csubst(e, k, v)), Core.decompile(Core.csubst(b, k, v))} == Core.Rwt{_, Core.subst(Core.decompile(b), k, Core.decompile(v))} : Core.Term}
      %decompile_csubst(b, k, v) : {Core.Rwt{Core.decompile(Core.csubst(e, k, v)), Core.decompile(Core.csubst(b, k, v))} == Core.Rwt{Core.decompile(Core.csubst(e, k, v)), _} : Core.Term}
      {==}

def is_cval(c: Core.Code) -> Bool:
  match c:
    case Core.CVar{_}: False{}
    case Core.CUnit{}: True{}
    case Core.CB0{}: True{}
    case Core.CB1{}: True{}
    case Core.CRfl{}: True{}
    case Core.CLam{_, _}: True{}
    case Core.CCutIf{_, _, _}: False{}
    case Core.CCutPair{a, b}: Bool.and(is_cval(a), is_cval(b))
    case Core.CCutLetPair{_, _}: False{}
    case Core.CCutApp{_, _}: False{}
    case Core.CCutRwt{_, _}: False{}

def is_cval_eq(c: Core.Code) -> {is_cval(c) == Core.is_val(Core.decompile(c)) : Bool}:
  match c:
    case Core.CVar{_}: {==}
    case Core.CUnit{}: {==}
    case Core.CB0{}: {==}
    case Core.CB1{}: {==}
    case Core.CRfl{}: {==}
    case Core.CLam{_, _}: {==}
    case Core.CCutIf{_, _, _}: {==}
    case Core.CCutPair{a, b}:
      %is_cval_eq(a) : {Bool.and(is_cval(a), is_cval(b)) == Bool.and(_, Core.is_val(Core.decompile(b))) : Bool}
      %is_cval_eq(b) : {Bool.and(is_cval(a), is_cval(b)) == Bool.and(is_cval(a), _) : Bool}
      {==}
    case Core.CCutLetPair{_, _}: {==}
    case Core.CCutApp{_, _}: {==}
    case Core.CCutRwt{_, _}: {==}

# Reference interpreter agreement with Steps
def eval_n_val(fuel: Nat, +t: Core.Term, isv: {Core.is_val(t) == True{} : Bool})
  -> {Core.eval_n(fuel, t) == Some{t} : Maybe<&2, Core.Term>}:
  match fuel:
    case 0n:
      %Equal.sym(Bool, Core.is_val(t), True{}, isv) : {Core.eval_or(_, t, None{}) == Some{t} : Maybe<&2, Core.Term>}
      {==}
    case 1n+k:
      %Equal.sym(Bool, Core.is_val(t), True{}, isv) : {Core.eval_or(_, t, Maybe.bind(&2, Core.Term, Core.Term, Core.step(t), u => Core.eval_n(k, u))) == Some{t} : Maybe<&2, Core.Term>}
      {==}

def step_not_val(b: Bool, +t: Core.Term, +mid: Core.Term,
  eb: {Core.is_val(t) == b : Bool},
  st: {Core.step(t) == Some{mid} : Maybe<&2, Core.Term>})
  -> {Core.is_val(t) == False{} : Bool}:
  match b:
    case False{}: eb
    case True{}:
      Empty.absurd({Core.is_val(t) == False{} : Bool},
        none_some_clash(Core.Term, mid,
          Equal.trans(Maybe<&2, Core.Term>, None{}, Core.step(t), Some{mid},
            Equal.sym(Maybe<&2, Core.Term>, Core.step(t), None{}, val_no_step(t, eb)), st)))

def eval_steps(n: Nat, fuel: Nat, +t: Core.Term, +v: Core.Term,
  steps: Core.Steps<t, v, n>,
  isv: {Core.is_val(v) == True{} : Bool},
  le: {Nat.is_le(n, fuel) == True{} : Bool})
  -> {Core.eval_n(fuel, t) == Some{v} : Maybe<&2, Core.Term>}:
  match n fuel steps:
    case 0n _ Core.Steps.Done{eq, _}:
      %Equal.sym(Core.Term, t, v, eq) : {Core.eval_n(fuel, _) == Some{v} : Maybe<&2, Core.Term>}
      eval_n_val(fuel, v, isv)
    case 0n _ Core.Steps.More{_, m, eq_n, _, _}:
      Empty.absurd({Core.eval_n(fuel, t) == Some{v} : Maybe<&2, Core.Term>}, nat_zero_succ(m, eq_n))
    case 1n+np _ Core.Steps.Done{_, eq_n}:
      Empty.absurd({Core.eval_n(fuel, t) == Some{v} : Maybe<&2, Core.Term>}, nat_zero_succ(np, Equal.sym(Nat, 1n+np, 0n, eq_n)))
    case 1n+np 0n Core.Steps.More{_, _, _, _, _}:
      Empty.absurd({Core.eval_n(0n, t) == Some{v} : Maybe<&2, Core.Term>}, bool_clash_l(le))
    case 1n++np 1n++fp Core.Steps.More{+mid, +m, eq_n, +s, rest}:
      +nv = step_not_val(Core.is_val(t), t, mid, {==}, s)
      %Equal.sym(Bool, Core.is_val(t), False{}, nv) : {Core.eval_or(_, t, Maybe.bind(&2, Core.Term, Core.Term, Core.step(t), u => Core.eval_n(fp, u))) == Some{v} : Maybe<&2, Core.Term>}
      %Equal.sym(Maybe<&2, Core.Term>, Core.step(t), Some{mid}, s) : {Maybe.bind(&2, Core.Term, Core.Term, _, u => Core.eval_n(fp, u)) == Some{v} : Maybe<&2, Core.Term>}
      eval_steps(np, fp, mid, v, cast_steps_n(mid, v, m, np, Equal.sym(Nat, np, m, nat_succ_inj(np, m, eq_n)), rest), isv, le)

def steps_le_weight_more(+np: Nat, +t: Core.Term, +mid: Core.Term, +ty: Core.Ty,
  inv: StepInv(t, mid, ty),
  ih: Core.HasType(Nil{}, mid, ty) -> {Core.live(mid) == True{} : Bool} -> {Nat.is_le(np, Core.weight(mid)) == True{} : Bool})
  -> {Nat.is_le(1n+np, Core.weight(t)) == True{} : Bool}:
  match inv:
    case Tuple{hm, Tuple{ltm, lm}}:
      le_trans(1n+np, 1n+Core.weight(mid), Core.weight(t), ih(hm, lm), lt_to_succ_le(Core.weight(mid), Core.weight(t), ltm))

def steps_le_weight(n: Nat, +t: Core.Term, +v: Core.Term,
  steps: Core.Steps<t, v, n>, +ty: Core.Ty,
  ht: Core.HasType(Nil{}, t, ty),
  lv: {Core.live(t) == True{} : Bool})
  -> {Nat.is_le(n, Core.weight(t)) == True{} : Bool}:
  match n steps:
    case 0n Core.Steps.Done{_, _}: le_zero_l(Core.weight(t))
    case 0n Core.Steps.More{_, m, eq_n, _, _}:
      Empty.absurd({Nat.is_le(0n, Core.weight(t)) == True{} : Bool}, nat_zero_succ(m, eq_n))
    case 1n+np Core.Steps.Done{_, eq_n}:
      Empty.absurd({Nat.is_le(1n+np, Core.weight(t)) == True{} : Bool}, nat_zero_succ(np, Equal.sym(Nat, 1n+np, 0n, eq_n)))
    case 1n++np Core.Steps.More{+mid, +m, eq_n, s, rest}:
      steps_le_weight_more(np, t, mid, ty, step_inv(t, mid, ty, ht, lv, s),
        hm => lm => steps_le_weight(np, mid, v, cast_steps_n(mid, v, m, np, Equal.sym(Nat, np, m, nat_succ_inj(np, m, eq_n)), rest), ty, hm, lm))

# Machine Continuation Plug, Well-Formedness, and Focus Cost
def plug_frame(f: Core.Frame, t: Core.Term) -> Core.Term:
  match f:
    case Core.FIf{t0, t1}: Core.If{t, Core.decompile(t0), Core.decompile(t1)}
    case Core.FPairL{snd}: Core.MkPair{t, Core.decompile(snd)}
    case Core.FPairR{fst}: Core.MkPair{Core.decompile(fst), t}
    case Core.FLetPair{b}: Core.LetPair{t, Core.decompile(b)}
    case Core.FAppL{arg}: Core.Apply{t, Core.decompile(arg)}
    case Core.FAppR{fun}: Core.Apply{Core.decompile(fun), t}
    case Core.FRwt{b}: Core.Rwt{t, Core.decompile(b)}

def plug(ks: List<&2, Core.Frame>, t: Core.Term) -> Core.Term:
  match ks:
    case Nil{}: t
    case f <> rest: plug(rest, plug_frame(f, t))

def plug_state(st: Core.MachineState) -> Core.Term:
  match st:
    case Core.MEval{c, ks}: plug(ks, Core.decompile(c))
    case Core.MRet{v, ks}: plug(ks, Core.decompile(v))
    case Core.MDone{v}: Core.decompile(v)

def wf_frame(f: Core.Frame) -> Bool:
  match f:
    case Core.FIf{_, _}: True{}
    case Core.FPairL{_}: True{}
    case Core.FPairR{v1}: is_cval(v1)
    case Core.FLetPair{_}: True{}
    case Core.FAppL{_}: True{}
    case Core.FAppR{vf}: is_cval(vf)
    case Core.FRwt{_}: True{}

def wf_ks(ks: List<&2, Core.Frame>) -> Bool:
  match ks:
    case Nil{}: True{}
    case f <> rest: Bool.and(wf_frame(f), wf_ks(rest))

def wf_state(st: Core.MachineState) -> Bool:
  match st:
    case Core.MEval{_, ks}: wf_ks(ks)
    case Core.MRet{v, ks}: Bool.and(is_cval(v), wf_ks(ks))
    case Core.MDone{_}: False{}

def eval_cost(c: Core.Code) -> Nat:
  match c:
    case Core.CVar{_}: 1n
    case Core.CUnit{}: 1n
    case Core.CB0{}: 1n
    case Core.CB1{}: 1n
    case Core.CRfl{}: 1n
    case Core.CLam{_, _}: 1n
    case Core.CCutIf{cond, _, _}: 1n+eval_cost(cond)
    case Core.CCutPair{a, b}: 3n+Nat.add(eval_cost(a), eval_cost(b))
    case Core.CCutLetPair{s, _}: 1n+eval_cost(s)
    case Core.CCutApp{f, x}: 2n+Nat.add(eval_cost(f), eval_cost(x))
    case Core.CCutRwt{e, _}: 1n+eval_cost(e)

def frame_cost(f: Core.Frame) -> Nat:
  match f:
    case Core.FIf{_, _}: 0n
    case Core.FPairL{snd}: 2n+eval_cost(snd)
    case Core.FPairR{_}: 1n
    case Core.FLetPair{_}: 0n
    case Core.FAppL{arg}: 1n+eval_cost(arg)
    case Core.FAppR{_}: 0n
    case Core.FRwt{_}: 0n

def ks_cost(ks: List<&2, Core.Frame>) -> Nat:
  match ks:
    case Nil{}: 0n
    case f <> rest: Nat.add(frame_cost(f), ks_cost(rest))

def focus_cost(st: Core.MachineState) -> Nat:
  match st:
    case Core.MEval{c, ks}: Nat.add(eval_cost(c), ks_cost(ks))
    case Core.MRet{_, ks}: ks_cost(ks)
    case Core.MDone{_}: 0n

def triple_succ(+a: Nat) -> {Core.triple(1n+a) == 3n+Core.triple(a) : Nat}:
  %nat_add_succ(a, 1n+a) : {1n+Nat.add(a, 1n+Nat.add(a, 1n+a)) == 3n+Core.triple(a) : Nat}
  %Equal.sym(Nat, Nat.add(a, 1n+a), 1n+Nat.add(a, a), nat_add_succ(a, a)) : {1n+Nat.add(a, 1n+_) == 3n+Core.triple(a) : Nat}
  %Equal.sym(Nat, Nat.add(a, 2n+Nat.add(a, a)), 1n+Nat.add(a, 1n+Nat.add(a, a)), nat_add_succ(a, 1n+Nat.add(a, a))) : {1n+_ == 3n+Core.triple(a) : Nat}
  %Equal.sym(Nat, Nat.add(a, 1n+Nat.add(a, a)), 1n+Nat.add(a, Nat.add(a, a)), nat_add_succ(a, Nat.add(a, a))) : {2n+_ == 3n+Core.triple(a) : Nat}
  {==}

def triple_add(a: Nat, +b: Nat) -> {Core.triple(Nat.add(a, b)) == Nat.add(Core.triple(a), Core.triple(b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat, Core.triple(1n+Nat.add(p, b)), 3n+Core.triple(Nat.add(p, b)), triple_succ(Nat.add(p, b))) : {_ == Nat.add(Core.triple(1n+p), Core.triple(b)) : Nat}
      %Equal.sym(Nat, Core.triple(1n+p), 3n+Core.triple(p), triple_succ(p)) : {3n+Core.triple(Nat.add(p, b)) == Nat.add(_, Core.triple(b)) : Nat}
      %triple_add(p, b) : {3n+Core.triple(Nat.add(p, b)) == 3n+_ : Nat}
      {==}

def triple_mono(+a: Nat, +b: Nat, +le: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Core.triple(a), Core.triple(b)) == True{} : Bool}:
  le_add_both(a, b, Nat.add(a, a), Nat.add(b, b), le, le_add_both(a, b, a, b, le, le))

def eval_cost_le(c: Core.Code) -> {Nat.is_le(eval_cost(c), Core.triple(Core.weight(Core.decompile(c)))) == True{} : Bool}:
  match c:
    case Core.CVar{_}: {==}
    case Core.CUnit{}: {==}
    case Core.CB0{}: {==}
    case Core.CB1{}: {==}
    case Core.CRfl{}: {==}
    case Core.CLam{_, +b}:
      le_zero_l(Nat.add(Core.weight(Core.decompile(b)), Nat.add(1n+Core.weight(Core.decompile(b)), 1n+Core.weight(Core.decompile(b)))))
    case Core.CCutIf{+cond, +t0, +t1}:
      +w0 = Core.weight(Core.decompile(cond))
      +wm = Nat.max(Core.weight(Core.decompile(t0)), Core.weight(Core.decompile(t1)))
      %Equal.sym(Nat, Core.triple(1n+Nat.add(w0, wm)), 3n+Core.triple(Nat.add(w0, wm)), triple_succ(Nat.add(w0, wm))) : {Nat.is_le(1n+eval_cost(cond), _) == True{} : Bool}
      %Equal.sym(Nat, Core.triple(Nat.add(w0, wm)), Nat.add(Core.triple(w0), Core.triple(wm)), triple_add(w0, wm)) : {Nat.is_le(1n+eval_cost(cond), 3n+_) == True{} : Bool}
      le_succ_r(eval_cost(cond), 1n+Nat.add(Core.triple(w0), Core.triple(wm)),
        le_succ_r(eval_cost(cond), Nat.add(Core.triple(w0), Core.triple(wm)),
          le_trans(eval_cost(cond), Core.triple(w0), Nat.add(Core.triple(w0), Core.triple(wm)),
            eval_cost_le(cond), le_add_r(Core.triple(w0), Core.triple(wm)))))
    case Core.CCutPair{+a, +b}:
      +wa = Core.weight(Core.decompile(a))
      +wb = Core.weight(Core.decompile(b))
      %Equal.sym(Nat, Core.triple(1n+Nat.add(wa, wb)), 3n+Core.triple(Nat.add(wa, wb)), triple_succ(Nat.add(wa, wb))) : {Nat.is_le(3n+Nat.add(eval_cost(a), eval_cost(b)), _) == True{} : Bool}
      %Equal.sym(Nat, Core.triple(Nat.add(wa, wb)), Nat.add(Core.triple(wa), Core.triple(wb)), triple_add(wa, wb)) : {Nat.is_le(3n+Nat.add(eval_cost(a), eval_cost(b)), 3n+_) == True{} : Bool}
      le_add_both(eval_cost(a), Core.triple(wa), eval_cost(b), Core.triple(wb), eval_cost_le(a), eval_cost_le(b))
    case Core.CCutLetPair{+s, +b}:
      +ws = Core.weight(Core.decompile(s))
      +wb = Core.weight(Core.decompile(b))
      %Equal.sym(Nat, Core.triple(1n+Nat.add(ws, wb)), 3n+Core.triple(Nat.add(ws, wb)), triple_succ(Nat.add(ws, wb))) : {Nat.is_le(1n+eval_cost(s), _) == True{} : Bool}
      %Equal.sym(Nat, Core.triple(Nat.add(ws, wb)), Nat.add(Core.triple(ws), Core.triple(wb)), triple_add(ws, wb)) : {Nat.is_le(1n+eval_cost(s), 3n+_) == True{} : Bool}
      le_succ_r(eval_cost(s), 1n+Nat.add(Core.triple(ws), Core.triple(wb)),
        le_succ_r(eval_cost(s), Nat.add(Core.triple(ws), Core.triple(wb)),
          le_trans(eval_cost(s), Core.triple(ws), Nat.add(Core.triple(ws), Core.triple(wb)),
            eval_cost_le(s), le_add_r(Core.triple(ws), Core.triple(wb)))))
    case Core.CCutApp{+f, +x}:
      +wf = Core.weight(Core.decompile(f))
      +wx = Core.weight(Core.decompile(x))
      %Equal.sym(Nat, Core.triple(1n+Nat.add(wf, wx)), 3n+Core.triple(Nat.add(wf, wx)), triple_succ(Nat.add(wf, wx))) : {Nat.is_le(2n+Nat.add(eval_cost(f), eval_cost(x)), _) == True{} : Bool}
      %Equal.sym(Nat, Core.triple(Nat.add(wf, wx)), Nat.add(Core.triple(wf), Core.triple(wx)), triple_add(wf, wx)) : {Nat.is_le(2n+Nat.add(eval_cost(f), eval_cost(x)), 3n+_) == True{} : Bool}
      le_succ_r(Nat.add(eval_cost(f), eval_cost(x)), Nat.add(Core.triple(wf), Core.triple(wx)),
        le_add_both(eval_cost(f), Core.triple(wf), eval_cost(x), Core.triple(wx), eval_cost_le(f), eval_cost_le(x)))
    case Core.CCutRwt{+e, +b}:
      +we = Core.weight(Core.decompile(e))
      +wb = Core.weight(Core.decompile(b))
      %Equal.sym(Nat, Core.triple(1n+Nat.add(we, wb)), 3n+Core.triple(Nat.add(we, wb)), triple_succ(Nat.add(we, wb))) : {Nat.is_le(1n+eval_cost(e), _) == True{} : Bool}
      %Equal.sym(Nat, Core.triple(Nat.add(we, wb)), Nat.add(Core.triple(we), Core.triple(wb)), triple_add(we, wb)) : {Nat.is_le(1n+eval_cost(e), 3n+_) == True{} : Bool}
      le_succ_r(eval_cost(e), 1n+Nat.add(Core.triple(we), Core.triple(wb)),
        le_succ_r(eval_cost(e), Nat.add(Core.triple(we), Core.triple(wb)),
          le_trans(eval_cost(e), Core.triple(we), Nat.add(Core.triple(we), Core.triple(wb)),
            eval_cost_le(e), le_add_r(Core.triple(we), Core.triple(wb)))))

def le_add_comm_assoc(+fc: Nat, +rc: Nat, +tw: Nat)
  -> {Nat.is_le(Nat.add(Nat.add(fc, rc), tw), Nat.add(rc, Nat.add(fc, tw))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(fc, rc), Nat.add(rc, fc), nat_add_comm(fc, rc)) : {Nat.is_le(Nat.add(_, tw), Nat.add(rc, Nat.add(fc, tw))) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(rc, fc), tw), Nat.add(rc, Nat.add(fc, tw)), nat_add_assoc(rc, fc, tw)) : {Nat.is_le(_, Nat.add(rc, Nat.add(fc, tw))) == True{} : Bool}
  le_refl(Nat.add(rc, Nat.add(fc, tw)))

def frame_cost_le(f: Core.Frame, +t: Core.Term)
  -> {Nat.is_le(Nat.add(frame_cost(f), Core.triple(Core.weight(t))), Core.triple(Core.weight(plug_frame(f, t)))) == True{} : Bool}:
  match f:
    case Core.FIf{+t0, +t1}:
      +wt = Core.weight(t)
      +wm = Nat.max(Core.weight(Core.decompile(t0)), Core.weight(Core.decompile(t1)))
      triple_mono(wt, 1n+Nat.add(wt, wm), le_succ_r(wt, Nat.add(wt, wm), le_add_r(wt, wm)))
    case Core.FPairL{+snd}:
      +wt = Core.weight(t)
      +wb = Core.weight(Core.decompile(snd))
      %Equal.sym(Nat, Core.triple(1n+Nat.add(wt, wb)), 3n+Core.triple(Nat.add(wt, wb)), triple_succ(Nat.add(wt, wb))) : {Nat.is_le(2n+Nat.add(eval_cost(snd), Core.triple(wt)), _) == True{} : Bool}
      %Equal.sym(Nat, Core.triple(Nat.add(wt, wb)), Nat.add(Core.triple(wt), Core.triple(wb)), triple_add(wt, wb)) : {Nat.is_le(2n+Nat.add(eval_cost(snd), Core.triple(wt)), 3n+_) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(eval_cost(snd), Core.triple(wt)), Nat.add(Core.triple(wt), eval_cost(snd)), nat_add_comm(eval_cost(snd), Core.triple(wt))) : {Nat.is_le(2n+_, 3n+Nat.add(Core.triple(wt), Core.triple(wb))) == True{} : Bool}
      le_succ_r(Nat.add(Core.triple(wt), eval_cost(snd)), Nat.add(Core.triple(wt), Core.triple(wb)),
        le_add_mono_r(Core.triple(wt), eval_cost(snd), Core.triple(wb), eval_cost_le(snd)))
    case Core.FPairR{+fst}:
      +wt = Core.weight(t)
      +wa = Core.weight(Core.decompile(fst))
      %Equal.sym(Nat, Core.triple(1n+Nat.add(wa, wt)), 3n+Core.triple(Nat.add(wa, wt)), triple_succ(Nat.add(wa, wt))) : {Nat.is_le(1n+Core.triple(wt), _) == True{} : Bool}
      %Equal.sym(Nat, Core.triple(Nat.add(wa, wt)), Nat.add(Core.triple(wa), Core.triple(wt)), triple_add(wa, wt)) : {Nat.is_le(1n+Core.triple(wt), 3n+_) == True{} : Bool}
      le_succ_r(Core.triple(wt), 1n+Nat.add(Core.triple(wa), Core.triple(wt)),
        le_succ_r(Core.triple(wt), Nat.add(Core.triple(wa), Core.triple(wt)),
          le_add_l(Core.triple(wa), Core.triple(wt))))
    case Core.FLetPair{+b}:
      +wt = Core.weight(t)
      +wb = Core.weight(Core.decompile(b))
      triple_mono(wt, 1n+Nat.add(wt, wb), le_succ_r(wt, Nat.add(wt, wb), le_add_r(wt, wb)))
    case Core.FAppL{+arg}:
      +wt = Core.weight(t)
      +wx = Core.weight(Core.decompile(arg))
      %Equal.sym(Nat, Core.triple(1n+Nat.add(wt, wx)), 3n+Core.triple(Nat.add(wt, wx)), triple_succ(Nat.add(wt, wx))) : {Nat.is_le(1n+Nat.add(eval_cost(arg), Core.triple(wt)), _) == True{} : Bool}
      %Equal.sym(Nat, Core.triple(Nat.add(wt, wx)), Nat.add(Core.triple(wt), Core.triple(wx)), triple_add(wt, wx)) : {Nat.is_le(1n+Nat.add(eval_cost(arg), Core.triple(wt)), 3n+_) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(eval_cost(arg), Core.triple(wt)), Nat.add(Core.triple(wt), eval_cost(arg)), nat_add_comm(eval_cost(arg), Core.triple(wt))) : {Nat.is_le(1n+_, 3n+Nat.add(Core.triple(wt), Core.triple(wx))) == True{} : Bool}
      le_succ_r(Nat.add(Core.triple(wt), eval_cost(arg)), 1n+Nat.add(Core.triple(wt), Core.triple(wx)),
        le_succ_r(Nat.add(Core.triple(wt), eval_cost(arg)), Nat.add(Core.triple(wt), Core.triple(wx)),
          le_add_mono_r(Core.triple(wt), eval_cost(arg), Core.triple(wx), eval_cost_le(arg))))
    case Core.FAppR{+fun}:
      +wt = Core.weight(t)
      +wf = Core.weight(Core.decompile(fun))
      triple_mono(wt, 1n+Nat.add(wf, wt), le_succ_r(wt, Nat.add(wf, wt), le_add_l(wf, wt)))
    case Core.FRwt{+b}:
      +wt = Core.weight(t)
      +wb = Core.weight(Core.decompile(b))
      triple_mono(wt, 1n+Nat.add(wt, wb), le_succ_r(wt, Nat.add(wt, wb), le_add_r(wt, wb)))

def ks_cost_le(ks: List<&2, Core.Frame>, +t: Core.Term)
  -> {Nat.is_le(Nat.add(ks_cost(ks), Core.triple(Core.weight(t))), Core.triple(Core.weight(plug(ks, t)))) == True{} : Bool}:
  match ks:
    case Nil{}: le_refl(Core.triple(Core.weight(t)))
    case +f <> +rest:
      +fc = frame_cost(f)
      +rc = ks_cost(rest)
      +tw = Core.triple(Core.weight(t))
      +pf = plug_frame(f, t)
      +le1 = le_trans(Nat.add(Nat.add(fc, rc), tw), Nat.add(rc, Nat.add(fc, tw)), Nat.add(rc, Core.triple(Core.weight(pf))),
               le_add_comm_assoc(fc, rc, tw),
               le_add_mono_r(rc, Nat.add(fc, tw), Core.triple(Core.weight(pf)), frame_cost_le(f, t)))
      le_trans(Nat.add(Nat.add(fc, rc), tw), Nat.add(rc, Core.triple(Core.weight(pf))), Core.triple(Core.weight(plug(rest, pf))),
        le1, ks_cost_le(rest, pf))

def focus_cost_le(st: Core.MachineState)
  -> {Nat.is_le(focus_cost(st), Core.triple(Core.weight(plug_state(st)))) == True{} : Bool}:
  match st:
    case Core.MEval{+c, +ks}:
      %Equal.sym(Nat, Nat.add(eval_cost(c), ks_cost(ks)), Nat.add(ks_cost(ks), eval_cost(c)), nat_add_comm(eval_cost(c), ks_cost(ks))) : {Nat.is_le(_, Core.triple(Core.weight(plug(ks, Core.decompile(c))))) == True{} : Bool}
      le_trans(Nat.add(ks_cost(ks), eval_cost(c)), Nat.add(ks_cost(ks), Core.triple(Core.weight(Core.decompile(c)))),
        Core.triple(Core.weight(plug(ks, Core.decompile(c)))),
        le_add_mono_r(ks_cost(ks), eval_cost(c), Core.triple(Core.weight(Core.decompile(c))), eval_cost_le(c)),
        ks_cost_le(ks, Core.decompile(c)))
    case Core.MRet{+v, +ks}:
      le_trans(ks_cost(ks), Nat.add(ks_cost(ks), Core.triple(Core.weight(Core.decompile(v)))),
        Core.triple(Core.weight(plug(ks, Core.decompile(v)))),
        le_add_r(ks_cost(ks), Core.triple(Core.weight(Core.decompile(v)))),
        ks_cost_le(ks, Core.decompile(v)))
    case Core.MDone{+v}: le_zero_l(Core.triple(Core.weight(Core.decompile(v))))

# Hole Typing & Evaluation Context Stepping
type HoleTyped<-t: Core.Term> is Data:
  HoleTyped.Mk{ty: Core.Ty, ht: Core.HasType(Nil{}, t, ty)}

def frame_hole_typed(f: Core.Frame, +t: Core.Term, +ty: Core.Ty, ht: Core.HasType(Nil{}, plug_frame(f, t), ty)) -> HoleTyped<t>:
  match f:
    case Core.FIf{_, _}:
      match ht:
        case Tuple{hc, _}: HoleTyped.Mk{Core.TBit{}, hc}
    case Core.FPairL{_}:
      match ty:
        case Core.TPair{ta, _}:
          match ht:
            case Tuple{ha, _}: HoleTyped.Mk{ta, ha}
        case Core.TEmpty{}: Empty.absurd(HoleTyped<t>, ht)
        case Core.TUnit{}: Empty.absurd(HoleTyped<t>, ht)
        case Core.TBit{}: Empty.absurd(HoleTyped<t>, ht)
        case Core.TFun{_, _}: Empty.absurd(HoleTyped<t>, ht)
        case Core.TEq{_, _}: Empty.absurd(HoleTyped<t>, ht)
    case Core.FPairR{_}:
      match ty:
        case Core.TPair{_, tb}:
          match ht:
            case Tuple{_, hb}: HoleTyped.Mk{tb, hb}
        case Core.TEmpty{}: Empty.absurd(HoleTyped<t>, ht)
        case Core.TUnit{}: Empty.absurd(HoleTyped<t>, ht)
        case Core.TBit{}: Empty.absurd(HoleTyped<t>, ht)
        case Core.TFun{_, _}: Empty.absurd(HoleTyped<t>, ht)
        case Core.TEq{_, _}: Empty.absurd(HoleTyped<t>, ht)
    case Core.FLetPair{_}:
      match ht:
        case Tuple{+ta, Tuple{+tb, Tuple{hs, _}}}: HoleTyped.Mk{Core.TPair{ta, tb}, hs}
    case Core.FAppL{_}:
      match ht:
        case Tuple{+dom, Tuple{hf, _}}: HoleTyped.Mk{Core.TFun{dom, ty}, hf}
    case Core.FAppR{_}:
      match ht:
        case Tuple{+dom, Tuple{_, hx}}: HoleTyped.Mk{dom, hx}
    case Core.FRwt{_}:
      match ht:
        case Tuple{+a, Tuple{he, _}}: HoleTyped.Mk{Core.TEq{a, ty}, he}

def plug_hole_typed_step(f: Core.Frame, +t: Core.Term, h: HoleTyped<plug_frame(f, t)>) -> HoleTyped<t>:
  match h:
    case HoleTyped.Mk{ty, ht}: frame_hole_typed(f, t, ty, ht)

def plug_hole_typed(ks: List<&2, Core.Frame>, +t: Core.Term, +ty: Core.Ty, ht: Core.HasType(Nil{}, plug(ks, t), ty)) -> HoleTyped<t>:
  match ks:
    case Nil{}: HoleTyped.Mk{ty, ht}
    case +f <> rest: plug_hole_typed_step(f, t, plug_hole_typed(rest, plug_frame(f, t), ty, ht))

def plug_frame_step(f: Core.Frame, +r: Core.Term, +r2: Core.Term,
  wf: {wf_frame(f) == True{} : Bool},
  sr: {Core.step(r) == Some{r2} : Maybe<&2, Core.Term>})
  -> {Core.step(plug_frame(f, r)) == Some{plug_frame(f, r2)} : Maybe<&2, Core.Term>}:
  match f:
    case Core.FIf{t0, t1}:
      Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, s => Core.step_if(s, r, Core.decompile(t0), Core.decompile(t1)), Core.step(r), Some{r2}, sr)
    case Core.FPairL{snd}:
      Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, s => Core.step_pair(s, Core.is_val(r), Core.step(Core.decompile(snd)), r, Core.decompile(snd)), Core.step(r), Some{r2}, sr)
    case Core.FPairR{+fst}:
      +vf = Equal.trans(Bool, Core.is_val(Core.decompile(fst)), is_cval(fst), True{}, Equal.sym(Bool, is_cval(fst), Core.is_val(Core.decompile(fst)), is_cval_eq(fst)), wf)
      +nsf = val_no_step(Core.decompile(fst), vf)
      %Equal.sym(Maybe<&2, Core.Term>, Core.step(Core.decompile(fst)), None{}, nsf) : {Core.step_pair(_, Core.is_val(Core.decompile(fst)), Core.step(r), Core.decompile(fst), r) == Some{Core.MkPair{Core.decompile(fst), r2}} : Maybe<&2, Core.Term>}
      %Equal.sym(Bool, Core.is_val(Core.decompile(fst)), True{}, vf) : {Core.step_pair_r(_, Core.step(r), Core.decompile(fst)) == Some{Core.MkPair{Core.decompile(fst), r2}} : Maybe<&2, Core.Term>}
      %Equal.sym(Maybe<&2, Core.Term>, Core.step(r), Some{r2}, sr) : {Core.step_pair_r(True{}, _, Core.decompile(fst)) == Some{Core.MkPair{Core.decompile(fst), r2}} : Maybe<&2, Core.Term>}
      {==}
    case Core.FLetPair{b}:
      Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, s => Core.step_letpair(s, r, Core.decompile(b)), Core.step(r), Some{r2}, sr)
    case Core.FAppL{arg}:
      Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, s => Core.step_app(s, Core.is_val(r), Core.step(Core.decompile(arg)), Core.is_val(Core.decompile(arg)), r, Core.decompile(arg)), Core.step(r), Some{r2}, sr)
    case Core.FAppR{+fun}:
      +vf = Equal.trans(Bool, Core.is_val(Core.decompile(fun)), is_cval(fun), True{}, Equal.sym(Bool, is_cval(fun), Core.is_val(Core.decompile(fun)), is_cval_eq(fun)), wf)
      +nsf = val_no_step(Core.decompile(fun), vf)
      %Equal.sym(Maybe<&2, Core.Term>, Core.step(Core.decompile(fun)), None{}, nsf) : {Core.step_app(_, Core.is_val(Core.decompile(fun)), Core.step(r), Core.is_val(r), Core.decompile(fun), r) == Some{Core.Apply{Core.decompile(fun), r2}} : Maybe<&2, Core.Term>}
      %Equal.sym(Bool, Core.is_val(Core.decompile(fun)), True{}, vf) : {Core.step_app_x(_, Core.step(r), Core.is_val(r), Core.decompile(fun), r) == Some{Core.Apply{Core.decompile(fun), r2}} : Maybe<&2, Core.Term>}
      %Equal.sym(Maybe<&2, Core.Term>, Core.step(r), Some{r2}, sr) : {Core.step_app_x(True{}, _, Core.is_val(r), Core.decompile(fun), r) == Some{Core.Apply{Core.decompile(fun), r2}} : Maybe<&2, Core.Term>}
      {==}
    case Core.FRwt{b}:
      Equal.cong(Maybe<&2, Core.Term>, Maybe<&2, Core.Term>, s => Core.step_rwt(s, r, Core.decompile(b)), Core.step(r), Some{r2}, sr)

def plug_step(ks: List<&2, Core.Frame>, +r: Core.Term, +r2: Core.Term,
  +wf: {wf_ks(ks) == True{} : Bool},
  sr: {Core.step(r) == Some{r2} : Maybe<&2, Core.Term>})
  -> {Core.step(plug(ks, r)) == Some{plug(ks, r2)} : Maybe<&2, Core.Term>}:
  match ks:
    case Nil{}: sr
    case +f <> rest:
      plug_step(rest, plug_frame(f, r), plug_frame(f, r2),
        bool_and_r(wf_frame(f), wf_ks(rest), wf),
        plug_frame_step(f, r, r2, bool_and_l(wf_frame(f), wf_ks(rest), wf), sr))

def mrun_n_mono_bind(ms: Maybe<&2, Core.MachineState>, +kp: Nat, +k2p: Nat, +v: Core.Term,
  le: {Nat.is_le(kp, k2p) == True{} : Bool},
  eq: {Maybe.bind(&2, Core.MachineState, Core.Term, ms, s2 => Core.mrun_n(kp, s2)) == Some{v} : Maybe<&2, Core.Term>},
  ih: @+s2: Core.MachineState -> {Core.mrun_n(kp, s2) == Some{v} : Maybe<&2, Core.Term>} -> {Core.mrun_n(k2p, s2) == Some{v} : Maybe<&2, Core.Term>})
  -> {Maybe.bind(&2, Core.MachineState, Core.Term, ms, s2 => Core.mrun_n(k2p, s2)) == Some{v} : Maybe<&2, Core.Term>}:
  match ms:
    case None{}: Empty.absurd({None{} == Some{v} : Maybe<&2, Core.Term>}, none_some_clash(Core.Term, v, eq))
    case Some{s2}: ih(s2, eq)

def mrun_n_mono(k: Nat, k2: Nat, +st: Core.MachineState, +v: Core.Term,
  +le: {Nat.is_le(k, k2) == True{} : Bool},
  eq: {Core.mrun_n(k, st) == Some{v} : Maybe<&2, Core.Term>})
  -> {Core.mrun_n(k2, st) == Some{v} : Maybe<&2, Core.Term>}:
  match k k2 st:
    case 0n 0n Core.MDone{_}: eq
    case 0n 1n+_ Core.MDone{_}: eq
    case 1n+_ 0n Core.MDone{_}: eq
    case 1n+_ 1n+_ Core.MDone{_}: eq
    case 0n _ Core.MEval{_, _}: Empty.absurd({Core.mrun_n(k2, st) == Some{v} : Maybe<&2, Core.Term>}, none_some_clash(Core.Term, v, eq))
    case 0n _ Core.MRet{_, _}: Empty.absurd({Core.mrun_n(k2, st) == Some{v} : Maybe<&2, Core.Term>}, none_some_clash(Core.Term, v, eq))
    case 1n+kp 0n Core.MEval{_, _}: Empty.absurd({None{} == Some{v} : Maybe<&2, Core.Term>}, bool_clash_l(le))
    case 1n+kp 0n Core.MRet{_, _}: Empty.absurd({None{} == Some{v} : Maybe<&2, Core.Term>}, bool_clash_l(le))
    case 1n++kp 1n++k2p Core.MEval{c, ks}:
      mrun_n_mono_bind(Core.mstep(Core.MEval{c, ks}), kp, k2p, v, le, eq, s2 => e => mrun_n_mono(kp, k2p, s2, v, le, e))
    case 1n++kp 1n++k2p Core.MRet{cv, ks}:
      mrun_n_mono_bind(Core.mstep(Core.MRet{cv, ks}), kp, k2p, v, le, eq, s2 => e => mrun_n_mono(kp, k2p, s2, v, le, e))

def mrun_n_step(+k: Nat, st: Core.MachineState, +st2: Core.MachineState,
  wf: {wf_state(st) == True{} : Bool},
  ms: {Core.mstep(st) == Some{st2} : Maybe<&2, Core.MachineState>})
  -> {Core.mrun_n(1n+k, st) == Core.mrun_n(k, st2) : Maybe<&2, Core.Term>}:
  match st:
    case Core.MDone{v}: Empty.absurd({Some{Core.decompile(v)} == Core.mrun_n(k, st2) : Maybe<&2, Core.Term>}, bool_clash_l(wf))
    case Core.MEval{c, ks}:
      %Equal.sym(Maybe<&2, Core.MachineState>, Core.mstep(Core.MEval{c, ks}), Some{st2}, ms) : {Maybe.bind(&2, Core.MachineState, Core.Term, _, s2 => Core.mrun_n(k, s2)) == Core.mrun_n(k, st2) : Maybe<&2, Core.Term>}
      {==}
    case Core.MRet{v, ks}:
      %Equal.sym(Maybe<&2, Core.MachineState>, Core.mstep(Core.MRet{v, ks}), Some{st2}, ms) : {Maybe.bind(&2, Core.MachineState, Core.Term, _, s2 => Core.mrun_n(k, s2)) == Core.mrun_n(k, st2) : Maybe<&2, Core.Term>}
      {==}

def mul_mono_l(a: Nat, b: Nat, +c: Nat, le: {Nat.is_le(a, b) == True{} : Bool})
  -> {Nat.is_le(Nat.mul(a, c), Nat.mul(b, c)) == True{} : Bool}:
  match a b:
    case 0n _: le_zero_l(Nat.mul(b, c))
    case 1n+ap 0n: Empty.absurd({Nat.is_le(Nat.add(c, Nat.mul(ap, c)), 0n) == True{} : Bool}, bool_clash_l(le))
    case 1n++ap 1n++bp: le_add_mono_r(c, Nat.mul(ap, c), Nat.mul(bp, c), mul_mono_l(ap, bp, c, le))

# Lemma A: Focus / Unfocus simulation on focus_cost
type FocusRes<-fc: Nat, -st: Core.MachineState> is Type:
  FocusRes.Val{
    eq_done: {Core.mrun_n(1n+fc, st) == Some{plug_state(st)} : Maybe<&2, Core.Term>},
    isv: {Core.is_val(plug_state(st)) == True{} : Bool}}
  FocusRes.Step{
    mid: Core.Term,
    st2: Core.MachineState,
    wf2: {wf_state(st2) == True{} : Bool},
    eq_plug: {plug_state(st2) == mid : Core.Term},
    s: {Core.step(plug_state(st)) == Some{mid} : Maybe<&2, Core.Term>},
    cont: @+rem: Nat -> @+val: Core.Term ->
          {Core.mrun_n(rem, st2) == Some{val} : Maybe<&2, Core.Term>} ->
          {Core.mrun_n(Nat.add(1n+fc, rem), st) == Some{val} : Maybe<&2, Core.Term>}}

def focus_lift(+fcp: Nat, +st: Core.MachineState, +st_next: Core.MachineState,
  +wf: {wf_state(st) == True{} : Bool},
  +ms: {Core.mstep(st) == Some{st_next} : Maybe<&2, Core.MachineState>},
  +eq_p: {plug_state(st_next) == plug_state(st) : Core.Term},
  res: FocusRes<fcp, st_next>) -> FocusRes<1n+fcp, st>:
  match res:
    case FocusRes.Val{eq_done, isv}:
      FocusRes.Val{
        Equal.trans(Maybe<&2, Core.Term>, Core.mrun_n(2n+fcp, st), Core.mrun_n(1n+fcp, st_next), Some{plug_state(st)},
          mrun_n_step(1n+fcp, st, st_next, wf, ms),
          Equal.trans(Maybe<&2, Core.Term>, Core.mrun_n(1n+fcp, st_next), Some{plug_state(st_next)}, Some{plug_state(st)},
            eq_done, Equal.cong(Core.Term, Maybe<&2, Core.Term>, x => Some{x}, plug_state(st_next), plug_state(st), eq_p))),
        %eq_p : {Core.is_val(_) == True{} : Bool}
        isv}
    case FocusRes.Step{mid, st2, wf2, eq_plug, s, cont}:
      FocusRes.Step{mid, st2, wf2, eq_plug,
        %eq_p : {Core.step(_) == Some{mid} : Maybe<&2, Core.Term>}
        s,
        rem => val => eq_r =>
          Equal.trans(Maybe<&2, Core.Term>, Core.mrun_n(2n+Nat.add(fcp, rem), st), Core.mrun_n(1n+Nat.add(fcp, rem), st_next), Some{val},
            mrun_n_step(1n+Nat.add(fcp, rem), st, st_next, wf, ms),
            cont(rem, val, eq_r))}

def focus_compute(+fc: Nat, +st: Core.MachineState, +st2: Core.MachineState, +mid: Core.Term,
  +wf: {wf_state(st) == True{} : Bool},
  +ms: {Core.mstep(st) == Some{st2} : Maybe<&2, Core.MachineState>},
  wf2: {wf_state(st2) == True{} : Bool},
  eq_plug: {plug_state(st2) == mid : Core.Term},
  s: {Core.step(plug_state(st)) == Some{mid} : Maybe<&2, Core.Term>})
  -> FocusRes<fc, st>:
  FocusRes.Step{mid, st2, wf2, eq_plug, s,
    rem => val => eq_r =>
      Equal.trans(Maybe<&2, Core.Term>, Core.mrun_n(1n+Nat.add(fc, rem), st), Core.mrun_n(Nat.add(fc, rem), st2), Some{val},
        mrun_n_step(Nat.add(fc, rem), st, st2, wf, ms),
        mrun_n_mono(rem, Nat.add(fc, rem), st2, val, le_add_l(fc, rem), eq_r))}

def focus_cvar_absurd(+fc: Nat, +i: Nat, +ks: List<&2, Core.Frame>, h: HoleTyped<Core.Var{i}>) -> FocusRes<fc, Core.MEval{Core.CVar{i}, ks}>:
  match h:
    case HoleTyped.Mk{th, ht}: Empty.absurd(FocusRes<fc, Core.MEval{Core.CVar{i}, ks}>, none_some_clash(Core.Ty, th, ht))

def focus_ret_if_go(+fc: Nat, v: Core.Code, +t0: Core.Code, +t1: Core.Code, +rest: List<&2, Core.Frame>,
  +wfr: {wf_ks(rest) == True{} : Bool},
  iv: {is_cval(v) == True{} : Bool},
  hc: Core.HasType(Nil{}, Core.decompile(v), Core.TBit{}))
  -> FocusRes<fc, Core.MRet{v, Core.FIf{t0, t1} <> rest}>:
  match v:
    case Core.CB0{}:
      focus_compute(fc, Core.MRet{Core.CB0{}, Core.FIf{t0, t1} <> rest}, Core.MEval{t0, rest}, plug(rest, Core.decompile(t0)),
        wfr, {==}, wfr, {==}, plug_step(rest, Core.If{Core.B0{}, Core.decompile(t0), Core.decompile(t1)}, Core.decompile(t0), wfr, {==}))
    case Core.CB1{}:
      focus_compute(fc, Core.MRet{Core.CB1{}, Core.FIf{t0, t1} <> rest}, Core.MEval{t1, rest}, plug(rest, Core.decompile(t1)),
        wfr, {==}, wfr, {==}, plug_step(rest, Core.If{Core.B1{}, Core.decompile(t0), Core.decompile(t1)}, Core.decompile(t1), wfr, {==}))
    case Core.CUnit{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CUnit{}, Core.FIf{t0, t1} <> rest}>, ty_clash_bit_unit(hc))
    case Core.CCutPair{a, b}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutPair{a, b}, Core.FIf{t0, t1} <> rest}>, hc)
    case Core.CLam{d, b}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CLam{d, b}, Core.FIf{t0, t1} <> rest}>, hc)
    case Core.CRfl{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CRfl{}, Core.FIf{t0, t1} <> rest}>, hc)
    case Core.CVar{i}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CVar{i}, Core.FIf{t0, t1} <> rest}>, bool_clash_l(iv))
    case Core.CCutIf{c, a, b}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutIf{c, a, b}, Core.FIf{t0, t1} <> rest}>, bool_clash_l(iv))
    case Core.CCutLetPair{s, b}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutLetPair{s, b}, Core.FIf{t0, t1} <> rest}>, bool_clash_l(iv))
    case Core.CCutApp{f, x}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutApp{f, x}, Core.FIf{t0, t1} <> rest}>, bool_clash_l(iv))
    case Core.CCutRwt{e, b}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutRwt{e, b}, Core.FIf{t0, t1} <> rest}>, bool_clash_l(iv))

def focus_ret_if(+fc: Nat, +v: Core.Code, +t0: Core.Code, +t1: Core.Code, +rest: List<&2, Core.Frame>,
  wfr: {wf_ks(rest) == True{} : Bool}, iv: {is_cval(v) == True{} : Bool},
  h: HoleTyped<Core.If{Core.decompile(v), Core.decompile(t0), Core.decompile(t1)}>)
  -> FocusRes<fc, Core.MRet{v, Core.FIf{t0, t1} <> rest}>:
  match h:
    case HoleTyped.Mk{_, Tuple{hc, _}}: focus_ret_if_go(fc, v, t0, t1, rest, wfr, iv, hc)

def letpair_step_eq(+v1: Core.Term, +v2: Core.Term, +b: Core.Term,
  nsp: {Core.step(Core.MkPair{v1, v2}) == None{} : Maybe<&2, Core.Term>},
  vv: {Bool.and(Core.is_val(v1), Core.is_val(v2)) == True{} : Bool})
  -> {Core.step(Core.LetPair{Core.MkPair{v1, v2}, b}) == Some{Core.subst(Core.subst(b, 0n, v1), 0n, v2)} : Maybe<&2, Core.Term>}:
  %Equal.sym(Maybe<&2, Core.Term>, Core.step(Core.MkPair{v1, v2}), None{}, nsp) : {Core.step_letpair(_, Core.MkPair{v1, v2}, b) == Some{Core.subst(Core.subst(b, 0n, v1), 0n, v2)} : Maybe<&2, Core.Term>}
  %Equal.sym(Bool, Bool.and(Core.is_val(v1), Core.is_val(v2)), True{}, vv) : {Core.step_letpair_v(_, v1, v2, b) == Some{Core.subst(Core.subst(b, 0n, v1), 0n, v2)} : Maybe<&2, Core.Term>}
  {==}

def focus_ret_letpair_go(+fc: Nat, v: Core.Code, +b: Core.Code, +rest: List<&2, Core.Frame>, +ta: Core.Ty, +tb: Core.Ty,
  +wfr: {wf_ks(rest) == True{} : Bool},
  +iv: {is_cval(v) == True{} : Bool},
  hs: Core.HasType(Nil{}, Core.decompile(v), Core.TPair{ta, tb}))
  -> FocusRes<fc, Core.MRet{v, Core.FLetPair{b} <> rest}>:
  match v:
    case Core.CCutPair{+v1, +v2}:
      +iv1 = bool_and_l(is_cval(v1), is_cval(v2), iv)
      +iv2 = bool_and_r(is_cval(v1), is_cval(v2), iv)
      +vv1 = Equal.trans(Bool, Core.is_val(Core.decompile(v1)), is_cval(v1), True{}, Equal.sym(Bool, is_cval(v1), Core.is_val(Core.decompile(v1)), is_cval_eq(v1)), iv1)
      +vv2 = Equal.trans(Bool, Core.is_val(Core.decompile(v2)), is_cval(v2), True{}, Equal.sym(Bool, is_cval(v2), Core.is_val(Core.decompile(v2)), is_cval_eq(v2)), iv2)
      +vv = bool_and_intro(Core.is_val(Core.decompile(v1)), Core.is_val(Core.decompile(v2)), vv1, vv2)
      +nsp = val_no_step(Core.MkPair{Core.decompile(v1), Core.decompile(v2)}, vv)
      +c1 = Core.csubst(b, 0n, v1)
      +c2 = Core.csubst(c1, 0n, v2)
      +eq_d1 = decompile_csubst(b, 0n, v1)
      +eq_d2 = Equal.trans(Core.Term, Core.decompile(c2), Core.subst(Core.decompile(c1), 0n, Core.decompile(v2)), Core.subst(Core.subst(Core.decompile(b), 0n, Core.decompile(v1)), 0n, Core.decompile(v2)),
                 decompile_csubst(c1, 0n, v2),
                 Equal.cong(Core.Term, Core.Term, x => Core.subst(x, 0n, Core.decompile(v2)), Core.decompile(c1), Core.subst(Core.decompile(b), 0n, Core.decompile(v1)), eq_d1))
      +sr = letpair_step_eq(Core.decompile(v1), Core.decompile(v2), Core.decompile(b), nsp, vv)
      focus_compute(fc, Core.MRet{Core.CCutPair{v1, v2}, Core.FLetPair{b} <> rest}, Core.MEval{c2, rest},
        plug(rest, Core.subst(Core.subst(Core.decompile(b), 0n, Core.decompile(v1)), 0n, Core.decompile(v2))),
        bool_and_intro(Bool.and(is_cval(v1), is_cval(v2)), wf_ks(rest), iv, wfr),
        {==}, wfr,
        Equal.cong(Core.Term, Core.Term, x => plug(rest, x), Core.decompile(c2), Core.subst(Core.subst(Core.decompile(b), 0n, Core.decompile(v1)), 0n, Core.decompile(v2)), eq_d2),
        plug_step(rest, Core.LetPair{Core.MkPair{Core.decompile(v1), Core.decompile(v2)}, Core.decompile(b)},
          Core.subst(Core.subst(Core.decompile(b), 0n, Core.decompile(v1)), 0n, Core.decompile(v2)), wfr, sr))
    case Core.CUnit{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CUnit{}, Core.FLetPair{b} <> rest}>, ty_clash_pair_unit(ta, tb, hs))
    case Core.CB0{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CB0{}, Core.FLetPair{b} <> rest}>, ty_clash_pair_bit(ta, tb, hs))
    case Core.CB1{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CB1{}, Core.FLetPair{b} <> rest}>, ty_clash_pair_bit(ta, tb, hs))
    case Core.CLam{d, b0}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CLam{d, b0}, Core.FLetPair{b} <> rest}>, hs)
    case Core.CRfl{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CRfl{}, Core.FLetPair{b} <> rest}>, hs)
    case Core.CVar{i}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CVar{i}, Core.FLetPair{b} <> rest}>, bool_clash_l(iv))
    case Core.CCutIf{c, t0, t1}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutIf{c, t0, t1}, Core.FLetPair{b} <> rest}>, bool_clash_l(iv))
    case Core.CCutLetPair{s, b0}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutLetPair{s, b0}, Core.FLetPair{b} <> rest}>, bool_clash_l(iv))
    case Core.CCutApp{f, x}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutApp{f, x}, Core.FLetPair{b} <> rest}>, bool_clash_l(iv))
    case Core.CCutRwt{e, b0}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutRwt{e, b0}, Core.FLetPair{b} <> rest}>, bool_clash_l(iv))

def focus_ret_letpair(+fc: Nat, +v: Core.Code, +b: Core.Code, +rest: List<&2, Core.Frame>,
  wfr: {wf_ks(rest) == True{} : Bool}, iv: {is_cval(v) == True{} : Bool},
  h: HoleTyped<Core.LetPair{Core.decompile(v), Core.decompile(b)}>)
  -> FocusRes<fc, Core.MRet{v, Core.FLetPair{b} <> rest}>:
  match h:
    case HoleTyped.Mk{_, Tuple{+ta, Tuple{+tb, Tuple{hs, _}}}}:
      focus_ret_letpair_go(fc, v, b, rest, ta, tb, wfr, iv, hs)

def appr_step_eq(+d: Core.Ty, +b: Core.Term, +x: Core.Term,
  nsx: {Core.step(x) == None{} : Maybe<&2, Core.Term>},
  vx: {Core.is_val(x) == True{} : Bool})
  -> {Core.step(Core.Apply{Core.Lam{d, b}, x}) == Some{Core.subst(b, 0n, x)} : Maybe<&2, Core.Term>}:
  %Equal.sym(Maybe<&2, Core.Term>, Core.step(x), None{}, nsx) : {Core.step_app_x(True{}, _, Core.is_val(x), Core.Lam{d, b}, x) == Some{Core.subst(b, 0n, x)} : Maybe<&2, Core.Term>}
  %Equal.sym(Bool, Core.is_val(x), True{}, vx) : {Core.step_app_beta(_, Core.Lam{d, b}, x) == Some{Core.subst(b, 0n, x)} : Maybe<&2, Core.Term>}
  {==}

def focus_ret_appr_go(+fc: Nat, vf: Core.Code, +v: Core.Code, +rest: List<&2, Core.Frame>, +dom: Core.Ty, +cod: Core.Ty,
  +wfr: {wf_ks(rest) == True{} : Bool},
  +ivf: {is_cval(vf) == True{} : Bool},
  +iv: {is_cval(v) == True{} : Bool},
  hf: Core.HasType(Nil{}, Core.decompile(vf), Core.TFun{dom, cod}))
  -> FocusRes<fc, Core.MRet{v, Core.FAppR{vf} <> rest}>:
  match vf:
    case Core.CLam{+d, +cb}:
      +vv = Equal.trans(Bool, Core.is_val(Core.decompile(v)), is_cval(v), True{}, Equal.sym(Bool, is_cval(v), Core.is_val(Core.decompile(v)), is_cval_eq(v)), iv)
      +nsv = val_no_step(Core.decompile(v), vv)
      +sr = appr_step_eq(d, Core.decompile(cb), Core.decompile(v), nsv, vv)
      focus_compute(fc, Core.MRet{v, Core.FAppR{Core.CLam{d, cb}} <> rest}, Core.MEval{Core.csubst(cb, 0n, v), rest},
        plug(rest, Core.subst(Core.decompile(cb), 0n, Core.decompile(v))),
        bool_and_intro(is_cval(v), wf_ks(rest), iv, wfr),
        {==}, wfr,
        Equal.cong(Core.Term, Core.Term, x => plug(rest, x), Core.decompile(Core.csubst(cb, 0n, v)), Core.subst(Core.decompile(cb), 0n, Core.decompile(v)), decompile_csubst(cb, 0n, v)),
        plug_step(rest, Core.Apply{Core.Lam{d, Core.decompile(cb)}, Core.decompile(v)}, Core.subst(Core.decompile(cb), 0n, Core.decompile(v)), wfr, sr))
    case Core.CUnit{}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CUnit{}} <> rest}>, ty_clash_fun_unit(dom, cod, hf))
    case Core.CB0{}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CB0{}} <> rest}>, ty_clash_fun_bit(dom, cod, hf))
    case Core.CB1{}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CB1{}} <> rest}>, ty_clash_fun_bit(dom, cod, hf))
    case Core.CCutPair{a, b}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CCutPair{a, b}} <> rest}>, hf)
    case Core.CRfl{}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CRfl{}} <> rest}>, hf)
    case Core.CVar{i}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CVar{i}} <> rest}>, bool_clash_l(ivf))
    case Core.CCutIf{c, t0, t1}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CCutIf{c, t0, t1}} <> rest}>, bool_clash_l(ivf))
    case Core.CCutLetPair{s, b}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CCutLetPair{s, b}} <> rest}>, bool_clash_l(ivf))
    case Core.CCutApp{f, x}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CCutApp{f, x}} <> rest}>, bool_clash_l(ivf))
    case Core.CCutRwt{e, b}: Empty.absurd(FocusRes<fc, Core.MRet{v, Core.FAppR{Core.CCutRwt{e, b}} <> rest}>, bool_clash_l(ivf))

def focus_ret_appr(+fc: Nat, +vf: Core.Code, +v: Core.Code, +rest: List<&2, Core.Frame>,
  wfr: {wf_ks(rest) == True{} : Bool}, ivf: {is_cval(vf) == True{} : Bool}, iv: {is_cval(v) == True{} : Bool},
  h: HoleTyped<Core.Apply{Core.decompile(vf), Core.decompile(v)}>)
  -> FocusRes<fc, Core.MRet{v, Core.FAppR{vf} <> rest}>:
  match h:
    case HoleTyped.Mk{+cod, Tuple{+dom, Tuple{hf, _}}}:
      focus_ret_appr_go(fc, vf, v, rest, dom, cod, wfr, ivf, iv, hf)

def focus_ret_rwt_go(+fc: Nat, v: Core.Code, +b: Core.Code, +rest: List<&2, Core.Frame>, +a: Core.Ty, +ty: Core.Ty,
  +wfr: {wf_ks(rest) == True{} : Bool},
  iv: {is_cval(v) == True{} : Bool},
  he: Core.HasType(Nil{}, Core.decompile(v), Core.TEq{a, ty}))
  -> FocusRes<fc, Core.MRet{v, Core.FRwt{b} <> rest}>:
  match v:
    case Core.CRfl{}:
      focus_compute(fc, Core.MRet{Core.CRfl{}, Core.FRwt{b} <> rest}, Core.MEval{b, rest}, plug(rest, Core.decompile(b)),
        wfr, {==}, wfr, {==}, plug_step(rest, Core.Rwt{Core.Rfl{}, Core.decompile(b)}, Core.decompile(b), wfr, {==}))
    case Core.CUnit{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CUnit{}, Core.FRwt{b} <> rest}>, ty_clash_eq_unit(a, ty, he))
    case Core.CB0{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CB0{}, Core.FRwt{b} <> rest}>, ty_clash_eq_bit(a, ty, he))
    case Core.CB1{}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CB1{}, Core.FRwt{b} <> rest}>, ty_clash_eq_bit(a, ty, he))
    case Core.CCutPair{x, y}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutPair{x, y}, Core.FRwt{b} <> rest}>, he)
    case Core.CLam{d, bd}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CLam{d, bd}, Core.FRwt{b} <> rest}>, he)
    case Core.CVar{i}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CVar{i}, Core.FRwt{b} <> rest}>, bool_clash_l(iv))
    case Core.CCutIf{c, t0, t1}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutIf{c, t0, t1}, Core.FRwt{b} <> rest}>, bool_clash_l(iv))
    case Core.CCutLetPair{s, bd}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutLetPair{s, bd}, Core.FRwt{b} <> rest}>, bool_clash_l(iv))
    case Core.CCutApp{f, x}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutApp{f, x}, Core.FRwt{b} <> rest}>, bool_clash_l(iv))
    case Core.CCutRwt{e, bd}: Empty.absurd(FocusRes<fc, Core.MRet{Core.CCutRwt{e, bd}, Core.FRwt{b} <> rest}>, bool_clash_l(iv))

def focus_ret_rwt(+fc: Nat, +v: Core.Code, +b: Core.Code, +rest: List<&2, Core.Frame>,
  wfr: {wf_ks(rest) == True{} : Bool}, iv: {is_cval(v) == True{} : Bool},
  h: HoleTyped<Core.Rwt{Core.decompile(v), Core.decompile(b)}>)
  -> FocusRes<fc, Core.MRet{v, Core.FRwt{b} <> rest}>:
  match h:
    case HoleTyped.Mk{+ty, Tuple{+a, Tuple{he, _}}}:
      focus_ret_rwt_go(fc, v, b, rest, a, ty, wfr, iv, he)

def le_add_reassoc_1(+a: Nat, +b: Nat, +c: Nat, +fc: Nat,
  e: {Nat.is_le(Nat.add(Nat.add(a, b), c), fc) == True{} : Bool})
  -> {Nat.is_le(Nat.add(a, Nat.add(b, c)), fc) == True{} : Bool}:
  %nat_add_assoc(a, b, c) : {Nat.is_le(_, fc) == True{} : Bool}
  e

def le_pair_cost(+a: Nat, +b: Nat, +c: Nat, +fcp: Nat,
  e: {Nat.is_le(2n+Nat.add(Nat.add(a, b), c), fcp) == True{} : Bool})
  -> {Nat.is_le(Nat.add(a, 2n+Nat.add(b, c)), fcp) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, 2n+Nat.add(b, c)), 2n+Nat.add(a, Nat.add(b, c)),
    Equal.trans(Nat, Nat.add(a, 2n+Nat.add(b, c)), 1n+Nat.add(a, 1n+Nat.add(b, c)), 2n+Nat.add(a, Nat.add(b, c)),
      nat_add_succ(a, 1n+Nat.add(b, c)),
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(a, 1n+Nat.add(b, c)), 1n+Nat.add(a, Nat.add(b, c)), nat_add_succ(a, Nat.add(b, c)))))
    : {Nat.is_le(_, fcp) == True{} : Bool}
  %nat_add_assoc(a, b, c) : {Nat.is_le(2n+_, fcp) == True{} : Bool}
  e

def le_app_cost(+a: Nat, +b: Nat, +c: Nat, +fcp: Nat,
  e: {Nat.is_le(1n+Nat.add(Nat.add(a, b), c), fcp) == True{} : Bool})
  -> {Nat.is_le(Nat.add(a, 1n+Nat.add(b, c)), fcp) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, 1n+Nat.add(b, c)), 1n+Nat.add(a, Nat.add(b, c)), nat_add_succ(a, Nat.add(b, c)))
    : {Nat.is_le(_, fcp) == True{} : Bool}
  %nat_add_assoc(a, b, c) : {Nat.is_le(1n+_, fcp) == True{} : Bool}
  e

def le_pairl_cost(+a: Nat, +c: Nat, +fcp: Nat,
  e: {Nat.is_le(1n+Nat.add(a, c), fcp) == True{} : Bool})
  -> {Nat.is_le(Nat.add(a, 1n+c), fcp) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, 1n+c), 1n+Nat.add(a, c), nat_add_succ(a, c)) : {Nat.is_le(_, fcp) == True{} : Bool}
  e

def focus_ret_frame_0(f: Core.Frame, +v: Core.Code, +rest: List<&2, Core.Frame>, +ty: Core.Ty,
  +wf: {wf_state(Core.MRet{v, f <> rest}) == True{} : Bool},
  le: {Nat.is_le(focus_cost(Core.MRet{v, f <> rest}), 0n) == True{} : Bool},
  ht: Core.HasType(Nil{}, plug_state(Core.MRet{v, f <> rest}), ty))
  -> FocusRes<0n, Core.MRet{v, f <> rest}>:
  match f:
    case Core.FIf{+t0, +t1}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FIf{t0, t1} <> rest), wf)
      +wfr = bool_and_r(is_cval(v), wf_ks(Core.FIf{t0, t1} <> rest), wf)
      focus_ret_if(0n, v, t0, t1, rest, wfr, iv, plug_hole_typed(rest, Core.If{Core.decompile(v), Core.decompile(t0), Core.decompile(t1)}, ty, ht))
    case Core.FPairL{snd}: Empty.absurd(FocusRes<0n, Core.MRet{v, Core.FPairL{snd} <> rest}>, bool_clash_l(le))
    case Core.FPairR{fst}: Empty.absurd(FocusRes<0n, Core.MRet{v, Core.FPairR{fst} <> rest}>, bool_clash_l(le))
    case Core.FLetPair{+b}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FLetPair{b} <> rest), wf)
      +wfr = bool_and_r(is_cval(v), wf_ks(Core.FLetPair{b} <> rest), wf)
      focus_ret_letpair(0n, v, b, rest, wfr, iv, plug_hole_typed(rest, Core.LetPair{Core.decompile(v), Core.decompile(b)}, ty, ht))
    case Core.FAppL{arg}: Empty.absurd(FocusRes<0n, Core.MRet{v, Core.FAppL{arg} <> rest}>, bool_clash_l(le))
    case Core.FAppR{+vf}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FAppR{vf} <> rest), wf)
      +wfk = bool_and_r(is_cval(v), wf_ks(Core.FAppR{vf} <> rest), wf)
      +wff = bool_and_l(is_cval(vf), wf_ks(rest), wfk)
      +wfr = bool_and_r(is_cval(vf), wf_ks(rest), wfk)
      focus_ret_appr(0n, vf, v, rest, wfr, wff, iv, plug_hole_typed(rest, Core.Apply{Core.decompile(vf), Core.decompile(v)}, ty, ht))
    case Core.FRwt{+b}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FRwt{b} <> rest), wf)
      +wfr = bool_and_r(is_cval(v), wf_ks(Core.FRwt{b} <> rest), wf)
      focus_ret_rwt(0n, v, b, rest, wfr, iv, plug_hole_typed(rest, Core.Rwt{Core.decompile(v), Core.decompile(b)}, ty, ht))

def focus_ret_frame_s(f: Core.Frame, +fcp: Nat, +v: Core.Code, +rest: List<&2, Core.Frame>, +ty: Core.Ty,
  +wf: {wf_state(Core.MRet{v, f <> rest}) == True{} : Bool},
  le: {Nat.is_le(focus_cost(Core.MRet{v, f <> rest}), 1n+fcp) == True{} : Bool},
  ht: Core.HasType(Nil{}, plug_state(Core.MRet{v, f <> rest}), ty),
  rec: @st_next: Core.MachineState -> {wf_state(st_next) == True{} : Bool} -> {Nat.is_le(focus_cost(st_next), fcp) == True{} : Bool} -> Core.HasType(Nil{}, plug_state(st_next), ty) -> FocusRes<fcp, st_next>)
  -> FocusRes<1n+fcp, Core.MRet{v, f <> rest}>:
  match f:
    case Core.FIf{+t0, +t1}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FIf{t0, t1} <> rest), wf)
      +wfr = bool_and_r(is_cval(v), wf_ks(Core.FIf{t0, t1} <> rest), wf)
      focus_ret_if(1n+fcp, v, t0, t1, rest, wfr, iv, plug_hole_typed(rest, Core.If{Core.decompile(v), Core.decompile(t0), Core.decompile(t1)}, ty, ht))
    case Core.FPairL{+snd}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FPairL{snd} <> rest), wf)
      +wfr = bool_and_r(is_cval(v), wf_ks(Core.FPairL{snd} <> rest), wf)
      focus_lift(fcp, Core.MRet{v, Core.FPairL{snd} <> rest}, Core.MEval{snd, Core.FPairR{v} <> rest}, wf, {==}, {==},
        rec(Core.MEval{snd, Core.FPairR{v} <> rest}, bool_and_intro(is_cval(v), wf_ks(rest), iv, wfr),
          le_pairl_cost(eval_cost(snd), ks_cost(rest), fcp, le), ht))
    case Core.FPairR{+v1}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FPairR{v1} <> rest), wf)
      +wfk = bool_and_r(is_cval(v), wf_ks(Core.FPairR{v1} <> rest), wf)
      +wff = bool_and_l(is_cval(v1), wf_ks(rest), wfk)
      +wfr = bool_and_r(is_cval(v1), wf_ks(rest), wfk)
      focus_lift(fcp, Core.MRet{v, Core.FPairR{v1} <> rest}, Core.MRet{Core.CCutPair{v1, v}, rest}, wf, {==}, {==},
        rec(Core.MRet{Core.CCutPair{v1, v}, rest},
          bool_and_intro(Bool.and(is_cval(v1), is_cval(v)), wf_ks(rest), bool_and_intro(is_cval(v1), is_cval(v), wff, iv), wfr),
          le, ht))
    case Core.FLetPair{+b}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FLetPair{b} <> rest), wf)
      +wfr = bool_and_r(is_cval(v), wf_ks(Core.FLetPair{b} <> rest), wf)
      focus_ret_letpair(1n+fcp, v, b, rest, wfr, iv, plug_hole_typed(rest, Core.LetPair{Core.decompile(v), Core.decompile(b)}, ty, ht))
    case Core.FAppL{+arg}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FAppL{arg} <> rest), wf)
      +wfr = bool_and_r(is_cval(v), wf_ks(Core.FAppL{arg} <> rest), wf)
      focus_lift(fcp, Core.MRet{v, Core.FAppL{arg} <> rest}, Core.MEval{arg, Core.FAppR{v} <> rest}, wf, {==}, {==},
        rec(Core.MEval{arg, Core.FAppR{v} <> rest}, bool_and_intro(is_cval(v), wf_ks(rest), iv, wfr), le, ht))
    case Core.FAppR{+vf}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FAppR{vf} <> rest), wf)
      +wfk = bool_and_r(is_cval(v), wf_ks(Core.FAppR{vf} <> rest), wf)
      +wff = bool_and_l(is_cval(vf), wf_ks(rest), wfk)
      +wfr = bool_and_r(is_cval(vf), wf_ks(rest), wfk)
      focus_ret_appr(1n+fcp, vf, v, rest, wfr, wff, iv, plug_hole_typed(rest, Core.Apply{Core.decompile(vf), Core.decompile(v)}, ty, ht))
    case Core.FRwt{+b}:
      +iv = bool_and_l(is_cval(v), wf_ks(Core.FRwt{b} <> rest), wf)
      +wfr = bool_and_r(is_cval(v), wf_ks(Core.FRwt{b} <> rest), wf)
      focus_ret_rwt(1n+fcp, v, b, rest, wfr, iv, plug_hole_typed(rest, Core.Rwt{Core.decompile(v), Core.decompile(b)}, ty, ht))

def focus_step(fc: Nat, st: Core.MachineState, +ty: Core.Ty,
  +wf: {wf_state(st) == True{} : Bool},
  le: {Nat.is_le(focus_cost(st), fc) == True{} : Bool},
  ht: Core.HasType(Nil{}, plug_state(st), ty))
  -> FocusRes<fc, st>:
  match fc st:
    case _ Core.MDone{v}: Empty.absurd(FocusRes<fc, Core.MDone{v}>, bool_clash_l(wf))
    case 0n Core.MEval{c, +ks}:
      match c:
        case Core.CVar{+i}: focus_cvar_absurd(0n, i, ks, plug_hole_typed(ks, Core.Var{i}, ty, ht))
        case Core.CUnit{}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CUnit{}, ks}>, bool_clash_l(le))
        case Core.CB0{}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CB0{}, ks}>, bool_clash_l(le))
        case Core.CB1{}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CB1{}, ks}>, bool_clash_l(le))
        case Core.CRfl{}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CRfl{}, ks}>, bool_clash_l(le))
        case Core.CLam{d, b}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CLam{d, b}, ks}>, bool_clash_l(le))
        case Core.CCutIf{cond, t0, t1}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CCutIf{cond, t0, t1}, ks}>, bool_clash_l(le))
        case Core.CCutPair{a, b}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CCutPair{a, b}, ks}>, bool_clash_l(le))
        case Core.CCutLetPair{s, b}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CCutLetPair{s, b}, ks}>, bool_clash_l(le))
        case Core.CCutApp{f, x}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CCutApp{f, x}, ks}>, bool_clash_l(le))
        case Core.CCutRwt{e, b}: Empty.absurd(FocusRes<0n, Core.MEval{Core.CCutRwt{e, b}, ks}>, bool_clash_l(le))
    case 1n++fcp Core.MEval{c, +ks}:
      match c:
        case Core.CVar{+i}: focus_cvar_absurd(1n+fcp, i, ks, plug_hole_typed(ks, Core.Var{i}, ty, ht))
        case Core.CUnit{}:
          focus_lift(fcp, Core.MEval{Core.CUnit{}, ks}, Core.MRet{Core.CUnit{}, ks}, wf, {==}, {==},
            focus_step(fcp, Core.MRet{Core.CUnit{}, ks}, ty, wf, le, ht))
        case Core.CB0{}:
          focus_lift(fcp, Core.MEval{Core.CB0{}, ks}, Core.MRet{Core.CB0{}, ks}, wf, {==}, {==},
            focus_step(fcp, Core.MRet{Core.CB0{}, ks}, ty, wf, le, ht))
        case Core.CB1{}:
          focus_lift(fcp, Core.MEval{Core.CB1{}, ks}, Core.MRet{Core.CB1{}, ks}, wf, {==}, {==},
            focus_step(fcp, Core.MRet{Core.CB1{}, ks}, ty, wf, le, ht))
        case Core.CRfl{}:
          focus_lift(fcp, Core.MEval{Core.CRfl{}, ks}, Core.MRet{Core.CRfl{}, ks}, wf, {==}, {==},
            focus_step(fcp, Core.MRet{Core.CRfl{}, ks}, ty, wf, le, ht))
        case Core.CLam{+d, +b}:
          focus_lift(fcp, Core.MEval{Core.CLam{d, b}, ks}, Core.MRet{Core.CLam{d, b}, ks}, wf, {==}, {==},
            focus_step(fcp, Core.MRet{Core.CLam{d, b}, ks}, ty, wf, le, ht))
        case Core.CCutIf{+cond, +t0, +t1}:
          focus_lift(fcp, Core.MEval{Core.CCutIf{cond, t0, t1}, ks}, Core.MEval{cond, Core.FIf{t0, t1} <> ks}, wf, {==}, {==},
            focus_step(fcp, Core.MEval{cond, Core.FIf{t0, t1} <> ks}, ty, wf, le, ht))
        case Core.CCutPair{+a, +b}:
          focus_lift(fcp, Core.MEval{Core.CCutPair{a, b}, ks}, Core.MEval{a, Core.FPairL{b} <> ks}, wf, {==}, {==},
            focus_step(fcp, Core.MEval{a, Core.FPairL{b} <> ks}, ty, wf,
              le_pair_cost(eval_cost(a), eval_cost(b), ks_cost(ks), fcp, le), ht))
        case Core.CCutLetPair{+s, +b}:
          focus_lift(fcp, Core.MEval{Core.CCutLetPair{s, b}, ks}, Core.MEval{s, Core.FLetPair{b} <> ks}, wf, {==}, {==},
            focus_step(fcp, Core.MEval{s, Core.FLetPair{b} <> ks}, ty, wf, le, ht))
        case Core.CCutApp{+f, +x}:
          focus_lift(fcp, Core.MEval{Core.CCutApp{f, x}, ks}, Core.MEval{f, Core.FAppL{x} <> ks}, wf, {==}, {==},
            focus_step(fcp, Core.MEval{f, Core.FAppL{x} <> ks}, ty, wf,
              le_app_cost(eval_cost(f), eval_cost(x), ks_cost(ks), fcp, le), ht))
        case Core.CCutRwt{+e, +b}:
          focus_lift(fcp, Core.MEval{Core.CCutRwt{e, b}, ks}, Core.MEval{e, Core.FRwt{b} <> ks}, wf, {==}, {==},
            focus_step(fcp, Core.MEval{e, Core.FRwt{b} <> ks}, ty, wf, le, ht))
    case 0n Core.MRet{+v, ks}:
      match ks:
        case Nil{}:
          +iv = bool_and_l(is_cval(v), True{}, wf)
          FocusRes.Val{{==}, Equal.trans(Bool, Core.is_val(Core.decompile(v)), is_cval(v), True{}, Equal.sym(Bool, is_cval(v), Core.is_val(Core.decompile(v)), is_cval_eq(v)), iv)}
        case f <> rest: focus_ret_frame_0(f, v, rest, ty, wf, le, ht)
    case 1n++fcp Core.MRet{+v, ks}:
      match ks:
        case Nil{}:
          +iv = bool_and_l(is_cval(v), True{}, wf)
          FocusRes.Val{{==}, Equal.trans(Bool, Core.is_val(Core.decompile(v)), is_cval(v), True{}, Equal.sym(Bool, is_cval(v), Core.is_val(Core.decompile(v)), is_cval_eq(v)), iv)}
        case f <> rest:
          focus_ret_frame_s(f, fcp, v, rest, ty, wf, le, ht,
            sn => wfn => len => htn => focus_step(fcp, sn, ty, wfn, len, htn))

# Lemma B: Machine Simulation along Steps<plug_state(st), val, n>
def cast_is_val(-a: Core.Term, -b: Core.Term, eq: {a == b : Core.Term}, iv: {Core.is_val(b) == True{} : Bool}) -> {Core.is_val(a) == True{} : Bool}:
  %Equal.sym(Core.Term, a, b, eq) : {Core.is_val(_) == True{} : Bool}
  iv

def cast_weight_le(-a: Core.Term, -b: Core.Term, -w: Nat, eq: {a == b : Core.Term}, le: {Nat.is_le(Core.weight(b), w) == True{} : Bool}) -> {Nat.is_le(Core.weight(a), w) == True{} : Bool}:
  %Equal.sym(Core.Term, a, b, eq) : {Nat.is_le(Core.weight(_), w) == True{} : Bool}
  le

def cast_ht_term(-a: Core.Term, -b: Core.Term, -ty: Core.Ty, eq: {a == b : Core.Term}, h: Core.HasType(Nil{}, b, ty)) -> Core.HasType(Nil{}, a, ty):
  %Equal.sym(Core.Term, a, b, eq) : Core.HasType(Nil{}, _, ty)
  h

def cast_live_term(-a: Core.Term, -b: Core.Term, eq: {a == b : Core.Term}, lv: {Core.live(b) == True{} : Bool}) -> {Core.live(a) == True{} : Bool}:
  %Equal.sym(Core.Term, a, b, eq) : {Core.live(_) == True{} : Bool}
  lv

def cast_step_term(-a: Core.Term, -b: Core.Term, -mid: Core.Term, eq: {a == b : Core.Term}, s: {Core.step(b) == Some{mid} : Maybe<&2, Core.Term>}) -> {Core.step(a) == Some{mid} : Maybe<&2, Core.Term>}:
  %Equal.sym(Core.Term, a, b, eq) : {Core.step(_) == Some{mid} : Maybe<&2, Core.Term>}
  s

def cast_mrun_cw(-c: Core.Code, -w: Nat, -val: Core.Term, eq: {Core.cweight(c) == w : Nat},
  r: {Core.mrun_n(Nat.mul(1n+w, 1n+Core.triple(w)), Core.MEval{c, Nil{}}) == Some{val} : Maybe<&2, Core.Term>})
  -> {Core.mrun(c) == Some{val} : Maybe<&2, Core.Term>}:
  %Equal.sym(Nat, Core.cweight(c), w, eq) : {Core.mrun_n(Nat.mul(1n+_, 1n+Core.triple(_)), Core.MEval{c, Nil{}}) == Some{val} : Maybe<&2, Core.Term>}
  r

def mfollow_done_go(+w: Nat, +st: Core.MachineState, +val: Core.Term,
  +eq_val: {plug_state(st) == val : Core.Term},
  isv: {Core.is_val(val) == True{} : Bool},
  res: FocusRes<Core.triple(w), st>)
  -> {Core.mrun_n(1n+Core.triple(w), st) == Some{val} : Maybe<&2, Core.Term>}:
  match res:
    case FocusRes.Val{eq_done, _}:
      Equal.trans(Maybe<&2, Core.Term>, Core.mrun_n(1n+Core.triple(w), st), Some{plug_state(st)}, Some{val},
        eq_done, Equal.cong(Core.Term, Maybe<&2, Core.Term>, x => Some{x}, plug_state(st), val, eq_val))
    case FocusRes.Step{mid, _, _, _, s, _}:
      Empty.absurd({Core.mrun_n(1n+Core.triple(w), st) == Some{val} : Maybe<&2, Core.Term>},
        none_some_clash(Core.Term, mid,
          Equal.trans(Maybe<&2, Core.Term>, None{}, Core.step(plug_state(st)), Some{mid},
            Equal.sym(Maybe<&2, Core.Term>, Core.step(plug_state(st)), None{}, val_no_step(plug_state(st), cast_is_val(plug_state(st), val, eq_val, isv))), s)))

def mfollow_done(+w: Nat, +st: Core.MachineState, +val: Core.Term,
  eq_val: {plug_state(st) == val : Core.Term},
  isv: {Core.is_val(val) == True{} : Bool},
  res: FocusRes<Core.triple(w), st>)
  -> {Core.mrun_n(Nat.add(1n+Core.triple(w), 0n), st) == Some{val} : Maybe<&2, Core.Term>}:
  %Equal.sym(Nat, Nat.add(1n+Core.triple(w), 0n), 1n+Core.triple(w), nat_add_zero(1n+Core.triple(w))) : {Core.mrun_n(_, st) == Some{val} : Maybe<&2, Core.Term>}
  mfollow_done_go(w, st, val, eq_val, isv, res)

def mfollow_more_inv(+np: Nat, +w: Nat, +st: Core.MachineState, +st2: Core.MachineState, +mid: Core.Term, +val: Core.Term, +ty: Core.Ty,
  le_w: {Nat.is_le(Core.weight(plug_state(st)), w) == True{} : Bool},
  wf2: {wf_state(st2) == True{} : Bool},
  +eq_p2: {plug_state(st2) == mid : Core.Term},
  inv: StepInv(plug_state(st), mid, ty),
  cont: @+rem: Nat -> @+v0: Core.Term -> {Core.mrun_n(rem, st2) == Some{v0} : Maybe<&2, Core.Term>} -> {Core.mrun_n(Nat.add(1n+Core.triple(w), rem), st) == Some{v0} : Maybe<&2, Core.Term>},
  ih: @+st_next: Core.MachineState -> {wf_state(st_next) == True{} : Bool} -> {plug_state(st_next) == mid : Core.Term} -> {Nat.is_le(Core.weight(plug_state(st_next)), w) == True{} : Bool} -> Core.HasType(Nil{}, mid, ty) -> {Core.live(mid) == True{} : Bool} -> {Core.mrun_n(Nat.mul(1n+np, 1n+Core.triple(w)), st_next) == Some{val} : Maybe<&2, Core.Term>})
  -> {Core.mrun_n(Nat.add(1n+Core.triple(w), Nat.mul(1n+np, 1n+Core.triple(w))), st) == Some{val} : Maybe<&2, Core.Term>}:
  match inv:
    case Tuple{hm, Tuple{ltm, lm}}:
      +le_mid = le_trans(Core.weight(mid), 1n+Core.weight(mid), w,
                  le_succ_r(Core.weight(mid), Core.weight(mid), le_refl(Core.weight(mid))),
                  lt_to_succ_le(Core.weight(mid), w, lt_le_trans(Core.weight(mid), Core.weight(plug_state(st)), w, ltm, le_w)))
      cont(Nat.mul(1n+np, 1n+Core.triple(w)), val, ih(st2, wf2, eq_p2, cast_weight_le(plug_state(st2), mid, w, eq_p2, le_mid), hm, lm))

def mfollow_more(+np: Nat, +w: Nat, +st: Core.MachineState, +mid: Core.Term, +val: Core.Term, +ty: Core.Ty,
  le_w: {Nat.is_le(Core.weight(plug_state(st)), w) == True{} : Bool},
  +s: {Core.step(plug_state(st)) == Some{mid} : Maybe<&2, Core.Term>},
  inv: StepInv(plug_state(st), mid, ty),
  res: FocusRes<Core.triple(w), st>,
  ih: @+st_next: Core.MachineState -> {wf_state(st_next) == True{} : Bool} -> {plug_state(st_next) == mid : Core.Term} -> {Nat.is_le(Core.weight(plug_state(st_next)), w) == True{} : Bool} -> Core.HasType(Nil{}, mid, ty) -> {Core.live(mid) == True{} : Bool} -> {Core.mrun_n(Nat.mul(1n+np, 1n+Core.triple(w)), st_next) == Some{val} : Maybe<&2, Core.Term>})
  -> {Core.mrun_n(Nat.add(1n+Core.triple(w), Nat.mul(1n+np, 1n+Core.triple(w))), st) == Some{val} : Maybe<&2, Core.Term>}:
  match res:
    case FocusRes.Val{_, isv}:
      Empty.absurd({Core.mrun_n(Nat.add(1n+Core.triple(w), Nat.mul(1n+np, 1n+Core.triple(w))), st) == Some{val} : Maybe<&2, Core.Term>},
        none_some_clash(Core.Term, mid,
          Equal.trans(Maybe<&2, Core.Term>, None{}, Core.step(plug_state(st)), Some{mid},
            Equal.sym(Maybe<&2, Core.Term>, Core.step(plug_state(st)), None{}, val_no_step(plug_state(st), isv)), s)))
    case FocusRes.Step{+mid2, +st2, wf2, eq_plug, s2, cont}:
      +eq_m = some_inj(Core.Term, mid2, mid, Equal.trans(Maybe<&2, Core.Term>, Some{mid2}, Core.step(plug_state(st)), Some{mid}, Equal.sym(Maybe<&2, Core.Term>, Core.step(plug_state(st)), Some{mid2}, s2), s))
      mfollow_more_inv(np, w, st, st2, mid, val, ty, le_w, wf2,
        Equal.trans(Core.Term, plug_state(st2), mid2, mid, eq_plug, eq_m),
        inv, cont, ih)

def machine_follows_steps(n: Nat, +w: Nat, +st: Core.MachineState, +t: Core.Term, +val: Core.Term, +ty: Core.Ty,
  +eq_p: {plug_state(st) == t : Core.Term},
  wf: {wf_state(st) == True{} : Bool},
  +le_w: {Nat.is_le(Core.weight(plug_state(st)), w) == True{} : Bool},
  steps: Core.Steps<t, val, n>,
  isv: {Core.is_val(val) == True{} : Bool},
  ht: Core.HasType(Nil{}, t, ty),
  lv: {Core.live(t) == True{} : Bool})
  -> {Core.mrun_n(Nat.mul(1n+n, 1n+Core.triple(w)), st) == Some{val} : Maybe<&2, Core.Term>}:
  match n steps:
    case 0n Core.Steps.Done{eq_tv, _}:
      +ht_p = cast_ht_term(plug_state(st), t, ty, eq_p, ht)
      +le_fc = le_trans(focus_cost(st), Core.triple(Core.weight(plug_state(st))), Core.triple(w), focus_cost_le(st), triple_mono(Core.weight(plug_state(st)), w, le_w))
      mfollow_done(w, st, val, Equal.trans(Core.Term, plug_state(st), t, val, eq_p, eq_tv), isv,
        focus_step(Core.triple(w), st, ty, wf, le_fc, ht_p))
    case 0n Core.Steps.More{_, m, eq_n, _, _}:
      Empty.absurd({Core.mrun_n(Nat.mul(1n, 1n+Core.triple(w)), st) == Some{val} : Maybe<&2, Core.Term>}, nat_zero_succ(m, eq_n))
    case 1n+np Core.Steps.Done{_, eq_n}:
      Empty.absurd({Core.mrun_n(Nat.mul(2n+np, 1n+Core.triple(w)), st) == Some{val} : Maybe<&2, Core.Term>}, nat_zero_succ(np, Equal.sym(Nat, 1n+np, 0n, eq_n)))
    case 1n++np Core.Steps.More{+mid, +m, eq_n, s, rest}:
      +ht_p = cast_ht_term(plug_state(st), t, ty, eq_p, ht)
      +lv_p = cast_live_term(plug_state(st), t, eq_p, lv)
      +s_p = cast_step_term(plug_state(st), t, mid, eq_p, s)
      +le_fc = le_trans(focus_cost(st), Core.triple(Core.weight(plug_state(st))), Core.triple(w), focus_cost_le(st), triple_mono(Core.weight(plug_state(st)), w, le_w))
      mfollow_more(np, w, st, mid, val, ty, le_w, s_p,
        step_inv(plug_state(st), mid, ty, ht_p, lv_p, s_p),
        focus_step(Core.triple(w), st, ty, wf, le_fc, ht_p),
        st2 => wf2 => eq2 => le2 => hm => lm =>
          machine_follows_steps(np, w, st2, mid, val, ty, eq2, wf2, le2,
            cast_steps_n(mid, val, m, np, Equal.sym(Nat, np, m, nat_succ_inj(np, m, eq_n)), rest),
            isv, hm, lm))

def agrees_from_halts(+t: Core.Term, +ty: Core.Ty,
  +ht: Core.HasType(Nil{}, t, ty),
  +lv: {Core.live(t) == True{} : Bool},
  h: Core.Halts<t>)
  -> {Core.mrun(Core.compile(t)) == Core.eval(t) : Maybe<&2, Core.Term>}:
  match h:
    case Core.Halts.Mk{+val, +n, +steps, +isv}:
      +le_nw = steps_le_weight(n, t, val, steps, ty, ht, lv)
      +eq_eval = eval_steps(n, Core.weight(t), t, val, steps, isv, le_nw)
      +eq_dc = decompile_compile(t)
      +eq_cw = cweight_compile(t)
      +le_st = cast_weight_le(Core.decompile(Core.compile(t)), t, Core.weight(t), eq_dc, le_refl(Core.weight(t)))
      +eq_m1 = machine_follows_steps(n, Core.weight(t), Core.MEval{Core.compile(t), Nil{}}, t, val, ty, eq_dc, {==}, le_st, steps, isv, ht, lv)
      +eq_m2 = mrun_n_mono(Nat.mul(1n+n, 1n+Core.triple(Core.weight(t))), Nat.mul(1n+Core.weight(t), 1n+Core.triple(Core.weight(t))),
                 Core.MEval{Core.compile(t), Nil{}}, val,
                 mul_mono_l(1n+n, 1n+Core.weight(t), 1n+Core.triple(Core.weight(t)), le_nw), eq_m1)
      +eq_mrun = cast_mrun_cw(Core.compile(t), Core.weight(t), val, eq_cw, eq_m2)
      Equal.trans(Maybe<&2, Core.Term>, Core.mrun(Core.compile(t)), Some{val}, Core.eval(t),
        eq_mrun, Equal.sym(Maybe<&2, Core.Term>, Core.eval(t), Some{val}, eq_eval))

def Laws.law_3_compiler_agrees(t, ty, ht, lv):
  agrees_from_halts(t, ty, ht, lv, Laws.law_1_termination(t, ty, ht, lv))

# ============================================================================
# 6. Concrete Non-Vacuity Witness (Real Beta-Reducing + Branching Program)
# ============================================================================

# ((lambda x: Bit. if x then () else ()) B1)
def witness_prog() -> Core.Term:
  Core.Apply{Core.Lam{Core.TBit{}, Core.If{Core.Var{0n}, Core.MkUnit{}, Core.MkUnit{}}}, Core.B1{}}

def witness_typed() -> Core.HasType(Nil{}, witness_prog(), Core.TUnit{}):
  Tuple{Core.TBit{}, Tuple{Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}, {==}}}

def witness_live() -> {Core.live(witness_prog()) == True{} : Bool}:
  {==}

def witness_halts() -> Core.Halts<witness_prog()>:
  Laws.law_1_termination(witness_prog(), Core.TUnit{}, witness_typed(), witness_live())

def witness_eval_eq() -> {Core.eval(witness_prog()) == Some{Core.MkUnit{}} : Maybe<&2, Core.Term>}:
  {==}

def witness_mrun_eq() -> {Core.mrun(Core.compile(witness_prog())) == Some{Core.MkUnit{}} : Maybe<&2, Core.Term>}:
  {==}
