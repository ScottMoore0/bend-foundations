# Constructive proofs of all 25 kernel invariants in LAWS.bend (0 @unsafe, 0 TODO).
import Base
import ./Syntax.bend as S
import ./Eval.bend as E
import ./SCT.bend as T
import ./Checker.bend as C
import ./LAWS.bend as Laws

# ---- Core Logic, Bool, Cmp & U32 Foundation ----

def BD(b: Bool, t: Type, f: Type) -> Type:
  match b:
    case True{}:
      t
    case False{}:
      f

def CD(c: Cmp, lt: Type, eq: Type, gt: Type) -> Type:
  match c:
    case LT{}:
      lt
    case EQ{}:
      eq
    case GT{}:
      gt

def bool_absurd_ft(-A: Type, h: {False{} == True{} : Bool}) -> A:
  %h : BD(_, A, Unit)
  Unit{}

def cmp_absurd_le(-A: Type, h: {LT{} == EQ{} : Cmp}) -> A:
  %h : CD(_, Unit, A, Unit)
  Unit{}

def cmp_absurd_ge(-A: Type, h: {GT{} == EQ{} : Cmp}) -> A:
  %h : CD(_, Unit, A, Unit)
  Unit{}

def cmp_absurd_el(-A: Type, h: {EQ{} == LT{} : Cmp}) -> A:
  %h : CD(_, A, Unit, Unit)
  Unit{}

def cmp_absurd_gl(-A: Type, h: {GT{} == LT{} : Cmp}) -> A:
  %h : CD(_, A, Unit, Unit)
  Unit{}

def bool_or_true_r(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bool_and_l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def bool_and_r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      bool_absurd_ft({b == True{} : Bool}, h)

def bool_and_both(-a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def bool_and_cong(-a1: Bool, -a2: Bool, -b1: Bool, -b2: Bool, ha: {a1 == a2 : Bool}, hb: {b1 == b2 : Bool}) -> {Bool.and(a1, b1) == Bool.and(a2, b2) : Bool}:
  %ha : {Bool.and(a1, b1) == Bool.and(_, b2) : Bool}
  %hb : {Bool.and(a1, b1) == Bool.and(a1, _) : Bool}
  {==}

def cmp_flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def cmp_flip_fin(t: Cmp, ab: Bool, bb: Bool) -> {cmp_flip(Word.cmp.fin(bb, ab, t)) == Word.cmp.fin(ab, bb, cmp_flip(t)) : Cmp}:
  match t ab bb:
    case LT{} _ _:
      {==}
    case GT{} _ _:
      {==}
    case EQ{} False{} False{}:
      {==}
    case EQ{} False{} True{}:
      {==}
    case EQ{} True{} False{}:
      {==}
    case EQ{} True{} True{}:
      {==}

def word_cmp_refl(n: Nat, a: Word(n)) -> {EQ{} == Word.cmp(n, a, a) : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a:
        case WCon{False{}, at}:
          %word_cmp_refl(p, at) : {EQ{} == Word.cmp.fin(False{}, False{}, _) : Cmp}
          {==}
        case WCon{True{}, at}:
          %word_cmp_refl(p, at) : {EQ{} == Word.cmp.fin(True{}, True{}, _) : Cmp}
          {==}

def word_cmp_flip(n: Nat, a: Word(n), b: Word(n)) -> {cmp_flip(Word.cmp(n, b, a)) == Word.cmp(n, a, b) : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          %word_cmp_flip(p, at, bt) : {cmp_flip(Word.cmp.fin(bb, ab, Word.cmp(p, bt, at))) == Word.cmp.fin(ab, bb, _) : Cmp}
          cmp_flip_fin(Word.cmp(p, bt, at), ab, bb)

def word_eq_step(p: Nat, t: Cmp, ab: Bool, bb: Bool, -at: Word(p), -bt: Word(p), et: {t == Word.cmp(p, at, bt) : Cmp}, h: {Word.cmp.fin(ab, bb, t) == EQ{} : Cmp}, ih: {Word.cmp(p, at, bt) == EQ{} : Cmp} -> {at == bt : Word(p)}) -> {WCon{ab, at} == WCon{bb, bt} : Word(1n+p)}:
  match t:
    case LT{}:
      cmp_absurd_le({WCon{ab, at} == WCon{bb, bt} : Word(1n+p)}, h)
    case GT{}:
      cmp_absurd_ge({WCon{ab, at} == WCon{bb, bt} : Word(1n+p)}, h)
    case EQ{}:
      match ab bb:
        case False{} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, at, bt, ih(Equal.sym(Cmp, EQ{}, Word.cmp(p, at, bt), et)))
        case True{} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, at, bt, ih(Equal.sym(Cmp, EQ{}, Word.cmp(p, at, bt), et)))
        case False{} True{}:
          cmp_absurd_le({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)}, h)
        case True{} False{}:
          cmp_absurd_ge({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)}, h)

def word_cmp_eq_sound(n: Nat, a: Word(n), b: Word(n), h: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          word_eq_step(p, Word.cmp(p, at, bt), ab, bb, at, bt, {==}, h, heq => word_cmp_eq_sound(p, at, bt, heq))

def word_lt_step(p: Nat, t1: Cmp, t2: Cmp, ab: Bool, bb: Bool, cb: Bool, +at: Word(p), +bt: Word(p), +ct: Word(p), e1: {t1 == Word.cmp(p, at, bt) : Cmp}, e2: {t2 == Word.cmp(p, bt, ct) : Cmp}, h1: {Word.cmp.fin(ab, bb, t1) == LT{} : Cmp}, h2: {Word.cmp.fin(bb, cb, t2) == LT{} : Cmp}, ih: {Word.cmp(p, at, bt) == LT{} : Cmp} -> {Word.cmp(p, bt, ct) == LT{} : Cmp} -> {Word.cmp(p, at, ct) == LT{} : Cmp}) -> {Word.cmp.fin(ab, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}:
  match t1 t2:
    case GT{} _:
      cmp_absurd_gl({Word.cmp.fin(ab, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}, h1)
    case _ GT{}:
      cmp_absurd_gl({Word.cmp.fin(ab, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}, h2)
    case LT{} LT{}:
      eq_ac = ih(Equal.sym(Cmp, LT{}, Word.cmp(p, at, bt), e1), Equal.sym(Cmp, LT{}, Word.cmp(p, bt, ct), e2))
      %Equal.sym(Cmp, Word.cmp(p, at, ct), LT{}, eq_ac) : {Word.cmp.fin(ab, cb, _) == LT{} : Cmp}
      {==}
    case LT{} EQ{}:
      eq_bc = word_cmp_eq_sound(p, bt, ct, Equal.sym(Cmp, EQ{}, Word.cmp(p, bt, ct), e2))
      %eq_bc : {Word.cmp.fin(ab, cb, Word.cmp(p, at, _)) == LT{} : Cmp}
      %e1 : {Word.cmp.fin(ab, cb, _) == LT{} : Cmp}
      {==}
    case EQ{} LT{}:
      eq_ab = word_cmp_eq_sound(p, at, bt, Equal.sym(Cmp, EQ{}, Word.cmp(p, at, bt), e1))
      %Equal.sym(Word(p), at, bt, eq_ab) : {Word.cmp.fin(ab, cb, Word.cmp(p, _, ct)) == LT{} : Cmp}
      %e2 : {Word.cmp.fin(ab, cb, _) == LT{} : Cmp}
      {==}
    case EQ{} EQ{}:
      match ab bb cb:
        case False{} True{} True{}:
          cmp_absurd_el({Word.cmp.fin(False{}, True{}, Word.cmp(p, at, ct)) == LT{} : Cmp}, h2)
        case False{} True{} False{}:
          cmp_absurd_gl({Word.cmp.fin(False{}, False{}, Word.cmp(p, at, ct)) == LT{} : Cmp}, h2)
        case False{} False{} _:
          cmp_absurd_el({Word.cmp.fin(False{}, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}, h1)
        case True{} False{} _:
          cmp_absurd_gl({Word.cmp.fin(True{}, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}, h1)
        case True{} True{} _:
          cmp_absurd_el({Word.cmp.fin(True{}, cb, Word.cmp(p, at, ct)) == LT{} : Cmp}, h1)

def word_cmp_lt_trans(n: Nat, +a: Word(n), +b: Word(n), +c: Word(n), h1: {Word.cmp(n, a, b) == LT{} : Cmp}, h2: {Word.cmp(n, b, c) == LT{} : Cmp}) -> {Word.cmp(n, a, c) == LT{} : Cmp}:
  match n:
    case 0n:
      cmp_absurd_el({EQ{} == LT{} : Cmp}, h1)
    case 1n++p:
      match a b c:
        case WCon{+ab, +at} WCon{+bb, +bt} WCon{+cb, +ct}:
          word_lt_step(p, Word.cmp(p, at, bt), Word.cmp(p, bt, ct), ab, bb, cb, at, bt, ct, {==}, {==}, h1, h2, e1 => e2 => word_cmp_lt_trans(p, at, bt, ct, e1, e2))

def word_add_zero(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, False{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, at}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, Word.zero(p), False{}, False{}), at, word_add_zero(p, at))
        case WCon{True{}, at}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, at, Word.zero(p), False{}, False{}), at, word_add_zero(p, at))

def u32_cmp_refl(a: U32) -> {EQ{} == U32.cmp(a, a) : Cmp}:
  match a:
    case U32{w}:
      word_cmp_refl(32n, w)

def u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  %u32_cmp_refl(a) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

def cmp_is_eq_flip(c: Cmp) -> {Cmp.is_eq(cmp_flip(c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def u32_cmp_flip(a: U32, b: U32) -> {cmp_flip(U32.cmp(b, a)) == U32.cmp(a, b) : Cmp}:
  match a b:
    case U32{x} U32{y}:
      word_cmp_flip(32n, x, y)

def u32_eq_sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  %u32_cmp_flip(a, b) : {Cmp.is_eq(_) == Cmp.is_eq(U32.cmp(b, a)) : Bool}
  cmp_is_eq_flip(U32.cmp(b, a))

def cmp_eq_from_bool(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      bool_absurd_ft({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      bool_absurd_ft({GT{} == EQ{} : Cmp}, h)

def cmp_lt_from_bool(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      bool_absurd_ft({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      bool_absurd_ft({GT{} == LT{} : Cmp}, h)

def u32_cmp_eq_sound(a: U32, b: U32, h: {U32.cmp(a, b) == EQ{} : Cmp}) -> {a == b : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, word_cmp_eq_sound(32n, x, y, h))

def u32_eq_sound(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  u32_cmp_eq_sound(a, b, cmp_eq_from_bool(U32.cmp(a, b), h))

def u32_cmp_lt_trans(+a: U32, +b: U32, +c: U32, h1: {U32.cmp(a, b) == LT{} : Cmp}, h2: {U32.cmp(b, c) == LT{} : Cmp}) -> {U32.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case U32{x} U32{y} U32{z}:
      word_cmp_lt_trans(32n, x, y, z, h1, h2)

def u32_lt_trans(+a: U32, +b: U32, +c: U32, h1: {U32.is_lt(a, b) == True{} : Bool}, h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  lt1 = cmp_lt_from_bool(U32.cmp(a, b), h1)
  lt2 = cmp_lt_from_bool(U32.cmp(b, c), h2)
  Equal.cong(Cmp, Bool, Cmp.is_lt, U32.cmp(a, c), LT{}, u32_cmp_lt_trans(a, b, c, lt1, lt2))

def u32_lt_asym(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  lt = cmp_lt_from_bool(U32.cmp(a, b), h)
  %u32_cmp_flip(b, a) : {Cmp.is_lt(_) == False{} : Bool}
  %Equal.sym(Cmp, U32.cmp(a, b), LT{}, lt) : {Cmp.is_lt(cmp_flip(_)) == False{} : Bool}
  {==}

def u32_ge_trans_go(+a: U32, +b: U32, +c: U32, cab: Cmp, cbc: Cmp, e1: {cab == U32.cmp(a, b) : Cmp}, e2: {cbc == U32.cmp(b, c) : Cmp}, h1: {Cmp.is_lt(cab) == False{} : Bool}, h2: {Cmp.is_lt(cbc) == False{} : Bool}) -> {U32.is_lt(a, c) == False{} : Bool}:
  match cab cbc:
    case LT{} _:
      bool_absurd_ft({U32.is_lt(a, c) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h1))
    case _ LT{}:
      bool_absurd_ft({U32.is_lt(a, c) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h2))
    case EQ{} _:
      eq_ab = u32_cmp_eq_sound(a, b, Equal.sym(Cmp, EQ{}, U32.cmp(a, b), e1))
      %Equal.sym(U32, a, b, eq_ab) : {U32.is_lt(_, c) == False{} : Bool}
      %e2 : {Cmp.is_lt(_) == False{} : Bool}
      h2
    case _ EQ{}:
      eq_bc = u32_cmp_eq_sound(b, c, Equal.sym(Cmp, EQ{}, U32.cmp(b, c), e2))
      %eq_bc : {U32.is_lt(a, _) == False{} : Bool}
      %e1 : {Cmp.is_lt(_) == False{} : Bool}
      h1
    case GT{} GT{}:
      lt_ba : {U32.cmp(b, a) == LT{} : Cmp} = Equal.trans(Cmp, U32.cmp(b, a), cmp_flip(U32.cmp(a, b)), LT{}, Equal.sym(Cmp, cmp_flip(U32.cmp(a, b)), U32.cmp(b, a), u32_cmp_flip(b, a)), Equal.cong(Cmp, Cmp, cmp_flip, U32.cmp(a, b), GT{}, Equal.sym(Cmp, GT{}, U32.cmp(a, b), e1)))
      lt_cb : {U32.cmp(c, b) == LT{} : Cmp} = Equal.trans(Cmp, U32.cmp(c, b), cmp_flip(U32.cmp(b, c)), LT{}, Equal.sym(Cmp, cmp_flip(U32.cmp(b, c)), U32.cmp(c, b), u32_cmp_flip(c, b)), Equal.cong(Cmp, Cmp, cmp_flip, U32.cmp(b, c), GT{}, Equal.sym(Cmp, GT{}, U32.cmp(b, c), e2)))
      lt_ca = u32_cmp_lt_trans(c, b, a, lt_cb, lt_ba)
      %u32_cmp_flip(a, c) : {Cmp.is_lt(_) == False{} : Bool}
      %Equal.sym(Cmp, U32.cmp(c, a), LT{}, lt_ca) : {Cmp.is_lt(cmp_flip(_)) == False{} : Bool}
      {==}

def u32_ge_trans(+a: U32, +b: U32, +c: U32, h1: {U32.is_lt(a, b) == False{} : Bool}, h2: {U32.is_lt(b, c) == False{} : Bool}) -> {U32.is_lt(a, c) == False{} : Bool}:
  u32_ge_trans_go(a, b, c, U32.cmp(a, b), U32.cmp(b, c), {==}, {==}, h1, h2)

def u32_add_zero(a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.adc(32n, w, Word.zero(32n), False{}, False{}), w, word_add_zero(32n, w))

# ---- 1. Quantity, Subtyping & Conversion Algebra ----

def Laws.q_eq_refl_sym(a, b):
  match a b:
    case S.Q0{} S.Q0{}:
      ({==}, {==})
    case S.Q0{} S.Q1{}:
      ({==}, {==})
    case S.Q0{} S.Q2{}:
      ({==}, {==})
    case S.Q1{} S.Q0{}:
      ({==}, {==})
    case S.Q1{} S.Q1{}:
      ({==}, {==})
    case S.Q1{} S.Q2{}:
      ({==}, {==})
    case S.Q2{} S.Q0{}:
      ({==}, {==})
    case S.Q2{} S.Q1{}:
      ({==}, {==})
    case S.Q2{} S.Q2{}:
      ({==}, {==})

def Laws.q_eq_sound(a, b, h):
  match a b:
    case S.Q0{} S.Q0{}:
      {==}
    case S.Q1{} S.Q1{}:
      {==}
    case S.Q2{} S.Q2{}:
      {==}
    case S.Q0{} S.Q1{}:
      bool_absurd_ft({S.Q0{} == S.Q1{} : S.Quan}, h)
    case S.Q0{} S.Q2{}:
      bool_absurd_ft({S.Q0{} == S.Q2{} : S.Quan}, h)
    case S.Q1{} S.Q0{}:
      bool_absurd_ft({S.Q1{} == S.Q0{} : S.Quan}, h)
    case S.Q1{} S.Q2{}:
      bool_absurd_ft({S.Q1{} == S.Q2{} : S.Quan}, h)
    case S.Q2{} S.Q0{}:
      bool_absurd_ft({S.Q2{} == S.Q0{} : S.Quan}, h)
    case S.Q2{} S.Q1{}:
      bool_absurd_ft({S.Q2{} == S.Q1{} : S.Quan}, h)

def Laws.q_fld_assoc(a, b, c):
  match a:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

def Laws.q_lin_idem_live(q):
  match q:
    case S.Q0{}:
      ({==}, {==})
    case S.Q1{}:
      ({==}, {==})
    case S.Q2{}:
      ({==}, {==})

def qmin_r2_lab(+k: U32, b2: Bool, b0: Bool, e2: {b2 == U32.is_eq(k, 2) : Bool}, e0: {b0 == U32.is_eq(k, 0) : Bool}) -> {S.pick_term(b2, S.TLab{2}, S.pick_term(b0, S.TLab{0}, S.TLab{k})) == S.TLab{k} : S.Term}:
  match b2 b0:
    case True{} _:
      eq = u32_eq_sound(k, 2, Equal.sym(Bool, True{}, U32.is_eq(k, 2), e2))
      %eq : {S.TLab{_} == S.TLab{k} : S.Term}
      {==}
    case False{} True{}:
      eq = u32_eq_sound(k, 0, Equal.sym(Bool, True{}, U32.is_eq(k, 0), e0))
      %eq : {S.TLab{_} == S.TLab{k} : S.Term}
      {==}
    case False{} False{}:
      {==}

def qmin_r2(a: S.Term) -> {S.qmin(a, S.TLab{2}) == a : S.Term}:
  match a:
    case S.TLab{+k}:
      qmin_r2_lab(k, U32.is_eq(k, 2), U32.is_eq(k, 0), {==}, {==})
    case S.TVar{_}:
      {==}
    case S.TRef{_}:
      {==}
    case S.TAnn{_, _}:
      {==}
    case S.TLet{_, _, _}:
      {==}
    case S.TTyp{_}:
      {==}
    case S.TMin{_, _}:
      {==}
    case S.TAll{_, _, _}:
      {==}
    case S.TLam{_, _}:
      {==}
    case S.TApp{_, _, _}:
      {==}
    case S.TSig{_, _, _}:
      {==}
    case S.TTup{_, _, _}:
      {==}
    case S.TPrj{_}:
      {==}
    case S.TEnu{_}:
      {==}
    case S.TMat{_, _, _}:
      {==}
    case S.TEfq{}:
      {==}
    case S.TEql{_, _, _}:
      {==}
    case S.TRfl{}:
      {==}
    case S.TRwt{_, _, _}:
      {==}

def pick_term_same(b: Bool, -x: S.Term) -> {S.pick_term(b, x, x) == x : S.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def qmin_r0(a: S.Term) -> {S.qmin(a, S.TLab{0}) == S.TLab{0} : S.Term}:
  match a:
    case S.TLab{+k}:
      %Equal.sym(S.Term, S.pick_term(U32.is_eq(k, 0), S.TLab{0}, S.TLab{0}), S.TLab{0}, pick_term_same(U32.is_eq(k, 0), S.TLab{0})) : {S.pick_term(U32.is_eq(k, 2), S.TLab{0}, _) == S.TLab{0} : S.Term}
      pick_term_same(U32.is_eq(k, 2), S.TLab{0})
    case S.TVar{_}:
      {==}
    case S.TRef{_}:
      {==}
    case S.TAnn{_, _}:
      {==}
    case S.TLet{_, _, _}:
      {==}
    case S.TTyp{_}:
      {==}
    case S.TMin{_, _}:
      {==}
    case S.TAll{_, _, _}:
      {==}
    case S.TLam{_, _}:
      {==}
    case S.TApp{_, _, _}:
      {==}
    case S.TSig{_, _, _}:
      {==}
    case S.TTup{_, _, _}:
      {==}
    case S.TPrj{_}:
      {==}
    case S.TEnu{_}:
      {==}
    case S.TMat{_, _, _}:
      {==}
    case S.TEfq{}:
      {==}
    case S.TEql{_, _, _}:
      {==}
    case S.TRfl{}:
      {==}
    case S.TRwt{_, _, _}:
      {==}

def Laws.qmin_unit_zero(a):
  ({==}, qmin_r2(a), {==}, qmin_r0(a))

def Laws.qge_leaf_bounds(bk, cl, g, h, ks):
  p2 : {E.qge_leaf(bk, cl, g, S.TLab{0}, ks) == E.QRet{True{}, True{}, ks} : E.QSt} =
    Equal.cong(Bool, E.QSt, b => E.qge_leaf_if(b, bk, cl, g, S.TLab{0}, ks),
      Bool.or(E.is_lab_id(g, 2), True{}), True{}, bool_or_true_r(E.is_lab_id(g, 2)))
  p3 : {E.qge_leaf(bk, cl, g, S.TLab{1}, ks) == E.QRet{True{}, True{}, ks} : E.QSt} =
    Equal.cong(Bool, E.QSt, b => E.qge_leaf_if(b, bk, cl, g, S.TLab{1}, ks),
      Bool.or(E.is_lab_id(g, 2), True{}), True{}, bool_or_true_r(E.is_lab_id(g, 2)))
  ({==}, p2, p3)

def u32_list_has_head(+k: U32, -rest: List<&2, U32>) -> {S.u32_list_has(Con{k, rest}, k) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_eq_refl(k)) : {Bool.or(_, S.u32_list_has(rest, k)) == True{} : Bool}
  {==}

def u32_list_has_cons(x: U32, +xs: List<&2, U32>, +k: U32, h: {S.u32_list_has(xs, k) == True{} : Bool}) -> {S.u32_list_has(Con{x, xs}, k) == True{} : Bool}:
  %Equal.sym(Bool, S.u32_list_has(xs, k), True{}, h) : {Bool.or(U32.is_eq(x, k), _) == True{} : Bool}
  bool_or_true_r(U32.is_eq(x, k))

def u32_list_sub_cons_r(xs: List<&2, U32>, +y: U32, +ys: List<&2, U32>, +h: {S.u32_list_sub(xs, ys) == True{} : Bool}) -> {S.u32_list_sub(xs, Con{y, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      hx = bool_and_l(S.u32_list_has(ys, x), S.u32_list_sub(rest, ys), h)
      hr = bool_and_r(S.u32_list_has(ys, x), S.u32_list_sub(rest, ys), h)
      bool_and_both(S.u32_list_has(Con{y, ys}, x), S.u32_list_sub(rest, Con{y, ys}),
        u32_list_has_cons(y, ys, x, hx),
        u32_list_sub_cons_r(rest, y, ys, hr))

def u32_list_sub_refl(xs: List<&2, U32>) -> {S.u32_list_sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      bool_and_both(S.u32_list_has(Con{x, rest}, x), S.u32_list_sub(rest, Con{x, rest}),
        u32_list_has_head(x, rest),
        u32_list_sub_cons_r(rest, x, rest, u32_list_sub_refl(rest)))

def Laws.fits_enu_refl(bk, cl, ks, rest):
  %Equal.sym(Bool, S.u32_list_sub(ks, ks), True{}, u32_list_sub_refl(ks)) : {E.fits_from_bool(_, rest) == E.FWork{rest} : E.FitsSt}
  {==}

def u32_has_from_sub_step(+y: U32, +x: U32, -ys: List<&2, U32>, -zs: List<&2, U32>, b: Bool, eb: {b == U32.is_eq(y, x) : Bool}, h_or: {Bool.or(b, S.u32_list_has(ys, x)) == True{} : Bool}, hy: {S.u32_list_has(zs, y) == True{} : Bool}, ih: {S.u32_list_has(ys, x) == True{} : Bool} -> {S.u32_list_has(zs, x) == True{} : Bool}) -> {S.u32_list_has(zs, x) == True{} : Bool}:
  match b:
    case True{}:
      eq_yx = u32_eq_sound(y, x, Equal.sym(Bool, True{}, U32.is_eq(y, x), eb))
      %eq_yx : {S.u32_list_has(zs, _) == True{} : Bool}
      hy
    case False{}:
      ih(h_or)

def u32_has_from_sub(ys: List<&2, U32>, +zs: List<&2, U32>, +x: U32, h_in: {S.u32_list_has(ys, x) == True{} : Bool}, +h_sub: {S.u32_list_sub(ys, zs) == True{} : Bool}) -> {S.u32_list_has(zs, x) == True{} : Bool}:
  match ys:
    case Nil{}:
      bool_absurd_ft({S.u32_list_has(zs, x) == True{} : Bool}, h_in)
    case Con{+y, +rest}:
      hy = bool_and_l(S.u32_list_has(zs, y), S.u32_list_sub(rest, zs), h_sub)
      hr = bool_and_r(S.u32_list_has(zs, y), S.u32_list_sub(rest, zs), h_sub)
      u32_has_from_sub_step(y, x, rest, zs, U32.is_eq(y, x), {==}, h_in, hy, h_rest => u32_has_from_sub(rest, zs, x, h_rest, hr))

def Laws.fits_enu_trans(xs, ys, zs, h1, h2):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      hx = bool_and_l(S.u32_list_has(ys, x), S.u32_list_sub(rest, ys), h1)
      hr = bool_and_r(S.u32_list_has(ys, x), S.u32_list_sub(rest, ys), h1)
      bool_and_both(S.u32_list_has(zs, x), S.u32_list_sub(rest, zs),
        u32_has_from_sub(ys, zs, x, hx, h2),
        Laws.fits_enu_trans(rest, ys, zs, hr, h2))

# ---- 2. Term, Substitution, Equality & Trie Invariants ----

def pick_u32_same(b: Bool, -x: U32) -> {S.pick_u32(b, x, x) == x : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def shift_go_zero(t: S.Term, +cut: U32) -> {S.term_shift_go(t, cut, 0) == t : S.Term}:
  match t:
    case S.TVar{+i}:
      %Equal.sym(U32, U32.add(i, 0), i, u32_add_zero(i)) : {S.TVar{S.pick_u32(U32.is_ge(i, cut), _, i)} == S.TVar{i} : S.Term}
      Equal.cong(U32, S.Term, x => S.TVar{x}, S.pick_u32(U32.is_ge(i, cut), i, i), i, pick_u32_same(U32.is_ge(i, cut), i))
    case S.TRef{_}:
      {==}
    case S.TAnn{+x, +T}:
      %Equal.sym(S.Term, S.term_shift_go(x, cut, 0), x, shift_go_zero(x, cut)) : {S.TAnn{_, S.term_shift_go(T, cut, 0)} == S.TAnn{x, T} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(T, cut, 0), T, shift_go_zero(T, cut)) : {S.TAnn{x, _} == S.TAnn{x, T} : S.Term}
      {==}
    case S.TLet{q, +v, +f}:
      %Equal.sym(S.Term, S.term_shift_go(v, cut, 0), v, shift_go_zero(v, cut)) : {S.TLet{q, _, S.term_shift_go(f, U32.add(cut, 1), 0)} == S.TLet{q, v, f} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(f, U32.add(cut, 1), 0), f, shift_go_zero(f, U32.add(cut, 1))) : {S.TLet{q, v, _} == S.TLet{q, v, f} : S.Term}
      {==}
    case S.TTyp{+q}:
      Equal.cong(S.Term, S.Term, x => S.TTyp{x}, S.term_shift_go(q, cut, 0), q, shift_go_zero(q, cut))
    case S.TMin{+a, +b}:
      %Equal.sym(S.Term, S.term_shift_go(a, cut, 0), a, shift_go_zero(a, cut)) : {S.TMin{_, S.term_shift_go(b, cut, 0)} == S.TMin{a, b} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(b, cut, 0), b, shift_go_zero(b, cut)) : {S.TMin{a, _} == S.TMin{a, b} : S.Term}
      {==}
    case S.TAll{q, +A, +B}:
      %Equal.sym(S.Term, S.term_shift_go(A, cut, 0), A, shift_go_zero(A, cut)) : {S.TAll{q, _, S.term_shift_go(B, U32.add(cut, 1), 0)} == S.TAll{q, A, B} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(B, U32.add(cut, 1), 0), B, shift_go_zero(B, U32.add(cut, 1))) : {S.TAll{q, A, _} == S.TAll{q, A, B} : S.Term}
      {==}
    case S.TLam{q, +f}:
      Equal.cong(S.Term, S.Term, x => S.TLam{q, x}, S.term_shift_go(f, U32.add(cut, 1), 0), f, shift_go_zero(f, U32.add(cut, 1)))
    case S.TApp{q, +f, +x}:
      %Equal.sym(S.Term, S.term_shift_go(f, cut, 0), f, shift_go_zero(f, cut)) : {S.TApp{q, _, S.term_shift_go(x, cut, 0)} == S.TApp{q, f, x} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(x, cut, 0), x, shift_go_zero(x, cut)) : {S.TApp{q, f, _} == S.TApp{q, f, x} : S.Term}
      {==}
    case S.TSig{q, +A, +B}:
      %Equal.sym(S.Term, S.term_shift_go(A, cut, 0), A, shift_go_zero(A, cut)) : {S.TSig{q, _, S.term_shift_go(B, U32.add(cut, 1), 0)} == S.TSig{q, A, B} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(B, U32.add(cut, 1), 0), B, shift_go_zero(B, U32.add(cut, 1))) : {S.TSig{q, A, _} == S.TSig{q, A, B} : S.Term}
      {==}
    case S.TTup{q, +a, +b}:
      %Equal.sym(S.Term, S.term_shift_go(a, cut, 0), a, shift_go_zero(a, cut)) : {S.TTup{q, _, S.term_shift_go(b, cut, 0)} == S.TTup{q, a, b} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(b, cut, 0), b, shift_go_zero(b, cut)) : {S.TTup{q, a, _} == S.TTup{q, a, b} : S.Term}
      {==}
    case S.TPrj{+h}:
      Equal.cong(S.Term, S.Term, x => S.TPrj{x}, S.term_shift_go(h, cut, 0), h, shift_go_zero(h, cut))
    case S.TEnu{_}:
      {==}
    case S.TLab{_}:
      {==}
    case S.TMat{k, +h, +m}:
      %Equal.sym(S.Term, S.term_shift_go(h, cut, 0), h, shift_go_zero(h, cut)) : {S.TMat{k, _, S.term_shift_go(m, cut, 0)} == S.TMat{k, h, m} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(m, cut, 0), m, shift_go_zero(m, cut)) : {S.TMat{k, h, _} == S.TMat{k, h, m} : S.Term}
      {==}
    case S.TEfq{}:
      {==}
    case S.TEql{+a, +b, +T}:
      %Equal.sym(S.Term, S.term_shift_go(a, cut, 0), a, shift_go_zero(a, cut)) : {S.TEql{_, S.term_shift_go(b, cut, 0), S.term_shift_go(T, cut, 0)} == S.TEql{a, b, T} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(b, cut, 0), b, shift_go_zero(b, cut)) : {S.TEql{a, _, S.term_shift_go(T, cut, 0)} == S.TEql{a, b, T} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(T, cut, 0), T, shift_go_zero(T, cut)) : {S.TEql{a, b, _} == S.TEql{a, b, T} : S.Term}
      {==}
    case S.TRfl{}:
      {==}
    case S.TRwt{+e, +P, +f}:
      %Equal.sym(S.Term, S.term_shift_go(e, cut, 0), e, shift_go_zero(e, cut)) : {S.TRwt{_, S.term_shift_go(P, U32.add(cut, 2), 0), S.term_shift_go(f, cut, 0)} == S.TRwt{e, P, f} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(P, U32.add(cut, 2), 0), P, shift_go_zero(P, U32.add(cut, 2))) : {S.TRwt{e, _, S.term_shift_go(f, cut, 0)} == S.TRwt{e, P, f} : S.Term}
      %Equal.sym(S.Term, S.term_shift_go(f, cut, 0), f, shift_go_zero(f, cut)) : {S.TRwt{e, P, _} == S.TRwt{e, P, f} : S.Term}
      {==}

def Laws.term_shift_zero(t, cut):
  ({==}, shift_go_zero(t, cut))

def u32_list_eq_refl(xs: List<&2, U32>) -> {S.u32_list_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      bool_and_both(U32.is_eq(a, a), S.u32_list_eq(rest, rest), u32_eq_refl(a), u32_list_eq_refl(rest))

def u32_list_eq_sym(xs: List<&2, U32>, ys: List<&2, U32>) -> {S.u32_list_eq(xs, ys) == S.u32_list_eq(ys, xs) : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+a, as} Con{+b, bs}:
      bool_and_cong(U32.is_eq(a, b), U32.is_eq(b, a), S.u32_list_eq(as, bs), S.u32_list_eq(bs, as),
        u32_eq_sym(a, b), u32_list_eq_sym(as, bs))

def Laws.u32_list_eq_refl_sym(xs, ys):
  (u32_list_eq_refl(xs), u32_list_eq_sym(xs, ys))

def Laws.eq_step_atom_refl(k, ks, rest):
  +p_var : {S.eq_push_if(U32.is_eq(k, k), rest) == S.EqWork{rest} : S.EqSt} = Equal.cong(Bool, S.EqSt, b => S.eq_push_if(b, rest), U32.is_eq(k, k), True{}, u32_eq_refl(k))
  p_enu : {S.eq_push_if(S.u32_list_eq(ks, ks), rest) == S.EqWork{rest} : S.EqSt} = Equal.cong(Bool, S.EqSt, b => S.eq_push_if(b, rest), S.u32_list_eq(ks, ks), True{}, u32_list_eq_refl(ks))
  (p_var, p_var, p_var, p_enu, {==}, {==})

def Laws.book_get_empty(k):
  ({==}, {==})

def bt_ins_step(-d: Nat, -sub: S.BookTrie, -rem: U32, -v: S.IDef, z: S.BTZip, -zs: List<&2, S.BTZip>, eq1: {S.bt_ins_go(d, sub, rem, v, Con{z, zs}) == S.bt_unzip(Con{z, zs}, S.bt_ins_go(d, sub, rem, v, Nil{})) : S.BookTrie}, eq2: {S.bt_ins_go(d, sub, rem, v, Con{z, Nil{}}) == S.bt_unzip(Con{z, Nil{}}, S.bt_ins_go(d, sub, rem, v, Nil{})) : S.BookTrie}) -> {S.bt_ins_go(d, sub, rem, v, Con{z, zs}) == S.bt_unzip(zs, S.bt_ins_go(d, sub, rem, v, Con{z, Nil{}})) : S.BookTrie}:
  match z:
    case S.BZLeft{r}:
      %Equal.sym(S.BookTrie, S.bt_ins_go(d, sub, rem, v, Con{S.BZLeft{r}, Nil{}}), S.BTNode{S.bt_ins_go(d, sub, rem, v, Nil{}), r}, eq2) : {S.bt_ins_go(d, sub, rem, v, Con{S.BZLeft{r}, zs}) == S.bt_unzip(zs, _) : S.BookTrie}
      eq1
    case S.BZRight{l}:
      %Equal.sym(S.BookTrie, S.bt_ins_go(d, sub, rem, v, Con{S.BZRight{l}, Nil{}}), S.BTNode{l, S.bt_ins_go(d, sub, rem, v, Nil{})}, eq2) : {S.bt_ins_go(d, sub, rem, v, Con{S.BZRight{l}, zs}) == S.bt_unzip(zs, _) : S.BookTrie}
      eq1

def bt_ins_unzip(d: Nat, t: S.BookTrie, +rem: U32, -v: S.IDef, zs: List<&2, S.BTZip>) -> {S.bt_ins_go(d, t, rem, v, zs) == S.bt_unzip(zs, S.bt_ins_go(d, t, rem, v, Nil{})) : S.BookTrie}:
  match d:
    case 0n:
      match t:
        case S.BTLeaf{_}:
          {==}
        case S.BTEmpty{}:
          {==}
        case S.BTNode{_, _}:
          {==}
    case 1n++p:
      match t:
        case S.BTNode{l, r}:
          +dn = S.bt_down_step(U32.is_eq(U32.and(rem, 1), 0), l, r)
          +sub = S.bt_down_sub(dn)
          +z = S.bt_down_z(dn)
          bt_ins_step(p, sub, U32.shr(rem), v, z, zs,
            bt_ins_unzip(p, sub, U32.shr(rem), v, Con{z, zs}),
            bt_ins_unzip(p, sub, U32.shr(rem), v, Con{z, Nil{}}))
        case S.BTEmpty{}:
          +dn = S.bt_down_step(U32.is_eq(U32.and(rem, 1), 0), S.BTEmpty{}, S.BTEmpty{})
          +sub = S.bt_down_sub(dn)
          +z = S.bt_down_z(dn)
          bt_ins_step(p, sub, U32.shr(rem), v, z, zs,
            bt_ins_unzip(p, sub, U32.shr(rem), v, Con{z, zs}),
            bt_ins_unzip(p, sub, U32.shr(rem), v, Con{z, Nil{}}))
        case S.BTLeaf{_}:
          +dn = S.bt_down_step(U32.is_eq(U32.and(rem, 1), 0), S.BTEmpty{}, S.BTEmpty{})
          +sub = S.bt_down_sub(dn)
          +z = S.bt_down_z(dn)
          bt_ins_step(p, sub, U32.shr(rem), v, z, zs,
            bt_ins_unzip(p, sub, U32.shr(rem), v, Con{z, zs}),
            bt_ins_unzip(p, sub, U32.shr(rem), v, Con{z, Nil{}}))

def bt_get_ins_empty_step(+p: Nat, +k: U32, +rem: U32, -idx: U32, -T: S.Term, -v: S.Term, -opq: Bool, bit: Bool, ebit: {bit == U32.is_eq(U32.and(rem, 1), 0) : Bool}, ih: {S.bt_get_go(p, S.bt_ins_go(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Nil{}), k, U32.shr(rem)) == Some{S.IDef{idx, S.Def{k, T, v, opq}}} : Maybe<&2, S.IDef>}) -> {S.bt_get_go(1n+p, S.bt_ins_go(p, S.bt_down_sub(S.bt_down_step(bit, S.BTEmpty{}, S.BTEmpty{})), U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Con{S.bt_down_z(S.bt_down_step(bit, S.BTEmpty{}, S.BTEmpty{})), Nil{}}), k, rem) == Some{S.IDef{idx, S.Def{k, T, v, opq}}} : Maybe<&2, S.IDef>}:
  match bit:
    case True{}:
      un = bt_ins_unzip(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Con{S.BZLeft{S.BTEmpty{}}, Nil{}})
      %Equal.sym(S.BookTrie, S.bt_ins_go(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Con{S.BZLeft{S.BTEmpty{}}, Nil{}}), S.BTNode{S.bt_ins_go(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Nil{}), S.BTEmpty{}}, un) : {S.bt_get_go(1n+p, _, k, rem) == Some{S.IDef{idx, S.Def{k, T, v, opq}}} : Maybe<&2, S.IDef>}
      %ebit : {S.bt_get_go(p, S.bt_pick(_, S.bt_ins_go(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Nil{}), S.BTEmpty{}), k, U32.shr(rem)) == Some{S.IDef{idx, S.Def{k, T, v, opq}}} : Maybe<&2, S.IDef>}
      ih
    case False{}:
      un = bt_ins_unzip(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Con{S.BZRight{S.BTEmpty{}}, Nil{}})
      %Equal.sym(S.BookTrie, S.bt_ins_go(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Con{S.BZRight{S.BTEmpty{}}, Nil{}}), S.BTNode{S.BTEmpty{}, S.bt_ins_go(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Nil{})}, un) : {S.bt_get_go(1n+p, _, k, rem) == Some{S.IDef{idx, S.Def{k, T, v, opq}}} : Maybe<&2, S.IDef>}
      %ebit : {S.bt_get_go(p, S.bt_pick(_, S.BTEmpty{}, S.bt_ins_go(p, S.BTEmpty{}, U32.shr(rem), S.IDef{idx, S.Def{k, T, v, opq}}, Nil{})), k, U32.shr(rem)) == Some{S.IDef{idx, S.Def{k, T, v, opq}}} : Maybe<&2, S.IDef>}
      ih

def bt_get_ins_empty(d: Nat, +k: U32, +rem: U32, -idx: U32, -T: S.Term, -v: S.Term, -opq: Bool) -> {S.bt_get_go(d, S.bt_ins_go(d, S.BTEmpty{}, rem, S.IDef{idx, S.Def{k, T, v, opq}}, Nil{}), k, rem) == Some{S.IDef{idx, S.Def{k, T, v, opq}}} : Maybe<&2, S.IDef>}:
  match d:
    case 0n:
      %Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_eq_refl(k)) : {S.pick_maybe_idef(_, Some{S.IDef{idx, S.Def{k, T, v, opq}}}, None{}) == Some{S.IDef{idx, S.Def{k, T, v, opq}}} : Maybe<&2, S.IDef>}
      {==}
    case 1n++p:
      bt_get_ins_empty_step(p, k, rem, idx, T, v, opq, U32.is_eq(U32.and(rem, 1), 0), {==}, bt_get_ins_empty(p, k, U32.shr(rem), idx, T, v, opq))

def Laws.book_get_singleton(id, T, v, opq):
  +eq_idef = bt_get_ins_empty(12n, id, id, 0, T, v, opq)
  p_get = Equal.cong(Maybe<&2, S.IDef>, Maybe<&2, S.Def>, S.book_get_snd,
    S.bt_get_go(12n, S.bt_ins_go(12n, S.BTEmpty{}, id, S.IDef{0, S.Def{id, T, v, opq}}, Nil{}), id, id),
    Some{S.IDef{0, S.Def{id, T, v, opq}}}, eq_idef)
  p_idx = Equal.cong(Maybe<&2, S.IDef>, Maybe<&2, U32>, S.book_get_fst,
    S.bt_get_go(12n, S.bt_ins_go(12n, S.BTEmpty{}, id, S.IDef{0, S.Def{id, T, v, opq}}, Nil{}), id, id),
    Some{S.IDef{0, S.Def{id, T, v, opq}}}, eq_idef)
  (p_get, p_idx)

def Laws.us_has_empty(k):
  {==}

def us_add_step(-d: Nat, -sub: T.U32Set, -k: U32, -rem: U32, z: T.USZip, -zs: List<&2, T.USZip>, eq1: {T.us_add_go(d, sub, k, rem, Con{z, zs}) == T.us_unzip(Con{z, zs}, T.us_add_go(d, sub, k, rem, Nil{})) : T.U32Set}, eq2: {T.us_add_go(d, sub, k, rem, Con{z, Nil{}}) == T.us_unzip(Con{z, Nil{}}, T.us_add_go(d, sub, k, rem, Nil{})) : T.U32Set}) -> {T.us_add_go(d, sub, k, rem, Con{z, zs}) == T.us_unzip(zs, T.us_add_go(d, sub, k, rem, Con{z, Nil{}})) : T.U32Set}:
  match z:
    case T.UZL{r}:
      %Equal.sym(T.U32Set, T.us_add_go(d, sub, k, rem, Con{T.UZL{r}, Nil{}}), T.USNode{T.us_add_go(d, sub, k, rem, Nil{}), r}, eq2) : {T.us_add_go(d, sub, k, rem, Con{T.UZL{r}, zs}) == T.us_unzip(zs, _) : T.U32Set}
      eq1
    case T.UZR{l}:
      %Equal.sym(T.U32Set, T.us_add_go(d, sub, k, rem, Con{T.UZR{l}, Nil{}}), T.USNode{l, T.us_add_go(d, sub, k, rem, Nil{})}, eq2) : {T.us_add_go(d, sub, k, rem, Con{T.UZR{l}, zs}) == T.us_unzip(zs, _) : T.U32Set}
      eq1

def us_add_unzip(d: Nat, s: T.U32Set, +k: U32, +rem: U32, zs: List<&2, T.USZip>) -> {T.us_add_go(d, s, k, rem, zs) == T.us_unzip(zs, T.us_add_go(d, s, k, rem, Nil{})) : T.U32Set}:
  match d:
    case 0n:
      match s:
        case T.USLeaf{_}:
          {==}
        case T.USEmpty{}:
          {==}
        case T.USNode{_, _}:
          {==}
    case 1n++p:
      match s:
        case T.USNode{l, r}:
          +dn = T.us_down(U32.is_eq(U32.and(rem, 1), 0), l, r)
          +sub = T.us_dsub(dn)
          +z = T.us_dz(dn)
          us_add_step(p, sub, k, U32.shr(rem), z, zs,
            us_add_unzip(p, sub, k, U32.shr(rem), Con{z, zs}),
            us_add_unzip(p, sub, k, U32.shr(rem), Con{z, Nil{}}))
        case T.USEmpty{}:
          +dn = T.us_down(U32.is_eq(U32.and(rem, 1), 0), T.USEmpty{}, T.USEmpty{})
          +sub = T.us_dsub(dn)
          +z = T.us_dz(dn)
          us_add_step(p, sub, k, U32.shr(rem), z, zs,
            us_add_unzip(p, sub, k, U32.shr(rem), Con{z, zs}),
            us_add_unzip(p, sub, k, U32.shr(rem), Con{z, Nil{}}))
        case T.USLeaf{_}:
          +dn = T.us_down(U32.is_eq(U32.and(rem, 1), 0), T.USEmpty{}, T.USEmpty{})
          +sub = T.us_dsub(dn)
          +z = T.us_dz(dn)
          us_add_step(p, sub, k, U32.shr(rem), z, zs,
            us_add_unzip(p, sub, k, U32.shr(rem), Con{z, zs}),
            us_add_unzip(p, sub, k, U32.shr(rem), Con{z, Nil{}}))

def us_leaf_add_has(+k: U32, +xs: List<&2, U32>, has: Bool, ehas: {has == S.u32_list_has(xs, k) : Bool}) -> {S.u32_list_has(T.us_leaf_add(has, k, xs), k) == True{} : Bool}:
  match has:
    case True{}:
      Equal.sym(Bool, True{}, S.u32_list_has(xs, k), ehas)
    case False{}:
      u32_list_has_head(k, xs)

def us_has_add_node(+p: Nat, +l: T.U32Set, +r: T.U32Set, +k: U32, +rem: U32, bit: Bool, ebit: {bit == U32.is_eq(U32.and(rem, 1), 0) : Bool}, ih_l: {T.us_has_go(p, T.us_add_go(p, l, k, U32.shr(rem), Nil{}), k, U32.shr(rem)) == True{} : Bool}, ih_r: {T.us_has_go(p, T.us_add_go(p, r, k, U32.shr(rem), Nil{}), k, U32.shr(rem)) == True{} : Bool}) -> {T.us_has_go(1n+p, T.us_add_go(p, T.us_dsub(T.us_down(bit, l, r)), k, U32.shr(rem), Con{T.us_dz(T.us_down(bit, l, r)), Nil{}}), k, rem) == True{} : Bool}:
  match bit:
    case True{}:
      un = us_add_unzip(p, l, k, U32.shr(rem), Con{T.UZL{r}, Nil{}})
      %Equal.sym(T.U32Set, T.us_add_go(p, l, k, U32.shr(rem), Con{T.UZL{r}, Nil{}}), T.USNode{T.us_add_go(p, l, k, U32.shr(rem), Nil{}), r}, un) : {T.us_has_go(1n+p, _, k, rem) == True{} : Bool}
      %ebit : {T.us_has_go(p, T.us_pick(_, T.us_add_go(p, l, k, U32.shr(rem), Nil{}), r), k, U32.shr(rem)) == True{} : Bool}
      ih_l
    case False{}:
      un = us_add_unzip(p, r, k, U32.shr(rem), Con{T.UZR{l}, Nil{}})
      %Equal.sym(T.U32Set, T.us_add_go(p, r, k, U32.shr(rem), Con{T.UZR{l}, Nil{}}), T.USNode{l, T.us_add_go(p, r, k, U32.shr(rem), Nil{})}, un) : {T.us_has_go(1n+p, _, k, rem) == True{} : Bool}
      %ebit : {T.us_has_go(p, T.us_pick(_, l, T.us_add_go(p, r, k, U32.shr(rem), Nil{})), k, U32.shr(rem)) == True{} : Bool}
      ih_r

def us_has_add_go(d: Nat, s: T.U32Set, +k: U32, +rem: U32) -> {T.us_has_go(d, T.us_add_go(d, s, k, rem, Nil{}), k, rem) == True{} : Bool}:
  match d:
    case 0n:
      match s:
        case T.USLeaf{+xs}:
          us_leaf_add_has(k, xs, S.u32_list_has(xs, k), {==})
        case T.USEmpty{}:
          u32_list_has_head(k, Nil{})
        case T.USNode{_, _}:
          u32_list_has_head(k, Nil{})
    case 1n++p:
      match s:
        case T.USNode{+l, +r}:
          us_has_add_node(p, l, r, k, rem, U32.is_eq(U32.and(rem, 1), 0), {==}, us_has_add_go(p, l, k, U32.shr(rem)), us_has_add_go(p, r, k, U32.shr(rem)))
        case T.USEmpty{}:
          +ih = us_has_add_go(p, T.USEmpty{}, k, U32.shr(rem))
          us_has_add_node(p, T.USEmpty{}, T.USEmpty{}, k, rem, U32.is_eq(U32.and(rem, 1), 0), {==}, ih, ih)
        case T.USLeaf{_}:
          +ih = us_has_add_go(p, T.USEmpty{}, k, U32.shr(rem))
          us_has_add_node(p, T.USEmpty{}, T.USEmpty{}, k, rem, U32.is_eq(U32.and(rem, 1), 0), {==}, ih, ih)

def Laws.us_has_after_add(s, k):
  us_has_add_go(12n, s, k, k)

# ---- 3. SCT Call-Matrix & Lexicographic Algebra ----

def Laws.rel_comp_laws(a, b, c):
  match a:
    case T.REq{}:
      ({==}, {==}, {==}, {==}, {==})
    case T.RLt{}:
      ({==}, {==}, {==}, {==}, {==})

def Laws.rel_join_laws(a, b, c):
  match a b:
    case T.REq{} T.REq{}:
      ({==}, {==}, {==})
    case T.REq{} T.RLt{}:
      ({==}, {==}, {==})
    case T.RLt{} T.REq{}:
      ({==}, {==}, {==})
    case T.RLt{} T.RLt{}:
      ({==}, {==}, {==})

def Laws.ord_then_laws(a, b, c):
  match a:
    case T.OLt{}:
      ({==}, {==}, {==})
    case T.OEq{}:
      ({==}, {==}, {==})
    case T.OGt{}:
      ({==}, {==}, {==})

def rel_eq_refl(r: T.Rel) -> {T.rel_eq(r, r) == True{} : Bool}:
  match r:
    case T.REq{}:
      {==}
    case T.RLt{}:
      {==}

def rel_eq_sym(a: T.Rel, b: T.Rel) -> {T.rel_eq(a, b) == T.rel_eq(b, a) : Bool}:
  match a b:
    case T.REq{} T.REq{}:
      {==}
    case T.REq{} T.RLt{}:
      {==}
    case T.RLt{} T.REq{}:
      {==}
    case T.RLt{} T.RLt{}:
      {==}

def arc_eq_refl(a: T.Arc) -> {T.arc_eq(a, a) == True{} : Bool}:
  match a:
    case T.Arc{+s, r, +d}:
      bool_and_both(U32.is_eq(s, s), Bool.and(T.rel_eq(r, r), U32.is_eq(d, d)),
        u32_eq_refl(s),
        bool_and_both(T.rel_eq(r, r), U32.is_eq(d, d), rel_eq_refl(r), u32_eq_refl(d)))

def arc_eq_sym(a: T.Arc, b: T.Arc) -> {T.arc_eq(a, b) == T.arc_eq(b, a) : Bool}:
  match a b:
    case T.Arc{+s1, r1, +d1} T.Arc{+s2, r2, +d2}:
      bool_and_cong(U32.is_eq(s1, s2), U32.is_eq(s2, s1),
        Bool.and(T.rel_eq(r1, r2), U32.is_eq(d1, d2)),
        Bool.and(T.rel_eq(r2, r1), U32.is_eq(d2, d1)),
        u32_eq_sym(s1, s2),
        bool_and_cong(T.rel_eq(r1, r2), T.rel_eq(r2, r1), U32.is_eq(d1, d2), U32.is_eq(d2, d1),
          rel_eq_sym(r1, r2), u32_eq_sym(d1, d2)))

def arcs_eq_refl(xs: List<&2, T.Arc>) -> {T.arcs_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      bool_and_both(T.arc_eq(a, a), T.arcs_eq(rest, rest), arc_eq_refl(a), arcs_eq_refl(rest))

def arcs_eq_sym(xs: List<&2, T.Arc>, ys: List<&2, T.Arc>) -> {T.arcs_eq(xs, ys) == T.arcs_eq(ys, xs) : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+a, rs} Con{+b, qs}:
      bool_and_cong(T.arc_eq(a, b), T.arc_eq(b, a), T.arcs_eq(rs, qs), T.arcs_eq(qs, rs),
        arc_eq_sym(a, b), arcs_eq_sym(rs, qs))

def edge_eq_refl(e: T.Edge) -> {T.edge_eq(e, e) == True{} : Bool}:
  match e:
    case T.Edge{+s, +d, +a}:
      bool_and_both(U32.is_eq(s, s), Bool.and(U32.is_eq(d, d), T.arcs_eq(a, a)),
        u32_eq_refl(s),
        bool_and_both(U32.is_eq(d, d), T.arcs_eq(a, a), u32_eq_refl(d), arcs_eq_refl(a)))

def edge_eq_sym(e1: T.Edge, e2: T.Edge) -> {T.edge_eq(e1, e2) == T.edge_eq(e2, e1) : Bool}:
  match e1 e2:
    case T.Edge{+s1, +d1, +a1} T.Edge{+s2, +d2, +a2}:
      bool_and_cong(U32.is_eq(s1, s2), U32.is_eq(s2, s1),
        Bool.and(U32.is_eq(d1, d2), T.arcs_eq(a1, a2)),
        Bool.and(U32.is_eq(d2, d1), T.arcs_eq(a2, a1)),
        u32_eq_sym(s1, s2),
        bool_and_cong(U32.is_eq(d1, d2), U32.is_eq(d2, d1), T.arcs_eq(a1, a2), T.arcs_eq(a2, a1),
          u32_eq_sym(d1, d2), arcs_eq_sym(a1, a2)))

def Laws.edge_eq_refl_sym(e1, e2):
  (edge_eq_refl(e1), edge_eq_sym(e1, e2))

def Laws.edge_comp_endpoints(s1, mid, d2, a1, a2):
  %Equal.sym(Bool, U32.is_eq(mid, mid), True{}, u32_eq_refl(mid)) : {T.edge_comp_if(_, s1, d2, a1, a2) == Some{T.Edge{s1, d2, T.norm_arcs(T.comp_arcs(a1, a2))}} : Maybe<&2, T.Edge>}
  {==}

def Laws.edge_is_idem_self_loop(s, d, arcs, h):
  eq_sd = bool_and_l(U32.is_eq(s, d), T.maybe_edge_eq(T.edge_comp(T.Edge{s, d, arcs}, T.Edge{s, d, arcs}), T.Edge{s, d, arcs}), h)
  u32_eq_sound(s, d, eq_sd)

def Laws.all_idem_safe_sound(e, rest, h_safe, h_idem):
  h_head = bool_and_l(Bool.or(Bool.not(T.edge_is_idem(e)), T.edge_has_strict_loop(e)), T.all_idem_safe(rest), h_safe)
  %h_idem : {Bool.or(Bool.not(_), T.edge_has_strict_loop(e)) == True{} : Bool}
  h_head

# ---- 4. Deterministic Parallel Merge & Checker Algebra ----

def Laws.par_merge_units(a):
  match a:
    case C.POk{}:
      ({==}, {==})
    case C.PErr{_, _}:
      ({==}, {==})

def par_merge_assoc_errs(+ia: U32, -ra: C.ChkRes, +ib: U32, -rb: C.ChkRes, +ic: U32, -rc: C.ChkRes, ab: Bool, bc: Bool, +eab: {ab == U32.is_lt(ia, ib) : Bool}, +ebc: {bc == U32.is_lt(ib, ic) : Bool}) -> {C.par_merge(C.pick_par(ab, C.PErr{ia, ra}, C.PErr{ib, rb}), C.PErr{ic, rc}) == C.par_merge(C.PErr{ia, ra}, C.pick_par(bc, C.PErr{ib, rb}, C.PErr{ic, rc})) : C.ParRes}:
  match ab bc:
    case True{} True{}:
      lt_ac = u32_lt_trans(ia, ib, ic, Equal.sym(Bool, True{}, U32.is_lt(ia, ib), eab), Equal.sym(Bool, True{}, U32.is_lt(ib, ic), ebc))
      %Equal.sym(Bool, U32.is_lt(ia, ic), True{}, lt_ac) : {C.pick_par(_, C.PErr{ia, ra}, C.PErr{ic, rc}) == C.pick_par(U32.is_lt(ia, ib), C.PErr{ia, ra}, C.PErr{ib, rb}) : C.ParRes}
      %eab : {C.PErr{ia, ra} == C.pick_par(_, C.PErr{ia, ra}, C.PErr{ib, rb}) : C.ParRes}
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      %ebc : {C.pick_par(_, C.PErr{ib, rb}, C.PErr{ic, rc}) == C.pick_par(U32.is_lt(ia, ib), C.PErr{ia, ra}, C.PErr{ib, rb}) : C.ParRes}
      %eab : {C.PErr{ib, rb} == C.pick_par(_, C.PErr{ia, ra}, C.PErr{ib, rb}) : C.ParRes}
      {==}
    case False{} False{}:
      ge_ac = u32_ge_trans(ia, ib, ic, Equal.sym(Bool, False{}, U32.is_lt(ia, ib), eab), Equal.sym(Bool, False{}, U32.is_lt(ib, ic), ebc))
      %ebc : {C.pick_par(_, C.PErr{ib, rb}, C.PErr{ic, rc}) == C.pick_par(U32.is_lt(ia, ic), C.PErr{ia, ra}, C.PErr{ic, rc}) : C.ParRes}
      %Equal.sym(Bool, U32.is_lt(ia, ic), False{}, ge_ac) : {C.PErr{ic, rc} == C.pick_par(_, C.PErr{ia, ra}, C.PErr{ic, rc}) : C.ParRes}
      {==}

def par_merge_ok_r(a: C.ParRes) -> {C.par_merge(a, C.POk{}) == a : C.ParRes}:
  match a:
    case C.POk{}:
      {==}
    case C.PErr{_, _}:
      {==}

def Laws.par_merge_assoc(a, b, c):
  match a b c:
    case C.POk{} _ _:
      {==}
    case C.PErr{_, _} C.POk{} _:
      {==}
    case C.PErr{+ia, ra} C.PErr{+ib, rb} C.POk{}:
      par_merge_ok_r(C.pick_par(U32.is_lt(ia, ib), C.PErr{ia, ra}, C.PErr{ib, rb}))
    case C.PErr{+ia, ra} C.PErr{+ib, rb} C.PErr{+ic, rc}:
      par_merge_assoc_errs(ia, ra, ib, rb, ic, rc, U32.is_lt(ia, ib), U32.is_lt(ib, ic), {==}, {==})

def Laws.par_merge_min_err(ia, ib, ra, rb, h):
  p1 : {C.pick_par(U32.is_lt(ia, ib), C.PErr{ia, ra}, C.PErr{ib, rb}) == C.PErr{ia, ra} : C.ParRes} =
    Equal.cong(Bool, C.ParRes, b => C.pick_par(b, C.PErr{ia, ra}, C.PErr{ib, rb}), U32.is_lt(ia, ib), True{}, h)
  p2 : {C.pick_par(U32.is_lt(ib, ia), C.PErr{ib, rb}, C.PErr{ia, ra}) == C.PErr{ia, ra} : C.ParRes} =
    Equal.cong(Bool, C.ParRes, b => C.pick_par(b, C.PErr{ib, rb}, C.PErr{ia, ra}), U32.is_lt(ib, ia), False{}, u32_lt_asym(ia, ib, h))
  (p1, p2)
