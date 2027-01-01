import BendCore.Eval

open Quan Term

-- Checker
-- =======

def Res.need (ok : Bool) (e : String) : Res Unit :=
  if ok then pure () else throw e

def Ctx.fail (c : Ctx) (x : String) (o : Term) : Res α :=
  let o := Term.show c.length (Ctx.zeta c o)
  throw ("expected: " ++ x ++ "\nobserved: " ++ o)

-- passes when r holds; else fails as out of fuel, or on the mismatch
def Ctx.need (c : Ctx) (r : Bool × Nat) (x : String) (o : Term) : Res Unit :=
  match r with
  | (true, _) => pure ()
  | (_, 0)    => throw "out of fuel"
  | _         => Ctx.fail c x o

def Ctx.fit (ck : Book) (c : Ctx) (U T : Term) : Res Unit :=
  let U := Ctx.zeta c U
  let T := Ctx.zeta c T
  Ctx.need c (Term.rigid Term.fits ck c.isEmpty FUEL U T) (Term.show c.length T) U

mutual

-- Γ[i] = A              Book[k] = T         Γ ⊢ T : *1   Γ ⊢ x : T
-- ----------- var       ----------- ref     ---------------------- ann
-- Γ ⊢ i : A             Γ ⊢ k : T           Γ ⊢ {x : T} : T
--
-- Γ ⊢ A : kindof(q, *1)   Γ, A ⊢ B : *1       Γ ⊢ f : ∀q x:A -> B   Γ ⊢ a : A
-- ------------------------------ all    ---------------------------- app
-- Γ ⊢ ∀q x:A -> B : *1                   Γ ⊢ (f q a) : B[a]
--
-- q : <Q0, Q1, Q2>
-- ------------ typ    ------------ enu    Γ ⊢ T : *1   Γ ⊢ a, b : T
-- Γ ⊢ *(q) : *1       Γ ⊢ <ks> : *2       ------------------------ eql
--                                         Γ ⊢ {a == b : T} : *2
-- Γ ⊢ a, b : <Q0, Q1, Q2>
-- ---------------------------- min
-- Γ ⊢ (a <&> b) : <Q0, Q1, Q2>
def Term.infer (ck : Book) : Nat → Ctx → Term → Res Term
  | 0, _, _ => throw "out of fuel"
  | _ + 1, c, Var i =>
    match c[i]? with
    | some (A, _) => pure (Term.ren (· + (i + 1)) A)
    | none        => throw "unbound variable"
  | _ + 1, _, Ref k =>
    match ck.get k with
    | some d => pure d.T
    | none   => throw ("unknown def: " ++ k)
  | n + 1, c, Ann x T => do
    Term.check ck n c T T1
    Term.check ck n c x T
    pure T
  | n + 1, c, Typ q => do
    Term.check ck n c q (Enu QS)
    pure T1
  | n + 1, c, Min a b => do
    Term.check ck n c a (Enu QS)
    Term.check ck n c b (Enu QS)
    pure (Enu QS)
  | n + 1, c, All q A B => do
    Term.check ck n c A (Term.kindof q T1)
    Term.check ck n ((A, none) :: c) B T1
    pure T1
  | n + 1, c, App q f x => do
    let F ← Term.infer ck n c f
    match Ctx.wnf ck c F with
    | All p A B => do
      Res.need (p == q) "an argument of its binder's quantity"
      Term.check ck n c x A
      pure (Term.inst B (Term.arg x A))
    | F => Ctx.fail c "a function" F
  | _ + 1, _, Enu _ => pure T2
  | n + 1, c, Eql a b T => do
    Term.check ck n c T T1
    Term.check ck n c a T
    Term.check ck n c b T
    pure T2
  | _ + 1, c, t => Ctx.fail c "an annotated term" t

-- Γ ⊢ v : V   V : *2 if q=2   Γ, V := v ⊢ f : T
-- -------------------------------------------- let
-- Γ ⊢ !q x = v; f : T
--
-- T = ∀p x:A -> B   live p = live q   A : *2 if q=2   Γ, A ⊢ f : B
-- ---------------------------------------------------------- lam
-- Γ ⊢ λq x => f : T
--
-- T = *(g)   Γ ⊢ A : kindof(q, *(g))   Γ, A ⊢ B : *(g)
-- ------------------------------------------------- sig
-- Γ ⊢ Σq x:A -> B : T
--
-- T = Σq x:A -> B   Γ ⊢ a : A   Γ ⊢ b : B[a]      T = <ks>   k ∈ ks
-- ------------------------------------ tup     ---------------- lab
-- Γ ⊢ (q a, b) : T                              Γ ⊢ .k : T
--
-- T = ∀q s:(Σr x:A -> B) -> P   live q
-- Γ ⊢ h : ∀fld(r, q) x:A -> ∀q y:B -> P[(r x, y)]
-- ---------------------------------------------- prj
-- Γ ⊢ λ{(,): h} : T
--
-- T = ∀q s:<ks> -> P   live q   k ∈ ks
-- Γ ⊢ h : P[.k]   Γ ⊢ m : ∀q s:<ks - k> -> P
-- ----------------------------------------- mat
-- Γ ⊢ λ{.k: h; m} : T
--
-- T = ∀q s:<> -> P   live q       T = {a == b : A}   a ≡ b
-- ------------------------ efq    ----------------------- rfl
-- Γ ⊢ λ{} : T                     Γ ⊢ {==} : T
--
-- Γ ⊢ e : {a == b : A}   Γ, x : A, h : {a == x : A} ⊢ P : *1
-- P[b, e] ≤ T   Γ ⊢ f : P[a, {==}]
-- ------------------------------------------------------- rwt
-- Γ ⊢ %e : x, h => P; f : T
--
-- Γ ⊢ x : A   Γ ⊢ f : ∀q s:A -> T[x := s]    f's head is a λ or a λ-match
-- -------------------------------------------------------------- elim
-- Γ ⊢ (f q x) : T
--
-- Γ ⊢ x : U   U ≤ T
-- ----------------- any
-- Γ ⊢ x : T
def Term.check (ck : Book) : Nat → Ctx → Term → Term → Res Unit
  | 0, _, _, _ => throw "out of fuel"
  | n + 1, c, Let q v f, T => do
    let V := Ctx.wnf ck c (← Term.infer ck n c v)
    if q == Q2 then
      Term.check ck n c V T2
    Term.check ck n ((V, some v) :: c) f (Term.ren Nat.succ T)
  | n + 1, c, Lam q f, T =>
    match Ctx.wnf ck c T with
    | All p A B => do
      let A := Ctx.wnf ck c A
      Res.need (Quan.live p == Quan.live q) "a λ of its binder's liveness"
      if q == Q2 then
        Term.check ck n c A T2
      Term.check ck n ((A, none) :: c) f B
    | T => Ctx.fail c "a function type" T
  | n + 1, c, Sig q A B, T =>
    match Ctx.wnf ck c T with
    | Typ g => do
      Term.check ck n c A (Term.kindof q (Typ g))
      Term.check ck n ((A, none) :: c) B (Typ (Term.ren Nat.succ g))
    | T => Ctx.fail c "a kind" T
  | n + 1, c, Tup q a b, T =>
    match Ctx.wnf ck c T with
    | Sig p A B => do
      Res.need (p == q) "a field of its Σ's quantity"
      Term.check ck n c a A
      Term.check ck n c b (Term.inst B a)
    | T => Ctx.fail c "a Σ type" T
  | _ + 1, c, Lab k, T =>
    match Ctx.wnf ck c T with
    | Enu ks => Res.need (ks.contains k) ("a label of " ++ Term.show 0 (Enu ks))
    | T      => Ctx.fail c "an enum" T
  | n + 1, c, Prj h, T =>
    match Ctx.wnf ck c T with
    | All q D P =>
      match Ctx.wnf ck c D with
      | Sig r A B => do
        Res.need (Quan.live q) "a live scrutinee"
        let P := Term.sub (Subst.tup r) P
        Term.check ck n c h (All (Quan.fld r q) A (All q B P))
      | D => Ctx.fail c "a Σ type" D
    | T => Ctx.fail c "a function type" T
  | n + 1, c, Mat k h m, T =>
    match Ctx.wnf ck c T with
    | All q D P =>
      match Ctx.wnf ck c D with
      | Enu ks => do
        Res.need (Quan.live q) "a live scrutinee"
        Res.need (ks.contains k) ("a label of " ++ Term.show 0 (Enu ks))
        Term.check ck n c h (Term.inst P (Lab k))
        Term.check ck n c m (All q (Enu (ks.erase k)) P)
      | D => Ctx.fail c "an enum" D
    | T => Ctx.fail c "a function type" T
  | _ + 1, c, Efq, T =>
    match Ctx.wnf ck c T with
    | All q D _ =>
      match Ctx.wnf ck c D with
      | Enu [] => Res.need (Quan.live q) "a live scrutinee"
      | D      => Ctx.fail c "an empty enum" D
    | T => Ctx.fail c "a function type" T
  | _ + 1, c, Rfl, T =>
    match Ctx.wnf ck c T with
    | Eql a b _ => Ctx.need c (Term.rigid Term.conv ck c.isEmpty FUEL a b) (Term.show c.length a) b
    | T => Ctx.fail c "an equation" T
  | n + 1, c, Rwt e P f, T => do
    let E ← Term.infer ck n c e
    match Ctx.wnf ck c E with
    | Eql a b A => do
      let E := Eql (Term.ren Nat.succ a) (Var 0) (Term.ren Nat.succ A)
      Term.check ck n ((E, none) :: (A, none) :: c) P T1
      Ctx.fit ck c (Term.inst (Term.inst P (Term.ren Nat.succ e)) b) T
      Term.check ck n c f (Term.inst (Term.inst P Rfl) a)
    | E => Ctx.fail c "an equation" E
  | n + 1, c, t@(App q f (Var i)), T =>
    if Term.node t then do
      let A ← Term.infer ck n c (Var i)
      let P := Term.ren (Ren.pick i) T
      Term.check ck n c f (All q A P)
    else do
      let U ← Term.infer ck n c t
      Ctx.fit ck c U T
  | n + 1, c, t, T => do
    let U ← Term.infer ck n c t
    Ctx.fit ck c U T

end
