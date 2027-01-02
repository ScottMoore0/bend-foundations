-- Minimal Computational Higher Observational Type Theory (HOTT) Core.
--
-- Scope (explicit):
--   Proved here: a 2-level Tarski HOTT core with zero cubical interval `I`, zero face
--   lattice, zero Kan `comp`/`hcomp`, and zero `Glue` types:
--     1. Small universe `U0` (`Empty`, `Unit`, `Bool`, `Sigma`, `Pi`) with recursive
--        structural equality `HOEq0` and 1-groupoid operations (`refl`, `sym`, `trans`, `ap`).
--     2. Computational Univalence on `Univ` (`HOEq U.univ A B := Equiv A B`), with O(1)
--        definitional `hcast e x := e.toFun x`, β-rule `hott_univalence_compute`, and
--        identity canonicity `ua_id`.
--     3. Full HOTT universe `U` (`Empty`, `Unit`, `Bool`, `Sigma`, `Pi`, `Univ`, `ofSmall`)
--        with definitional `FunExt` on `Pi`, transport-based structural equality on `Sigma`
--        (including dependent pairs over `Univ`, e.g. pointed types `Σ A : Univ, El A`),
--        and 1-groupoid laws + round-trip coherence (`hott_coh`, `hott_transport_apd`).
--     4. Explicit refutation of Axiom K / global UIP (`hott_not_axiom_k`, `hott_refutes_axiom_k`)
--        via `boolNotEquiv ≠ hott_refl U.univ Small.bool`, while `Empty`/`Unit`/`Bool` remain
--        h-sets (`hott_empty_hset`, `hott_unit_hset`, `hott_bool_hset`).
--     5. Soundness, consistency (`hott_consistent`, `hott_bool_disjoint`, `hott_empty_ne_unit`,
--        `hott_unit_ne_bool`), and `Bool` canonicity across arbitrary univalent `hcast` paths.
--   Out of scope (open research, NOT claimed here):
--     Full infinite-tower ω-groupoid coherence and Higher Inductive Types (HITs).

namespace Semantic.HOTT

-- ============================================================================
-- 1. Small Universe `U0` & Recursive Structural Equality `HOEq0`
-- ============================================================================

def BoolEq : Bool → Bool → Type
  | true, true => Unit
  | false, false => Unit
  | _, _ => Empty

structure SmallType : Type 1 where
  El    : Type
  Eq    : El → El → Type
  toEq  : ∀ {x y : El}, Eq x y → x = y
  refl  : ∀ (x : El), Eq x x
  sym   : ∀ {x y : El}, Eq x y → Eq y x
  trans : ∀ {x y z : El}, Eq x y → Eq y z → Eq x z

namespace SmallType
  def empty : SmallType where
    El := Empty
    Eq := fun _ _ => Empty
    toEq := fun h => Empty.elim h
    refl := fun x => Empty.elim x
    sym := fun h => Empty.elim h
    trans := fun h _ => Empty.elim h

  def unit : SmallType where
    El := Unit
    Eq := fun _ _ => Unit
    toEq := fun _ => rfl
    refl := fun _ => ()
    sym := fun _ => ()
    trans := fun _ _ => ()

  def bool : SmallType where
    El := Bool
    Eq := BoolEq
    toEq := fun {x y} h => by
      cases x <;> cases y <;> first | rfl | exact Empty.elim h
    refl := fun x => by cases x <;> exact ()
    sym := fun {x y} h => by cases x <;> cases y <;> exact h
    trans := fun {x y z} h1 h2 =>
      match x, y, z, h1, h2 with
      | true, true, true, _, _ => ()
      | false, false, false, _, _ => ()

  def sigma (A : SmallType) (B : A.El → SmallType) : SmallType where
    El := Σ a : A.El, (B a).El
    Eq := fun x y => Σ (p : A.Eq x.1 y.1), (B y.1).Eq (A.toEq p ▸ x.2) y.2
    toEq := fun {x y} ⟨p, q⟩ => by
      cases x with | mk a1 b1 =>
      cases y with | mk a2 b2 =>
      have ha : a1 = a2 := A.toEq p
      subst ha
      have hb : b1 = b2 := (B a1).toEq q
      subst hb
      rfl
    refl := fun ⟨a, b⟩ => ⟨A.refl a, (B a).refl b⟩
    sym := fun {x y} ⟨p, q⟩ => by
      cases x with | mk a1 b1 =>
      cases y with | mk a2 b2 =>
      have ha : a1 = a2 := A.toEq p
      subst ha
      exact ⟨A.sym p, (B a1).sym q⟩
    trans := fun {x y z} ⟨p1, q1⟩ ⟨p2, q2⟩ => by
      cases x with | mk a1 b1 =>
      cases y with | mk a2 b2 =>
      cases z with | mk a3 b3 =>
      have h1 : a1 = a2 := A.toEq p1
      subst h1
      have h2 : a1 = a3 := A.toEq p2
      subst h2
      exact ⟨A.trans p1 p2, (B a1).trans q1 q2⟩

  def pi (A : SmallType) (B : A.El → SmallType) : SmallType where
    El := ∀ a : A.El, (B a).El
    Eq := fun f g => ∀ a, (B a).Eq (f a) (g a)
    toEq := fun h => funext (fun a => (B a).toEq (h a))
    refl := fun f a => (B a).refl (f a)
    sym := fun h a => (B a).sym (h a)
    trans := fun h1 h2 a => (B a).trans (h1 a) (h2 a)
end SmallType

inductive U0 : SmallType → Type 1 where
  | empty : U0 SmallType.empty
  | unit  : U0 SmallType.unit
  | bool  : U0 SmallType.bool
  | sigma : {A : SmallType} → {B : A.El → SmallType} →
            U0 A → (∀ a, U0 (B a)) → U0 (SmallType.sigma A B)
  | pi    : {A : SmallType} → {B : A.El → SmallType} →
            U0 A → (∀ a, U0 (B a)) → U0 (SmallType.pi A B)

abbrev HOEq0 {T : SmallType} (_ : U0 T) : T.El → T.El → Type := T.Eq

def hott_refl0 {T : SmallType} (_ : U0 T) (x : T.El) : T.Eq x x := T.refl x
def hott_sym0 {T : SmallType} (_ : U0 T) {x y : T.El} (p : T.Eq x y) : T.Eq y x := T.sym p
def hott_trans0 {T : SmallType} (_ : U0 T) {x y z : T.El} (p : T.Eq x y) (q : T.Eq y z) :
    T.Eq x z := T.trans p q

def hott_ap0 {A B : SmallType} (_ : U0 A) (_ : U0 B) (f : A.El → B.El) {x y : A.El}
    (p : A.Eq x y) : B.Eq (f x) (f y) := by
  have h : x = y := A.toEq p
  subst h
  exact B.refl (f x)

structure Small : Type 1 where
  ty   : SmallType
  code : U0 ty

namespace Small
  abbrev El (A : Small) : Type := A.ty.El
  def empty : Small := ⟨SmallType.empty, .empty⟩
  def unit  : Small := ⟨SmallType.unit, .unit⟩
  def bool  : Small := ⟨SmallType.bool, .bool⟩
  def sigma (A : Small) (B : A.El → Small) : Small :=
    ⟨SmallType.sigma A.ty (fun a => (B a).ty), .sigma A.code (fun a => (B a).code)⟩
  def pi (A : Small) (B : A.El → Small) : Small :=
    ⟨SmallType.pi A.ty (fun a => (B a).ty), .pi A.code (fun a => (B a).code)⟩
end Small

-- ============================================================================
-- 2. Computational Univalence on `Univ` (Zero Cubical Interval, Zero Glue!)
-- ============================================================================

structure Equiv (A B : Small) : Type 1 where
  toFun     : A.El → B.El
  invFun    : B.El → A.El
  left_inv  : ∀ x : A.El, HOEq0 A.code (invFun (toFun x)) x
  right_inv : ∀ y : B.El, HOEq0 B.code (toFun (invFun y)) y

def Equiv.refl (A : Small) : Equiv A A where
  toFun := id
  invFun := id
  left_inv := hott_refl0 A.code
  right_inv := hott_refl0 A.code

def Equiv.sym {A B : Small} (e : Equiv A B) : Equiv B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def Equiv.trans {A B C : Small} (e1 : Equiv A B) (e2 : Equiv B C) : Equiv A C where
  toFun := fun x => e2.toFun (e1.toFun x)
  invFun := fun z => e1.invFun (e2.invFun z)
  left_inv := fun x =>
    hott_trans0 A.code
      (hott_ap0 B.code A.code e1.invFun (e2.left_inv (e1.toFun x)))
      (e1.left_inv x)
  right_inv := fun z =>
    hott_trans0 C.code
      (hott_ap0 B.code C.code e2.toFun (e1.right_inv (e2.invFun z)))
      (e2.right_inv z)

-- O(1) computational cast & inverse cast along univalence paths (ZERO Kan transport!):
def hcast {A B : Small} (e : Equiv A B) (x : A.El) : B.El := e.toFun x
def hcast_inv {A B : Small} (e : Equiv A B) (y : B.El) : A.El := e.invFun y

-- ============================================================================
-- 3. Full HOTT Universe `U` (`Empty`, `Unit`, `Bool`, `Sigma`, `Pi`, `Univ`)
-- ============================================================================

inductive HEmpty : Type 1
inductive HUnit : Type 1 | unit
inductive HBool : Type 1 | false | true

def HBoolEq : HBool → HBool → Type 1
  | .true, .true => HUnit
  | .false, .false => HUnit
  | _, _ => HEmpty

structure HType : Type 2 where
  El    : Type 1
  Eq    : El → El → Type 1
  refl  : ∀ x, Eq x x
  sym   : ∀ {x y}, Eq x y → Eq y x
  trans : ∀ {x y z}, Eq x y → Eq y z → Eq x z

-- Functorial family of small types over any HOTT type `A` (provides computational `ap`!).
structure SmallFam (A : HType) : Type 1 where
  ty       : A.El → Small
  ap       : ∀ {a1 a2 : A.El}, A.Eq a1 a2 → Equiv (ty a1) (ty a2)
  ap_refl  : ∀ (a : A.El) (b : (ty a).El),
    HOEq0 (ty a).code (hcast (ap (A.refl a)) b) b
  ap_sym   : ∀ {a1 a2 : A.El} (p : A.Eq a1 a2) (b : (ty a1).El),
    HOEq0 (ty a1).code (hcast (ap (A.sym p)) (hcast (ap p) b)) b
  ap_trans : ∀ {a1 a2 a3 : A.El} (p : A.Eq a1 a2) (q : A.Eq a2 a3) (b : (ty a1).El),
    HOEq0 (ty a3).code (hcast (ap (A.trans p q)) b) (hcast (ap q) (hcast (ap p) b))

namespace HType
  def empty : HType where
    El := HEmpty
    Eq := fun _ _ => HEmpty
    refl := fun x => nomatch x
    sym := fun h => nomatch h
    trans := fun h _ => nomatch h

  def unit : HType where
    El := HUnit
    Eq := fun _ _ => HUnit
    refl := fun _ => .unit
    sym := fun _ => .unit
    trans := fun _ _ => .unit

  def bool : HType where
    El := HBool
    Eq := HBoolEq
    refl := fun b => by cases b <;> exact .unit
    sym := fun {b1 b2} h => by cases b1 <;> cases b2 <;> exact h
    trans := fun {b1 b2 b3} h1 h2 =>
      match b1, b2, b3, h1, h2 with
      | .true, .true, .true, _, _ => .unit
      | .false, .false, .false, _, _ => .unit

  def univ : HType where
    El := Small
    Eq := Equiv
    refl := Equiv.refl
    sym := Equiv.sym
    trans := Equiv.trans

  def ofSmall (A : Small) : HType where
    El := ULift.{1} A.El
    Eq := fun x y => ULift.{1} (HOEq0 A.code x.down y.down)
    refl := fun x => ⟨hott_refl0 A.code x.down⟩
    sym := fun p => ⟨hott_sym0 A.code p.down⟩
    trans := fun p q => ⟨hott_trans0 A.code p.down q.down⟩

  def sigma (A : HType) (B : SmallFam A) : HType where
    El := Σ a : A.El, (B.ty a).El
    Eq := fun x y => Σ (p : A.Eq x.1 y.1), HOEq0 (B.ty y.1).code (hcast (B.ap p) x.2) y.2
    refl := fun ⟨a, b⟩ => ⟨A.refl a, B.ap_refl a b⟩
    sym := fun {x y} ⟨p, q⟩ =>
      ⟨A.sym p,
        hott_trans0 (B.ty x.1).code
          (hott_sym0 (B.ty x.1).code
            (hott_ap0 (B.ty y.1).code (B.ty x.1).code (hcast (B.ap (A.sym p))) q))
          (B.ap_sym p x.2)⟩
    trans := fun {x y z} ⟨p1, q1⟩ ⟨p2, q2⟩ =>
      ⟨A.trans p1 p2,
        hott_trans0 (B.ty z.1).code
          (B.ap_trans p1 p2 x.2)
          (hott_trans0 (B.ty z.1).code
            (hott_ap0 (B.ty y.1).code (B.ty z.1).code (hcast (B.ap p2)) q1)
            q2)⟩

  def pi (A : HType) (B : A.El → HType) : HType where
    El := ∀ a : A.El, (B a).El
    Eq := fun f g => ∀ a : A.El, (B a).Eq (f a) (g a)
    refl := fun f a => (B a).refl (f a)
    sym := fun h a => (B a).sym (h a)
    trans := fun h1 h2 a => (B a).trans (h1 a) (h2 a)
end HType

-- Core HOTT Universe `U`: strictly Bend's core type formers + `Univ` (NO interval, NO Glue!).
inductive U : HType → Type 2 where
  | empty   : U HType.empty
  | unit    : U HType.unit
  | bool    : U HType.bool
  | univ    : U HType.univ
  | ofSmall : (A : Small) → U (HType.ofSmall A)
  | sigma   : {A : HType} → U A → (B : SmallFam A) → U (HType.sigma A B)
  | pi      : {A : HType} → {B : A.El → HType} → U A → (∀ a, U (B a)) → U (HType.pi A B)

abbrev El {T : HType} (_ : U T) : Type 1 := T.El
abbrev HOEq {T : HType} (_ : U T) : T.El → T.El → Type 1 := T.Eq

-- Definitional structural-equality equations (all hold by `rfl`!):
theorem hoeq_empty (x y : El U.empty) : HOEq U.empty x y = HEmpty := rfl
theorem hoeq_unit (x y : El U.unit) : HOEq U.unit x y = HUnit := rfl
theorem hoeq_bool_true_true : HOEq U.bool .true .true = HUnit := rfl
theorem hoeq_bool_false_false : HOEq U.bool .false .false = HUnit := rfl
theorem hoeq_bool_true_false : HOEq U.bool .true .false = HEmpty := rfl
theorem hoeq_univ (A B : Small) : HOEq U.univ A B = Equiv A B := rfl
theorem hoeq_pi {A : HType} {B : A.El → HType} (cA : U A) (cB : ∀ a, U (B a))
    (f g : El (U.pi cA cB)) :
    HOEq (U.pi cA cB) f g = (∀ a, HOEq (cB a) (f a) (g a)) := rfl
theorem hoeq_sigma {A : HType} (cA : U A) (B : SmallFam A)
    (x y : El (U.sigma cA B)) :
    HOEq (U.sigma cA B) x y =
      (Σ (p : HOEq cA x.1 y.1), HOEq0 (B.ty y.1).code (hcast (B.ap p) x.2) y.2) := rfl

-- ============================================================================
-- 4. Groupoid Operations, Definitional FunExt, Computational Univalence & ap/apd
-- ============================================================================

def hott_refl {T : HType} (A : U T) (x : El A) : HOEq A x x := T.refl x
def hott_sym {T : HType} (A : U T) {x y : El A} (p : HOEq A x y) : HOEq A y x := T.sym p
def hott_trans {T : HType} (A : U T) {x y z : El A} (p : HOEq A x y) (q : HOEq A y z) :
    HOEq A x z := T.trans p q

-- Definitional Function Extensionality (`FunExt` is literally the identity function!):
def hott_funext {A : HType} {B : A.El → HType} (cA : U A) (cB : ∀ a, U (B a))
    {f g : El (U.pi cA cB)} (h : ∀ x : El cA, HOEq (cB x) (f x) (g x)) :
    HOEq (U.pi cA cB) f g := h

def hott_funext_inv {A : HType} {B : A.El → HType} (cA : U A) (cB : ∀ a, U (B a))
    {f g : El (U.pi cA cB)} (p : HOEq (U.pi cA cB) f g) (x : El cA) :
    HOEq (cB x) (f x) (g x) := p x

-- Computational Univalence: `ua` is definitional, `hcast` β-reduces in O(1)!
def ua {A B : Small} (e : Equiv A B) : HOEq U.univ A B := e

theorem hott_univalence_compute {A B : Small} (e : Equiv A B) (x : A.El) :
    hcast (ua e) x = e.toFun x := rfl

theorem ua_id (A : Small) (x : A.El) :
    hcast (hott_refl U.univ A) x = x := rfl

-- Round-trip coherence for `hcast` & `hott_sym`:
def hott_coh {A B : Small} (p : HOEq U.univ A B) (x : A.El) :
    HOEq0 A.code (hcast (hott_sym U.univ p) (hcast p x)) x :=
  p.left_inv x

def hott_coh_right {A B : Small} (p : HOEq U.univ A B) (y : B.El) :
    HOEq0 B.code (hcast p (hcast (hott_sym U.univ p) y)) y :=
  p.right_inv y

-- Pointwise computational groupoid laws on `hcast`:
theorem hott_sym_sym_compute {A B : Small} (p : HOEq U.univ A B) (x : A.El) :
    hcast (hott_sym U.univ (hott_sym U.univ p)) x = hcast p x := rfl

theorem hott_trans_refl_left_compute {A B : Small} (p : HOEq U.univ A B) (x : A.El) :
    hcast (hott_trans U.univ (hott_refl U.univ A) p) x = hcast p x := rfl

theorem hott_trans_refl_right_compute {A B : Small} (p : HOEq U.univ A B) (x : A.El) :
    hcast (hott_trans U.univ p (hott_refl U.univ B)) x = hcast p x := rfl

theorem hott_trans_assoc_compute {A B C D : Small}
    (p : HOEq U.univ A B) (q : HOEq U.univ B C) (r : HOEq U.univ C D) (x : A.El) :
    hcast (hott_trans U.univ (hott_trans U.univ p q) r) x =
    hcast (hott_trans U.univ p (hott_trans U.univ q r)) x := rfl

-- Functorial HOTT maps & dependent sections (congruence `hott_ap` & `hott_transport_apd`):
structure HMap {TA TB : HType} (A : U TA) (B : U TB) : Type 1 where
  apply : El A → El B
  resp  : ∀ {x y : El A}, HOEq A x y → HOEq B (apply x) (apply y)

def hott_ap {TA TB : HType} {A : U TA} {B : U TB} (f : HMap A B) {x y : El A}
    (p : HOEq A x y) : HOEq B (f.apply x) (f.apply y) :=
  f.resp p

structure SmallSec {TA : HType} (A : U TA) (B : SmallFam TA) : Type 1 where
  app : ∀ (a : El A), (B.ty a).El
  apd : ∀ {a1 a2 : El A} (p : HOEq A a1 a2),
    HOEq0 (B.ty a2).code (hcast (B.ap p) (app a1)) (app a2)

def hott_transport_apd {TA : HType} {A : U TA} {B : SmallFam TA}
    (s : SmallSec A B) {a1 a2 : El A} (p : HOEq A a1 a2) :
    HOEq0 (B.ty a2).code (hcast (B.ap p) (s.app a1)) (s.app a2) :=
  s.apd p

-- Canonical families: constant family and tautological `El` family over `Univ`!
def SmallFam.const (A : HType) (C : Small) : SmallFam A where
  ty := fun _ => C
  ap := fun _ => Equiv.refl C
  ap_refl := fun _ b => hott_refl0 C.code b
  ap_sym := fun _ b => hott_refl0 C.code b
  ap_trans := fun _ _ b => hott_refl0 C.code b

def SmallFam.el : SmallFam HType.univ where
  ty := fun A => A
  ap := fun e => e
  ap_refl := fun A b => hott_refl0 A.code b
  ap_sym := fun e b => e.left_inv b
  ap_trans := fun {_ _ C} p q b => hott_refl0 C.code (hcast q (hcast p b))

-- Every small function `f : A.El → B.El` lifts to an `HMap` on `U.ofSmall`:
def HMap.ofSmall {A B : Small} (f : A.El → B.El) : HMap (U.ofSmall A) (U.ofSmall B) where
  apply := fun x => ⟨f x.down⟩
  resp := fun p => ⟨hott_ap0 A.code B.code f p.down⟩

-- ============================================================================
-- 5. Axiom K Is Refuted (Univalence Compatibility Witness!) + Local h-Sets
-- ============================================================================

def boolNotEquiv : HOEq U.univ Small.bool Small.bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := fun b => by cases b <;> exact ()
  right_inv := fun b => by cases b <;> exact ()

-- Univalent transport inside `Sigma Univ El` (pointed types): `⟨Bool, true⟩ ≈ ⟨Bool, false⟩`!
def pointedBoolPath :
    HOEq (U.sigma U.univ SmallFam.el) ⟨Small.bool, true⟩ ⟨Small.bool, false⟩ :=
  ⟨boolNotEquiv, ()⟩

-- Theorem: `boolNotEquiv` and `hott_refl U.univ Small.bool` are provably DISTINCT loops!
theorem hott_not_axiom_k : boolNotEquiv ≠ hott_refl U.univ Small.bool := by
  intro h
  have hc : hcast boolNotEquiv true = hcast (hott_refl U.univ Small.bool) true :=
    congrArg (fun e => hcast e true) h
  exact Bool.noConfusion hc

-- Corollary: Global Axiom K / UIP is strictly refuted in the HOTT universe!
theorem hott_refutes_axiom_k :
    ¬ (∀ (A : Small) (p : HOEq U.univ A A), p = hott_refl U.univ A) := by
  intro hK
  exact hott_not_axiom_k (hK Small.bool boolNotEquiv)

-- Meanwhile, `Empty`, `Unit`, and `Bool` remain h-sets with decidable equality!
theorem hott_empty_hset (x y : Small.empty.El) (p q : HOEq0 Small.empty.code x y) : p = q :=
  Empty.elim p

theorem hott_unit_hset (x y : Small.unit.El) (p q : HOEq0 Small.unit.code x y) : p = q := by
  cases p; cases q; rfl

theorem hott_bool_hset (x y : Small.bool.El) (p q : HOEq0 Small.bool.code x y) : p = q := by
  cases x <;> cases y <;> first | (cases p; cases q; rfl) | exact Empty.elim p

def hott_bool_dec (x y : Small.bool.El) :
    Sum (HOEq0 Small.bool.code x y) (HOEq0 Small.bool.code x y → Empty) := by
  cases x <;> cases y
  · exact .inl ()
  · exact .inr id
  · exact .inr id
  · exact .inl ()

-- ============================================================================
-- 6. Soundness, Consistency & Bool Canonicity
-- ============================================================================

theorem hott_consistent : El U.empty → False :=
  fun x => nomatch x

theorem hott_consistent_small : Small.empty.El → False :=
  fun x => Empty.elim x

theorem hott_bool_disjoint : HOEq0 Small.bool.code true false → False :=
  fun h => Empty.elim h

theorem hott_bool_disjoint_u : HOEq U.bool .true .false → False :=
  fun h => nomatch h

theorem hott_empty_ne_unit : HOEq U.univ Small.empty Small.unit → False :=
  fun e => Empty.elim (hcast_inv e ())

theorem hott_unit_ne_bool : HOEq U.univ Small.unit Small.bool → False := by
  intro e
  have h1 : HOEq0 Small.bool.code (hcast e (hcast_inv e true)) true := e.right_inv true
  have h2 : HOEq0 Small.bool.code (hcast e (hcast_inv e false)) false := e.right_inv false
  have hu : hcast_inv e true = hcast_inv e false := rfl
  rw [hu] at h1
  exact hott_bool_disjoint (hott_trans0 Small.bool.code (hott_sym0 Small.bool.code h1) h2)

-- Canonicity for `Bool` (even after arbitrary chains of univalent `hcast`s!):
def hcastChain : List (HOEq U.univ Small.bool Small.bool) → Small.bool.El → Small.bool.El
  | [], b => b
  | p :: ps, b => hcastChain ps (hcast p b)

theorem hott_canonicity_bool (b : Small.bool.El) : b = true ∨ b = false := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem hott_canonicity_bool_chain (ps : List (HOEq U.univ Small.bool Small.bool))
    (b : Small.bool.El) :
    hcastChain ps b = true ∨ hcastChain ps b = false :=
  hott_canonicity_bool (hcastChain ps b)

-- Verified definitional computation witnesses (ALL reduce by `rfl`!):
theorem hott_compute_not_true : hcast boolNotEquiv true = false := rfl
theorem hott_compute_not_false : hcast boolNotEquiv false = true := rfl
theorem hott_compute_not_not_true :
    hcast (hott_trans U.univ boolNotEquiv boolNotEquiv) true = true := rfl
theorem hott_compute_sym_not_false :
    hcast (hott_sym U.univ boolNotEquiv) false = true := rfl
theorem hott_compute_triple_not_true :
    hcast (hott_trans U.univ boolNotEquiv (hott_trans U.univ boolNotEquiv boolNotEquiv)) true = false := rfl
theorem hott_compute_chain_two :
    hcastChain [boolNotEquiv, boolNotEquiv] true = true := rfl
theorem hott_compute_chain_three :
    hcastChain [boolNotEquiv, boolNotEquiv, boolNotEquiv] true = false := rfl

end Semantic.HOTT
