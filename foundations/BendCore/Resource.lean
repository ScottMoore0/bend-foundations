-- Parameterized resource/quantity algebra for BendCore.
-- `Quan` is BendTT's concrete affine/copyable instance (Q0, Q1, Q2).
-- `GradedQuan` provides a QTT + stratified closure-level instance for Bend 3 research.

class ResourceAlgebra (Q : Type) where
  erased   : Q
  affine   : Q
  copyable : Q
  live     : Q → Bool
  lin      : Q → Q
  fld      : Q → Q → Q
  allows   : Q → Nat → Bool
  isCopy   : Q → Bool
  mark     : Q → String

class LawfulResourceAlgebra (Q : Type) [ResourceAlgebra Q] : Prop where
  live_erased   : ResourceAlgebra.live (ResourceAlgebra.erased (Q := Q)) = false
  live_affine   : ResourceAlgebra.live (ResourceAlgebra.affine (Q := Q)) = true
  live_copyable : ResourceAlgebra.live (ResourceAlgebra.copyable (Q := Q)) = true
  lin_idemp     : ∀ q : Q, ResourceAlgebra.lin (ResourceAlgebra.lin q) = ResourceAlgebra.lin q
  lin_live      : ∀ q : Q, ResourceAlgebra.live (ResourceAlgebra.lin q) = ResourceAlgebra.live q
  fld_live      : ∀ r q : Q, ResourceAlgebra.live q = true →
                    ResourceAlgebra.live (ResourceAlgebra.fld r q) = ResourceAlgebra.live r
  allows_live   : ∀ q : Q, ∀ n, ResourceAlgebra.allows q n = true → n ≠ 0 →
                    ResourceAlgebra.live q = true
  allows_copy   : ∀ q : Q, ∀ n, ResourceAlgebra.allows q n = true → 2 ≤ n →
                    ResourceAlgebra.isCopy q = true

inductive Quan where
  | Q0 | Q1 | Q2
  deriving DecidableEq, Repr, Inhabited

def Quan.live : Quan → Bool
  | .Q0 => false
  | _   => true

def Quan.lin : Quan → Quan
  | .Q2 => .Q1
  | q   => q

def Quan.fld : Quan → Quan → Quan
  | .Q0, _ => .Q0
  | .Q1, q => q
  | .Q2, _ => .Q2

def Quan.allows : Quan → Nat → Bool
  | .Q0, n => n == 0
  | .Q1, n => n ≤ 1
  | .Q2, _ => true

def Quan.isCopy : Quan → Bool
  | .Q2 => true
  | _   => false

def Quan.mark : Quan → String
  | .Q0 => "-"
  | .Q1 => ""
  | .Q2 => "+"

instance : ResourceAlgebra Quan where
  erased   := .Q0
  affine   := .Q1
  copyable := .Q2
  live     := Quan.live
  lin      := Quan.lin
  fld      := Quan.fld
  allows   := Quan.allows
  isCopy   := Quan.isCopy
  mark     := Quan.mark

instance : LawfulResourceAlgebra Quan where
  live_erased   := rfl
  live_affine   := rfl
  live_copyable := rfl
  lin_idemp     := by intro q; cases q <;> rfl
  lin_live      := by intro q; cases q <;> rfl
  fld_live      := by intro r q hq; cases r <;> cases q <;> first | rfl | exact nomatch hq
  allows_live   := by intro q n ha hn; cases q; exact absurd (beq_iff_eq.1 ha) hn; rfl; rfl
  allows_copy   := by intro q n ha hn; cases q <;> simp [ResourceAlgebra.allows, ResourceAlgebra.isCopy, Quan.allows, Quan.isCopy] at ha ⊢ <;> omega

-- QTT {0, 1, ω} + stratified copyable-closure levels `strat lvl` for Track 4A.
inductive GradedQuan where
  | zero
  | one
  | omega
  | strat (lvl : Nat)
  deriving DecidableEq, Repr, Inhabited

def GradedQuan.live : GradedQuan → Bool
  | .zero => false
  | _     => true

def GradedQuan.lin : GradedQuan → GradedQuan
  | .zero => .zero
  | _     => .one

def GradedQuan.fld : GradedQuan → GradedQuan → GradedQuan
  | .zero, _           => .zero
  | .one, q            => q
  | .omega, _          => .omega
  | .strat k, .one     => .strat k
  | .strat _, .zero    => .zero
  | .strat k, .omega   => .strat k
  | .strat k, .strat j => .strat (min k j)

def GradedQuan.allows : GradedQuan → Nat → Bool
  | .zero, n    => n == 0
  | .one, n     => n ≤ 1
  | .omega, _   => true
  | .strat _, _ => true

def GradedQuan.isCopy : GradedQuan → Bool
  | .omega   => true
  | .strat _ => true
  | _        => false

def GradedQuan.mark : GradedQuan → String
  | .zero    => "-"
  | .one     => ""
  | .omega   => "+"
  | .strat k => "+" ++ toString k

instance : ResourceAlgebra GradedQuan where
  erased   := .zero
  affine   := .one
  copyable := .omega
  live     := GradedQuan.live
  lin      := GradedQuan.lin
  fld      := GradedQuan.fld
  allows   := GradedQuan.allows
  isCopy   := GradedQuan.isCopy
  mark     := GradedQuan.mark

instance : LawfulResourceAlgebra GradedQuan where
  live_erased   := rfl
  live_affine   := rfl
  live_copyable := rfl
  lin_idemp     := by intro q; cases q <;> rfl
  lin_live      := by intro q; cases q <;> rfl
  fld_live      := by intro r q hq; cases r <;> cases q <;> first | rfl | exact nomatch hq
  allows_live   := by intro q n ha hn; cases q; exact absurd (beq_iff_eq.1 ha) hn; rfl; rfl; rfl
  allows_copy   := by intro q n ha hn; cases q <;> simp [ResourceAlgebra.allows, ResourceAlgebra.isCopy, GradedQuan.allows, GradedQuan.isCopy] at ha ⊢ <;> omega
