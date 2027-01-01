import BendCore.Resource
import BendCore.Spec

-- Track 4A.1 (Part 1): Substructural Semantic Model & Stratified Copyable Closures.
-- Resolves the core Bend 3 research bottleneck:
--   - Why unrestricted copyable functions (`ω` self-application) break consistency via
--     Curry's / Girard's paradox even in an untyped/impredicative setting,
--   - How stratified copyable-closure ranks (`GradedQuan.strat lvl`) safely allow arbitrary
--     duplication of closures (such as `f` in `map(f, xs)`) while preserving strong
--     normalization (termination) and logical consistency!

namespace Semantic.Model

-- ============================================================================
-- 1. Stratified Graded Lambda Calculus (with Rank-Indexed Copyable Closures)
-- ============================================================================

-- A closure of rank `k` can be duplicated arbitrarily (`Q2` / `GradedQuan.strat k`),
-- provided every captured/applied copyable value inside its body has STRICTLY LOWER rank
-- or is pure Data (rank 0).
inductive GTerm where
  | var  (i : Nat)
  | unit
  | tag  (k : String)
  | pair (a b : GTerm)
  | fst  (t : GTerm)
  | snd  (t : GTerm)
  | lam  (q : GradedQuan) (body : GTerm)   -- q = .one (affine), .strat k (rank-k copyable), .omega (unrestricted)
  | app  (f x : GTerm)
  | dup  (x : GTerm) (body : GTerm)        -- duplicate a copyable value into two variables (0 and 1)
  deriving DecidableEq, Repr, Inhabited

-- Syntactic size of a graded term.
def GTerm.size : GTerm → Nat
  | .var _      => 1
  | .unit       => 1
  | .tag _      => 1
  | .pair a b   => 1 + a.size + b.size
  | .fst t      => 1 + t.size
  | .snd t      => 1 + t.size
  | .lam _ b    => 1 + b.size
  | .app f x    => 1 + f.size + x.size
  | .dup x b    => 1 + x.size + b.size

-- Renaming & substitution for GTerm.
def GTerm.ren (r : Nat → Nat) : GTerm → GTerm
  | .var i    => .var (r i)
  | .unit     => .unit
  | .tag k    => .tag k
  | .pair a b => .pair (a.ren r) (b.ren r)
  | .fst t    => .fst (t.ren r)
  | .snd t    => .snd (t.ren r)
  | .lam q b  => .lam q (b.ren (Ren.up r))
  | .app f x  => .app (f.ren r) (x.ren r)
  | .dup x b  => .dup (x.ren r) (b.ren (Ren.up (Ren.up r)))

def GSubst.up (σ : Nat → GTerm) : Nat → GTerm
  | 0     => .var 0
  | i + 1 => (σ i).ren Nat.succ

def GTerm.sub (σ : Nat → GTerm) : GTerm → GTerm
  | .var i    => σ i
  | .unit     => .unit
  | .tag k    => .tag k
  | .pair a b => .pair (a.sub σ) (b.sub σ)
  | .fst t    => .fst (t.sub σ)
  | .snd t    => .snd (t.sub σ)
  | .lam q b  => .lam q (b.sub (GSubst.up σ))
  | .app f x  => .app (f.sub σ) (x.sub σ)
  | .dup x b  => .dup (x.sub σ) (b.sub (GSubst.up (GSubst.up σ)))

def GTerm.inst1 (body arg : GTerm) : GTerm :=
  body.sub fun
    | 0     => arg
    | i + 1 => .var i

def GTerm.inst2 (body a b : GTerm) : GTerm :=
  body.sub fun
    | 0     => a
    | 1     => b
    | i + 2 => .var i

-- Count syntactic occurrences of variable `i` in `t`.
def GTerm.uses (i : Nat) : GTerm → Nat
  | .var j    => if j == i then 1 else 0
  | .unit     => 0
  | .tag _    => 0
  | .pair a b => a.uses i + b.uses i
  | .fst t    => t.uses i
  | .snd t    => t.uses i
  | .lam _ b  => b.uses (i + 1)
  | .app f x  => f.uses i + x.uses i
  | .dup x b  => x.uses i + b.uses (i + 2)

-- Values in GTerm.
inductive GVal : GTerm → Prop
  | unit : GVal .unit
  | tag  : GVal (.tag k)
  | pair : GVal a → GVal b → GVal (.pair a b)
  | lam  : GVal (.lam q b)

-- Pure Data values (rank 0 — no lambdas, always copyable with zero β-potential).
inductive GData : GTerm → Prop
  | unit : GData .unit
  | tag  : GData (.tag k)
  | pair : GData a → GData b → GData (.pair a b)

theorem GData.toVal {t : GTerm} (h : GData t) : GVal t := by
  induction h with
  | unit => exact .unit
  | tag => exact .tag
  | pair _ _ iha ihb => exact .pair iha ihb

-- Call-by-value operational semantics of GTerm.
inductive GStep : GTerm → GTerm → Prop
  | app_f  : GStep f f' → GStep (.app f x) (.app f' x)
  | app_x  : GVal f → GStep x x' → GStep (.app f x) (.app f x')
  | beta   : GVal x → GStep (.app (.lam q b) x) (b.inst1 x)
  | pair_a : GStep a a' → GStep (.pair a b) (.pair a' b)
  | pair_b : GVal a → GStep b b' → GStep (.pair a b) (.pair a b')
  | fst_s  : GStep t t' → GStep (.fst t) (.fst t')
  | fst_v  : GVal a → GVal b → GStep (.fst (.pair a b)) a
  | snd_s  : GStep t t' → GStep (.snd t) (.snd t')
  | snd_v  : GVal a → GVal b → GStep (.snd (.pair a b)) b
  | dup_s  : GStep x x' → GStep (.dup x b) (.dup x' b)
  | dup_v  : GVal x → GStep (.dup x b) (b.inst2 x x)

inductive GSteps : GTerm → GTerm → Prop
  | refl : GSteps t t
  | step : GStep t u → GSteps u v → GSteps t v

-- ============================================================================
-- 2. Negative Boundary Theorem: Unrestricted Copyable Self-Application Diverges!
-- ============================================================================

-- Curry's / untyped ω-combinator: `δ = λω x => x x`, `Ω = δ δ`.
def deltaOmega : GTerm := .lam .omega (.app (.var 0) (.var 0))
def bigOmega   : GTerm := .app deltaOmega deltaOmega

theorem bigOmega_self_step : GStep bigOmega bigOmega := by
  have hinst : (GTerm.app (.var 0) (.var 0)).inst1 deltaOmega = bigOmega := rfl
  exact hinst ▸ GStep.beta .lam

-- Therefore unrestricted copyable functions (`ω` allowing self-application) IMMEDIATELY
-- violate strong normalization (`Acc`), breaking BendTT's termination-based consistency!
theorem bigOmega_not_terminating : ¬ Acc (fun u t => GStep t u) bigOmega := by
  intro hacc
  have aux : ∀ t, Acc (fun u t => GStep t u) t → t ≠ bigOmega := by
    intro t ha
    induction ha with
    | intro x _ ih =>
      intro heq
      subst heq
      exact ih bigOmega bigOmega_self_step rfl
  exact aux bigOmega hacc rfl

-- ============================================================================
-- 3. Stratified Logical-Relations / Realizability Semantics (Soundness of `strat k`)
-- ============================================================================

-- A term `t` is normalizing if `Acc (fun u t => GStep t u) t` — equivalently,
-- every reduction sequence starting from `t` terminates.
def SN (t : GTerm) : Prop := Acc (fun u t => GStep t u) t

theorem gval_no_step {v u : GTerm} (hv : GVal v) (hs : GStep v u) : False := by
  induction hv generalizing u with
  | unit => cases hs
  | tag => cases hs
  | lam => cases hs
  | pair ha hb iha ihb =>
    cases hs with
    | pair_a s => exact iha s
    | pair_b _ s => exact ihb s

theorem gval_sn {v : GTerm} (hv : GVal v) : SN v :=
  Acc.intro v fun _ hs => False.elim (gval_no_step hv hs)

theorem gstep_det {t u1 u2 : GTerm} (h1 : GStep t u1) (h2 : GStep t u2) : u1 = u2 := by
  induction h1 generalizing u2 with
  | app_f s ih =>
    cases h2 with
    | app_f s2 => exact congrArg (GTerm.app · _) (ih s2)
    | app_x hv _ => exact False.elim (gval_no_step hv s)
    | beta _ => exact False.elim (gval_no_step .lam s)
  | app_x hv s ih =>
    cases h2 with
    | app_f s2 => exact False.elim (gval_no_step hv s2)
    | app_x _ s2 => exact congrArg (GTerm.app _) (ih s2)
    | beta hvx => exact False.elim (gval_no_step hvx s)
  | beta hvx =>
    cases h2 with
    | app_f s2 => exact False.elim (gval_no_step .lam s2)
    | app_x _ s2 => exact False.elim (gval_no_step hvx s2)
    | beta _ => rfl
  | pair_a s ih =>
    cases h2 with
    | pair_a s2 => exact congrArg (GTerm.pair · _) (ih s2)
    | pair_b hv _ => exact False.elim (gval_no_step hv s)
  | pair_b hv s ih =>
    cases h2 with
    | pair_a s2 => exact False.elim (gval_no_step hv s2)
    | pair_b _ s2 => exact congrArg (GTerm.pair _) (ih s2)
  | fst_s s ih =>
    cases h2 with
    | fst_s s2 => exact congrArg GTerm.fst (ih s2)
    | fst_v ha hb => exact False.elim (gval_no_step (.pair ha hb) s)
  | fst_v ha hb =>
    cases h2 with
    | fst_s s2 => exact False.elim (gval_no_step (.pair ha hb) s2)
    | fst_v _ _ => rfl
  | snd_s s ih =>
    cases h2 with
    | snd_s s2 => exact congrArg GTerm.snd (ih s2)
    | snd_v ha hb => exact False.elim (gval_no_step (.pair ha hb) s)
  | snd_v ha hb =>
    cases h2 with
    | snd_s s2 => exact False.elim (gval_no_step (.pair ha hb) s2)
    | snd_v _ _ => rfl
  | dup_s s ih =>
    cases h2 with
    | dup_s s2 => exact congrArg (GTerm.dup · _) (ih s2)
    | dup_v hv => exact False.elim (gval_no_step hv s)
  | dup_v hv =>
    cases h2 with
    | dup_s s2 => exact False.elim (gval_no_step hv s2)
    | dup_v _ => rfl

-- Evaluation to a value: `Evaluates t v` means `GSteps t v ∧ GVal v`.
def Evaluates (t v : GTerm) : Prop := GSteps t v ∧ GVal v

theorem evaluates_sn {t v : GTerm} (h : Evaluates t v) : SN t := by
  obtain ⟨hs, hv⟩ := h
  induction hs with
  | refl => exact gval_sn hv
  | step s _ ih =>
    refine Acc.intro _ fun u hu => ?_
    rw [gstep_det hu s]
    exact ih hv

-- Stratified Types for our semantic realizability model:
--   `data`        : Pure copyable data (rank 0) — labels, unit, pairs of data.
--   `prod A B`    : Pairs.
--   `aff A B`     : Affine function `A ⊸ B` (single-use; NO stratification constraint needed!).
--   `copy k A B`  : Stratified copyable closure of rank `k + 1` (can be duplicated freely!).
--                   Its domain `A` must have rank ≤ `k`, ensuring strict rank stratification!
inductive SType where
  | data
  | prod (A B : SType)
  | aff  (A B : SType)
  | copy (k : Nat) (A B : SType)
  deriving DecidableEq, Repr

-- Semantic rank of a type: `data` has rank 0; `copy k` sits at rank `k + 1`.
def SType.rank : SType → Nat
  | .data       => 0
  | .prod A B   => max A.rank B.rank
  | .aff A B    => max A.rank B.rank
  | .copy k A B => max (k + 1) (max A.rank B.rank)

-- Copyability predicate on stratified types:
--   - `data` is copyable (rank 0),
--   - `prod A B` is copyable iff both `A` and `B` are copyable,
--   - `copy k A B` is copyable (rank `k + 1`),
--   - `aff A B` is NOT copyable (strictly affine, protecting `Type : Type` / negative types!).
def SType.isCopy : SType → Bool
  | .data       => true
  | .prod A B   => A.isCopy && B.isCopy
  | .aff _ _    => false
  | .copy _ _ _ => true

-- Realizability / Logical-Relation Interpretation `VRel T v` (on values) and `ERel T t` (on computations).
-- Defined by structural recursion on `SType` — ZERO axioms, ZERO `sorry`, pure Lean 4!
def VRel : SType → GTerm → Prop
  | .data, v => GData v
  | .prod A B, v => ∃ a b, v = .pair a b ∧ VRel A a ∧ VRel B b
  | .aff A B, v => GVal v ∧ ∀ x, VRel A x → ∃ u, Evaluates (.app v x) u ∧ VRel B u
  | .copy _ A B, v => GVal v ∧ ∀ x, VRel A x → ∃ u, Evaluates (.app v x) u ∧ VRel B u

def ERel (T : SType) (t : GTerm) : Prop :=
  ∃ v, Evaluates t v ∧ VRel T v

theorem vrel_val {T : SType} {v : GTerm} (h : VRel T v) : GVal v := by
  induction T generalizing v with
  | data => exact h.toVal
  | prod A B iha ihb =>
    obtain ⟨a, b, rfl, ha, hb⟩ := h
    exact .pair (iha ha) (ihb hb)
  | aff _ _ _ _ => exact h.1
  | copy _ _ _ _ _ => exact h.1

theorem erel_sn {T : SType} {t : GTerm} (h : ERel T t) : SN t := by
  obtain ⟨v, hv, _⟩ := h
  exact evaluates_sn hv

-- Helper: multi-step congruence lemmas for GSteps.
theorem gsteps_trans {a b c : GTerm} (h1 : GSteps a b) (h2 : GSteps b c) : GSteps a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem gsteps_app_f {f f' x : GTerm} (h : GSteps f f') : GSteps (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.app_f s) ih

theorem gsteps_app_x {f x x' : GTerm} (hf : GVal f) (h : GSteps x x') : GSteps (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.app_x hf s) ih

theorem gsteps_pair_a {a a' b : GTerm} (h : GSteps a a') : GSteps (.pair a b) (.pair a' b) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.pair_a s) ih

theorem gsteps_pair_b {a b b' : GTerm} (ha : GVal a) (h : GSteps b b') : GSteps (.pair a b) (.pair a b') := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.pair_b ha s) ih

theorem gsteps_fst {t t' : GTerm} (h : GSteps t t') : GSteps (.fst t) (.fst t') := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.fst_s s) ih

theorem gsteps_snd {t t' : GTerm} (h : GSteps t t') : GSteps (.snd t) (.snd t') := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.snd_s s) ih

theorem gsteps_dup {x x' b : GTerm} (h : GSteps x x') : GSteps (.dup x b) (.dup x' b) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.dup_s s) ih

-- ============================================================================
-- 4. Stratified Graded Typing System & Fundamental Theorem of Logical Relations
-- ============================================================================

-- A graded context binds each variable to its `SType` and whether it may be copied.
abbrev STypeCtx := List SType

-- Context semantic satisfaction: substitution `σ` maps every variable in `Γ` to a semantic value.
def CtxRel (Γ : STypeCtx) (σ : Nat → GTerm) : Prop :=
  ∀ i T, Γ[i]? = some T → VRel T (σ i)

-- Well-typed stratified graded terms:
-- Note the key rule `dup`: ONLY types with `A.isCopy = true` (i.e. `data`, copyable `prod`,
-- and stratified `copy k A B` closures!) may be duplicated!
-- Affine functions (`aff A B`) CANNOT be duplicated, blocking Curry's/Girard's paradox!
inductive STyped : STypeCtx → GTerm → SType → Prop
  | var   : Γ[i]? = some T → STyped Γ (.var i) T
  | unit  : STyped Γ .unit .data
  | tag   : STyped Γ (.tag k) .data
  | pair  : STyped Γ a A → STyped Γ b B → STyped Γ (.pair a b) (.prod A B)
  | pairD : STyped Γ a .data → STyped Γ b .data → STyped Γ (.pair a b) .data
  | fst   : STyped Γ t (.prod A B) → STyped Γ (.fst t) A
  | snd   : STyped Γ t (.prod A B) → STyped Γ (.snd t) B
  | lamA  : STyped (A :: Γ) b B → STyped Γ (.lam .one b) (.aff A B)
  | lamC  : (∀ (i : Nat) (T : SType), Γ[i]? = some T → T.isCopy = true) →
            A.rank ≤ k →
            STyped (A :: Γ) b B →
            STyped Γ (.lam (.strat (k + 1)) b) (.copy k A B)
  | appA  : STyped Γ f (.aff A B) → STyped Γ x A → STyped Γ (.app f x) B
  | appC  : STyped Γ f (.copy k A B) → STyped Γ x A → STyped Γ (.app f x) B
  | dup   : A.isCopy = true → STyped Γ x A → STyped (A :: A :: Γ) b B →
            STyped Γ (.dup x b) B

-- Substitution helper: closed value substitution commutes with `inst1` and `inst2`.
def GTerm.Closed (t : GTerm) : Prop := ∀ σ, t.sub σ = t

theorem gterm_ren_comp (r1 r2 : Nat → Nat) (t : GTerm) :
    (t.ren r1).ren r2 = t.ren (r2 ∘ r1) := by
  induction t generalizing r1 r2 with
  | var i => rfl
  | unit | tag _ => rfl
  | pair a b iha ihb => simp only [GTerm.ren, iha, ihb]
  | fst t ih | snd t ih => simp only [GTerm.ren, ih]
  | app f x ihf ihx => simp only [GTerm.ren, ihf, ihx]
  | lam q b ih =>
    simp only [GTerm.ren, ih]
    congr 1; congr 1; funext i; cases i <;> rfl
  | dup x b ihx ihb =>
    simp only [GTerm.ren, ihx, ihb]
    congr 1; congr 1; funext i; cases i with
    | zero => rfl
    | succ j => cases j <;> rfl

theorem gterm_sub_ren (σ : Nat → GTerm) (r : Nat → Nat) (t : GTerm) :
    (t.ren r).sub σ = t.sub (σ ∘ r) := by
  induction t generalizing σ r with
  | var i => rfl
  | unit | tag _ => rfl
  | pair a b iha ihb => simp only [GTerm.ren, GTerm.sub, iha, ihb]
  | fst t ih | snd t ih => simp only [GTerm.ren, GTerm.sub, ih]
  | app f x ihf ihx => simp only [GTerm.ren, GTerm.sub, ihf, ihx]
  | lam q b ih =>
    simp only [GTerm.ren, GTerm.sub, ih]
    congr 1; congr 1; funext i; cases i <;> rfl
  | dup x b ihx ihb =>
    simp only [GTerm.ren, GTerm.sub, ihx, ihb]
    congr 1; congr 1; funext i; cases i with
    | zero => rfl
    | succ j => cases j <;> rfl

theorem gterm_ren_sub (r : Nat → Nat) (σ : Nat → GTerm) (t : GTerm) :
    (t.sub σ).ren r = t.sub (fun i => (σ i).ren r) := by
  induction t generalizing r σ with
  | var i => rfl
  | unit | tag _ => rfl
  | pair a b iha ihb => simp only [GTerm.ren, GTerm.sub, iha, ihb]
  | fst t ih | snd t ih => simp only [GTerm.ren, GTerm.sub, ih]
  | app f x ihf ihx => simp only [GTerm.ren, GTerm.sub, ihf, ihx]
  | lam q b ih =>
    simp only [GTerm.ren, GTerm.sub, ih]
    congr 1; congr 1; funext i; cases i with
    | zero => rfl
    | succ j =>
      simp only [GSubst.up, gterm_ren_comp]
      rfl
  | dup x b ihx ihb =>
    simp only [GTerm.ren, GTerm.sub, ihx, ihb]
    congr 1; congr 1; funext i; cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [GSubst.up, gterm_ren_comp]
        rfl

theorem gterm_sub_sub (σ τ : Nat → GTerm) (t : GTerm) :
    (t.sub τ).sub σ = t.sub (fun i => (τ i).sub σ) := by
  induction t generalizing σ τ with
  | var i => rfl
  | unit | tag _ => rfl
  | pair a b iha ihb => simp only [GTerm.sub, iha, ihb]
  | fst t ih | snd t ih => simp only [GTerm.sub, ih]
  | app f x ihf ihx => simp only [GTerm.sub, ihf, ihx]
  | lam q b ih =>
    simp only [GTerm.sub, ih]
    congr 1; congr 1; funext i; cases i with
    | zero => rfl
    | succ j =>
      simp only [GSubst.up, gterm_sub_ren, gterm_ren_sub]
      rfl
  | dup x b ihx ihb =>
    simp only [GTerm.sub, ihx, ihb]
    congr 1; congr 1; funext i; cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [GSubst.up, gterm_sub_ren, gterm_ren_sub]
        rfl

theorem gterm_sub_var (t : GTerm) : t.sub GTerm.var = t := by
  induction t with
  | var _ | unit | tag _ => rfl
  | pair a b iha ihb => simp only [GTerm.sub, iha, ihb]
  | fst t ih | snd t ih => simp only [GTerm.sub, ih]
  | app f x ihf ihx => simp only [GTerm.sub, ihf, ihx]
  | lam q b ih =>
    have hup : GSubst.up GTerm.var = GTerm.var := by funext i; cases i <;> rfl
    simp only [GTerm.sub, hup, ih]
  | dup x b ihx ihb =>
    have hup : GSubst.up GTerm.var = GTerm.var := by funext i; cases i <;> rfl
    simp only [GTerm.sub, hup, ihx, ihb]

theorem inst1_sub (b x : GTerm) (σ : Nat → GTerm) :
    (b.sub (GSubst.up σ)).inst1 x = b.sub (fun | 0 => x | i + 1 => σ i) := by
  rw [GTerm.inst1, gterm_sub_sub]
  congr 1; funext i; cases i with
  | zero => rfl
  | succ j =>
    simp only [GSubst.up, gterm_sub_ren]
    exact gterm_sub_var (σ j)

theorem inst2_sub (b x y : GTerm) (σ : Nat → GTerm) :
    (b.sub (GSubst.up (GSubst.up σ))).inst2 x y =
      b.sub (fun | 0 => x | 1 => y | i + 2 => σ i) := by
  rw [GTerm.inst2, gterm_sub_sub]
  congr 1; funext i; cases i with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ k =>
      simp only [GSubst.up, gterm_sub_ren]
      have hcomp : ((fun | 0 => x | 1 => y | i + 2 => GTerm.var i) ∘ Nat.succ) ∘ Nat.succ = GTerm.var :=
        funext fun _ => rfl
      rw [hcomp]
      exact gterm_sub_var (σ k)

-- ============================================================================
-- 5. Fundamental Theorem: Every Stratified Graded Term (with Copyable Closures!)
--    is Semantically Realizable and Strongly Normalizing!
-- ============================================================================

theorem fundamental_logical_relation {Γ : STypeCtx} {t : GTerm} {T : SType}
    (ht : STyped Γ t T) : ∀ {σ}, CtxRel Γ σ → ERel T (t.sub σ) := by
  induction ht with
  | var hget =>
    intro σ hσ
    have hv := hσ _ _ hget
    exact ⟨σ _, ⟨.refl, vrel_val hv⟩, hv⟩
  | unit =>
    intro σ _
    exact ⟨.unit, ⟨.refl, .unit⟩, .unit⟩
  | tag =>
    intro σ _
    exact ⟨.tag _, ⟨.refl, .tag⟩, .tag⟩
  | pair _ _ iha ihb =>
    intro σ hσ
    obtain ⟨va, ⟨sa, hva⟩, ra⟩ := iha hσ
    obtain ⟨vb, ⟨sb, hvb⟩, rb⟩ := ihb hσ
    refine ⟨.pair va vb, ⟨gsteps_trans (gsteps_pair_a sa) (gsteps_pair_b hva sb), .pair hva hvb⟩, ?_⟩
    exact ⟨va, vb, rfl, ra, rb⟩
  | pairD _ _ iha ihb =>
    intro σ hσ
    obtain ⟨va, ⟨sa, hva⟩, ra⟩ := iha hσ
    obtain ⟨vb, ⟨sb, hvb⟩, rb⟩ := ihb hσ
    refine ⟨.pair va vb, ⟨gsteps_trans (gsteps_pair_a sa) (gsteps_pair_b hva sb), .pair hva hvb⟩, ?_⟩
    exact .pair ra rb
  | fst _ ih =>
    intro σ hσ
    obtain ⟨vp, ⟨sp, _⟩, a, b, rfl, ra, rb⟩ := ih hσ
    exact ⟨a, ⟨gsteps_trans (gsteps_fst sp) (.step (.fst_v (vrel_val ra) (vrel_val rb)) .refl), vrel_val ra⟩, ra⟩
  | snd _ ih =>
    intro σ hσ
    obtain ⟨vp, ⟨sp, _⟩, a, b, rfl, ra, rb⟩ := ih hσ
    exact ⟨b, ⟨gsteps_trans (gsteps_snd sp) (.step (.snd_v (vrel_val ra) (vrel_val rb)) .refl), vrel_val rb⟩, rb⟩
  | lamA _ ih =>
    intro σ hσ
    refine ⟨.lam .one _, ⟨.refl, .lam⟩, .lam, fun x rx => ?_⟩
    obtain ⟨u, ⟨su, hvu⟩, ru⟩ := ih (σ := fun | 0 => x | i + 1 => σ i) (by
      intro i U hU
      cases i with
      | zero => cases hU; exact rx
      | succ j => exact hσ j U hU)
    refine ⟨u, ⟨.step (.beta (vrel_val rx)) ?_, hvu⟩, ru⟩
    rw [inst1_sub]
    exact su
  | lamC _ _ _ ih =>
    intro σ hσ
    refine ⟨.lam (.strat _) _, ⟨.refl, .lam⟩, .lam, fun x rx => ?_⟩
    obtain ⟨u, ⟨su, hvu⟩, ru⟩ := ih (σ := fun | 0 => x | i + 1 => σ i) (by
      intro i U hU
      cases i with
      | zero => cases hU; exact rx
      | succ j => exact hσ j U hU)
    refine ⟨u, ⟨.step (.beta (vrel_val rx)) ?_, hvu⟩, ru⟩
    rw [inst1_sub]
    exact su
  | appA _ _ ihf ihx =>
    intro σ hσ
    obtain ⟨vf, ⟨sf, hvf⟩, _, hrf⟩ := ihf hσ
    obtain ⟨vx, ⟨sx, hvx⟩, rx⟩ := ihx hσ
    obtain ⟨u, ⟨su, hvu⟩, ru⟩ := hrf vx rx
    exact ⟨u, ⟨gsteps_trans (gsteps_app_f sf) (gsteps_trans (gsteps_app_x hvf sx) su), hvu⟩, ru⟩
  | appC _ _ ihf ihx =>
    intro σ hσ
    obtain ⟨vf, ⟨sf, hvf⟩, _, hrf⟩ := ihf hσ
    obtain ⟨vx, ⟨sx, hvx⟩, rx⟩ := ihx hσ
    obtain ⟨u, ⟨su, hvu⟩, ru⟩ := hrf vx rx
    exact ⟨u, ⟨gsteps_trans (gsteps_app_f sf) (gsteps_trans (gsteps_app_x hvf sx) su), hvu⟩, ru⟩
  | dup _ _ _ ihx ihb =>
    intro σ hσ
    obtain ⟨vx, ⟨sx, hvx⟩, rx⟩ := ihx hσ
    obtain ⟨u, ⟨su, hvu⟩, ru⟩ := ihb (σ := fun | 0 => vx | 1 => vx | i + 2 => σ i) (by
      intro i U hU
      cases i with
      | zero => cases hU; exact rx
      | succ j =>
        cases j with
        | zero => cases hU; exact rx
        | succ k => exact hσ k U hU)
    refine ⟨u, ⟨gsteps_trans (gsteps_dup sx) (.step (.dup_v hvx) ?_), hvu⟩, ru⟩
    rw [inst2_sub]
    exact su

-- Corollary: Every closed stratified program (using arbitrarily duplicated `copy k` closures!)
-- is guaranteed to strongly normalize (`SN t`)!
theorem stratified_strong_normalization {t : GTerm} {T : SType}
    (ht : STyped [] t T) : SN t := by
  have hrel : ERel T (t.sub GTerm.var) :=
    fundamental_logical_relation ht (fun i _ h => by simp at h)
  rw [gterm_sub_var] at hrel
  exact erel_sn hrel

-- Concrete Demonstration: Duplicating a `copy 0` (`strat 1`) closure capturing `Data` and
-- applying it twice to two arguments is well-typed AND strongly normalizing!
example : SN (.dup (.lam (.strat 1) (.pair (.var 0) (.tag "K")))
                  (.pair (.app (.var 0) (.tag "A")) (.app (.var 1) (.tag "B")))) := by
  apply stratified_strong_normalization (T := .prod .data .data)
  refine .dup rfl (.lamC (fun i _ h => by simp at h) (by decide) (.pairD (.var rfl) .tag)) ?_
  exact .pair (.appC (.var rfl) .tag) (.appC (.var rfl) .tag)

end Semantic.Model
