-- Elementary Affine Logic (EAL) Core Calculus with `Type : Type`, Live λ Contraction,
-- Assumption-Free Elementary-Time Strong Normalization, Consistency, and Verified
-- Polynomial-Time Automatic Box Inference (Difference-Constraint Solver).

namespace Semantic.EAL

-- ============================================================================
-- 1. Syntax, Types, Renaming, Single-Variable Substitution, and Level Metrics
-- ============================================================================

inductive Mode where
  | aff
  | modal
  deriving DecidableEq, Repr, Inhabited

inductive EALTy where
  | type
  | empty
  | unit
  | tag
  | prod    (A B : EALTy)
  | arr     (A B : EALTy)
  | bang    (A : EALTy)
  | tvar    (i : Nat)
  | forallT (B : EALTy)
  deriving DecidableEq, Repr, Inhabited

def tyRenUp (r : Nat → Nat) : Nat → Nat
  | 0     => 0
  | i + 1 => r i + 1

def EALTy.ren (r : Nat → Nat) : EALTy → EALTy
  | .type      => .type
  | .empty     => .empty
  | .unit      => .unit
  | .tag       => .tag
  | .prod A B  => .prod (A.ren r) (B.ren r)
  | .arr A B   => .arr (A.ren r) (B.ren r)
  | .bang A    => .bang (A.ren r)
  | .tvar i    => .tvar (r i)
  | .forallT B => .forallT (B.ren (tyRenUp r))

def tySubUp (σ : Nat → EALTy) : Nat → EALTy
  | 0     => .tvar 0
  | i + 1 => (σ i).ren Nat.succ

def EALTy.sub (σ : Nat → EALTy) : EALTy → EALTy
  | .type      => .type
  | .empty     => .empty
  | .unit      => .unit
  | .tag       => .tag
  | .prod A B  => .prod (A.sub σ) (B.sub σ)
  | .arr A B   => .arr (A.sub σ) (B.sub σ)
  | .bang A    => .bang (A.sub σ)
  | .tvar i    => σ i
  | .forallT B => .forallT (B.sub (tySubUp σ))

def EALTy.inst (B C : EALTy) : EALTy :=
  B.sub fun
    | 0     => C
    | i + 1 => .tvar i

def EALTy.wrapBang : Nat → EALTy → EALTy
  | 0,     T => T
  | k + 1, T => .bang (wrapBang k T)

theorem ealty_ren_comp (r1 r2 : Nat → Nat) (T : EALTy) :
    (T.ren r1).ren r2 = T.ren (r2 ∘ r1) := by
  induction T generalizing r1 r2 with
  | type | empty | unit | tag | tvar _ => rfl
  | prod A B iha ihb | arr A B iha ihb => simp only [EALTy.ren, iha, ihb]
  | bang A ih => simp only [EALTy.ren, ih]
  | forallT B ih =>
    simp only [EALTy.ren, ih]
    congr 1; congr 1; funext i; cases i <;> rfl

theorem ealty_sub_ren (σ : Nat → EALTy) (r : Nat → Nat) (T : EALTy) :
    (T.ren r).sub σ = T.sub (σ ∘ r) := by
  induction T generalizing σ r with
  | type | empty | unit | tag | tvar _ => rfl
  | prod A B iha ihb | arr A B iha ihb => simp only [EALTy.ren, EALTy.sub, iha, ihb]
  | bang A ih => simp only [EALTy.ren, EALTy.sub, ih]
  | forallT B ih =>
    simp only [EALTy.ren, EALTy.sub, ih]
    congr 1; congr 1; funext i; cases i <;> rfl

theorem ealty_ren_sub (r : Nat → Nat) (σ : Nat → EALTy) (T : EALTy) :
    (T.sub σ).ren r = T.sub (fun i => (σ i).ren r) := by
  induction T generalizing r σ with
  | type | empty | unit | tag | tvar _ => rfl
  | prod A B iha ihb | arr A B iha ihb => simp only [EALTy.ren, EALTy.sub, iha, ihb]
  | bang A ih => simp only [EALTy.ren, EALTy.sub, ih]
  | forallT B ih =>
    simp only [EALTy.ren, EALTy.sub, ih]
    congr 1; congr 1; funext i; cases i with
    | zero => rfl
    | succ j => simp only [tySubUp, ealty_ren_comp]; rfl

theorem ealty_sub_sub (σ τ : Nat → EALTy) (T : EALTy) :
    (T.sub τ).sub σ = T.sub (fun i => (τ i).sub σ) := by
  induction T generalizing σ τ with
  | type | empty | unit | tag | tvar _ => rfl
  | prod A B iha ihb | arr A B iha ihb => simp only [EALTy.sub, iha, ihb]
  | bang A ih => simp only [EALTy.sub, ih]
  | forallT B ih =>
    simp only [EALTy.sub, ih]
    congr 1; congr 1; funext i; cases i with
    | zero => rfl
    | succ j => simp only [tySubUp, ealty_sub_ren, ealty_ren_sub]; rfl

theorem ealty_sub_tvar (T : EALTy) : T.sub EALTy.tvar = T := by
  induction T with
  | type | empty | unit | tag | tvar _ => rfl
  | prod A B iha ihb | arr A B iha ihb => simp only [EALTy.sub, iha, ihb]
  | bang A ih => simp only [EALTy.sub, ih]
  | forallT B ih =>
    have hup : tySubUp EALTy.tvar = EALTy.tvar := by funext i; cases i <;> rfl
    simp only [EALTy.sub, hup, ih]

theorem ealty_inst_sub (B C : EALTy) (σ : Nat → EALTy) :
    (B.inst C).sub σ = (B.sub (tySubUp σ)).inst (C.sub σ) := by
  simp only [EALTy.inst, ealty_sub_sub]
  congr 1; funext i; cases i with
  | zero => rfl
  | succ j => simp only [tySubUp, ealty_sub_ren]; exact (ealty_sub_tvar (σ j)).symm

theorem ealty_inst_ren_succ (T C : EALTy) :
    (T.ren Nat.succ).inst C = T := by
  simp only [EALTy.inst, ealty_sub_ren]
  exact ealty_sub_tvar T

inductive EALTerm where
  | var    (i : Nat)
  | type
  | empty
  | unitTy
  | tagTy
  | unit
  | tag    (k : String)
  | pair   (a b : EALTerm)
  | fst    (t : EALTerm)
  | snd    (t : EALTerm)
  | lam    (body : EALTerm)
  | app    (f x : EALTerm)
  | tlam   (body : EALTerm)
  | tapp   (f : EALTerm)
  | box    (e : EALTerm)
  | letbox (e body : EALTerm)
  deriving DecidableEq, Repr, Inhabited

def EALTerm.ren (r : Nat → Nat) : EALTerm → EALTerm
  | .var i      => .var (r i)
  | .type       => .type
  | .empty      => .empty
  | .unitTy     => .unitTy
  | .tagTy      => .tagTy
  | .unit       => .unit
  | .tag k      => .tag k
  | .pair a b   => .pair (a.ren r) (b.ren r)
  | .fst t      => .fst (t.ren r)
  | .snd t      => .snd (t.ren r)
  | .lam b      => .lam (b.ren (tyRenUp r))
  | .app f x    => .app (f.ren r) (x.ren r)
  | .tlam b     => .tlam (b.ren r)
  | .tapp f     => .tapp (f.ren r)
  | .box e      => .box (e.ren r)
  | .letbox e b => .letbox (e.ren r) (b.ren (tyRenUp r))

def EALTerm.subAt : EALTerm → Nat → EALTerm → EALTerm
  | .var j,      idx, v => if j < idx then .var j else if j == idx then v else .var (j - 1)
  | .type,       _,   _ => .type
  | .empty,      _,   _ => .empty
  | .unitTy,     _,   _ => .unitTy
  | .tagTy,      _,   _ => .tagTy
  | .unit,       _,   _ => .unit
  | .tag k,      _,   _ => .tag k
  | .pair a b,   idx, v => .pair (a.subAt idx v) (b.subAt idx v)
  | .fst t,      idx, v => .fst (t.subAt idx v)
  | .snd t,      idx, v => .snd (t.subAt idx v)
  | .lam b,      idx, v => .lam (b.subAt (idx + 1) (v.ren Nat.succ))
  | .app f x,    idx, v => .app (f.subAt idx v) (x.subAt idx v)
  | .tlam b,     idx, v => .tlam (b.subAt idx v)
  | .tapp f,     idx, v => .tapp (f.subAt idx v)
  | .box e,      idx, v => .box (e.subAt idx v)
  | .letbox e b, idx, v => .letbox (e.subAt idx v) (b.subAt (idx + 1) (v.ren Nat.succ))

def EALTerm.inst1 (body arg : EALTerm) : EALTerm :=
  body.subAt 0 arg

def EALTerm.uses (i : Nat) : EALTerm → Nat
  | .var j      => if j == i then 1 else 0
  | .type | .empty | .unitTy | .tagTy | .unit | .tag _ => 0
  | .pair a b   => a.uses i + b.uses i
  | .fst t      => t.uses i
  | .snd t      => t.uses i
  | .lam b      => b.uses (i + 1)
  | .app f x    => f.uses i + x.uses i
  | .tlam b     => b.uses i
  | .tapp f     => f.uses i
  | .box e      => e.uses i
  | .letbox e b => e.uses i + b.uses (i + 1)

def EALTerm.size : EALTerm → Nat
  | .var _ | .type | .empty | .unitTy | .tagTy | .unit | .tag _ => 1
  | .pair a b   => 1 + a.size + b.size
  | .fst t      => 1 + t.size
  | .snd t      => 1 + t.size
  | .lam b      => 1 + b.size
  | .app f x    => 1 + f.size + x.size
  | .tlam b     => 1 + b.size
  | .tapp f     => 1 + f.size
  | .box e      => 1 + e.size
  | .letbox e b => 1 + e.size + b.size

def EALTerm.maxDepth : EALTerm → Nat
  | .var _ | .type | .empty | .unitTy | .tagTy | .unit | .tag _ => 0
  | .pair a b   => max a.maxDepth b.maxDepth
  | .fst t      => t.maxDepth
  | .snd t      => t.maxDepth
  | .lam b      => b.maxDepth
  | .app f x    => max f.maxDepth x.maxDepth
  | .tlam b     => b.maxDepth
  | .tapp f     => f.maxDepth
  | .box e      => 1 + e.maxDepth
  | .letbox e b => max e.maxDepth b.maxDepth

def EALTerm.levelCount : EALTerm → Nat → Nat → Nat
  | .var _,      cur, k => if cur == k then 1 else 0
  | .type,       cur, k => if cur == k then 1 else 0
  | .empty,      cur, k => if cur == k then 1 else 0
  | .unitTy,     cur, k => if cur == k then 1 else 0
  | .tagTy,      cur, k => if cur == k then 1 else 0
  | .unit,       cur, k => if cur == k then 1 else 0
  | .tag _,      cur, k => if cur == k then 1 else 0
  | .pair a b,   cur, k => (if cur == k then 1 else 0) + a.levelCount cur k + b.levelCount cur k
  | .fst t,      cur, k => (if cur == k then 1 else 0) + t.levelCount cur k
  | .snd t,      cur, k => (if cur == k then 1 else 0) + t.levelCount cur k
  | .lam b,      cur, k => (if cur == k then 1 else 0) + b.levelCount cur k
  | .app f x,    cur, k => (if cur == k then 1 else 0) + f.levelCount cur k + x.levelCount cur k
  | .tlam b,     cur, k => (if cur == k then 1 else 0) + b.levelCount cur k
  | .tapp f,     cur, k => (if cur == k then 1 else 0) + f.levelCount cur k
  | .box e,      cur, k => (if cur == k then 1 else 0) + e.levelCount (cur + 1) k
  | .letbox e b, cur, k => (if cur == k then 1 else 0) + e.levelCount cur k + b.levelCount cur k

def EALTerm.wrapBoxes : Nat → EALTerm → EALTerm
  | 0,     t => t
  | k + 1, t => .box (wrapBoxes k t)

theorem levelCount_ren (r : Nat → Nat) (t : EALTerm) (cur k : Nat) :
    (t.ren r).levelCount cur k = t.levelCount cur k := by
  induction t generalizing r cur k with
  | var _ | type | empty | unitTy | tagTy | unit | tag _ => rfl
  | pair a b iha ihb | app a b iha ihb | letbox a b iha ihb =>
    simp only [EALTerm.ren, EALTerm.levelCount, iha, ihb]
  | fst t ih | snd t ih | lam t ih | tlam t ih | tapp t ih | box t ih =>
    simp only [EALTerm.ren, EALTerm.levelCount, ih]

theorem levelCount_le_size (t : EALTerm) (cur k : Nat) :
    t.levelCount cur k ≤ t.size := by
  induction t generalizing cur k with
  | var _ | type | empty | unitTy | tagTy | unit | tag _ =>
    simp only [EALTerm.levelCount, EALTerm.size]; split <;> omega
  | pair a b iha ihb | app a b iha ihb | letbox a b iha ihb =>
    simp only [EALTerm.levelCount, EALTerm.size]
    have ha := iha cur k; have hb := ihb cur k
    split <;> omega
  | fst t ih | snd t ih | lam t ih | tlam t ih | tapp t ih =>
    simp only [EALTerm.levelCount, EALTerm.size]
    have ht := ih cur k
    split <;> omega
  | box e ih =>
    simp only [EALTerm.levelCount, EALTerm.size]
    have he := ih (cur + 1) k
    split <;> omega

theorem levelCount_zero_of_lt (t : EALTerm) {cur k : Nat} (h : k < cur) :
    t.levelCount cur k = 0 := by
  induction t generalizing cur k with
  | var _ | type | empty | unitTy | tagTy | unit | tag _ =>
    have hne : (cur == k) = false := beq_false_of_ne (by omega)
    simp [EALTerm.levelCount, hne]
  | pair a b iha ihb | app a b iha ihb | letbox a b iha ihb =>
    have hne : (cur == k) = false := beq_false_of_ne (by omega)
    simp [EALTerm.levelCount, hne, iha h, ihb h]
  | fst t ih | snd t ih | lam t ih | tlam t ih | tapp t ih =>
    have hne : (cur == k) = false := beq_false_of_ne (by omega)
    simp [EALTerm.levelCount, hne, ih h]
  | box e ih =>
    have hne : (cur == k) = false := beq_false_of_ne (by omega)
    simp [EALTerm.levelCount, hne, ih (by omega : k < cur + 1)]

theorem levelCount_zero_of_gt (t : EALTerm) {cur k : Nat} (h : cur + t.maxDepth < k) :
    t.levelCount cur k = 0 := by
  induction t generalizing cur k with
  | var _ | type | empty | unitTy | tagTy | unit | tag _ =>
    simp only [EALTerm.levelCount, EALTerm.maxDepth] at *
    have hne : (cur == k) = false := beq_false_of_ne (by omega)
    simp [hne]
  | pair a b iha ihb | app a b iha ihb | letbox a b iha ihb =>
    simp only [EALTerm.levelCount, EALTerm.maxDepth] at *
    have hne : (cur == k) = false := beq_false_of_ne (by omega)
    rw [iha (by omega), ihb (by omega)]; simp [hne]
  | fst t ih | snd t ih | lam t ih | tlam t ih | tapp t ih =>
    simp only [EALTerm.levelCount, EALTerm.maxDepth] at *
    have hne : (cur == k) = false := beq_false_of_ne (by omega)
    rw [ih (by omega)]; simp [hne]
  | box e ih =>
    simp only [EALTerm.levelCount, EALTerm.maxDepth] at *
    have hne : (cur == k) = false := beq_false_of_ne (by omega)
    rw [ih (by omega)]; simp [hne]

theorem uses_ren_of_not_hit {r : Nat → Nat} {k : Nat} (h : ∀ j, r j ≠ k) (t : EALTerm) :
    (t.ren r).uses k = 0 := by
  induction t generalizing r k with
  | var j =>
    simp only [EALTerm.ren, EALTerm.uses]
    have hne : (r j == k) = false := beq_false_of_ne (h j)
    simp [hne]
  | type | empty | unitTy | tagTy | unit | tag _ => rfl
  | pair a b iha ihb | app a b iha ihb =>
    simp only [EALTerm.ren, EALTerm.uses, iha h, ihb h]
  | fst t ih | snd t ih | tlam t ih | tapp t ih | box t ih =>
    simp only [EALTerm.ren, EALTerm.uses, ih h]
  | lam b ih =>
    simp only [EALTerm.ren, EALTerm.uses]
    exact ih fun j => by cases j with
      | zero => simp [tyRenUp]
      | succ m => simp [tyRenUp]; exact h m
  | letbox e b ihe ihb =>
    simp only [EALTerm.ren, EALTerm.uses, ihe h]
    have h0 := ihb (r := tyRenUp r) (k := k + 1) fun j => by
      cases j with
      | zero => simp [tyRenUp]
      | succ m => simp [tyRenUp]; exact h m
    omega

theorem uses_ren_inj {r : Nat → Nat} (hinj : ∀ a b, r a = r b → a = b) (i : Nat) (t : EALTerm) :
    (t.ren r).uses (r i) = t.uses i := by
  induction t generalizing r i with
  | var j =>
    simp only [EALTerm.ren, EALTerm.uses]
    by_cases h : j = i
    · subst h; simp
    · have hne : r j ≠ r i := fun heq => h (hinj j i heq)
      simp [beq_false_of_ne h, beq_false_of_ne hne]
  | type | empty | unitTy | tagTy | unit | tag _ => rfl
  | pair a b iha ihb | app a b iha ihb =>
    simp only [EALTerm.ren, EALTerm.uses, iha hinj, ihb hinj]
  | fst t ih | snd t ih | tlam t ih | tapp t ih | box t ih =>
    simp only [EALTerm.ren, EALTerm.uses, ih hinj]
  | lam b ih =>
    have hinj' : ∀ a b, tyRenUp r a = tyRenUp r b → a = b := by
      intro a b hab
      cases a <;> cases b <;> simp [tyRenUp] at hab ⊢
      exact hinj _ _ hab
    simp only [EALTerm.ren, EALTerm.uses]
    exact ih hinj' (i + 1)
  | letbox e b ihe ihb =>
    have hinj' : ∀ a b, tyRenUp r a = tyRenUp r b → a = b := by
      intro a b hab
      cases a <;> cases b <;> simp [tyRenUp] at hab ⊢
      exact hinj _ _ hab
    simp only [EALTerm.ren, EALTerm.uses, ihe hinj]
    exact congrArg (e.uses i + ·) (ihb hinj' (i + 1))

theorem uses_subAt_lt {k idx : Nat} (hlt : k < idx) {v : EALTerm} (hv : v.uses k = 0) (t : EALTerm) :
    (t.subAt idx v).uses k = t.uses k := by
  induction t generalizing k idx v with
  | var j =>
    simp only [EALTerm.subAt]
    by_cases h1 : j < idx
    · simp [h1]
    · by_cases h2 : j = idx
      · subst h2
        have hne : (j == k) = false := beq_false_of_ne (by omega)
        simp [h1, EALTerm.uses, hv, hne]
      · have hne1 : (j == idx) = false := beq_false_of_ne h2
        have hne2 : (j == k) = false := beq_false_of_ne (by omega)
        have hne3 : (j - 1 == k) = false := beq_false_of_ne (by omega)
        simp [h1, hne1, EALTerm.uses, hne2, hne3]
  | type | empty | unitTy | tagTy | unit | tag _ => rfl
  | pair a b iha ihb | app a b iha ihb =>
    simp only [EALTerm.subAt, EALTerm.uses, iha hlt hv, ihb hlt hv]
  | fst t ih | snd t ih | tlam t ih | tapp t ih | box t ih =>
    simp only [EALTerm.subAt, EALTerm.uses, ih hlt hv]
  | lam b ih =>
    simp only [EALTerm.subAt, EALTerm.uses]
    have hv' : (v.ren Nat.succ).uses (k + 1) = 0 := by
      have := uses_ren_inj (fun _ _ h => Nat.succ.inj h) k v
      simpa using this.trans hv
    exact ih (by omega) hv'
  | letbox e b ihe ihb =>
    simp only [EALTerm.subAt, EALTerm.uses, ihe hlt hv]
    have hv' : (v.ren Nat.succ).uses (k + 1) = 0 := by
      have := uses_ren_inj (fun _ _ h => Nat.succ.inj h) k v
      simpa using this.trans hv
    rw [ihb (by omega) hv']

theorem uses_subAt_ge {k idx : Nat} (hge : idx ≤ k) (v t : EALTerm) :
    (t.subAt idx v).uses k = t.uses (k + 1) + t.uses idx * v.uses k := by
  induction t generalizing k idx v with
  | var j =>
    simp only [EALTerm.subAt]
    by_cases h1 : j < idx
    · have hne1 : (j == k) = false := beq_false_of_ne (by omega)
      have hne2 : (j == k + 1) = false := beq_false_of_ne (by omega)
      have hne3 : (j == idx) = false := beq_false_of_ne (by omega)
      simp [h1, EALTerm.uses, hne1, hne2, hne3]
    · by_cases h2 : j = idx
      · subst h2
        have hne : (j == k + 1) = false := beq_false_of_ne (by omega)
        simp [h1, EALTerm.uses, hne]
      · have hne1 : (j == idx) = false := beq_false_of_ne h2
        simp only [h1, ↓reduceIte, hne1, Bool.false_eq_true, EALTerm.uses, Nat.zero_mul, Nat.add_zero]
        by_cases h3 : j = k + 1
        · subst h3; simp
        · have hne2 : (j - 1 == k) = false := beq_false_of_ne (by omega)
          have hne3 : (j == k + 1) = false := beq_false_of_ne h3
          simp [hne2, hne3]
  | type | empty | unitTy | tagTy | unit | tag _ => simp [EALTerm.subAt, EALTerm.uses]
  | pair a b iha ihb | app a b iha ihb =>
    simp only [EALTerm.subAt, EALTerm.uses, iha hge, ihb hge]
    rw [Nat.add_mul]; omega
  | fst t ih | snd t ih | tlam t ih | tapp t ih | box t ih =>
    simp only [EALTerm.subAt, EALTerm.uses, ih hge]
  | lam b ih =>
    simp only [EALTerm.subAt, EALTerm.uses]
    rw [ih (by omega : idx + 1 ≤ k + 1)]
    have hr := uses_ren_inj (fun _ _ h => Nat.succ.inj h) k v
    simpa using congrArg (b.uses (k + 2) + b.uses (idx + 1) * ·) hr
  | letbox e b ihe ihb =>
    simp only [EALTerm.subAt, EALTerm.uses, ihe hge]
    rw [ihb (by omega : idx + 1 ≤ k + 1)]
    have hr : (v.ren Nat.succ).uses (k + 1) = v.uses k :=
      uses_ren_inj (fun _ _ h => Nat.succ.inj h) k v
    rw [hr, Nat.add_mul]; omega

-- ============================================================================
-- 2. EAL Stratification (`EALStrat`) & Typing with `Type : Type` (`EALTyped`)
-- ============================================================================

structure StratEntry where
  lvl  : Nat
  mode : Mode
  deriving DecidableEq, Repr, Inhabited

inductive EALStrat : List StratEntry → Nat → EALTerm → Prop
  | var    : Δ[i]? = some e → e.lvl = d → EALStrat Δ d (.var i)
  | type   : EALStrat Δ d .type
  | empty  : EALStrat Δ d .empty
  | unitTy : EALStrat Δ d .unitTy
  | tagTy  : EALStrat Δ d .tagTy
  | unit   : EALStrat Δ d .unit
  | tag    : EALStrat Δ d (.tag k)
  | pair   : EALStrat Δ d a → EALStrat Δ d b → EALStrat Δ d (.pair a b)
  | fst    : EALStrat Δ d t → EALStrat Δ d (.fst t)
  | snd    : EALStrat Δ d t → EALStrat Δ d (.snd t)
  | lam    : body.uses 0 ≤ 1 →
             EALStrat ({ lvl := d, mode := .aff } :: Δ) d body →
             EALStrat Δ d (.lam body)
  | app    : EALStrat Δ d f → EALStrat Δ d x → EALStrat Δ d (.app f x)
  | tlam   : EALStrat Δ d body → EALStrat Δ d (.tlam body)
  | tapp   : EALStrat Δ d f → EALStrat Δ d (.tapp f)
  | box    : EALStrat Δ (d + 1) e → EALStrat Δ d (.box e)
  | letbox : EALStrat Δ d e →
             EALStrat ({ lvl := d + 1, mode := .modal } :: Δ) d body →
             EALStrat Δ d (.letbox e body)

structure TypedEntry where
  ty   : EALTy
  lvl  : Nat
  mode : Mode
  deriving DecidableEq, Repr, Inhabited

def TypedEntry.toStrat (e : TypedEntry) : StratEntry :=
  { lvl := e.lvl, mode := e.mode }

def TypedEntry.shiftTy (e : TypedEntry) : TypedEntry :=
  { e with ty := e.ty.ren Nat.succ }

def TypedEntry.subTy (σ : Nat → EALTy) (e : TypedEntry) : TypedEntry :=
  { e with ty := e.ty.sub σ }

-- EAL Typing Judgment with:
--   - `Type : Type` (`EALTyped.type`)
--   - Impredicative polymorphism `∀(X : Type). B` (`tlam` / `tapp`)
--   - Affine lambdas (`uses 0 body ≤ 1`) at depth `d`
--   - Functorial EAL boxes (`box` at depth `d + 1`) and copyable modal binders (`letbox` at depth `d + 1`)
--   - NO dereliction (`!A ⊸ A`) and NO digging (`!A ⊸ !!A`)
inductive EALTyped : List TypedEntry → Nat → EALTerm → EALTy → Prop
  | var    : Γ[i]? = some e → e.lvl = d → EALTyped Γ d (.var i) e.ty
  | type   : EALTyped Γ d .type .type
  | empty  : EALTyped Γ d .empty .type
  | unitTy : EALTyped Γ d .unitTy .type
  | tagTy  : EALTyped Γ d .tagTy .type
  | unit   : EALTyped Γ d .unit .unit
  | tag    : EALTyped Γ d (.tag k) .tag
  | pair   : EALTyped Γ d a A → EALTyped Γ d b B → EALTyped Γ d (.pair a b) (.prod A B)
  | fst    : EALTyped Γ d t (.prod A B) → EALTyped Γ d (.fst t) A
  | snd    : EALTyped Γ d t (.prod A B) → EALTyped Γ d (.snd t) B
  | lam    : body.uses 0 ≤ 1 →
             EALTyped ({ ty := A, lvl := d, mode := .aff } :: Γ) d body B →
             EALTyped Γ d (.lam body) (.arr A B)
  | app    : EALTyped Γ d f (.arr A B) → EALTyped Γ d x A → EALTyped Γ d (.app f x) B
  | tlam   : EALTyped (Γ.map TypedEntry.shiftTy) d body B →
             EALTyped Γ d (.tlam body) (.forallT B)
  | tapp   : EALTyped Γ d f (.forallT B) →
             EALTyped Γ d (.tapp f) (B.inst C)
  | box    : EALTyped Γ (d + 1) e A → EALTyped Γ d (.box e) (.bang A)
  | letbox : EALTyped Γ d e (.bang A) →
             EALTyped ({ ty := A, lvl := d + 1, mode := .modal } :: Γ) d body B →
             EALTyped Γ d (.letbox e body) B

theorem EALTyped.toStrat {Γ : List TypedEntry} {d : Nat} {t : EALTerm} {T : EALTy}
    (ht : EALTyped Γ d t T) : EALStrat (Γ.map TypedEntry.toStrat) d t := by
  induction ht with
  | var hget hlvl =>
    exact .var (by rw [List.getElem?_map, hget]; rfl) hlvl
  | type => exact .type
  | empty => exact .empty
  | unitTy => exact .unitTy
  | tagTy => exact .tagTy
  | unit => exact .unit
  | tag => exact .tag
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | lam huses _ ih => exact .lam huses ih
  | app _ _ ihf ihx => exact .app ihf ihx
  | @tlam _ _ _ Γ0 _ ih =>
    have hmap : List.map TypedEntry.toStrat (List.map TypedEntry.shiftTy Γ0) =
                List.map TypedEntry.toStrat Γ0 := by
      rw [List.map_map]; rfl
    rw [hmap] at ih
    exact .tlam ih
  | tapp _ ih => exact .tapp ih
  | box _ ih => exact .box ih
  | letbox _ _ ihe ihb => exact .letbox ihe ihb

-- Negative theorem 1: Unboxed self-application `ω = λx. x x` is strictly untypable,
-- even with `Type : Type` and impredicative polymorphism!
def omegaTerm : EALTerm := .lam (.app (.var 0) (.var 0))

theorem omega_unstratified : ¬ EALStrat [] 0 omegaTerm := by
  intro h
  cases h with
  | lam huses _ =>
    simp [EALTerm.uses] at huses

theorem omega_untypable : ∀ T : EALTy, ¬ EALTyped [] 0 omegaTerm T := by
  intro T ht
  exact omega_unstratified ht.toStrat

-- Negative theorem 2: Attempting dereliction (`λx. letbox x in (x x)` at depth 0)
-- is also strictly rejected!
def omegaDerelictTerm : EALTerm := .lam (.letbox (.var 0) (.app (.var 0) (.var 0)))

theorem omega_derelict_untypable : ∀ T : EALTy, ¬ EALTyped [] 0 omegaDerelictTerm T := by
  intro T ht
  have hs := ht.toStrat
  cases hs with
  | lam _ hb =>
    cases hb with
    | letbox _ hb2 =>
      cases hb2 with
      | app hf _ =>
        cases hf with
        | var hget hlvl =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simp at hlvl

-- Stratification helper lemmas
theorem uses_zero_of_lt_lvl {Δ : List StratEntry} {d : Nat} {t : EALTerm}
    (hs : EALStrat Δ d t) :
    ∀ {i e}, Δ[i]? = some e → e.lvl < d → t.uses i = 0 := by
  induction hs with
  | var hget hlvl =>
    rename_i Δ0 j e0 d0
    intro i e' hget' hlt
    simp only [EALTerm.uses]
    by_cases h : j = i
    · subst h; rw [hget] at hget'; cases hget'; omega
    · simp [beq_false_of_ne h]
  | type | empty | unitTy | tagTy | unit | tag => intro _ _ _ _; rfl
  | pair _ _ iha ihb | app _ _ iha ihb =>
    intro i e hget hlt
    simp only [EALTerm.uses, iha hget hlt, ihb hget hlt]
  | fst _ ih | snd _ ih | tlam _ ih | tapp _ ih =>
    intro i e hget hlt
    exact ih hget hlt
  | lam _ _ ih =>
    intro i e hget hlt
    exact ih (i := i + 1) hget hlt
  | box _ ih =>
    intro i e hget hlt
    exact ih hget (by omega)
  | letbox _ _ ihe ihb =>
    intro i e hget hlt
    simp only [EALTerm.uses, ihe hget hlt, ihb (i := i + 1) hget hlt]

theorem uses_le_levelCount {Δ : List StratEntry} {cur : Nat} {t : EALTerm}
    (hs : EALStrat Δ cur t) :
    ∀ {i e}, Δ[i]? = some e → t.uses i ≤ t.levelCount cur e.lvl := by
  induction hs with
  | var hget hlvl =>
    rename_i Δ0 j e0 d0
    intro i e' hget'
    simp only [EALTerm.uses, EALTerm.levelCount]
    by_cases h : j = i
    · subst h; rw [hget] at hget'; cases hget'; simp [hlvl]
    · simp [beq_false_of_ne h]
  | type | empty | unitTy | tagTy | unit | tag =>
    intro _ _ _; simp [EALTerm.uses]
  | pair _ _ iha ihb | app _ _ iha ihb =>
    intro i e hget
    have ha := iha hget; have hb := ihb hget
    simp only [EALTerm.uses, EALTerm.levelCount]; omega
  | fst _ ih | snd _ ih | tlam _ ih | tapp _ ih =>
    intro i e hget
    have ht := ih hget
    simp only [EALTerm.uses, EALTerm.levelCount]; omega
  | lam _ _ ih =>
    intro i e hget
    have hb := ih (i := i + 1) hget
    simp only [EALTerm.uses, EALTerm.levelCount]; omega
  | box _ ih =>
    intro i e hget
    have he := ih hget
    simp only [EALTerm.uses, EALTerm.levelCount]; omega
  | letbox _ _ ihe ihb =>
    intro i e hget
    have he := ihe hget; have hb := ihb (i := i + 1) hget
    simp only [EALTerm.uses, EALTerm.levelCount]; omega

theorem levelCount_subAt_exact {Δ : List StratEntry} {cur : Nat} {t : EALTerm}
    (hs : EALStrat Δ cur t) :
    ∀ {idx e} (v : EALTerm) (k : Nat),
      Δ[idx]? = some e →
      (t.subAt idx v).levelCount cur k + (if e.lvl == k then t.uses idx else 0) =
        t.levelCount cur k + t.uses idx * v.levelCount e.lvl k := by
  induction hs with
  | var hget hlvl =>
    rename_i j e0 d0
    intro idx e v k hidx
    simp only [EALTerm.subAt, EALTerm.uses]
    by_cases h1 : j < idx
    · have hne : (j == idx) = false := beq_false_of_ne (by omega)
      simp [h1, hne, EALTerm.levelCount]
    · by_cases h2 : j = idx
      · subst h2
        rw [hget] at hidx; cases hidx
        simp [h1, EALTerm.levelCount, hlvl, Nat.add_comm]
      · have hne : (j == idx) = false := beq_false_of_ne h2
        simp [h1, hne, EALTerm.levelCount]
  | type | empty | unitTy | tagTy | unit | tag =>
    intro _ _ _ _ _; simp [EALTerm.subAt, EALTerm.uses]
  | pair _ _ iha ihb | app _ _ iha ihb =>
    intro idx e v k hidx
    have ha := iha v k hidx
    have hb := ihb v k hidx
    simp only [EALTerm.subAt, EALTerm.levelCount, EALTerm.uses]
    rw [Nat.add_mul]
    split at ha <;> split at hb <;> simp_all <;> omega
  | fst _ ih | snd _ ih | tlam _ ih | tapp _ ih =>
    intro idx e v k hidx
    have ht := ih v k hidx
    simp only [EALTerm.subAt, EALTerm.levelCount, EALTerm.uses]
    omega
  | lam _ _ ih =>
    intro idx e v k hidx
    have hb := ih (idx := idx + 1) (v.ren Nat.succ) k hidx
    rw [levelCount_ren] at hb
    simp only [EALTerm.subAt, EALTerm.levelCount, EALTerm.uses]
    omega
  | box _ ih =>
    intro idx e v k hidx
    have he := ih v k hidx
    simp only [EALTerm.subAt, EALTerm.levelCount, EALTerm.uses]
    omega
  | letbox _ _ ihe ihb =>
    intro idx e v k hidx
    have he := ihe v k hidx
    have hb := ihb (idx := idx + 1) (v.ren Nat.succ) k hidx
    rw [levelCount_ren] at hb
    simp only [EALTerm.subAt, EALTerm.levelCount, EALTerm.uses]
    rw [Nat.add_mul]
    split at he <;> split at hb <;> simp_all <;> omega

-- Renaming & Weakening for EALStrat and EALTyped
theorem eal_strat_ren {Δ Δ' : List StratEntry} {d : Nat} {t : EALTerm}
    (hs : EALStrat Δ d t) :
    ∀ {r : Nat → Nat},
      (∀ i e, Δ[i]? = some e → Δ'[r i]? = some e) →
      (∀ b Δ0 d0, EALStrat Δ0 d0 b → True) →
      (∀ i j, r i = r j → i = j) →
      EALStrat Δ' d (t.ren r) := by
  induction hs generalizing Δ' with
  | var hget hlvl =>
    intro r hr _ _
    exact .var (hr _ _ hget) hlvl
  | type => intro _ _ _ _; exact .type
  | empty => intro _ _ _ _; exact .empty
  | unitTy => intro _ _ _ _; exact .unitTy
  | tagTy => intro _ _ _ _; exact .tagTy
  | unit => intro _ _ _ _; exact .unit
  | tag => intro _ _ _ _; exact .tag
  | pair _ _ iha ihb =>
    intro r hr htr hinj
    exact .pair (iha hr htr hinj) (ihb hr htr hinj)
  | fst _ ih => intro r hr htr hinj; exact .fst (ih hr htr hinj)
  | snd _ ih => intro r hr htr hinj; exact .snd (ih hr htr hinj)
  | lam huses _ ih =>
    rename_i d0 Δ0 body _
    intro r hr htr hinj
    have hinj' : ∀ a b, tyRenUp r a = tyRenUp r b → a = b := by
      intro a b hab
      cases a <;> cases b <;> simp [tyRenUp] at hab ⊢
      exact hinj _ _ hab
    have huses' : (body.ren (tyRenUp r)).uses 0 ≤ 1 := by
      have heq := uses_ren_inj hinj' 0 body
      simp only [tyRenUp] at heq
      rw [heq]; exact huses
    refine .lam huses' (ih (r := tyRenUp r) ?_ htr hinj')
    intro i e hi
    cases i with
    | zero => exact hi
    | succ j => exact hr j e hi
  | app _ _ ihf ihx =>
    intro r hr htr hinj
    exact .app (ihf hr htr hinj) (ihx hr htr hinj)
  | tlam _ ih => intro r hr htr hinj; exact .tlam (ih hr htr hinj)
  | tapp _ ih => intro r hr htr hinj; exact .tapp (ih hr htr hinj)
  | box _ ih => intro r hr htr hinj; exact .box (ih hr htr hinj)
  | letbox _ _ ihe ihb =>
    intro r hr htr hinj
    have hinj' : ∀ a b, tyRenUp r a = tyRenUp r b → a = b := by
      intro a b hab
      cases a <;> cases b <;> simp [tyRenUp] at hab ⊢
      exact hinj _ _ hab
    refine .letbox (ihe hr htr hinj) (ihb (r := tyRenUp r) ?_ htr hinj')
    intro i e hi
    cases i with
    | zero => exact hi
    | succ j => exact hr j e hi

theorem eal_strat_ren_inj {Δ Δ' : List StratEntry} {d : Nat} {t : EALTerm}
    (hs : EALStrat Δ d t) {r : Nat → Nat}
    (hr : ∀ i e, Δ[i]? = some e → Δ'[r i]? = some e)
    (hinj : ∀ i j, r i = r j → i = j) :
    EALStrat Δ' d (t.ren r) :=
  eal_strat_ren hs hr (fun _ _ _ _ => trivial) hinj

theorem eal_typed_ren_inj {Γ Γ' : List TypedEntry} {d : Nat} {t : EALTerm} {T : EALTy}
    (ht : EALTyped Γ d t T) :
    ∀ {r : Nat → Nat},
      (∀ i e, Γ[i]? = some e → Γ'[r i]? = some e) →
      (∀ i j, r i = r j → i = j) →
      EALTyped Γ' d (t.ren r) T := by
  induction ht generalizing Γ' with
  | var hget hlvl =>
    intro r hr _; exact .var (hr _ _ hget) hlvl
  | type => intro _ _ _; exact .type
  | empty => intro _ _ _; exact .empty
  | unitTy => intro _ _ _; exact .unitTy
  | tagTy => intro _ _ _; exact .tagTy
  | unit => intro _ _ _; exact .unit
  | tag => intro _ _ _; exact .tag
  | pair _ _ iha ihb => intro r hr hinj; exact .pair (iha hr hinj) (ihb hr hinj)
  | fst _ ih => intro r hr hinj; exact .fst (ih hr hinj)
  | snd _ ih => intro r hr hinj; exact .snd (ih hr hinj)
  | lam huses _ ih =>
    rename_i A0 d0 Γ0 body B0 _
    intro r hr hinj
    have hinj' : ∀ a b, tyRenUp r a = tyRenUp r b → a = b := by
      intro a b hab
      cases a <;> cases b <;> simp [tyRenUp] at hab ⊢
      exact hinj _ _ hab
    have huses' : (body.ren (tyRenUp r)).uses 0 ≤ 1 := by
      have heq := uses_ren_inj hinj' 0 body
      simp only [tyRenUp] at heq
      rw [heq]; exact huses
    refine .lam huses' (ih (r := tyRenUp r) ?_ hinj')
    intro i e hi
    cases i with
    | zero => exact hi
    | succ j => exact hr j e hi
  | app _ _ ihf ihx => intro r hr hinj; exact .app (ihf hr hinj) (ihx hr hinj)
  | tlam _ ih =>
    intro r hr hinj
    refine .tlam (ih (r := r) ?_ hinj)
    intro i e hi
    rw [List.getElem?_map] at hi ⊢
    simp only [Option.map_eq_some_iff] at hi
    obtain ⟨e0, h0, rfl⟩ := hi
    rw [hr i e0 h0]
    rfl
  | tapp _ ih => intro r hr hinj; exact .tapp (ih hr hinj)
  | box _ ih => intro r hr hinj; exact .box (ih hr hinj)
  | letbox _ _ ihe ihb =>
    intro r hr hinj
    have hinj' : ∀ a b, tyRenUp r a = tyRenUp r b → a = b := by
      intro a b hab
      cases a <;> cases b <;> simp [tyRenUp] at hab ⊢
      exact hinj _ _ hab
    refine .letbox (ihe hr hinj) (ihb (r := tyRenUp r) ?_ hinj')
    intro i e hi
    cases i with
    | zero => exact hi
    | succ j => exact hr j e hi

theorem eal_typed_tySub {Γ : List TypedEntry} {d : Nat} {t : EALTerm} {T : EALTy}
    (ht : EALTyped Γ d t T) :
    ∀ σ : Nat → EALTy, EALTyped (Γ.map (TypedEntry.subTy σ)) d t (T.sub σ) := by
  induction ht with
  | var hget hlvl =>
    rename_i Γ0 i e0 d0
    intro σ
    exact .var (e := e0.subTy σ) (by rw [List.getElem?_map, hget]; rfl) hlvl
  | type => intro _; exact .type
  | empty => intro _; exact .empty
  | unitTy => intro _; exact .unitTy
  | tagTy => intro _; exact .tagTy
  | unit => intro _; exact .unit
  | tag => intro _; exact .tag
  | pair _ _ iha ihb => intro σ; exact .pair (iha σ) (ihb σ)
  | fst _ ih => intro σ; exact .fst (ih σ)
  | snd _ ih => intro σ; exact .snd (ih σ)
  | lam huses _ ih => intro σ; exact .lam huses (ih σ)
  | app _ _ ihf ihx => intro σ; exact .app (ihf σ) (ihx σ)
  | @tlam _ _ _ Γ0 _ ih =>
    intro σ
    refine .tlam ?_
    have hmap : List.map TypedEntry.shiftTy (List.map (TypedEntry.subTy σ) Γ0) =
                List.map (TypedEntry.subTy (tySubUp σ)) (List.map TypedEntry.shiftTy Γ0) := by
      rw [List.map_map, List.map_map]
      congr 1; funext e
      simp only [Function.comp, TypedEntry.shiftTy, TypedEntry.subTy]
      congr 1
      rw [ealty_ren_sub, ealty_sub_ren]
      rfl
    rw [hmap]
    exact ih (tySubUp σ)
  | tapp _ ih =>
    intro σ
    rw [ealty_inst_sub]
    exact .tapp (ih σ)
  | box _ ih => intro σ; exact .box (ih σ)
  | letbox _ _ ihe ihb => intro σ; exact .letbox (ihe σ) (ihb σ)

-- Single-variable substitution lemma for `EALStrat` and `EALTyped`.
theorem getElem?_append_split {α : Type} (l1 l2 : List α) (e : α) (j : Nat) :
    (l1 ++ e :: l2)[j]? =
      if j < l1.length then l1[j]?
      else if j == l1.length then some e
      else l2[j - l1.length - 1]? := by
  by_cases h1 : j < l1.length
  · simp [h1, List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega : l1.length ≤ j)]
    by_cases h2 : j = l1.length
    · subst h2; simp
    · have hne : (j == l1.length) = false := beq_false_of_ne h2
      have hpos : j - l1.length = (j - l1.length - 1) + 1 := by omega
      simp only [h1, ↓reduceIte, hne, Bool.false_eq_true]
      rw [hpos]; rfl

theorem getElem?_append_sub {α : Type} (l1 l2 : List α) (j : Nat) :
    (l1 ++ l2)[j]? =
      if j < l1.length then l1[j]?
      else l2[j - l1.length]? := by
  by_cases h1 : j < l1.length
  · simp [h1, List.getElem?_append_left h1]
  · simp [h1, List.getElem?_append_right (by omega : l1.length ≤ j)]

theorem eal_strat_subAt {Δ : List StratEntry} {d : Nat} {t : EALTerm}
    (hs : EALStrat Δ d t) :
    ∀ {Δ1 Δ2 e v},
      Δ = Δ1 ++ e :: Δ2 →
      EALStrat (Δ1 ++ Δ2) e.lvl v →
      EALStrat (Δ1 ++ Δ2) d (t.subAt Δ1.length v) := by
  induction hs with
  | var hget hlvl =>
    rename_i j e0 d0
    intro Δ1 Δ2 e v heq hv
    subst heq
    rw [getElem?_append_split] at hget
    simp only [EALTerm.subAt]
    by_cases h1 : j < Δ1.length
    · simp only [h1, ↓reduceIte] at hget ⊢
      exact .var (by rw [List.getElem?_append_left h1]; exact hget) hlvl
    · by_cases h2 : j = Δ1.length
      · subst h2
        simp only [h1, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hget ⊢
        subst hget; subst hlvl; exact hv
      · have hne : (j == Δ1.length) = false := beq_false_of_ne h2
        simp only [h1, ↓reduceIte, hne, Bool.false_eq_true] at hget ⊢
        refine .var ?_ hlvl
        rw [List.getElem?_append_right (by omega : Δ1.length ≤ j - 1)]
        have hsub : j - 1 - Δ1.length = j - Δ1.length - 1 := by omega
        rw [hsub]; exact hget
  | type => intro _ _ _ _ _ _; exact .type
  | empty => intro _ _ _ _ _ _; exact .empty
  | unitTy => intro _ _ _ _ _ _; exact .unitTy
  | tagTy => intro _ _ _ _ _ _; exact .tagTy
  | unit => intro _ _ _ _ _ _; exact .unit
  | tag => intro _ _ _ _ _ _; exact .tag
  | pair _ _ iha ihb => intro Δ1 Δ2 e v heq hv; exact .pair (iha heq hv) (ihb heq hv)
  | fst _ ih => intro Δ1 Δ2 e v heq hv; exact .fst (ih heq hv)
  | snd _ ih => intro Δ1 Δ2 e v heq hv; exact .snd (ih heq hv)
  | lam huses _ ih =>
    rename_i d0 Δ0 body _
    intro Δ1 Δ2 e v heq hv
    subst heq
    have hv' : EALStrat (({ lvl := d0, mode := .aff } :: Δ1) ++ Δ2) e.lvl (v.ren Nat.succ) :=
      eal_strat_ren_inj hv (fun i e0 hi => hi) (fun _ _ h => Nat.succ.inj h)
    have hv0 : (v.ren Nat.succ).uses 0 = 0 := uses_ren_of_not_hit (fun j => Nat.succ_ne_zero j) v
    have huses' : (body.subAt (Δ1.length + 1) (v.ren Nat.succ)).uses 0 ≤ 1 := by
      rw [uses_subAt_lt (Nat.zero_lt_succ _) hv0]; exact huses
    exact .lam huses' (ih (Δ1 := { lvl := d0, mode := .aff } :: Δ1) (Δ2 := Δ2) rfl hv')
  | app _ _ ihf ihx => intro Δ1 Δ2 e v heq hv; exact .app (ihf heq hv) (ihx heq hv)
  | tlam _ ih => intro Δ1 Δ2 e v heq hv; exact .tlam (ih heq hv)
  | tapp _ ih => intro Δ1 Δ2 e v heq hv; exact .tapp (ih heq hv)
  | box _ ih => intro Δ1 Δ2 e v heq hv; exact .box (ih heq hv)
  | letbox _ _ ihe ihb =>
    rename_i Δ0 d0 e0 b0 _ _
    intro Δ1 Δ2 e v heq hv
    subst heq
    have hv' : EALStrat (({ lvl := d0 + 1, mode := .modal } :: Δ1) ++ Δ2) e.lvl (v.ren Nat.succ) :=
      eal_strat_ren_inj hv (fun i e0 hi => hi) (fun _ _ h => Nat.succ.inj h)
    exact .letbox (ihe rfl hv) (ihb (Δ1 := { lvl := d0 + 1, mode := .modal } :: Δ1) (Δ2 := Δ2) rfl hv')

theorem eal_typed_subAt {Γ : List TypedEntry} {d : Nat} {t : EALTerm} {T : EALTy}
    (ht : EALTyped Γ d t T) :
    ∀ {Γ1 Γ2 e v},
      Γ = Γ1 ++ e :: Γ2 →
      EALTyped (Γ1 ++ Γ2) e.lvl v e.ty →
      EALTyped (Γ1 ++ Γ2) d (t.subAt Γ1.length v) T := by
  induction ht with
  | var hget hlvl =>
    rename_i j e0 d0
    intro Γ1 Γ2 e v heq hv
    subst heq
    rw [getElem?_append_split] at hget
    simp only [EALTerm.subAt]
    by_cases h1 : j < Γ1.length
    · simp only [h1, ↓reduceIte] at hget ⊢
      exact .var (by rw [List.getElem?_append_left h1]; exact hget) hlvl
    · by_cases h2 : j = Γ1.length
      · subst h2
        simp only [h1, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hget ⊢
        subst hget; subst hlvl; exact hv
      · have hne : (j == Γ1.length) = false := beq_false_of_ne h2
        simp only [h1, ↓reduceIte, hne, Bool.false_eq_true] at hget ⊢
        refine .var ?_ hlvl
        rw [List.getElem?_append_right (by omega : Γ1.length ≤ j - 1)]
        have hsub : j - 1 - Γ1.length = j - Γ1.length - 1 := by omega
        rw [hsub]; exact hget
  | type => intro _ _ _ _ _ _; exact .type
  | empty => intro _ _ _ _ _ _; exact .empty
  | unitTy => intro _ _ _ _ _ _; exact .unitTy
  | tagTy => intro _ _ _ _ _ _; exact .tagTy
  | unit => intro _ _ _ _ _ _; exact .unit
  | tag => intro _ _ _ _ _ _; exact .tag
  | pair _ _ iha ihb => intro Γ1 Γ2 e v heq hv; exact .pair (iha heq hv) (ihb heq hv)
  | fst _ ih => intro Γ1 Γ2 e v heq hv; exact .fst (ih heq hv)
  | snd _ ih => intro Γ1 Γ2 e v heq hv; exact .snd (ih heq hv)
  | lam huses _ ih =>
    rename_i A0 d0 Γ0 body B0 _
    intro Γ1 Γ2 e v heq hv
    subst heq
    have hv' : EALTyped (({ ty := A0, lvl := d0, mode := .aff } :: Γ1) ++ Γ2) e.lvl (v.ren Nat.succ) e.ty :=
      eal_typed_ren_inj hv (fun i e0 hi => hi) (fun _ _ h => Nat.succ.inj h)
    have hv0 : (v.ren Nat.succ).uses 0 = 0 := uses_ren_of_not_hit (fun j => Nat.succ_ne_zero j) v
    have huses' : (body.subAt (Γ1.length + 1) (v.ren Nat.succ)).uses 0 ≤ 1 := by
      rw [uses_subAt_lt (Nat.zero_lt_succ _) hv0]; exact huses
    exact .lam huses' (ih (Γ1 := { ty := A0, lvl := d0, mode := .aff } :: Γ1) (Γ2 := Γ2) rfl hv')
  | app _ _ ihf ihx => intro Γ1 Γ2 e v heq hv; exact .app (ihf heq hv) (ihx heq hv)
  | tlam _ ih =>
    intro Γ1 Γ2 e v heq hv
    subst heq
    have hmap : List.map TypedEntry.shiftTy (Γ1 ++ e :: Γ2) =
                List.map TypedEntry.shiftTy Γ1 ++ e.shiftTy :: List.map TypedEntry.shiftTy Γ2 := by
      simp
    have hv' : EALTyped (List.map TypedEntry.shiftTy Γ1 ++ List.map TypedEntry.shiftTy Γ2)
                        e.lvl v (e.ty.ren Nat.succ) := by
      have := eal_typed_tySub hv (fun i => .tvar (i + 1))
      have heq1 : ∀ T : EALTy, T.sub (fun i => .tvar (i + 1)) = T.ren Nat.succ := by
        intro T
        have h1 := ealty_sub_ren EALTy.tvar Nat.succ T
        rw [ealty_sub_tvar] at h1
        exact h1.symm
      have heq2 : List.map (TypedEntry.subTy (fun i => .tvar (i + 1))) (Γ1 ++ Γ2) =
                  List.map TypedEntry.shiftTy Γ1 ++ List.map TypedEntry.shiftTy Γ2 := by
        rw [List.map_append]; congr 1 <;> (congr 1; funext x; simp [TypedEntry.subTy, TypedEntry.shiftTy, heq1])
      rw [heq2, heq1] at this
      exact this
    have hres := ih hmap hv'
    simp only [List.length_map, ← List.map_append] at hres
    exact .tlam hres
  | tapp _ ih => intro Γ1 Γ2 e v heq hv; exact .tapp (ih heq hv)
  | box _ ih => intro Γ1 Γ2 e v heq hv; exact .box (ih heq hv)
  | letbox _ _ ihe ihb =>
    rename_i Γ0 d0 e0 A0 b0 B0 _ _
    intro Γ1 Γ2 e v heq hv
    subst heq
    have hv' : EALTyped (({ ty := A0, lvl := d0 + 1, mode := .modal } :: Γ1) ++ Γ2) e.lvl (v.ren Nat.succ) e.ty :=
      eal_typed_ren_inj hv (fun i e0 hi => hi) (fun _ _ h => Nat.succ.inj h)
    exact .letbox (ihe rfl hv) (ihb (Γ1 := { ty := A0, lvl := d0 + 1, mode := .modal } :: Γ1) (Γ2 := Γ2) rfl hv')

-- ============================================================================
-- 3. Operational Semantics, Subject Reduction, and Progress
-- ============================================================================

-- Full (arbitrary-order) EAL β/letbox/projection reduction.
inductive EALStep : EALTerm → EALTerm → Prop
  | beta        : EALStep (.app (.lam b) x) (b.inst1 x)
  | tbeta       : EALStep (.tapp (.tlam b)) b
  | letbox_beta : EALStep (.letbox (.box v) b) (b.inst1 v)
  | fst_beta    : EALStep (.fst (.pair a b)) a
  | snd_beta    : EALStep (.snd (.pair a b)) b
  | pair_a      : EALStep a a' → EALStep (.pair a b) (.pair a' b)
  | pair_b      : EALStep b b' → EALStep (.pair a b) (.pair a b')
  | fst_s       : EALStep t t' → EALStep (.fst t) (.fst t')
  | snd_s       : EALStep t t' → EALStep (.snd t) (.snd t')
  | lam_s       : EALStep b b' → EALStep (.lam b) (.lam b')
  | app_f       : EALStep f f' → EALStep (.app f x) (.app f' x)
  | app_x       : EALStep x x' → EALStep (.app f x) (.app f x')
  | tlam_s      : EALStep b b' → EALStep (.tlam b) (.tlam b')
  | tapp_s      : EALStep f f' → EALStep (.tapp f) (.tapp f')
  | box_s       : EALStep e e' → EALStep (.box e) (.box e')
  | letbox_e    : EALStep e e' → EALStep (.letbox e b) (.letbox e' b)
  | letbox_b    : EALStep b b' → EALStep (.letbox e b) (.letbox e b')

inductive EALSteps : EALTerm → EALTerm → Prop
  | refl : EALSteps t t
  | step : EALStep t u → EALSteps u v → EALSteps t v

theorem ealSteps_trans {a b c : EALTerm} (h1 : EALSteps a b) (h2 : EALSteps b c) :
    EALSteps a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem eal_step_uses_le {Δ : List StratEntry} {d : Nat} {t t' : EALTerm}
    (hs : EALStrat Δ d t) (hstep : EALStep t t') :
    ∀ {i e}, Δ[i]? = some e → e.lvl ≤ d → t'.uses i ≤ t.uses i := by
  induction hstep generalizing Δ d with
  | beta =>
    rename_i b x
    intro i e _ _
    cases hs with
    | app hf hx =>
      cases hf with
      | lam huses _ =>
        simp only [EALTerm.inst1, EALTerm.uses]
        rw [uses_subAt_ge (Nat.zero_le i)]
        have : b.uses 0 * x.uses i ≤ x.uses i := by
          cases h0 : b.uses 0 with
          | zero => simp
          | succ n =>
            have hn : n = 0 := by omega
            rw [hn]; simp
        omega
  | tbeta =>
    intro i _ _ _; simp [EALTerm.uses]
  | letbox_beta =>
    intro i e hget hle
    cases hs with
    | letbox he _ =>
      cases he with
      | box hv =>
        simp only [EALTerm.inst1, EALTerm.uses]
        rw [uses_subAt_ge (Nat.zero_le i)]
        have hv0 : EALTerm.uses i _ = 0 := uses_zero_of_lt_lvl hv hget (by omega)
        rw [hv0]; simp
  | fst_beta =>
    intro i _ _ _; simp [EALTerm.uses]
  | snd_beta =>
    intro i _ _ _; simp [EALTerm.uses]
  | pair_a _ ih =>
    intro i e hget hle
    cases hs with
    | pair ha _ =>
      have := ih ha hget hle; simp only [EALTerm.uses]; omega
  | pair_b _ ih =>
    intro i e hget hle
    cases hs with
    | pair _ hb =>
      have := ih hb hget hle; simp only [EALTerm.uses]; omega
  | fst_s _ ih =>
    intro i e hget hle; cases hs with | fst h => exact ih h hget hle
  | snd_s _ ih =>
    intro i e hget hle; cases hs with | snd h => exact ih h hget hle
  | lam_s _ ih =>
    intro i e hget hle
    cases hs with
    | lam _ hb => exact ih hb (i := i + 1) hget hle
  | app_f _ ih =>
    intro i e hget hle
    cases hs with
    | app hf _ => have := ih hf hget hle; simp only [EALTerm.uses]; omega
  | app_x _ ih =>
    intro i e hget hle
    cases hs with
    | app _ hx => have := ih hx hget hle; simp only [EALTerm.uses]; omega
  | tlam_s _ ih =>
    intro i e hget hle; cases hs with | tlam h => exact ih h hget hle
  | tapp_s _ ih =>
    intro i e hget hle; cases hs with | tapp h => exact ih h hget hle
  | box_s _ ih =>
    intro i e hget hle
    cases hs with
    | box h => exact ih h hget (by omega)
  | letbox_e _ ih =>
    intro i e hget hle
    cases hs with
    | letbox he _ => have := ih he hget hle; simp only [EALTerm.uses]; omega
  | letbox_b _ ih =>
    intro i e hget hle
    cases hs with
    | letbox _ hb =>
      have := ih hb (i := i + 1) hget hle; simp only [EALTerm.uses]; omega

theorem eal_strat_preservation {Δ : List StratEntry} {d : Nat} {t t' : EALTerm}
    (hs : EALStrat Δ d t) (hstep : EALStep t t') : EALStrat Δ d t' := by
  induction hstep generalizing Δ d with
  | beta =>
    cases hs with
    | app hf hx =>
      cases hf with
      | lam _ hb => exact eal_strat_subAt hb (Δ1 := []) rfl hx
  | tbeta =>
    cases hs with
    | tapp hf => cases hf with | tlam hb => exact hb
  | letbox_beta =>
    cases hs with
    | letbox he hb =>
      cases he with
      | box hv => exact eal_strat_subAt hb (Δ1 := []) rfl hv
  | fst_beta =>
    cases hs with
    | fst hp => cases hp with | pair ha _ => exact ha
  | snd_beta =>
    cases hs with
    | snd hp => cases hp with | pair _ hb => exact hb
  | pair_a _ ih => cases hs with | pair ha hb => exact .pair (ih ha) hb
  | pair_b _ ih => cases hs with | pair ha hb => exact .pair ha (ih hb)
  | fst_s _ ih => cases hs with | fst h => exact .fst (ih h)
  | snd_s _ ih => cases hs with | snd h => exact .snd (ih h)
  | lam_s hstep ih =>
    cases hs with
    | lam huses hb =>
      have hle : _ ≤ _ := eal_step_uses_le hb hstep (i := 0) rfl (Nat.le_refl d)
      exact .lam (Nat.le_trans hle huses) (ih hb)
  | app_f _ ih => cases hs with | app hf hx => exact .app (ih hf) hx
  | app_x _ ih => cases hs with | app hf hx => exact .app hf (ih hx)
  | tlam_s _ ih => cases hs with | tlam h => exact .tlam (ih h)
  | tapp_s _ ih => cases hs with | tapp h => exact .tapp (ih h)
  | box_s _ ih => cases hs with | box h => exact .box (ih h)
  | letbox_e _ ih => cases hs with | letbox he hb => exact .letbox (ih he) hb
  | letbox_b _ ih => cases hs with | letbox he hb => exact .letbox he (ih hb)

theorem eal_subject_reduction {Γ : List TypedEntry} {d : Nat} {t t' : EALTerm} {T : EALTy}
    (ht : EALTyped Γ d t T) (hstep : EALStep t t') : EALTyped Γ d t' T := by
  induction hstep generalizing Γ d T with
  | beta =>
    cases ht with
    | app hf hx =>
      cases hf with
      | lam _ hb => exact eal_typed_subAt hb (Γ1 := []) rfl hx
  | tbeta =>
    cases ht with
    | tapp hf =>
      rename_i B C
      cases hf with
      | tlam hb =>
        have hsub := eal_typed_tySub hb (fun | 0 => C | i + 1 => .tvar i)
        have hctx : List.map (TypedEntry.subTy (fun | 0 => C | i + 1 => .tvar i))
                      (List.map TypedEntry.shiftTy Γ) = Γ := by
          rw [List.map_map]
          have hid : (TypedEntry.subTy (fun | 0 => C | i + 1 => .tvar i) ∘ TypedEntry.shiftTy) = id := by
            funext e
            simp only [Function.comp, TypedEntry.subTy, TypedEntry.shiftTy, id]
            have : (e.ty.ren Nat.succ).sub (fun | 0 => C | i + 1 => .tvar i) = e.ty :=
              ealty_inst_ren_succ e.ty C
            rw [this]
          rw [hid, List.map_id]
        rw [hctx] at hsub
        exact hsub
  | letbox_beta =>
    cases ht with
    | letbox he hb =>
      cases he with
      | box hv => exact eal_typed_subAt hb (Γ1 := []) rfl hv
  | fst_beta =>
    cases ht with
    | fst hp => cases hp with | pair ha _ => exact ha
  | snd_beta =>
    cases ht with
    | snd hp => cases hp with | pair _ hb => exact hb
  | pair_a _ ih => cases ht with | pair ha hb => exact .pair (ih ha) hb
  | pair_b _ ih => cases ht with | pair ha hb => exact .pair ha (ih hb)
  | fst_s _ ih => cases ht with | fst h => exact .fst (ih h)
  | snd_s _ ih => cases ht with | snd h => exact .snd (ih h)
  | lam_s hstep ih =>
    cases ht with
    | lam huses hb =>
      have hle := eal_step_uses_le hb.toStrat hstep (i := 0) rfl (Nat.le_refl d)
      exact .lam (Nat.le_trans hle huses) (ih hb)
  | app_f _ ih => cases ht with | app hf hx => exact .app (ih hf) hx
  | app_x _ ih => cases ht with | app hf hx => exact .app hf (ih hx)
  | tlam_s _ ih => cases ht with | tlam h => exact .tlam (ih h)
  | tapp_s _ ih => cases ht with | tapp h => exact .tapp (ih h)
  | box_s _ ih => cases ht with | box h => exact .box (ih h)
  | letbox_e _ ih => cases ht with | letbox he hb => exact .letbox (ih he) hb
  | letbox_b _ ih => cases ht with | letbox he hb => exact .letbox he (ih hb)

inductive IsHeadVal : EALTerm → Prop
  | type   : IsHeadVal .type
  | empty  : IsHeadVal .empty
  | unitTy : IsHeadVal .unitTy
  | tagTy  : IsHeadVal .tagTy
  | unit   : IsHeadVal .unit
  | tag    : IsHeadVal (.tag k)
  | pair   : IsHeadVal (.pair a b)
  | lam    : IsHeadVal (.lam b)
  | tlam   : IsHeadVal (.tlam b)
  | box    : IsHeadVal (.box e)

theorem canonical_empty {d : Nat} {v : EALTerm} (hv : IsHeadVal v) (ht : EALTyped [] d v .empty) :
    False := by
  cases hv <;> cases ht

theorem eal_progress {d : Nat} {t : EALTerm} {T : EALTy} (ht : EALTyped [] d t T) :
    IsHeadVal t ∨ ∃ t', EALStep t t' := by
  generalize hctx : ([] : List TypedEntry) = Γ at ht
  induction ht with
  | var hget _ => subst hctx; simp at hget
  | type => exact .inl .type
  | empty => exact .inl .empty
  | unitTy => exact .inl .unitTy
  | tagTy => exact .inl .tagTy
  | unit => exact .inl .unit
  | tag => exact .inl .tag
  | pair _ _ _ _ => exact .inl .pair
  | lam _ _ _ => exact .inl .lam
  | tlam _ _ => exact .inl .tlam
  | box _ _ => exact .inl .box
  | fst hp ih =>
    subst hctx
    rcases ih rfl with hv | ⟨p', hs⟩
    · cases hv <;> cases hp
      exact .inr ⟨_, .fst_beta⟩
    · exact .inr ⟨.fst p', .fst_s hs⟩
  | snd hp ih =>
    subst hctx
    rcases ih rfl with hv | ⟨p', hs⟩
    · cases hv <;> cases hp
      exact .inr ⟨_, .snd_beta⟩
    · exact .inr ⟨.snd p', .snd_s hs⟩
  | app hf _ ihf _ =>
    subst hctx
    rcases ihf rfl with hv | ⟨f', hs⟩
    · cases hv <;> cases hf
      exact .inr ⟨_, .beta⟩
    · exact .inr ⟨.app f' _, .app_f hs⟩
  | tapp hf ih =>
    subst hctx
    rcases ih rfl with hv | ⟨f', hs⟩
    · cases hv <;> cases hf
      exact .inr ⟨_, .tbeta⟩
    · exact .inr ⟨.tapp f', .tapp_s hs⟩
  | letbox he _ ihe _ =>
    subst hctx
    rcases ihe rfl with hv | ⟨e', hs⟩
    · cases hv <;> cases he
      exact .inr ⟨_, .letbox_beta⟩
    · exact .inr ⟨.letbox e' _, .letbox_e hs⟩

-- ============================================================================
-- 4. Assumption-Free Elementary-Time Strong Normalization & Consistency
-- ============================================================================

-- Explicit elementary tower function: tower 0 n = n, tower (k + 1) n = 2 ^ (tower k n).
def tower : Nat → Nat → Nat
  | 0,     n => n
  | k + 1, n => 2 ^ tower k n

-- Level-weighted reduction potential for depth profile `f : Nat → Nat` up to max depth `D`.
def levelPot (f : Nat → Nat) : Nat → Nat
  | 0     => f 0
  | k + 1 => (f (k + 1) + levelPot f k + 2) ^ (2 ^ levelPot f k)

def termPot (D : Nat) (t : EALTerm) : Nat :=
  levelPot (t.levelCount 0) D

theorem pow_lt_pow_left {a b n : Nat} (hab : a < b) (hn : 0 < n) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hab
    | succ k =>
      have h1 : a ^ (k + 1) < b ^ (k + 1) := ih (Nat.zero_lt_succ k)
      have hbpos : 0 < b := by omega
      simp only [Nat.pow_succ]
      have h2 : a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have h3 : a ^ (k + 1) * b < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right h1 hbpos
      exact Nat.lt_of_le_of_lt h2 h3

theorem pow_le_pow_right {a m n : Nat} (ha : 0 < a) (hmn : m ≤ n) : a ^ m ≤ a ^ n :=
  Nat.pow_le_pow_right ha hmn

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n :=
  Nat.pow_pos (by omega : 0 < 2)

theorem le_pow_self (a n : Nat) (hn : 0 < n) : a ≤ a ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    cases a with
    | zero => simp [Nat.zero_pow (Nat.zero_lt_succ m)]
    | succ k =>
      have h1 : 1 ≤ (k + 1) ^ m := Nat.one_le_pow m (k + 1) (Nat.zero_lt_succ k)
      calc k + 1 = 1 * (k + 1) := (Nat.one_mul _).symm
        _ ≤ (k + 1) ^ m * (k + 1) := Nat.mul_le_mul_right _ h1
        _ = (k + 1) ^ (m + 1) := (Nat.pow_succ _ _).symm

theorem levelPot_mono (f : Nat → Nat) (k : Nat) : levelPot f k ≤ levelPot f (k + 1) := by
  simp only [levelPot]
  have h1 : levelPot f k ≤ f (k + 1) + levelPot f k + 2 := by omega
  exact Nat.le_trans h1 (le_pow_self _ _ (two_pow_pos _))

theorem levelPot_mono_le (f : Nat → Nat) {i k : Nat} (hik : i ≤ k) :
    levelPot f i ≤ levelPot f k := by
  induction hik with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (levelPot_mono f _)

theorem entry_le_levelPot (f : Nat → Nat) (i : Nat) : f i ≤ levelPot f i := by
  cases i with
  | zero => exact Nat.le_refl _
  | succ m =>
    simp only [levelPot]
    have h1 : f (m + 1) ≤ f (m + 1) + levelPot f m + 2 := by omega
    exact Nat.le_trans h1 (le_pow_self _ _ (two_pow_pos _))

theorem levelPot_congr {f f' : Nat → Nat} {k : Nat} (h : ∀ j ≤ k, f' j = f j) :
    levelPot f' k = levelPot f k := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [levelPot, h (m + 1) (Nat.le_refl _), ih (fun j hj => h j (by omega))]

theorem quad_dominates (a p : Nat) : a + a * a + p + 2 < (a + p + 2) ^ 2 := by
  have : (a + p + 2) ^ 2 = (a + p + 2) * (a + p + 2) := Nat.pow_two _
  rw [this]
  have hcomm : p * a = a * p := Nat.mul_comm p a
  have hmul : (a + p + 2) * (a + p + 2) =
      a * a + 2 * (a * p) + 4 * a + p * p + 4 * p + 4 := by
    simp only [Nat.add_mul, Nat.mul_add, hcomm]; omega
  omega

theorem cross_dominates (a p : Nat) : a + p * a + p + 2 < (a + p + 2) ^ 2 := by
  have : (a + p + 2) ^ 2 = (a + p + 2) * (a + p + 2) := Nat.pow_two _
  rw [this]
  have hmul : (a + p + 2) * (a + p + 2) =
      a * a + 2 * (p * a) + 4 * a + p * p + 4 * p + 4 := by
    have hcomm : a * p = p * a := Nat.mul_comm a p
    simp only [Nat.add_mul, Nat.mul_add, hcomm]; omega
  omega

-- Core elementary decrease lemma: any step at depth `d ≤ D` strictly decreases `levelPot f D`!
theorem levelPot_strict_decrease {f f' : Nat → Nat} {d : Nat}
    (hlt : ∀ j < d, f' j = f j)
    (hdec : f' d < f d)
    (hgt : ∀ j > d, f' j ≤ f j + f (d + 1) * f j) :
    ∀ k ≥ d, levelPot f' k < levelPot f k := by
  intro k hkd
  induction k with
  | zero =>
    have hd : d = 0 := by omega
    subst hd; exact hdec
  | succ m ih =>
    by_cases heq : m + 1 = d
    · subst heq
      have hprev : levelPot f' m = levelPot f m :=
        levelPot_congr (fun j hj => hlt j (by omega))
      simp only [levelPot, hprev]
      exact pow_lt_pow_left (by omega) (two_pow_pos _)
    · have hmd : m ≥ d := by omega
      have hpm : levelPot f' m < levelPot f m := ih hmd
      have hbase : f' (m + 1) + levelPot f' m + 2 < (f (m + 1) + levelPot f m + 2) ^ 2 := by
        have hstep := hgt (m + 1) (by omega)
        by_cases hmd_eq : m = d
        · subst hmd_eq
          have hq := quad_dominates (f (m + 1)) (levelPot f m)
          omega
        · have hle1 : d + 1 ≤ m := by omega
          have hfd1 : f (d + 1) ≤ levelPot f m :=
            Nat.le_trans (entry_le_levelPot f (d + 1)) (levelPot_mono_le f hle1)
          have hmul : f (d + 1) * f (m + 1) ≤ levelPot f m * f (m + 1) :=
            Nat.mul_le_mul_right _ hfd1
          have hc := cross_dominates (f (m + 1)) (levelPot f m)
          omega
      simp only [levelPot]
      have h1 : (f' (m + 1) + levelPot f' m + 2) ^ (2 ^ levelPot f' m) <
                ((f (m + 1) + levelPot f m + 2) ^ 2) ^ (2 ^ levelPot f' m) :=
        pow_lt_pow_left hbase (two_pow_pos _)
      have h2 : ((f (m + 1) + levelPot f m + 2) ^ 2) ^ (2 ^ levelPot f' m) =
                (f (m + 1) + levelPot f m + 2) ^ (2 ^ (levelPot f' m + 1)) := by
        rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
      have h3 : (f (m + 1) + levelPot f m + 2) ^ (2 ^ (levelPot f' m + 1)) ≤
                (f (m + 1) + levelPot f m + 2) ^ (2 ^ levelPot f m) :=
        pow_le_pow_right (by omega) (pow_le_pow_right (by omega) hpm)
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

-- Elementary tower upper bound on `levelPot`.
theorem add_one_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

theorem two_mul_le_two_pow {n : Nat} (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => decide
      | succ r =>
        have h1 : 2 * (r + 2) ≤ 2 ^ (r + 2) := ih (by omega)
        have h2 : 2 ^ (r + 3) = 2 ^ (r + 2) * 2 := Nat.pow_succ 2 (r + 2)
        omega

theorem two_mul_add_two_le_two_pow_succ {n : Nat} (hn : 2 ≤ n) : 2 * n + 2 ≤ 2 ^ (n + 1) := by
  have := two_mul_le_two_pow hn
  rw [Nat.pow_succ]; omega

theorem tower_ge_self (k n : Nat) : n ≤ tower k n := by
  induction k with
  | zero => exact Nat.le_refl n
  | succ m ih =>
    simp only [tower]
    have h1 := add_one_le_two_pow (tower m n)
    omega

theorem tower_mono_right (k : Nat) {a b : Nat} (h : a ≤ b) : tower k a ≤ tower k b := by
  induction k with
  | zero => exact h
  | succ m ih => exact pow_le_pow_right (by omega) ih

theorem levelPot_le_tower {f : Nat → Nat} {s : Nat} (hs : ∀ k, f k ≤ s) (k : Nat) :
    levelPot f k ≤ tower (3 * k) (s + 2) := by
  induction k with
  | zero =>
    simp only [levelPot, tower]
    have := hs 0; omega
  | succ m ih =>
    let T := tower (3 * m) (s + 2)
    have hT2 : 2 ≤ T := Nat.le_trans (by omega : 2 ≤ s + 2) (tower_ge_self (3 * m) (s + 2))
    have hfm : f (m + 1) ≤ T := Nat.le_trans (hs (m + 1)) (Nat.le_trans (by omega) (tower_ge_self _ _))
    have hbase : f (m + 1) + levelPot f m + 2 ≤ 2 ^ (T + 1) := by
      have h1 := two_mul_add_two_le_two_pow_succ hT2
      omega
    have hexp : 2 ^ levelPot f m ≤ 2 ^ T := pow_le_pow_right (by omega) ih
    have hstep1 : (f (m + 1) + levelPot f m + 2) ^ (2 ^ levelPot f m) ≤
                  (2 ^ (T + 1)) ^ (2 ^ T) :=
      Nat.le_trans (Nat.pow_le_pow_left hbase _) (pow_le_pow_right (two_pow_pos _) hexp)
    have hstep2 : (2 ^ (T + 1)) ^ (2 ^ T) = 2 ^ ((T + 1) * 2 ^ T) := (Nat.pow_mul 2 _ _).symm
    have hstep3 : (T + 1) * 2 ^ T ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_right _ (add_one_le_two_pow T)
    have hstep4 : 2 ^ T * 2 ^ T = 2 ^ (2 * T) := by rw [← Nat.pow_add]; congr 1; omega
    have hstep5 : 2 * T ≤ 2 ^ T := two_mul_le_two_pow hT2
    have hstep6 : 2 ^ (2 * T) ≤ 2 ^ (2 ^ T) := pow_le_pow_right (by omega) hstep5
    have hstep7 : 2 ^ ((T + 1) * 2 ^ T) ≤ 2 ^ (2 ^ (2 ^ T)) :=
      pow_le_pow_right (by omega) (Nat.le_trans hstep3 (hstep4 ▸ hstep6))
    have h3 : 3 * (m + 1) = (3 * m) + 3 := by omega
    rw [h3]
    simp only [tower, levelPot]
    exact Nat.le_trans hstep1 (hstep2 ▸ hstep7)

-- Helpers: adding nonnegative context terms preserves the step-profile inequality!
theorem profile_add_const {a a' b b' c : Nat} (hstep : a' ≤ a + b * a) :
    a' + c ≤ (a + c) + (b + b') * (a + c) := by
  have hmul : b * a ≤ (b + b') * (a + c) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem profile_add_bin {a a' b c1 c2 d1 d2 : Nat} (hstep : a' ≤ a + b * a) :
    c1 + a' + c2 ≤ (c1 + a + c2) + (d1 + b + d2) * (c1 + a + c2) := by
  have hmul : b * a ≤ (d1 + b + d2) * (c1 + a + c2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem profile_add_binR {a a' b c1 c2 d1 d2 : Nat} (hstep : a' ≤ a + b * a) :
    c1 + c2 + a' ≤ (c1 + c2 + a) + (d1 + d2 + b) * (c1 + c2 + a) := by
  have hmul : b * a ≤ (d1 + d2 + b) * (c1 + c2 + a) := Nat.mul_le_mul (by omega) (by omega)
  omega

-- Depth profile behavior under a single EALStep at depth `cur`.
theorem eal_step_profile {Δ : List StratEntry} {cur : Nat} {t t' : EALTerm}
    (hs : EALStrat Δ cur t) (hstep : EALStep t t') :
    ∃ d ≥ cur,
      d ≤ cur + t.maxDepth ∧
      (∀ j < d, t'.levelCount cur j = t.levelCount cur j) ∧
      t'.levelCount cur d < t.levelCount cur d ∧
      (∀ j > d, t'.levelCount cur j ≤ t.levelCount cur j + t.levelCount cur (d + 1) * t.levelCount cur j) := by
  induction hstep generalizing Δ cur with
  | beta =>
    rename_i b x
    cases hs with
    | app hf hx =>
      cases hf with
      | lam huses hb =>
        refine ⟨cur, Nat.le_refl _, Nat.le_add_right _ _, ?_, ?_, ?_⟩
        · intro j hj
          rw [levelCount_zero_of_lt _ hj, levelCount_zero_of_lt _ hj]
        · have hex := levelCount_subAt_exact hb (idx := 0) x cur rfl
          simp only [EALTerm.inst1, EALTerm.levelCount, beq_self_eq_true, ↓reduceIte] at hex ⊢
          have hmul : b.uses 0 * x.levelCount cur cur ≤ x.levelCount cur cur := by
            have h1 := Nat.mul_le_mul_right (x.levelCount cur cur) huses
            simpa using h1
          omega
        · intro j hj
          have hex := levelCount_subAt_exact hb (idx := 0) x j rfl
          have hne : (cur == j) = false := beq_false_of_ne (by omega)
          simp only [EALTerm.inst1, EALTerm.levelCount, hne, Bool.false_eq_true, ↓reduceIte] at hex ⊢
          have hmul : b.uses 0 * x.levelCount cur j ≤ x.levelCount cur j := by
            have h1 := Nat.mul_le_mul_right (x.levelCount cur j) huses
            simpa using h1
          omega
  | tbeta =>
    refine ⟨cur, Nat.le_refl _, Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · intro j hj; rw [levelCount_zero_of_lt _ hj, levelCount_zero_of_lt _ hj]
    · simp [EALTerm.levelCount]; omega
    · intro j hj
      have hne : (cur == j) = false := beq_false_of_ne (by omega)
      simp [EALTerm.levelCount, hne]
  | letbox_beta =>
    rename_i v b
    cases hs with
    | letbox he hb =>
      cases he with
      | box hv =>
        refine ⟨cur, Nat.le_refl _, Nat.le_add_right _ _, ?_, ?_, ?_⟩
        · intro j hj; rw [levelCount_zero_of_lt _ hj, levelCount_zero_of_lt _ hj]
        · have hex := levelCount_subAt_exact hb (idx := 0) v cur rfl
          have hne : (cur + 1 == cur) = false := beq_false_of_ne (by omega)
          have hv0 : v.levelCount (cur + 1) cur = 0 := levelCount_zero_of_lt v (by omega)
          simp only [EALTerm.inst1, EALTerm.levelCount, beq_self_eq_true, ↓reduceIte, hne,
            Bool.false_eq_true, hv0, Nat.mul_zero, Nat.add_zero] at hex ⊢
          omega
        · intro j hj
          have hex := levelCount_subAt_exact hb (idx := 0) v j rfl
          have hne : (cur == j) = false := beq_false_of_ne (by omega)
          have huses : b.uses 0 ≤ b.levelCount cur (cur + 1) :=
            uses_le_levelCount hb (i := 0) rfl
          simp only [EALTerm.inst1, EALTerm.levelCount, hne, Bool.false_eq_true, ↓reduceIte] at hex ⊢
          have hne2 : (cur == cur + 1) = false := beq_false_of_ne (by omega)
          simp only [hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have h1 : (b.subAt 0 v).levelCount cur j ≤ b.levelCount cur j + b.uses 0 * v.levelCount (cur + 1) j := by
            omega
          have h2 : b.uses 0 * v.levelCount (cur + 1) j ≤
                    (v.levelCount (cur + 1) (cur + 1) + b.levelCount cur (cur + 1)) *
                    (v.levelCount (cur + 1) j + b.levelCount cur j) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
  | fst_beta =>
    refine ⟨cur, Nat.le_refl _, Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · intro j hj; rw [levelCount_zero_of_lt _ hj, levelCount_zero_of_lt _ hj]
    · simp [EALTerm.levelCount]; omega
    · intro j hj
      have hne : (cur == j) = false := beq_false_of_ne (by omega)
      simp [EALTerm.levelCount, hne]; omega
  | snd_beta =>
    refine ⟨cur, Nat.le_refl _, Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · intro j hj; rw [levelCount_zero_of_lt _ hj, levelCount_zero_of_lt _ hj]
    · simp [EALTerm.levelCount]; omega
    · intro j hj
      have hne : (cur == j) = false := beq_false_of_ne (by omega)
      simp [EALTerm.levelCount, hne]; omega
  | @pair_a a0 a'0 b0 _ ih =>
    cases hs with
    | pair ha _ =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih ha
      refine ⟨d, hge, by simp [EALTerm.maxDepth]; omega, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj; simp only [EALTerm.levelCount]; exact profile_add_bin (hgt j hj)
  | @pair_b b0 b'0 a0 _ ih =>
    cases hs with
    | pair _ hb =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih hb
      refine ⟨d, hge, by simp [EALTerm.maxDepth]; omega, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj; simp only [EALTerm.levelCount]; exact profile_add_binR (hgt j hj)
  | fst_s _ ih =>
    cases hs with
    | fst ht =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih ht
      refine ⟨d, hge, hmax, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj
        have hstep := hgt j hj
        simp only [EALTerm.levelCount]
        have h1 := profile_add_const (b' := if cur == d + 1 then 1 else 0)
                    (c := if cur == j then 1 else 0) hstep
        have hne1 : (cur == d + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (cur == j) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h1 ⊢
        exact h1
  | snd_s _ ih =>
    cases hs with
    | snd ht =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih ht
      refine ⟨d, hge, hmax, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj
        have hstep := hgt j hj
        simp only [EALTerm.levelCount]
        have h1 := profile_add_const (b' := if cur == d + 1 then 1 else 0)
                    (c := if cur == j then 1 else 0) hstep
        have hne1 : (cur == d + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (cur == j) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h1 ⊢
        exact h1
  | lam_s _ ih =>
    cases hs with
    | lam _ hb =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih hb
      refine ⟨d, hge, hmax, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj
        have hstep := hgt j hj
        simp only [EALTerm.levelCount]
        have h1 := profile_add_const (b' := if cur == d + 1 then 1 else 0)
                    (c := if cur == j then 1 else 0) hstep
        have hne1 : (cur == d + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (cur == j) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h1 ⊢
        exact h1
  | @app_f f0 f'0 x0 _ ih =>
    cases hs with
    | app hf _ =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih hf
      refine ⟨d, hge, by simp [EALTerm.maxDepth]; omega, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj; simp only [EALTerm.levelCount]; exact profile_add_bin (hgt j hj)
  | @app_x x0 x'0 f0 _ ih =>
    cases hs with
    | app _ hx =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih hx
      refine ⟨d, hge, by simp [EALTerm.maxDepth]; omega, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj; simp only [EALTerm.levelCount]; exact profile_add_binR (hgt j hj)
  | tlam_s _ ih =>
    cases hs with
    | tlam hb =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih hb
      refine ⟨d, hge, hmax, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj
        have hstep := hgt j hj
        simp only [EALTerm.levelCount]
        have h1 := profile_add_const (b' := if cur == d + 1 then 1 else 0)
                    (c := if cur == j then 1 else 0) hstep
        have hne1 : (cur == d + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (cur == j) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h1 ⊢
        exact h1
  | tapp_s _ ih =>
    cases hs with
    | tapp hf =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih hf
      refine ⟨d, hge, hmax, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj
        have hstep := hgt j hj
        simp only [EALTerm.levelCount]
        have h1 := profile_add_const (b' := if cur == d + 1 then 1 else 0)
                    (c := if cur == j then 1 else 0) hstep
        have hne1 : (cur == d + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (cur == j) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h1 ⊢
        exact h1
  | box_s _ ih =>
    cases hs with
    | box he =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih he
      refine ⟨d, by omega, by simp [EALTerm.maxDepth]; omega, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj
        have hstep := hgt j hj
        simp only [EALTerm.levelCount]
        have h1 := profile_add_const (b' := if cur == d + 1 then 1 else 0)
                    (c := if cur == j then 1 else 0) hstep
        have hne1 : (cur == d + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (cur == j) = false := beq_false_of_ne (by omega)
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h1 ⊢
        exact h1
  | @letbox_e e0 e'0 b0 _ ih =>
    cases hs with
    | letbox he _ =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih he
      refine ⟨d, hge, by simp [EALTerm.maxDepth]; omega, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj; simp only [EALTerm.levelCount]; exact profile_add_bin (hgt j hj)
  | @letbox_b b0 b'0 e0 _ ih =>
    cases hs with
    | letbox _ hb =>
      obtain ⟨d, hge, hmax, hlt, hdec, hgt⟩ := ih hb
      refine ⟨d, hge, by simp [EALTerm.maxDepth]; omega, ?_, ?_, ?_⟩
      · intro j hj; simp [EALTerm.levelCount, hlt j hj]
      · simp [EALTerm.levelCount]; omega
      · intro j hj; simp only [EALTerm.levelCount]; exact profile_add_binR (hgt j hj)

-- Max depth never increases under EALStep for stratified terms!
theorem maxDepth_subAt_le {Δ : List StratEntry} {cur : Nat} {t : EALTerm}
    (hs : EALStrat Δ cur t) :
    ∀ {idx e v}, Δ[idx]? = some e →
      cur + (t.subAt idx v).maxDepth ≤ max (cur + t.maxDepth) (e.lvl + v.maxDepth) := by
  induction hs with
  | var hget hlvl =>
    rename_i j e0 d0
    intro idx e v hidx
    simp only [EALTerm.subAt]
    by_cases h1 : j < idx
    · simp only [h1, ↓reduceIte, EALTerm.maxDepth]; omega
    · by_cases h2 : j = idx
      · subst h2; rw [hget] at hidx; cases hidx
        simp only [h1, ↓reduceIte, beq_self_eq_true, hlvl]; omega
      · have hne : (j == idx) = false := beq_false_of_ne h2
        simp only [h1, ↓reduceIte, hne, Bool.false_eq_true, EALTerm.maxDepth]; omega
  | type | empty | unitTy | tagTy | unit | tag =>
    intro _ _ _ _; simp only [EALTerm.subAt, EALTerm.maxDepth]; omega
  | pair _ _ iha ihb | app _ _ iha ihb =>
    intro idx e v hidx
    have ha := iha (v := v) hidx; have hb := ihb (v := v) hidx
    simp only [EALTerm.subAt, EALTerm.maxDepth]; omega
  | fst _ ih | snd _ ih | tlam _ ih | tapp _ ih =>
    intro idx e v hidx
    exact ih (v := v) hidx
  | lam _ _ ih =>
    intro idx e v hidx
    have hr : ∀ r t0, (EALTerm.ren r t0).maxDepth = t0.maxDepth := by
      intro r t0; induction t0 generalizing r with
      | var _ | type | empty | unitTy | tagTy | unit | tag _ => rfl
      | pair _ _ ha hb | app _ _ ha hb | letbox _ _ ha hb => simp [EALTerm.ren, EALTerm.maxDepth, ha, hb]
      | fst _ h | snd _ h | lam _ h | tlam _ h | tapp _ h | box _ h => simp [EALTerm.ren, EALTerm.maxDepth, h]
    have hb := ih (idx := idx + 1) (v := v.ren Nat.succ) hidx
    rw [hr] at hb
    exact hb
  | box _ ih =>
    intro idx e v hidx
    have he := ih (v := v) hidx
    simp only [EALTerm.subAt, EALTerm.maxDepth]; omega
  | letbox _ _ ihe ihb =>
    intro idx e v hidx
    have hr : ∀ r t0, (EALTerm.ren r t0).maxDepth = t0.maxDepth := by
      intro r t0; induction t0 generalizing r with
      | var _ | type | empty | unitTy | tagTy | unit | tag _ => rfl
      | pair _ _ ha hb | app _ _ ha hb | letbox _ _ ha hb => simp [EALTerm.ren, EALTerm.maxDepth, ha, hb]
      | fst _ h | snd _ h | lam _ h | tlam _ h | tapp _ h | box _ h => simp [EALTerm.ren, EALTerm.maxDepth, h]
    have he := ihe (v := v) hidx
    have hb := ihb (idx := idx + 1) (v := v.ren Nat.succ) hidx
    rw [hr] at hb
    simp only [EALTerm.subAt, EALTerm.maxDepth]; omega

theorem eal_step_maxDepth_le {Δ : List StratEntry} {cur : Nat} {t t' : EALTerm}
    (hs : EALStrat Δ cur t) (hstep : EALStep t t') : t'.maxDepth ≤ t.maxDepth := by
  induction hstep generalizing Δ cur with
  | beta =>
    rename_i b x
    cases hs with
    | app hf hx =>
      cases hf with
      | lam _ hb =>
        have := maxDepth_subAt_le hb (idx := 0) (v := x) rfl
        simp only [EALTerm.inst1, EALTerm.maxDepth] at this ⊢; omega
  | tbeta => simp [EALTerm.maxDepth]
  | letbox_beta =>
    rename_i v b
    cases hs with
    | letbox he hb =>
      cases he with
      | box hv =>
        have := maxDepth_subAt_le hb (idx := 0) (v := v) rfl
        simp only [EALTerm.inst1, EALTerm.maxDepth] at this ⊢; omega
  | fst_beta => simp [EALTerm.maxDepth]; omega
  | snd_beta => simp [EALTerm.maxDepth]; omega
  | pair_a _ ih => cases hs with | pair ha _ => have := ih ha; simp [EALTerm.maxDepth]; omega
  | pair_b _ ih => cases hs with | pair _ hb => have := ih hb; simp [EALTerm.maxDepth]; omega
  | fst_s _ ih => cases hs with | fst h => exact ih h
  | snd_s _ ih => cases hs with | snd h => exact ih h
  | lam_s _ ih => cases hs with | lam _ h => exact ih h
  | app_f _ ih => cases hs with | app hf _ => have := ih hf; simp [EALTerm.maxDepth]; omega
  | app_x _ ih => cases hs with | app _ hx => have := ih hx; simp [EALTerm.maxDepth]; omega
  | tlam_s _ ih => cases hs with | tlam h => exact ih h
  | tapp_s _ ih => cases hs with | tapp h => exact ih h
  | box_s _ ih => cases hs with | box h => have := ih h; simp [EALTerm.maxDepth]; omega
  | letbox_e _ ih => cases hs with | letbox he _ => have := ih he; simp [EALTerm.maxDepth]; omega
  | letbox_b _ ih => cases hs with | letbox _ hb => have := ih hb; simp [EALTerm.maxDepth]; omega

-- Strict potential decrease theorem for ANY EALStep of a well-stratified term!
theorem eal_step_pot_lt {Δ : List StratEntry} {D : Nat} {t t' : EALTerm}
    (hs : EALStrat Δ 0 t) (hD : t.maxDepth ≤ D) (hstep : EALStep t t') :
    termPot D t' < termPot D t := by
  obtain ⟨d, _, hmax, hlt, hdec, hgt⟩ := eal_step_profile hs hstep
  exact levelPot_strict_decrease hlt hdec hgt D (by omega)

-- Explicit elementary step-count bound: any `n`-step reduction sequence from a well-stratified
-- term `t` of max depth `≤ D` has length `n ≤ termPot D t ≤ tower (3 * D) (t.size + 2)`!
inductive EALStepsN : Nat → EALTerm → EALTerm → Prop
  | zero : EALStepsN 0 t t
  | succ : EALStep t u → EALStepsN n u v → EALStepsN (n + 1) t v

theorem eal_stepsN_le_pot {Δ : List StratEntry} {D n : Nat} {t v : EALTerm}
    (hs : EALStrat Δ 0 t) (hD : t.maxDepth ≤ D) (hsteps : EALStepsN n t v) :
    n ≤ termPot D t := by
  induction hsteps with
  | zero => exact Nat.zero_le _
  | succ s _ ih =>
    have hs' := eal_strat_preservation hs s
    have hD' := Nat.le_trans (eal_step_maxDepth_le hs s) hD
    have hlt := eal_step_pot_lt hs hD s
    have hle := ih hs' hD'
    omega

theorem eal_elementary_bound {Δ : List StratEntry} {n : Nat} {t v : EALTerm}
    (hs : EALStrat Δ 0 t) (hsteps : EALStepsN n t v) :
    n ≤ tower (3 * t.maxDepth) (t.size + 2) := by
  have h1 := eal_stepsN_le_pot hs (Nat.le_refl t.maxDepth) hsteps
  have h2 := levelPot_le_tower (f := t.levelCount 0) (s := t.size) (levelCount_le_size t 0) t.maxDepth
  exact Nat.le_trans h1 h2

-- Assumption-free Strong Normalization (`Acc`) for ALL well-stratified EAL terms!
def EALSN (t : EALTerm) : Prop := Acc (fun u t => EALStep t u) t

theorem eal_strat_strong_normalization {Δ : List StratEntry} {t : EALTerm}
    (hs : EALStrat Δ 0 t) : EALSN t := by
  let D := t.maxDepth
  suffices aux : ∀ m t, EALStrat Δ 0 t → t.maxDepth ≤ D → termPot D t ≤ m → EALSN t from
    aux (termPot D t) t hs (Nat.le_refl D) (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro t hst hDt hpot
    refine Acc.intro t fun u hstep => ?_
    have hlt := eal_step_pot_lt hst hDt hstep
    omega
  | succ k ih =>
    intro t hst hDt hpot
    refine Acc.intro t fun u hstep => ?_
    have hsu := eal_strat_preservation hst hstep
    have hDu := Nat.le_trans (eal_step_maxDepth_le hst hstep) hDt
    have hlt := eal_step_pot_lt hst hDt hstep
    exact ih u hsu hDu (by omega)

-- Assumption-free Strong Normalization for ALL well-typed EAL terms (even with `Type : Type`!)
theorem eal_strong_normalization {Γ : List TypedEntry} {t : EALTerm} {T : EALTy}
    (ht : EALTyped Γ 0 t T) : EALSN t :=
  eal_strat_strong_normalization ht.toStrat

-- Explicit bounded termination to a normal form in ≤ tower (3 * t.maxDepth) (t.size + 2) steps.
theorem eal_terminates {Γ : List TypedEntry} {t : EALTerm} {T : EALTy}
    (ht : EALTyped Γ 0 t T) :
    ∃ n v, n ≤ tower (3 * t.maxDepth) (t.size + 2) ∧
           EALStepsN n t v ∧ ¬ ∃ u, EALStep v u := by
  have hsn : EALSN t := eal_strong_normalization ht
  suffices aux : ∀ t, EALSN t → ∃ n v, EALStepsN n t v ∧ ¬ ∃ u, EALStep v u by
    obtain ⟨n, v, hsteps, hnf⟩ := aux t hsn
    exact ⟨n, v, eal_elementary_bound ht.toStrat hsteps, hsteps, hnf⟩
  intro t0 hacc
  induction hacc with
  | intro x _ ih =>
    by_cases hex : ∃ u, EALStep x u
    · obtain ⟨u, hs⟩ := hex
      obtain ⟨n, v, hsteps, hnf⟩ := ih u hs
      exact ⟨n + 1, v, .succ hs hsteps, hnf⟩
    · exact ⟨0, x, .zero, hex⟩

-- Logical Consistency of EAL with `Type : Type` and live λ contraction:
-- NO closed well-typed EAL term inhabits `Empty`!
theorem eal_consistent : ¬ ∃ t : EALTerm, EALTyped [] 0 t .empty := by
  rintro ⟨t, ht⟩
  have hsn : EALSN t := eal_strong_normalization ht
  suffices aux : ∀ x, EALSN x → EALTyped [] 0 x .empty → False from aux t hsn ht
  intro x hacc hx
  induction hacc with
  | intro y _ ih =>
    rcases eal_progress hx with hv | ⟨u, hstep⟩
    · exact canonical_empty hv hx
    · exact ih u hstep (eal_subject_reduction hx hstep)

-- ============================================================================
-- 5. Copyable Higher-Order Closures & `map(f, xs)` in EAL
-- ============================================================================

-- Polymorphic EAL Church list type: `List A := ∀X. !(A ⊸ X ⊸ X) ⊸ !(X ⊸ X)`.
def ealListTy (A : EALTy) : EALTy :=
  .forallT (.arr (.bang (.arr (A.ren Nat.succ) (.arr (.tvar 0) (.tvar 0))))
                 (.bang (.arr (.tvar 0) (.tvar 0))))

def ealMapTy (A B : EALTy) : EALTy :=
  .arr (.bang (.arr A B)) (.arr (ealListTy A) (ealListTy B))

-- `nil : List A`
def ealNil : EALTerm :=
  .tlam (.lam (.box (.lam (.var 0))))

-- `cons : !A ⊸ List A ⊸ List A`
-- Uses `letbox` to duplicate the step function `s'` across the head and tail!
def ealCons : EALTerm :=
  .lam (.lam (.tlam (.lam
    (.letbox (.var 2)
      (.letbox (.var 1)
        (.letbox (.app (.tapp (.var 3)) (.box (.var 0)))
          (.box (.lam (.app (.app (.var 2) (.var 3)) (.app (.var 1) (.var 0)))))))))))

-- `map : !(A ⊸ B) ⊸ List A ⊸ List B`
-- Unboxes the higher-order closure `f : !(A ⊸ B)` and applies it across every element of `xs`!
def ealMap : EALTerm :=
  .lam (.lam (.tlam (.lam
    (.letbox (.var 2)
      (.letbox (.var 1)
        (.app (.tapp (.var 3))
              (.box (.lam (.lam (.app (.app (.var 2) (.app (.var 3) (.var 1))) (.var 0)))))))))))

theorem eal_nil_typable (A : EALTy) : EALTyped [] 0 ealNil (ealListTy A) := by
  refine .tlam (.lam (by decide) (.box (.lam (by decide) (.var (e := { ty := .tvar 0, lvl := 1, mode := .aff }) rfl rfl))))

theorem eal_cons_typable (A : EALTy) :
    EALTyped [] 0 ealCons (.arr (.bang A) (.arr (ealListTy A) (ealListTy A))) := by
  refine .lam (by decide) (.lam (by decide) (.tlam (.lam (by decide) ?_)))
  refine .letbox (A := A.ren Nat.succ) (.var (e := { ty := (A.ren Nat.succ).bang, lvl := 0, mode := .aff }) rfl rfl) ?_
  refine .letbox (A := EALTy.arr (A.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0)))
    (.var (e := { ty := (EALTy.arr (A.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0))).bang, lvl := 0, mode := .aff }) rfl rfl) ?_
  have hvar : EALTyped
      ({ ty := EALTy.arr (A.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0)), lvl := 0 + 1, mode := .modal } ::
        { ty := A.ren Nat.succ, lvl := 0 + 1, mode := .modal } ::
          { ty := (EALTy.arr (A.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0))).bang, lvl := 0, mode := .aff } ::
            List.map TypedEntry.shiftTy
              [{ ty := ealListTy A, lvl := 0, mode := .aff }, { ty := A.bang, lvl := 0, mode := .aff }])
      0 (.var 3) ((ealListTy A).ren Nat.succ) :=
    .var (e := { ty := (ealListTy A).ren Nat.succ, lvl := 0, mode := .aff }) rfl rfl
  have hxs : EALTyped
      ({ ty := EALTy.arr (A.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0)), lvl := 0 + 1, mode := .modal } ::
        { ty := A.ren Nat.succ, lvl := 0 + 1, mode := .modal } ::
          { ty := (EALTy.arr (A.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0))).bang, lvl := 0, mode := .aff } ::
            List.map TypedEntry.shiftTy
              [{ ty := ealListTy A, lvl := 0, mode := .aff }, { ty := A.bang, lvl := 0, mode := .aff }])
      0 (.tapp (.var 3))
      (.arr (.bang (.arr (A.ren Nat.succ) (.arr (.tvar 0) (.tvar 0))))
            (.bang (.arr (.tvar 0) (.tvar 0)))) := by
    have ht := EALTyped.tapp (C := .tvar 0) hvar
    have hinst : (EALTy.arr (.bang (.arr ((A.ren Nat.succ).ren (tyRenUp Nat.succ)) (.arr (.tvar 0) (.tvar 0))))
                    (.bang (.arr (.tvar 0) (.tvar 0)))).inst (.tvar 0) =
                 .arr (.bang (.arr (A.ren Nat.succ) (.arr (.tvar 0) (.tvar 0))))
                      (.bang (.arr (.tvar 0) (.tvar 0))) := by
      simp only [EALTy.inst, EALTy.sub, ealty_sub_ren]
      have hsub : A.sub (fun i => EALTy.tvar (i + 1)) = A.ren Nat.succ := by
        have h1 := ealty_sub_ren EALTy.tvar Nat.succ A
        rw [ealty_sub_tvar] at h1; exact h1.symm
      have hcomp : (((fun x => match x with | 0 => EALTy.tvar 0 | i + 1 => EALTy.tvar i) ∘ tyRenUp Nat.succ) ∘ Nat.succ) =
                   fun i => EALTy.tvar (i + 1) := by funext i; rfl
      rw [hcomp, hsub]
    simpa [ealListTy, EALTy.ren, tyRenUp, hinst] using ht
  refine .letbox (A := EALTy.arr (.tvar 0) (.tvar 0)) (.app hxs (.box (.var (e := { ty := EALTy.arr (A.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0)), lvl := 1, mode := .modal }) rfl rfl))) ?_
  refine .box (.lam (by decide) ?_)
  exact .app (.app (.var (e := { ty := EALTy.arr (A.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0)), lvl := 1, mode := .modal }) rfl rfl)
                   (.var (e := { ty := A.ren Nat.succ, lvl := 1, mode := .modal }) rfl rfl))
             (.app (.var (e := { ty := EALTy.arr (.tvar 0) (.tvar 0), lvl := 1, mode := .modal }) rfl rfl)
                   (.var (e := { ty := .tvar 0, lvl := 1, mode := .aff }) rfl rfl))

theorem eal_map_typable (A B : EALTy) :
    EALTyped [] 0 ealMap (ealMapTy A B) := by
  refine .lam (by decide) (.lam (by decide) (.tlam (.lam (by decide) ?_)))
  refine .letbox (A := EALTy.arr (A.ren Nat.succ) (B.ren Nat.succ))
    (.var (e := { ty := (EALTy.arr (A.ren Nat.succ) (B.ren Nat.succ)).bang, lvl := 0, mode := .aff }) rfl rfl) ?_
  refine .letbox (A := EALTy.arr (B.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0)))
    (.var (e := { ty := (EALTy.arr (B.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0))).bang, lvl := 0, mode := .aff }) rfl rfl) ?_
  have hvar : EALTyped
      ({ ty := EALTy.arr (B.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0)), lvl := 0 + 1, mode := .modal } ::
        { ty := EALTy.arr (A.ren Nat.succ) (B.ren Nat.succ), lvl := 0 + 1, mode := .modal } ::
          { ty := (EALTy.arr (B.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0))).bang, lvl := 0, mode := .aff } ::
            List.map TypedEntry.shiftTy
              [{ ty := ealListTy A, lvl := 0, mode := .aff }, { ty := (A.arr B).bang, lvl := 0, mode := .aff }])
      0 (.var 3) ((ealListTy A).ren Nat.succ) :=
    .var (e := { ty := (ealListTy A).ren Nat.succ, lvl := 0, mode := .aff }) rfl rfl
  have hxs : EALTyped
      ({ ty := EALTy.arr (B.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0)), lvl := 0 + 1, mode := .modal } ::
        { ty := EALTy.arr (A.ren Nat.succ) (B.ren Nat.succ), lvl := 0 + 1, mode := .modal } ::
          { ty := (EALTy.arr (B.ren Nat.succ) (EALTy.arr (.tvar 0) (.tvar 0))).bang, lvl := 0, mode := .aff } ::
            List.map TypedEntry.shiftTy
              [{ ty := ealListTy A, lvl := 0, mode := .aff }, { ty := (A.arr B).bang, lvl := 0, mode := .aff }])
      0 (.tapp (.var 3))
      (.arr (.bang (.arr (A.ren Nat.succ) (.arr (.tvar 0) (.tvar 0))))
            (.bang (.arr (.tvar 0) (.tvar 0)))) := by
    have ht := EALTyped.tapp (C := .tvar 0) hvar
    have hinst : (EALTy.arr (.bang (.arr ((A.ren Nat.succ).ren (tyRenUp Nat.succ)) (.arr (.tvar 0) (.tvar 0))))
                    (.bang (.arr (.tvar 0) (.tvar 0)))).inst (.tvar 0) =
                 .arr (.bang (.arr (A.ren Nat.succ) (.arr (.tvar 0) (.tvar 0))))
                      (.bang (.arr (.tvar 0) (.tvar 0))) := by
      simp only [EALTy.inst, EALTy.sub, ealty_sub_ren]
      have hsub : A.sub (fun i => EALTy.tvar (i + 1)) = A.ren Nat.succ := by
        have h1 := ealty_sub_ren EALTy.tvar Nat.succ A
        rw [ealty_sub_tvar] at h1; exact h1.symm
      have hcomp : (((fun x => match x with | 0 => EALTy.tvar 0 | i + 1 => EALTy.tvar i) ∘ tyRenUp Nat.succ) ∘ Nat.succ) =
                   fun i => EALTy.tvar (i + 1) := by funext i; rfl
      rw [hcomp, hsub]
    simpa [ealListTy, EALTy.ren, tyRenUp, hinst] using ht
  refine .app hxs (.box (.lam (by decide) (.lam (by decide) ?_)))
  exact .app (.app (.var (e := { ty := .arr (B.ren Nat.succ) (.arr (.tvar 0) (.tvar 0)), lvl := 1, mode := .modal }) rfl rfl)
                   (.app (.var (e := { ty := .arr (A.ren Nat.succ) (B.ren Nat.succ), lvl := 1, mode := .modal }) rfl rfl)
                         (.var (e := { ty := A.ren Nat.succ, lvl := 1, mode := .aff }) rfl rfl)))
             (.var (e := { ty := .tvar 0, lvl := 1, mode := .aff }) rfl rfl)

-- Concrete capturing closure `λk. letbox k in map (box (λx. (k', x))) [box "A", box "B"]`:
-- Captures `k : !Tag` from level 0 inside a boxed closure at level 1 and duplicates it across a list!
def ealSampleList : EALTerm :=
  .app (.app ealCons (.box (.tag "A")))
    (.app (.app ealCons (.box (.tag "B"))) ealNil)

def ealCaptureMapApp : EALTerm :=
  .letbox (.box (.tag "K"))
    (.app (.app ealMap (.box (.lam (.pair (.var 1) (.var 0))))) ealSampleList)

-- Extract the two mapped pairs into a homogeneous 2-slot shift register of type
-- `Prod (Prod Tag Tag) (Prod Tag Tag)`:
--   step := `λh. λacc. pair h (fst acc)`
--   init := `pair (pair (tag "0") (tag "0")) (pair (tag "0") (tag "0"))`
-- Evaluates `map (λx. (K, x)) ["A", "B"]` to `box ((K, A), (K, B))`!
def ealSlotTy : EALTy := .prod (.prod .tag .tag) (.prod .tag .tag)

def ealRunCaptureMap : EALTerm :=
  .letbox (.app (.tapp ealCaptureMapApp) (.box (.lam (.lam (.pair (.var 1) (.fst (.var 0)))))))
    (.box (.app (.var 0) (.pair (.pair (.tag "0") (.tag "0")) (.pair (.tag "0") (.tag "0")))))

theorem eal_capture_map_typable :
    EALTyped [] 0 ealRunCaptureMap (.bang ealSlotTy) := by
  have hlist : EALTyped [{ ty := .tag, lvl := 1, mode := .modal }] 0 ealSampleList (ealListTy .tag) := by
    have hcons : EALTyped [{ ty := .tag, lvl := 1, mode := .modal }] 0 ealCons
        (.arr (.bang .tag) (.arr (ealListTy .tag) (ealListTy .tag))) :=
      eal_typed_ren_inj (eal_cons_typable .tag) (fun i _ h => by simp at h) (fun _ _ h => Nat.succ.inj h)
    have hnil : EALTyped [{ ty := .tag, lvl := 1, mode := .modal }] 0 ealNil (ealListTy .tag) :=
      eal_typed_ren_inj (eal_nil_typable .tag) (fun i _ h => by simp at h) (fun _ _ h => Nat.succ.inj h)
    exact .app (.app hcons (.box .tag)) (.app (.app hcons (.box .tag)) hnil)
  have hmap : EALTyped [{ ty := .tag, lvl := 1, mode := .modal }] 0 ealMap (ealMapTy .tag (.prod .tag .tag)) :=
    eal_typed_ren_inj (eal_map_typable .tag (.prod .tag .tag))
      (fun i _ h => by simp at h) (fun _ _ h => Nat.succ.inj h)
  have hclos : EALTyped [{ ty := .tag, lvl := 1, mode := .modal }] 0
      (.box (.lam (.pair (.var 1) (.var 0)))) (.bang (.arr .tag (.prod .tag .tag))) :=
    .box (.lam (by decide) (.pair (.var (e := { ty := .tag, lvl := 1, mode := .modal }) rfl rfl)
                                  (.var (e := { ty := .tag, lvl := 1, mode := .aff }) rfl rfl)))
  have hcap : EALTyped [] 0 ealCaptureMapApp (ealListTy (.prod .tag .tag)) :=
    .letbox (.box .tag) (.app (.app hmap hclos) hlist)
  have htapp : EALTyped [] 0 (.tapp ealCaptureMapApp)
      (.arr (.bang (.arr (.prod .tag .tag) (.arr ealSlotTy ealSlotTy)))
            (.bang (.arr ealSlotTy ealSlotTy))) := by
    simpa [ealListTy, EALTy.inst, EALTy.sub, EALTy.ren, ealSlotTy] using
      EALTyped.tapp (C := ealSlotTy) hcap
  have hstep : EALTyped [] 0 (.box (.lam (.lam (.pair (.var 1) (.fst (.var 0))))))
      (.bang (.arr (.prod .tag .tag) (.arr ealSlotTy ealSlotTy))) :=
    .box (.lam (by decide) (.lam (by decide)
      (.pair (.var (e := { ty := .prod .tag .tag, lvl := 1, mode := .aff }) rfl rfl)
             (.fst (.var (e := { ty := ealSlotTy, lvl := 1, mode := .aff }) rfl rfl)))))
  refine .letbox (.app htapp hstep)
    (.box (.app (.var (e := { ty := .arr ealSlotTy ealSlotTy, lvl := 1, mode := .modal }) rfl rfl) ?_))
  exact .pair (.pair .tag .tag) (.pair .tag .tag)

-- Concrete deterministic stepper (computable evaluator) proved sound w.r.t. `EALStep`,
-- enabling kernel-checked evaluation of `ealRunCaptureMap`!
def step1? : EALTerm → Option EALTerm
  | .app (.lam b) x      => some (b.inst1 x)
  | .tapp (.tlam b)      => some b
  | .letbox (.box v) b   => some (b.inst1 v)
  | .fst (.pair a _)     => some a
  | .snd (.pair _ b)     => some b
  | .pair a b            => match step1? a with
                            | some a' => some (.pair a' b)
                            | none    => (step1? b).map (.pair a)
  | .fst t               => (step1? t).map .fst
  | .snd t               => (step1? t).map .snd
  | .lam b               => (step1? b).map .lam
  | .app f x             => match step1? f with
                            | some f' => some (.app f' x)
                            | none    => (step1? x).map (.app f)
  | .tlam b              => (step1? b).map .tlam
  | .tapp f              => (step1? f).map .tapp
  | .box e               => (step1? e).map .box
  | .letbox e b          => match step1? e with
                            | some e' => some (.letbox e' b)
                            | none    => (step1? b).map (.letbox e)
  | _                    => none

theorem step1?_sound {t u : EALTerm} (h : step1? t = some u) : EALStep t u := by
  induction t generalizing u with
  | var _ | type | empty | unitTy | tagTy | unit | tag _ => unfold step1? at h; cases h
  | pair a b iha ihb =>
    unfold step1? at h
    cases ha : step1? a with
    | some a' =>
      rw [ha] at h; cases h; exact .pair_a (iha ha)
    | none =>
      rw [ha, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      exact .pair_b (ihb hb)
  | fst t ih =>
    cases t with
    | pair a b => unfold step1? at h; cases h; exact .fst_beta
    | var _ | type | empty | unitTy | tagTy | unit | tag _ | fst _ | snd _
    | lam _ | app _ _ | tlam _ | tapp _ | box _ | letbox _ _ =>
      unfold step1? at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨t', ht, rfl⟩ := h
      exact .fst_s (ih ht)
  | snd t ih =>
    cases t with
    | pair a b => unfold step1? at h; cases h; exact .snd_beta
    | var _ | type | empty | unitTy | tagTy | unit | tag _ | fst _ | snd _
    | lam _ | app _ _ | tlam _ | tapp _ | box _ | letbox _ _ =>
      unfold step1? at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨t', ht, rfl⟩ := h
      exact .snd_s (ih ht)
  | lam b ih =>
    unfold step1? at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact .lam_s (ih hb)
  | app f x ihf ihx =>
    cases f with
    | lam b => unfold step1? at h; cases h; exact .beta
    | var _ | type | empty | unitTy | tagTy | unit | tag _ | pair _ _ | fst _ | snd _
    | app _ _ | tlam _ | tapp _ | box _ | letbox _ _ =>
      unfold step1? at h
      cases hf : step1? _ with
      | some f' =>
        rw [hf] at h; cases h; exact .app_f (ihf hf)
      | none =>
        rw [hf, Option.map_eq_some_iff] at h
        obtain ⟨x', hx, rfl⟩ := h
        exact .app_x (ihx hx)
  | tlam b ih =>
    unfold step1? at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact .tlam_s (ih hb)
  | tapp f ih =>
    cases f with
    | tlam b => unfold step1? at h; cases h; exact .tbeta
    | var _ | type | empty | unitTy | tagTy | unit | tag _ | pair _ _ | fst _ | snd _
    | lam _ | app _ _ | tapp _ | box _ | letbox _ _ =>
      unfold step1? at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨f', hf, rfl⟩ := h
      exact .tapp_s (ih hf)
  | box e ih =>
    unfold step1? at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    exact .box_s (ih he)
  | letbox e b ihe ihb =>
    cases e with
    | box v => unfold step1? at h; cases h; exact .letbox_beta
    | var _ | type | empty | unitTy | tagTy | unit | tag _ | pair _ _ | fst _ | snd _
    | lam _ | app _ _ | tlam _ | tapp _ | letbox _ _ =>
      unfold step1? at h
      cases he : step1? _ with
      | some e' =>
        rw [he] at h; cases h; exact .letbox_e (ihe he)
      | none =>
        rw [he, Option.map_eq_some_iff] at h
        obtain ⟨b', hb, rfl⟩ := h
        exact .letbox_b (ihb hb)

def evalFuel : Nat → EALTerm → EALTerm
  | 0,     t => t
  | n + 1, t => match step1? t with
                | some t' => evalFuel n t'
                | none    => t

theorem evalFuel_sound (n : Nat) (t : EALTerm) : EALSteps t (evalFuel n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ k ih =>
    simp only [evalFuel]
    cases h : step1? t with
    | none => exact .refl
    | some t' => exact .step (step1?_sound h) (ih t')

-- Verified evaluation of `map (λx. ("K", x)) ["A", "B"]`:
-- Reduces cleanly via `EALSteps` to `box (("K", "A"), ("K", "B"))`!
theorem eal_map_eval :
    EALSteps ealRunCaptureMap
      (.box (.pair (.pair (.tag "K") (.tag "A")) (.pair (.tag "K") (.tag "B")))) := by
  have heq : evalFuel 64 ealRunCaptureMap =
      .box (.pair (.pair (.tag "K") (.tag "A")) (.pair (.tag "K") (.tag "B"))) := by decide
  rw [← heq]
  exact evalFuel_sound 64 ealRunCaptureMap

-- ============================================================================
-- 6. Verified Polynomial-Time Automatic Box Inference (Difference Constraints)
-- ============================================================================

-- Difference constraint `assign dst ≥ assign src + weight` over finite level variables.
structure DiffConstraint where
  src    : Nat
  dst    : Nat
  weight : Int
  deriving DecidableEq, Repr, Inhabited

def DiffConstraint.holds (assign : Nat → Nat) (c : DiffConstraint) : Prop :=
  (assign c.src : Int) + c.weight ≤ (assign c.dst : Int)

def Satisfies (assign : Nat → Nat) (cs : List DiffConstraint) : Prop :=
  ∀ c ∈ cs, c.holds assign

def addIntNat (a : Nat) : Int → Nat
  | Int.ofNat n   => a + n
  | Int.negSucc n => a - (n + 1)

def leIntNat (a : Nat) (w : Int) (b : Nat) : Bool :=
  match w with
  | Int.ofNat n   => decide (a + n ≤ b)
  | Int.negSucc n => decide (a ≤ b + (n + 1))

theorem addIntNat_eq (a : Nat) (w : Int) : addIntNat a w = ((a : Int) + w).toNat := by
  cases w with
  | ofNat n => simp [addIntNat]; omega
  | negSucc n => simp [addIntNat]; omega

theorem leIntNat_iff (a : Nat) (w : Int) (b : Nat) :
    leIntNat a w b = true ↔ (a : Int) + w ≤ (b : Int) := by
  cases w with
  | ofNat n => simp [leIntNat]; omega
  | negSucc n => simp [leIntNat]; omega

def DiffConstraint.check (assign : Nat → Nat) (c : DiffConstraint) : Bool :=
  leIntNat (assign c.src) c.weight (assign c.dst)

def checkAll (assign : Nat → Nat) (cs : List DiffConstraint) : Bool :=
  cs.all (DiffConstraint.check assign)

theorem checkAll_eq_true_iff (assign : Nat → Nat) (cs : List DiffConstraint) :
    checkAll assign cs = true ↔ Satisfies assign cs := by
  simp only [checkAll, List.all_eq_true, DiffConstraint.check, leIntNat_iff,
    Satisfies, DiffConstraint.holds]

-- Synchronous Bellman-Ford relaxation on `Array Nat` (runs in O(|cs|) per pass).
def bfPass (cs : List DiffConstraint) (d : Array Nat) : Array Nat :=
  cs.foldl (fun acc c =>
    if h : c.dst < acc.size then
      let cand := addIntNat (d.getD c.src 0) c.weight
      acc.set c.dst (max acc[c.dst] cand)
    else acc) d

-- Early-stopping Bellman-Ford iteration: terminates immediately once all constraints hold!
def bfIterate (cs : List DiffConstraint) : Nat → Array Nat → Array Nat
  | 0,     d => d
  | k + 1, d =>
    if checkAll (fun i => d.getD i 0) cs then d
    else bfIterate cs k (bfPass cs d)

-- Main decidable polynomial-time difference-constraint solver (`O(n * |cs|)`):
-- Returns minimal `Nat` box levels satisfying all constraints, or `none` if unsatisfiable.
def solveBoxLevels (numVars : Nat) (cs : List DiffConstraint) : Option (Array Nat) :=
  let d := bfIterate cs numVars (Array.replicate numVars 0)
  if checkAll (fun i => d.getD i 0) cs then some d else none

-- Pure functional specification of one Bellman-Ford pass (for clean graph-theoretic proofs).
def relaxVal (cs : List DiffConstraint) (f : Nat → Nat) (v : Nat) : Nat :=
  cs.foldl (fun cur c =>
    if c.dst == v then max cur ((f c.src : Int) + c.weight).toNat else cur) (f v)

def bfFun (cs : List DiffConstraint) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0,     f => f
  | k + 1, f => bfFun cs k (relaxVal cs f)

theorem bfPass_size (cs : List DiffConstraint) (d : Array Nat) :
    (bfPass cs d).size = d.size := by
  unfold bfPass
  suffices ∀ (l : List DiffConstraint) (acc : Array Nat),
      (l.foldl (fun acc c =>
        if h : c.dst < acc.size then
          acc.set c.dst (max acc[c.dst] (addIntNat (d.getD c.src 0) c.weight))
        else acc) acc).size = acc.size from this cs d
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons c rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    split <;> simp

theorem bfPass_getD (cs : List DiffConstraint) (d : Array Nat) {v : Nat} (hv : v < d.size) :
    (bfPass cs d).getD v 0 = relaxVal cs (fun i => d.getD i 0) v := by
  unfold bfPass relaxVal
  suffices ∀ (l : List DiffConstraint) (acc : Array Nat),
      acc.size = d.size →
      (l.foldl (fun acc c =>
        if h : c.dst < acc.size then
          acc.set c.dst (max acc[c.dst] (addIntNat (d.getD c.src 0) c.weight))
        else acc) acc).getD v 0 =
      l.foldl (fun cur c =>
        if c.dst == v then max cur ((d.getD c.src 0 : Int) + c.weight).toNat else cur)
        (acc.getD v 0) from this cs d rfl
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons c rest ih =>
    intro acc hsize
    simp only [List.foldl_cons]
    split
    · rename_i hdst
      rw [ih _ (by simp [hsize])]
      congr 1
      by_cases heq : c.dst = v
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Array.getD, Array.size_set, hdst, ↓reduceDIte,
          addIntNat_eq]
        exact Array.getElem_set_self hdst
      · have hne : (c.dst == v) = false := beq_false_of_ne heq
        have hv' : v < acc.size := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.getD, Array.size_set, hv', ↓reduceDIte,
          addIntNat_eq]
        exact Array.getElem_set_ne hdst hv' heq
    · rename_i hdst
      have hne : (c.dst == v) = false := beq_false_of_ne (by omega)
      rw [ih _ hsize]
      simp [hne]

theorem bfIterate_size (cs : List DiffConstraint) (k : Nat) (d : Array Nat) :
    (bfIterate cs k d).size = d.size := by
  induction k generalizing d with
  | zero => rfl
  | succ m ih =>
    simp only [bfIterate]
    split
    · rfl
    · rw [ih, bfPass_size]

def boundedConstraints (numVars : Nat) (cs : List DiffConstraint) : Prop :=
  ∀ c ∈ cs, c.src < numVars ∧ c.dst < numVars

theorem relaxVal_congr {cs : List DiffConstraint} {n : Nat} (hb : boundedConstraints n cs)
    {f g : Nat → Nat} (hfg : ∀ v < n, f v = g v) {v : Nat} (hv : v < n) :
    relaxVal cs f v = relaxVal cs g v := by
  unfold relaxVal
  rw [hfg v hv]
  suffices ∀ (l : List DiffConstraint) (init : Nat),
      (∀ c ∈ l, c.src < n) →
      l.foldl (fun cur c => if c.dst == v then max cur ((f c.src : Int) + c.weight).toNat else cur) init =
      l.foldl (fun cur c => if c.dst == v then max cur ((g c.src : Int) + c.weight).toNat else cur) init from
    this cs (g v) (fun c hc => (hb c hc).1)
  intro l
  induction l with
  | nil => intro init _; rfl
  | cons c rest ih =>
    intro init hsrc
    simp only [List.foldl_cons]
    have hcs : f c.src = g c.src := hfg c.src (hsrc c List.mem_cons_self)
    rw [hcs]
    exact ih _ (fun c' hc' => hsrc c' (List.mem_cons_of_mem _ hc'))

theorem bfFun_congr {cs : List DiffConstraint} {n : Nat} (hb : boundedConstraints n cs)
    (j : Nat) {f g : Nat → Nat} (hfg : ∀ u < n, f u = g u) :
    ∀ u < n, bfFun cs j f u = bfFun cs j g u := by
  induction j generalizing f g with
  | zero => intro u hu; exact hfg u hu
  | succ r ihr =>
    intro u hu
    exact ihr (fun w hw => relaxVal_congr hb hfg hw) u hu

-- Early-stopping `bfIterate` returns EITHER an already-satisfying `d_j` (with `j ≤ k`)
-- OR the exact `k`-step Bellman-Ford array `bfFun cs k`!
theorem bfIterate_spec {n : Nat} {cs : List DiffConstraint} (hb : boundedConstraints n cs)
    (k : Nat) (d : Array Nat) (hsz : d.size = n) :
    ∃ j ≤ k,
      (∀ v < n, (bfIterate cs k d).getD v 0 = bfFun cs j (fun i => d.getD i 0) v) ∧
      (j = k ∨ checkAll (fun i => (bfIterate cs k d).getD i 0) cs = true) := by
  induction k generalizing d with
  | zero =>
    exact ⟨0, Nat.le_refl 0, fun _ _ => rfl, .inl rfl⟩
  | succ m ih =>
    simp only [bfIterate]
    by_cases hchk : checkAll (fun i => d.getD i 0) cs = true
    · simp only [hchk, ↓reduceIte]
      exact ⟨0, Nat.zero_le _, fun _ _ => rfl, .inr trivial⟩
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hjm, hget, hterm⟩ := ih (bfPass cs d) (by rw [bfPass_size, hsz])
      refine ⟨j + 1, by omega, ?_, ?_⟩
      · intro v hv
        rw [hget v hv]
        simp only [bfFun]
        exact bfFun_congr hb j (fun u hu => bfPass_getD cs d (hsz ▸ hu)) v hv
      · rcases hterm with rfl | hsat
        · exact .inl rfl
        · exact .inr hsat

-- Properties of `relaxVal`
theorem foldl_max_ge_init (cs : List DiffConstraint) (f : Nat → Nat) (v init : Nat) :
    init ≤ cs.foldl (fun cur c => if c.dst == v then max cur ((f c.src : Int) + c.weight).toNat else cur) init := by
  induction cs generalizing init with
  | nil => exact Nat.le_refl _
  | cons c rest ih =>
    simp only [List.foldl_cons]
    split
    · exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    · exact ih _

theorem relaxVal_ge_self (cs : List DiffConstraint) (f : Nat → Nat) (v : Nat) :
    f v ≤ relaxVal cs f v :=
  foldl_max_ge_init cs f v (f v)

theorem relaxVal_ge_edge (cs : List DiffConstraint) (f : Nat → Nat) {c : DiffConstraint} (hc : c ∈ cs) :
    ((f c.src : Int) + c.weight).toNat ≤ relaxVal cs f c.dst := by
  unfold relaxVal
  suffices ∀ (l : List DiffConstraint) (init : Nat), c ∈ l →
      ((f c.src : Int) + c.weight).toNat ≤
      l.foldl (fun cur e => if e.dst == c.dst then max cur ((f e.src : Int) + e.weight).toNat else cur) init from
    this cs (f c.dst) hc
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons e rest ih =>
    intro init hmem
    simp only [List.foldl_cons]
    cases hmem with
    | head =>
      simp only [beq_self_eq_true, ↓reduceIte]
      exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init rest f c.dst _)
    | tail _ htail =>
      exact ih _ htail

theorem relaxVal_eq_or_edge (cs : List DiffConstraint) (f : Nat → Nat) (v : Nat) :
    relaxVal cs f v = f v ∨
    ∃ c ∈ cs, c.dst = v ∧ relaxVal cs f v = ((f c.src : Int) + c.weight).toNat := by
  unfold relaxVal
  suffices ∀ (l : List DiffConstraint) (init : Nat),
      let r := l.foldl (fun cur e => if e.dst == v then max cur ((f e.src : Int) + e.weight).toNat else cur) init
      r = init ∨ ∃ c ∈ l, c.dst = v ∧ r = ((f c.src : Int) + c.weight).toNat from
    this cs (f v)
  intro l
  induction l with
  | nil => intro init; exact .inl rfl
  | cons e rest ih =>
    intro init
    simp only [List.foldl_cons]
    by_cases heq : e.dst = v
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      rcases ih (max init ((f e.src : Int) + e.weight).toNat) with h1 | ⟨c, hcmem, hcdst, hceq⟩
      · by_cases hle : ((f e.src : Int) + e.weight).toNat ≤ init
        · exact .inl (h1.trans (Nat.max_eq_left hle))
        · exact .inr ⟨e, List.mem_cons_self, heq, h1.trans (Nat.max_eq_right (by omega))⟩
      · exact .inr ⟨c, List.mem_cons_of_mem _ hcmem, hcdst, hceq⟩
    · have hne : (e.dst == v) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rcases ih init with h1 | ⟨c, hcmem, hcdst, hceq⟩
      · exact .inl h1
      · exact .inr ⟨c, List.mem_cons_of_mem _ hcmem, hcdst, hceq⟩

-- Graph paths and Pigeonhole Principle cycle elimination (for Bellman-Ford completeness!).
def pathWeight : List DiffConstraint → Int
  | []      => 0
  | c :: es => c.weight + pathWeight es

inductive IsPath (cs : List DiffConstraint) : Nat → Nat → List DiffConstraint → Prop
  | nil  (v : Nat) : IsPath cs v v []
  | cons {u mid v es} (c : DiffConstraint) :
      c ∈ cs → c.src = u → c.dst = mid →
      IsPath cs mid v es →
      IsPath cs u v (c :: es)

theorem isPath_append {cs : List DiffConstraint} {u m v : Nat} {es1 es2 : List DiffConstraint}
    (h1 : IsPath cs u m es1) (h2 : IsPath cs m v es2) : IsPath cs u v (es1 ++ es2) := by
  induction h1 with
  | nil _ => exact h2
  | cons c hc hsrc hdst _ ih => exact .cons c hc hsrc hdst (ih h2)

theorem pathWeight_append (es1 es2 : List DiffConstraint) :
    pathWeight (es1 ++ es2) = pathWeight es1 + pathWeight es2 := by
  induction es1 with
  | nil => simp [pathWeight]
  | cons c rest ih => simp [pathWeight, ih, Int.add_assoc]

theorem isPath_telescope {cs : List DiffConstraint} {assign : Nat → Nat}
    (hsat : Satisfies assign cs) {u v : Nat} {es : List DiffConstraint}
    (hp : IsPath cs u v es) :
    (assign u : Int) + pathWeight es ≤ (assign v : Int) := by
  induction hp with
  | nil _ => simp [pathWeight]
  | cons c hc hsrc hdst _ ih =>
    have hstep : (assign c.src : Int) + c.weight ≤ (assign c.dst : Int) := hsat c hc
    rw [hsrc, hdst] at hstep
    simp only [pathWeight]
    omega

theorem no_positive_cycle {cs : List DiffConstraint} {assign : Nat → Nat}
    (hsat : Satisfies assign cs) {v : Nat} {cyc : List DiffConstraint}
    (hp : IsPath cs v v cyc) : pathWeight cyc ≤ 0 := by
  have := isPath_telescope hsat hp
  omega

-- Helper: inserting an element `m` into a list that already contains a duplicate `a` preserves a duplicate `a`!
theorem list_insert_preserves_dup {m a : Nat} :
    ∀ (xs ys p q r : List Nat),
      xs ++ ys = p ++ [a] ++ q ++ [a] ++ r →
      ∃ P Q R, xs ++ m :: ys = P ++ [a] ++ Q ++ [a] ++ R := by
  intro xs
  induction xs with
  | nil =>
    intro ys p q r h
    exact ⟨m :: p, q, r, by simpa [List.append_assoc] using congrArg (m :: ·) h⟩
  | cons x xs ih =>
    intro ys p q r h
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨hxa, htail⟩ := h
      subst x
      suffices aux : ∀ (l1 l2 q0 r0 : List Nat),
          l1 ++ l2 = q0 ++ [a] ++ r0 →
          ∃ Q' R', l1 ++ m :: l2 = Q' ++ [a] ++ R' by
        obtain ⟨Q', R', hqr⟩ := aux xs ys q r (by simpa [List.append_assoc] using htail)
        exact ⟨[], Q', R', by simpa [List.append_assoc] using congrArg (a :: ·) hqr⟩
      intro l1
      induction l1 with
      | nil =>
        intro l2 q0 r0 h0
        exact ⟨m :: q0, r0, by simpa [List.append_assoc] using congrArg (m :: ·) h0⟩
      | cons y l1 ihl =>
        intro l2 q0 r0 h0
        cases q0 with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h0
          obtain ⟨hya, ht⟩ := h0
          subst y
          exact ⟨[], l1 ++ m :: l2, by simp⟩
        | cons z q1 =>
          simp only [List.cons_append, List.cons.injEq] at h0
          obtain ⟨rfl, ht⟩ := h0
          obtain ⟨Q', R', hqr⟩ := ihl l2 q1 r0 ht
          exact ⟨y :: Q', R', by simpa [List.append_assoc] using congrArg (y :: ·) hqr⟩
    | cons y p1 =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨P, Q, R, hres⟩ := ih ys p1 q r htail
      exact ⟨x :: P, Q, R, by simpa [List.append_assoc] using congrArg (x :: ·) hres⟩

-- Pigeonhole Principle on `List Nat`: any list of length > n with elements < n has a duplicate.
theorem list_pigeonhole :
    ∀ (n : Nat) (l : List Nat),
      (∀ x ∈ l, x < n) → n < l.length →
      ∃ (p q r : List Nat) (a : Nat), l = p ++ [a] ++ q ++ [a] ++ r := by
  intro n
  induction n with
  | zero =>
    intro l hlt hlen
    cases l with
    | nil => simp at hlen
    | cons x _ => have := hlt x List.mem_cons_self; omega
  | succ m ih =>
    intro l hlt hlen
    by_cases hmem : m ∈ l
    · obtain ⟨p, rest, rfl⟩ := List.append_of_mem hmem
      by_cases hmem2 : m ∈ rest
      · obtain ⟨q, r, rfl⟩ := List.append_of_mem hmem2
        exact ⟨p, q, r, m, by simp [List.append_assoc]⟩
      · by_cases hmem1 : m ∈ p
        · obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hmem1
          exact ⟨p1, p2, rest, m, by simp [List.append_assoc]⟩
        · have hlt' : ∀ x ∈ p ++ rest, x < m := by
            intro x hx
            have hxlt : x < m + 1 := hlt x (by
              simp only [List.mem_append, List.mem_cons] at hx ⊢
              rcases hx with h | h
              · exact .inl h
              · exact .inr (.inr h))
            have hne : x ≠ m := by
              intro heq; subst heq
              rcases List.mem_append.mp hx with h | h
              · exact hmem1 h
              · exact hmem2 h
            omega
          have hlen' : m < (p ++ rest).length := by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          obtain ⟨p', q', r', a, heq⟩ := ih (p ++ rest) hlt' hlen'
          obtain ⟨P, Q, R, hfinal⟩ := list_insert_preserves_dup (m := m) p rest p' q' r' heq
          exact ⟨P, Q, R, a, hfinal⟩
    · have hlt' : ∀ x ∈ l, x < m := by
        intro x hx
        have := hlt x hx
        have hne : x ≠ m := fun heq => hmem (heq ▸ hx)
        omega
      exact ih l hlt' (by omega)

def pathVerts (u : Nat) : List DiffConstraint → List Nat
  | []      => [u]
  | c :: es => u :: pathVerts c.dst es

theorem pathVerts_length (u : Nat) (es : List DiffConstraint) :
    (pathVerts u es).length = es.length + 1 := by
  induction es generalizing u with
  | nil => rfl
  | cons c rest ih => simp [pathVerts, ih]

theorem pathVerts_lt {cs : List DiffConstraint} {n : Nat} (hb : boundedConstraints n cs)
    {u v : Nat} (hu : u < n) {es : List DiffConstraint} (hp : IsPath cs u v es) :
    ∀ x ∈ pathVerts u es, x < n := by
  induction hp with
  | nil _ => intro x hx; simp [pathVerts] at hx; subst hx; exact hu
  | cons c hc hsrc hdst _ ih =>
    intro x hx
    simp only [pathVerts, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact hu
    · exact ih (hdst ▸ (hb c hc).2) x (hdst ▸ hrest)

theorem isPath_split_at_vert {cs : List DiffConstraint} {u v : Nat} {es : List DiffConstraint}
    (hp : IsPath cs u v es) :
    ∀ {p q : List Nat} {a : Nat},
      pathVerts u es = p ++ a :: q →
      ∃ es1 es2, es = es1 ++ es2 ∧ es1.length = p.length ∧
                 IsPath cs u a es1 ∧ IsPath cs a v es2 := by
  induction hp with
  | nil w =>
    intro p q a heq
    simp only [pathVerts] at heq
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      exact ⟨[], [], rfl, rfl, .nil _, .nil _⟩
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨_, hnil⟩ := heq
      have := congrArg List.length hnil
      simp at this
  | cons c hc hsrc hdst hrest ih =>
    rename_i u0 mid v0 es0
    intro p q a heq
    simp only [pathVerts] at heq
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      exact ⟨[], c :: es0, rfl, rfl, .nil _, .cons c hc hsrc hdst hrest⟩
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨_, htail⟩ := heq
      obtain ⟨es1, es2, hes, hlen, hp1, hp2⟩ := ih (hdst ▸ htail)
      exact ⟨c :: es1, es2, by simp [hes], by simp [hlen], .cons c hc hsrc hdst hp1, hp2⟩

-- Cycle elimination: if no positive cycles exist, every path shortens to length < n with ≥ weight!
theorem shorten_path {cs : List DiffConstraint} {n : Nat} (hb : boundedConstraints n cs)
    (hnocyc : ∀ v cyc, IsPath cs v v cyc → pathWeight cyc ≤ 0)
    {u v : Nat} (hu : u < n) {es : List DiffConstraint} (hp : IsPath cs u v es) :
    ∃ es', IsPath cs u v es' ∧ es'.length < n ∧ pathWeight es ≤ pathWeight es' := by
  suffices aux : ∀ m u v es, es.length ≤ m → u < n → IsPath cs u v es →
      ∃ es', IsPath cs u v es' ∧ es'.length < n ∧ pathWeight es ≤ pathWeight es' from
    aux es.length u v es (Nat.le_refl _) hu hp
  intro m
  induction m with
  | zero =>
    intro u v es hlen hu hp
    have h0 : es.length = 0 := by omega
    cases es with
    | nil =>
      cases hp
      exact ⟨[], .nil _, by omega, Int.le_refl _⟩
    | cons _ _ => simp at h0
  | succ k ih =>
    intro u v es hlen hu hp
    by_cases hlt : es.length < n
    · exact ⟨es, hp, hlt, Int.le_refl _⟩
    · have hvlen : n < (pathVerts u es).length := by rw [pathVerts_length]; omega
      have hvlt := pathVerts_lt hb hu hp
      obtain ⟨p, q, r, a, heq⟩ := list_pigeonhole n (pathVerts u es) hvlt hvlen
      have heq1 : pathVerts u es = p ++ a :: (q ++ a :: r) := by simp [heq, List.append_assoc]
      obtain ⟨es1, es23, hes1, hlen1, hp1, hp23⟩ := isPath_split_at_vert hp heq1
      -- Now split `es23` at the second occurrence of `a`!
      have hv23 : pathVerts a es23 = a :: q ++ a :: r := by
        -- Compute `pathVerts` of `es1 ++ es23`
        have hdrop : ∀ {x y z : Nat} {l1 l2 : List DiffConstraint},
            IsPath cs x y l1 → IsPath cs y z l2 →
            (pathVerts x (l1 ++ l2)).drop l1.length = pathVerts y l2 := by
          intro x y z l1 l2 h1 h2
          induction h1 with
          | nil _ => rfl
          | cons c' _ _ hdst' _ ih' =>
            simp only [List.cons_append, pathVerts, List.length_cons, List.drop_succ_cons]
            rw [hdst']
            exact ih' h2
        have hd := hdrop hp1 hp23
        rw [← hes1, heq1, hlen1] at hd
        simp only [List.drop_left] at hd
        exact hd.symm
      have heq2 : pathVerts a es23 = (a :: q) ++ a :: r := by simpa using hv23
      obtain ⟨cyc, es2, hes2, hcycled, hcyc, hp2⟩ := isPath_split_at_vert hp23 heq2
      have hcycw : pathWeight cyc ≤ 0 := hnocyc a cyc hcyc
      have hshort : IsPath cs u v (es1 ++ es2) := isPath_append hp1 hp2
      have hlen_short : (es1 ++ es2).length ≤ k := by
        have htot : es.length = es1.length + cyc.length + es2.length := by
          rw [hes1, hes2]; simp [List.length_append, Nat.add_assoc]
        simp only [List.length_append, List.length_cons] at hcycled htot ⊢
        omega
      have hw_short : pathWeight es ≤ pathWeight (es1 ++ es2) := by
        rw [hes1, hes2, pathWeight_append, pathWeight_append, pathWeight_append]
        omega
      obtain ⟨es', hp', hlt', hw'⟩ := ih u v (es1 ++ es2) hlen_short hu hshort
      exact ⟨es', hp', hlt', Int.le_trans hw_short hw'⟩

-- Optimality of `bfFun cs k (fun _ => 0)`:
-- (1) Every positive value is witnessed by a path of length ≤ k.
theorem bfFun_witness (cs : List DiffConstraint) (k : Nat) :
    ∀ v, bfFun cs k (fun _ => 0) v > 0 →
      ∃ u es, IsPath cs u v es ∧ es.length ≤ k ∧ (bfFun cs k (fun _ => 0) v : Int) = pathWeight es := by
  induction k with
  | zero => intro v h; simp [bfFun] at h
  | succ m ih =>
    -- Note `bfFun cs (m + 1) f = relaxVal cs (bfFun cs m f)`!
    have hcomm : ∀ (j : Nat) (f : Nat → Nat),
        bfFun cs (j + 1) f = relaxVal cs (bfFun cs j f) := by
      intro j
      induction j with
      | zero => intro f; rfl
      | succ r ihr => intro f; exact ihr (relaxVal cs f)
    intro v hpos
    rw [hcomm] at hpos ⊢
    rcases relaxVal_eq_or_edge cs (bfFun cs m (fun _ => 0)) v with heq | ⟨c, hc, hdst, heq⟩
    · rw [heq] at hpos ⊢
      obtain ⟨u, es, hp, hlen, hw⟩ := ih v hpos
      exact ⟨u, es, hp, by omega, hw⟩
    · rw [heq] at hpos ⊢
      have harg_pos : (bfFun cs m (fun _ => 0) c.src : Int) + c.weight > 0 := by omega
      by_cases hsrc : bfFun cs m (fun _ => 0) c.src > 0
      · obtain ⟨u, es, hp, hlen, hw⟩ := ih c.src hsrc
        refine ⟨u, es ++ [c], isPath_append hp (.cons c hc rfl hdst (.nil _)), by simp; omega, ?_⟩
        rw [pathWeight_append]
        simp only [pathWeight, Int.add_zero]
        omega
      · have h0 : bfFun cs m (fun _ => 0) c.src = 0 := by omega
        refine ⟨c.src, [c], .cons c hc rfl hdst (.nil _), by simp, ?_⟩
        simp only [pathWeight, Int.add_zero, h0]
        omega

theorem isPath_snoc_cases {cs : List DiffConstraint} {u v : Nat} {es : List DiffConstraint}
    (hp : IsPath cs u v es) :
    es = [] ∨
    ∃ mid es1 c, es = es1 ++ [c] ∧ c ∈ cs ∧ c.src = mid ∧ c.dst = v ∧ IsPath cs u mid es1 := by
  induction hp with
  | nil _ => exact .inl rfl
  | cons c hc hsrc hdst hrest ih =>
    rcases ih with rfl | ⟨mid2, es1, c2, rfl, hc2, hsrc2, hdst2, hp1⟩
    · cases hrest
      exact .inr ⟨_, [], c, rfl, hc, hsrc, hdst, .nil _⟩
    · exact .inr ⟨mid2, c :: es1, c2, rfl, hc2, hsrc2, hdst2, .cons c hc hsrc hdst hp1⟩

-- (2) Every path of length ≤ k ending at `v` has weight ≤ `bfFun cs k (fun _ => 0) v`.
theorem bfFun_ge_path (cs : List DiffConstraint) :
    ∀ k u v es, IsPath cs u v es → es.length ≤ k →
      pathWeight es ≤ (bfFun cs k (fun _ => 0) v : Int) := by
  have hcomm : ∀ (j : Nat) (f : Nat → Nat),
      bfFun cs (j + 1) f = relaxVal cs (bfFun cs j f) := by
    intro j
    induction j with
    | zero => intro f; rfl
    | succ r ihr => intro f; exact ihr (relaxVal cs f)
  intro k
  induction k with
  | zero =>
    intro u v es hp hlen
    cases es with
    | nil => simp [pathWeight, bfFun]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro u v es hp hlen
    rw [hcomm]
    rcases isPath_snoc_cases hp with rfl | ⟨mid, es1, c, rfl, hc, hsrc, hdst, hp1⟩
    · simp [pathWeight]
    · have hlen1 : es1.length ≤ m := by simp at hlen; omega
      have hprev : pathWeight es1 ≤ (bfFun cs m (fun _ => 0) mid : Int) := ih u mid es1 hp1 hlen1
      have hedge : ((bfFun cs m (fun _ => 0) c.src : Int) + c.weight).toNat ≤
                   relaxVal cs (bfFun cs m (fun _ => 0)) c.dst :=
        relaxVal_ge_edge cs _ hc
      rw [hsrc, hdst] at hedge
      rw [pathWeight_append]
      simp only [pathWeight, Int.add_zero]
      omega

-- Soundness of `solveBoxLevels` on constraints:
theorem solveBoxLevels_sound_constraints {n : Nat} {cs : List DiffConstraint} {assign : Array Nat}
    (h : solveBoxLevels n cs = some assign) :
    Satisfies (fun i => assign.getD i 0) cs := by
  unfold solveBoxLevels at h
  dsimp only at h
  split at h
  · rename_i hchk
    cases h
    exact (checkAll_eq_true_iff _ cs).mp hchk
  · cases h

-- Minimality of `solveBoxLevels`: the returned `Nat` assignment is componentwise minimal
-- among ALL `Nat` solutions!
theorem solveBoxLevels_minimal {n : Nat} {cs : List DiffConstraint}
    (hb : boundedConstraints n cs)
    {assign : Array Nat} (h : solveBoxLevels n cs = some assign)
    {sol : Nat → Nat} (hsol : Satisfies sol cs) :
    ∀ v < n, assign.getD v 0 ≤ sol v := by
  unfold solveBoxLevels at h
  dsimp only at h
  split at h
  · cases h
    intro v hv
    obtain ⟨j, _, hget, _⟩ := bfIterate_spec hb n (Array.replicate n 0) (by simp)
    rw [hget v hv]
    have hinit : ∀ u, (Array.replicate n 0).getD u 0 = 0 := by
      intro u; simp [Array.getD]
    have heq : (fun i => (Array.replicate n 0).getD i 0) = (fun _ => 0) := funext hinit
    rw [heq]
    by_cases hpos : bfFun cs j (fun _ => 0) v > 0
    · obtain ⟨u, es, hp, _, hw⟩ := bfFun_witness cs j v hpos
      have htel := isPath_telescope hsol hp
      omega
    · omega
  · cases h

-- Completeness of `solveBoxLevels`: whenever ANY valid `Nat` level assignment satisfies `cs`,
-- `solveBoxLevels` ALWAYS succeeds (never falsely rejects a boxable program)!
theorem solveBoxLevels_complete {n : Nat} {cs : List DiffConstraint}
    (hb : boundedConstraints n cs)
    (hsol : ∃ sol : Nat → Nat, Satisfies sol cs) :
    ∃ assign : Array Nat, solveBoxLevels n cs = some assign := by
  obtain ⟨sol, hsat⟩ := hsol
  unfold solveBoxLevels
  dsimp only
  let d := bfIterate cs n (Array.replicate n 0)
  have hcheck : checkAll (fun i => d.getD i 0) cs = true := by
    obtain ⟨j, _, hget, hterm⟩ := bfIterate_spec hb n (Array.replicate n 0) (by simp)
    rcases hterm with hjn | hdone
    · rw [hjn] at hget
      rw [checkAll_eq_true_iff]
      intro c hc
      have hsrc : c.src < n := (hb c hc).1
      have hdst : c.dst < n := (hb c hc).2
      have hinit : (fun i => (Array.replicate n 0).getD i 0) = (fun _ => 0) := by
        funext u; simp [Array.getD]
      have hd_src : d.getD c.src 0 = bfFun cs n (fun _ => 0) c.src := by
        have h1 := hget c.src hsrc
        rw [hinit] at h1
        exact h1
      have hd_dst : d.getD c.dst 0 = bfFun cs n (fun _ => 0) c.dst := by
        have h1 := hget c.dst hdst
        rw [hinit] at h1
        exact h1
      show (d.getD c.src 0 : Int) + c.weight ≤ (d.getD c.dst 0 : Int)
      rw [hd_src, hd_dst]
      by_cases hpos : bfFun cs n (fun _ => 0) c.src > 0
      · obtain ⟨u, es, hp, _, hw⟩ := bfFun_witness cs n c.src hpos
        have hu : u < n := by
          cases hp with
          | nil _ => exact hsrc
          | cons c0 hc0 hsrc0 _ _ => exact hsrc0 ▸ (hb c0 hc0).1
        have hp_ext : IsPath cs u c.dst (es ++ [c]) :=
          isPath_append hp (.cons c hc rfl rfl (.nil _))
        obtain ⟨es', hp', hlt', hw'⟩ :=
          shorten_path hb (fun v cyc hcyc => no_positive_cycle hsat hcyc) hu hp_ext
        have hge := bfFun_ge_path cs n u c.dst es' hp' (Nat.le_of_lt hlt')
        rw [pathWeight_append] at hw'
        simp only [pathWeight, Int.add_zero] at hw'
        omega
      · have h0 : bfFun cs n (fun _ => 0) c.src = 0 := by omega
        have h1 : 1 ≤ n := by omega
        have hge := bfFun_ge_path cs n c.src c.dst [c] (.cons c hc rfl rfl (.nil _)) (by simp; omega)
        simp only [pathWeight, Int.add_zero] at hge
        omega
    · exact hdone
  exact ⟨d, by show (if checkAll (fun i => d.getD i 0) cs = true then some d else none) = some d; rw [hcheck]; rfl⟩

-- Explicit positive-cycle witness verifier & finder (for illegal self-application like `λx. x x`).
def checkCycleChain (cs : List DiffConstraint) (start : Nat) : List DiffConstraint → Bool
  | []      => false
  | [c]     => decide (c ∈ cs) && (c.dst == start)
  | c :: d :: rest => decide (c ∈ cs) && (c.dst == d.src) && checkCycleChain cs start (d :: rest)

def verifyPositiveCycle (cs : List DiffConstraint) (cyc : List DiffConstraint) : Bool :=
  match cyc with
  | []     => false
  | c :: _ => checkCycleChain cs c.src cyc && decide (pathWeight cyc > 0)

theorem checkCycleChain_isPath {cs : List DiffConstraint} {start : Nat} {cyc : List DiffConstraint}
    (h : checkCycleChain cs start cyc = true) :
    match cyc with
    | []     => False
    | c :: _ => IsPath cs c.src start cyc := by
  induction cyc with
  | nil => simp [checkCycleChain] at h
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [checkCycleChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact .cons c h.1 rfl h.2 (.nil _)
    | cons d tail =>
      simp only [checkCycleChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hp := ih h.2
      exact .cons c h.1.1 rfl h.1.2 hp

-- Soundness of explicit cycle witness: a verified positive cycle proves NO solution exists!
theorem verifyPositiveCycle_unsat {cs : List DiffConstraint} {cyc : List DiffConstraint}
    (h : verifyPositiveCycle cs cyc = true) :
    ∀ assign : Nat → Nat, ¬ Satisfies assign cs := by
  intro assign hsat
  cases cyc with
  | nil => simp [verifyPositiveCycle] at h
  | cons c rest =>
    simp only [verifyPositiveCycle, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : IsPath cs c.src c.src (c :: rest) := checkCycleChain_isPath h.1
    have hle := no_positive_cycle hsat hp
    omega

-- Executable cycle extractor using Bellman-Ford parent pointers.
def bfPassWithPred (cs : List DiffConstraint)
    (d : Array Nat) (pred : Array (Option DiffConstraint)) :
    Array Nat × Array (Option DiffConstraint) :=
  cs.foldl (fun (acc, p) c =>
    if h : c.dst < acc.size then
      let cand := ((d.getD c.src 0 : Int) + c.weight).toNat
      if cand > acc[c.dst] then
        (acc.set c.dst cand, if hp : c.dst < p.size then p.set c.dst (some c) else p)
      else (acc, p)
    else (acc, p)) (d, pred)

def extractCycleFrom (pred : Array (Option DiffConstraint)) (start : Nat) (fuel : Nat)
    (visited : List Nat) (acc : List DiffConstraint) : Option (List DiffConstraint) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match pred.getD start none with
    | none   => none
    | some c =>
      let acc' := c :: acc
      if c.src ∈ visited then
        -- Trim edges after the repeated vertex `c.src`
        let rec takeUntil (target : Nat) : List DiffConstraint → List DiffConstraint
          | []      => []
          | e :: es => if e.dst == target then [e] else e :: takeUntil target es
        some (takeUntil c.src acc')
      else
        extractCycleFrom pred c.src f (start :: visited) acc'

def findPositiveCycle (numVars : Nat) (cs : List DiffConstraint) : Option (List DiffConstraint) :=
  let rec loop (k : Nat) (d : Array Nat) (p : Array (Option DiffConstraint)) :=
    match k with
    | 0     => (d, p)
    | m + 1 =>
      let (d', p') := bfPassWithPred cs d p
      loop m d' p'
  let (d, p) := loop (numVars + 1) (Array.replicate numVars 0) (Array.replicate numVars none)
  match cs.find? (fun c => !DiffConstraint.check (fun i => d.getD i 0) c) with
  | none   => none
  | some c =>
    let p' := if h : c.dst < p.size then p.set c.dst (some c) else p
    extractCycleFrom p' c.dst (numVars + 2) [c.dst] []

-- ============================================================================
-- 6.1 Unboxed Pythonish Surface Terms, Constraint Generation, & Elaboration
-- ============================================================================

-- Unboxed Pythonish surface terms: ZERO manual `box` or `letbox` syntax!
inductive SurfTerm where
  | var  (i : Nat)
  | unit
  | tag  (k : String)
  | pair (a b : SurfTerm)
  | fst  (t : SurfTerm)
  | snd  (t : SurfTerm)
  | lam  (body : SurfTerm)
  | app  (f x : SurfTerm)
  deriving DecidableEq, Repr, Inhabited

-- Node-ID annotated AST (allocated in preorder; `lam` also gets `useId` for its bound variable).
inductive AnnTerm where
  | var  (id : Nat) (i : Nat)
  | unit (id : Nat)
  | tag  (id : Nat) (k : String)
  | pair (id : Nat) (a b : AnnTerm)
  | fst  (id : Nat) (t : AnnTerm)
  | snd  (id : Nat) (t : AnnTerm)
  | lam  (id : Nat) (useId : Nat) (body : AnnTerm)
  | app  (id : Nat) (f x : AnnTerm)
  deriving DecidableEq, Repr, Inhabited

def AnnTerm.rootId : AnnTerm → Nat
  | .var id _     => id
  | .unit id      => id
  | .tag id _     => id
  | .pair id _ _  => id
  | .fst id _     => id
  | .snd id _     => id
  | .lam id _ _   => id
  | .app id _ _   => id

def AnnTerm.uses (i : Nat) : AnnTerm → Nat
  | .var _ j     => if j == i then 1 else 0
  | .unit _      => 0
  | .tag _ _     => 0
  | .pair _ a b  => a.uses i + b.uses i
  | .fst _ t     => t.uses i
  | .snd _ t     => t.uses i
  | .lam _ _ b   => b.uses (i + 1)
  | .app _ f x   => f.uses i + x.uses i

def annotateGo (next : Nat) : SurfTerm → AnnTerm × Nat
  | .var i     => (.var next i, next + 1)
  | .unit      => (.unit next, next + 1)
  | .tag k     => (.tag next k, next + 1)
  | .pair a b  =>
    let (aa, n1) := annotateGo (next + 1) a
    let (ab, n2) := annotateGo n1 b
    (.pair next aa ab, n2)
  | .fst t     =>
    let (at_, n1) := annotateGo (next + 1) t
    (.fst next at_, n1)
  | .snd t     =>
    let (at_, n1) := annotateGo (next + 1) t
    (.snd next at_, n1)
  | .lam b     =>
    let (ab, n1) := annotateGo (next + 2) b
    (.lam next (next + 1) ab, n1)
  | .app f x   =>
    let (af, n1) := annotateGo (next + 1) f
    let (ax, n2) := annotateGo n1 x
    (.app next af ax, n2)

def annotate (s : SurfTerm) : AnnTerm × Nat :=
  annotateGo 0 s

-- Two level variables per node ID `u`:
--   `boxV u  = 2 * u`     : EAL box depth `B(u)`
--   `rankV u = 2 * u + 1` : stratification application rank `R(u)`
def boxV (u : Nat) : Nat := 2 * u
def rankV (u : Nat) : Nat := 2 * u + 1

def eqDiff (u v : Nat) : List DiffConstraint :=
  [{ src := u, dst := v, weight := 0 }, { src := v, dst := u, weight := 0 }]

def geDiff (u v : Nat) (c : Int) : DiffConstraint :=
  { src := v, dst := u, weight := c }

-- Pure difference-constraint generation over finite level variables (ZERO higher-order unification!).
def genAnnConstraints (env : List Nat) : AnnTerm → List DiffConstraint
  | .var id i =>
    match env[i]? with
    | some uid => eqDiff (boxV id) (boxV uid) ++ eqDiff (rankV id) (rankV uid)
    | none     => []
  | .unit _ => []
  | .tag _ _ => []
  | .pair id a b =>
    eqDiff (boxV a.rootId) (boxV id) ++
    eqDiff (boxV b.rootId) (boxV id) ++
    [geDiff (rankV id) (rankV a.rootId) 0, geDiff (rankV id) (rankV b.rootId) 0] ++
    genAnnConstraints env a ++ genAnnConstraints env b
  | .fst id t =>
    eqDiff (boxV t.rootId) (boxV id) ++
    [geDiff (rankV t.rootId) (rankV id) 0] ++
    genAnnConstraints env t
  | .snd id t =>
    eqDiff (boxV t.rootId) (boxV id) ++
    [geDiff (rankV t.rootId) (rankV id) 0] ++
    genAnnConstraints env t
  | .lam id uid body =>
    let useCs :=
      if body.uses 0 ≤ 1 then
        [geDiff (boxV uid) (boxV id) 0, geDiff (boxV id) (boxV uid) (-1)]
      else
        [geDiff (boxV uid) (boxV id) 1, geDiff (boxV id) (boxV uid) (-1)]
    useCs ++
    [geDiff (boxV body.rootId) (boxV id) 0,
     geDiff (rankV id) (rankV uid) 1,
     geDiff (rankV id) (rankV body.rootId) 1] ++
    genAnnConstraints (uid :: env) body
  | .app id f x =>
    let directCs :=
      match f with
      | .lam _ fuid _ => eqDiff (boxV x.rootId) (boxV fuid)
      | _             => []
    eqDiff (boxV f.rootId) (boxV id) ++
    [geDiff (boxV x.rootId) (boxV id) 0,
     geDiff (rankV f.rootId) (rankV x.rootId) 1,
     geDiff (rankV f.rootId) (rankV id) 1] ++
    directCs ++
    genAnnConstraints env f ++ genAnnConstraints env x

def genConstraints (s : SurfTerm) : List DiffConstraint :=
  let (ann, _) := annotate s
  genAnnConstraints [] ann

def numLevelVars (s : SurfTerm) : Nat :=
  let (_, n) := annotate s
  2 * n

-- Automatic box/letbox elaboration from the inferred level assignment!
def skipOneRen : Nat → Nat
  | 0     => 0
  | i + 1 => i + 2

def elaborateAnn (assign : Nat → Nat) : AnnTerm → EALTerm
  | .var _ i         => .var i
  | .unit _          => .unit
  | .tag _ k         => .tag k
  | .pair _ a b      => .pair (elaborateAnn assign a) (elaborateAnn assign b)
  | .fst _ t         => .fst (elaborateAnn assign t)
  | .snd _ t         => .snd (elaborateAnn assign t)
  | .lam id uid body =>
    let dLam  := assign (boxV id)
    let dUse  := assign (boxV uid)
    let dBody := assign (boxV body.rootId)
    let bodyE := EALTerm.wrapBoxes (dBody - dLam) (elaborateAnn assign body)
    if dUse == dLam then
      .lam bodyE
    else
      .lam (.letbox (.var 0) (bodyE.ren skipOneRen))
  | .app id f x      =>
    let dApp := assign (boxV id)
    let dArg := assign (boxV x.rootId)
    .app (elaborateAnn assign f) (EALTerm.wrapBoxes (dArg - dApp) (elaborateAnn assign x))

def elaborate (s : SurfTerm) (assign : Nat → Nat) : EALTerm :=
  let (ann, _) := annotate s
  EALTerm.wrapBoxes (assign (boxV ann.rootId)) (elaborateAnn assign ann)

-- Closedness predicate on `AnnTerm` (all free variables within `depth`).
def AnnTerm.closedAt (depth : Nat) : AnnTerm → Prop
  | .var _ i    => i < depth
  | .unit _     => True
  | .tag _ _    => True
  | .pair _ a b => a.closedAt depth ∧ b.closedAt depth
  | .fst _ t    => t.closedAt depth
  | .snd _ t    => t.closedAt depth
  | .lam _ _ b  => b.closedAt (depth + 1)
  | .app _ f x  => f.closedAt depth ∧ x.closedAt depth

def SurfTerm.closed (s : SurfTerm) : Prop :=
  (annotate s).1.closedAt 0

-- Helper lemmas for elaboration soundness.
theorem skipOneRen_inj : ∀ a b, skipOneRen a = skipOneRen b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [skipOneRen] at h ⊢
  omega

theorem uses_wrapBoxes (k i : Nat) (t : EALTerm) :
    (EALTerm.wrapBoxes k t).uses i = t.uses i := by
  induction k with
  | zero => rfl
  | succ m ih => exact ih

theorem elaborateAnn_uses (assign : Nat → Nat) (t : AnnTerm) :
    ∀ i, (elaborateAnn assign t).uses i = t.uses i := by
  induction t with
  | var _ j => intro i; rfl
  | unit _ | tag _ _ => intro i; rfl
  | pair _ a b iha ihb => intro i; simp [elaborateAnn, EALTerm.uses, AnnTerm.uses, iha, ihb]
  | fst _ t ih | snd _ t ih => intro i; simp [elaborateAnn, EALTerm.uses, AnnTerm.uses, ih]
  | app _ f x ihf ihx =>
    intro i
    simp [elaborateAnn, EALTerm.uses, AnnTerm.uses, uses_wrapBoxes, ihf, ihx]
  | lam id uid body ih =>
    intro i
    simp only [elaborateAnn, AnnTerm.uses]
    split
    · simp [EALTerm.uses, uses_wrapBoxes, ih]
    · simp only [EALTerm.uses]
      have h1 : (0 == i + 1) = false := beq_false_of_ne (by omega)
      have h2 : ((EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV id))
                    (elaborateAnn assign body)).ren skipOneRen).uses (i + 2) =
                (elaborateAnn assign body).uses (i + 1) := by
        have hr := uses_ren_inj skipOneRen_inj (i + 1)
          (EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV id)) (elaborateAnn assign body))
        simpa [skipOneRen, uses_wrapBoxes] using hr
      simp [h1, h2, ih]

theorem eal_strat_wrapBoxes {Δ : List StratEntry} {d k : Nat} {t : EALTerm}
    (hs : EALStrat Δ (d + k) t) : EALStrat Δ d (EALTerm.wrapBoxes k t) := by
  induction k generalizing d with
  | zero => simpa [EALTerm.wrapBoxes] using hs
  | succ m ih =>
    refine .box (ih ?_)
    have heq : d + 1 + m = d + (m + 1) := by omega
    rw [heq]; exact hs

theorem eal_typed_wrapBoxes {Γ : List TypedEntry} {d k : Nat} {t : EALTerm} {T : EALTy}
    (ht : EALTyped Γ (d + k) t T) : EALTyped Γ d (EALTerm.wrapBoxes k t) (EALTy.wrapBang k T) := by
  induction k generalizing d with
  | zero => simpa [EALTerm.wrapBoxes, EALTy.wrapBang] using ht
  | succ m ih =>
    refine .box (ih ?_)
    have heq : d + 1 + m = d + (m + 1) := by omega
    rw [heq]; exact ht

theorem satisfies_append {assign : Nat → Nat} {l1 l2 : List DiffConstraint}
    (h : Satisfies assign (l1 ++ l2)) : Satisfies assign l1 ∧ Satisfies assign l2 :=
  ⟨fun c hc => h c (List.mem_append_left l2 hc), fun c hc => h c (List.mem_append_right l1 hc)⟩

theorem eqDiff_holds {assign : Nat → Nat} {u v : Nat}
    (h : Satisfies assign (eqDiff u v)) : assign u = assign v := by
  have h1 := h { src := u, dst := v, weight := 0 } (by simp [eqDiff])
  have h2 := h { src := v, dst := u, weight := 0 } (by simp [eqDiff])
  simp only [DiffConstraint.holds] at h1 h2
  omega

-- Core Elaboration Stratification Soundness:
-- Any level assignment satisfying `genAnnConstraints` elaborates `t` into a genuinely `EALStrat` term!
theorem elaborateAnn_strat {assign : Nat → Nat} :
    ∀ {env : List Nat} {Δ : List StratEntry} {t : AnnTerm},
      t.closedAt env.length →
      (∀ (i : Nat) (uid : Nat), env[i]? = some uid → ∃ e : StratEntry, Δ[i]? = some e ∧ e.lvl = assign (boxV uid)) →
      Satisfies assign (genAnnConstraints env t) →
      EALStrat Δ (assign (boxV t.rootId)) (elaborateAnn assign t) := by
  intro env Δ t
  induction t generalizing env Δ with
  | var nid i =>
    intro hcl henv hsat
    have hlt : i < env.length := hcl
    have hsome : ∃ uid, env[i]? = some uid := ⟨env[i], List.getElem?_eq_getElem hlt⟩
    obtain ⟨uid, huid⟩ := hsome
    obtain ⟨e, he, hlvl⟩ := henv i uid huid
    simp only [genAnnConstraints, huid] at hsat
    have heq := eqDiff_holds (satisfies_append hsat).1
    exact .var he (by simp only [AnnTerm.rootId]; rw [hlvl, ← heq])
  | unit _ => intro _ _ _; exact .unit
  | tag _ _ => intro _ _ _; exact .tag
  | pair nid a b iha ihb =>
    intro ⟨hcla, hclb⟩ henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨h1, hsat⟩ := satisfies_append hsat
    obtain ⟨h2, hsat⟩ := satisfies_append hsat
    obtain ⟨_, hsat⟩ := satisfies_append hsat
    obtain ⟨hsa, hsb⟩ := satisfies_append hsat
    have ha := iha hcla henv hsa
    have hb := ihb hclb henv hsb
    rw [eqDiff_holds h1] at ha
    rw [eqDiff_holds h2] at hb
    exact .pair ha hb
  | fst nid t ih =>
    intro hcl henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨h1, hsat⟩ := satisfies_append hsat
    obtain ⟨_, hst⟩ := satisfies_append hsat
    have ht := ih hcl henv hst
    rw [eqDiff_holds h1] at ht
    exact .fst ht
  | snd nid t ih =>
    intro hcl henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨h1, hsat⟩ := satisfies_append hsat
    obtain ⟨_, hst⟩ := satisfies_append hsat
    have ht := ih hcl henv hst
    rw [eqDiff_holds h1] at ht
    exact .snd ht
  | app nid f x ihf ihx =>
    intro ⟨hclf, hclx⟩ henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨h1, hsat⟩ := satisfies_append hsat
    obtain ⟨h2, hsat⟩ := satisfies_append hsat
    obtain ⟨_, hsat⟩ := satisfies_append hsat
    obtain ⟨hsf, hsx⟩ := satisfies_append hsat
    have hf := ihf hclf henv hsf
    have hx := ihx hclx henv hsx
    rw [eqDiff_holds h1] at hf
    have hge : assign (boxV nid) ≤ assign (boxV x.rootId) := by
      have hc := h2 (geDiff (boxV x.rootId) (boxV nid) 0) (by simp)
      simp [geDiff, DiffConstraint.holds] at hc; omega
    have hsum : assign (boxV nid) + (assign (boxV x.rootId) - assign (boxV nid)) = assign (boxV x.rootId) := by
      omega
    have hx' : EALStrat Δ (assign (boxV nid) + (assign (boxV x.rootId) - assign (boxV nid))) (elaborateAnn assign x) := by
      rw [hsum]; exact hx
    exact .app hf (eal_strat_wrapBoxes hx')
  | lam nid uid body ih =>
    intro hcl henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨huseC, hsat⟩ := satisfies_append hsat
    obtain ⟨hbodyC, hsbody⟩ := satisfies_append hsat
    have hgeB : assign (boxV nid) ≤ assign (boxV body.rootId) := by
      have hc := hbodyC (geDiff (boxV body.rootId) (boxV nid) 0) (by simp)
      simp [geDiff, DiffConstraint.holds] at hc; omega
    have hsumB : assign (boxV nid) + (assign (boxV body.rootId) - assign (boxV nid)) = assign (boxV body.rootId) := by
      omega
    simp only [elaborateAnn, AnnTerm.rootId]
    by_cases heqU : assign (boxV uid) = assign (boxV nid)
    · have huses1 : body.uses 0 ≤ 1 := by
        by_cases h1 : body.uses 0 ≤ 1
        · exact h1
        · simp only [h1, ↓reduceIte] at huseC
          have hc := huseC (geDiff (boxV uid) (boxV nid) 1) (by simp)
          simp [geDiff, DiffConstraint.holds] at hc; omega
      simp only [heqU, beq_self_eq_true, ↓reduceIte]
      have hbodyS : EALStrat ({ lvl := assign (boxV nid), mode := .aff } :: Δ)
                      (assign (boxV body.rootId)) (elaborateAnn assign body) := by
        refine ih (env := uid :: env) hcl ?_ hsbody
        intro i u hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact ⟨{ lvl := assign (boxV nid), mode := .aff }, rfl, heqU.symm⟩
        | succ j => exact henv j u hi
      have hbodyS' : EALStrat ({ lvl := assign (boxV nid), mode := .aff } :: Δ)
                       (assign (boxV nid) + (assign (boxV body.rootId) - assign (boxV nid)))
                       (elaborateAnn assign body) := by rw [hsumB]; exact hbodyS
      have hwrap := eal_strat_wrapBoxes hbodyS'
      have husesE : (EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV nid))
                      (elaborateAnn assign body)).uses 0 ≤ 1 := by
        rw [uses_wrapBoxes, elaborateAnn_uses]; exact huses1
      exact .lam husesE hwrap
    · have hne : (assign (boxV uid) == assign (boxV nid)) = false := beq_false_of_ne heqU
      have hsuccU : assign (boxV uid) = assign (boxV nid) + 1 := by
        by_cases hu : body.uses 0 ≤ 1
        · simp only [hu, ↓reduceIte] at huseC
          have hc1 := huseC (geDiff (boxV uid) (boxV nid) 0) (by simp)
          have hc2 := huseC (geDiff (boxV nid) (boxV uid) (-1)) (by simp)
          simp [geDiff, DiffConstraint.holds] at hc1 hc2; omega
        · simp only [hu, ↓reduceIte] at huseC
          have hc1 := huseC (geDiff (boxV uid) (boxV nid) 1) (by simp)
          have hc2 := huseC (geDiff (boxV nid) (boxV uid) (-1)) (by simp)
          simp [geDiff, DiffConstraint.holds] at hc1 hc2; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hbodyS : EALStrat ({ lvl := assign (boxV nid) + 1, mode := .modal } :: Δ)
                      (assign (boxV body.rootId)) (elaborateAnn assign body) := by
        refine ih (env := uid :: env) hcl ?_ hsbody
        intro i u hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact ⟨{ lvl := assign (boxV nid) + 1, mode := .modal }, rfl, hsuccU.symm⟩
        | succ j => exact henv j u hi
      have hbodyS' : EALStrat ({ lvl := assign (boxV nid) + 1, mode := .modal } :: Δ)
                       (assign (boxV nid) + (assign (boxV body.rootId) - assign (boxV nid)))
                       (elaborateAnn assign body) := by rw [hsumB]; exact hbodyS
      have hwrap := eal_strat_wrapBoxes hbodyS'
      have hren : EALStrat ({ lvl := assign (boxV nid) + 1, mode := .modal } ::
                            { lvl := assign (boxV nid), mode := .aff } :: Δ)
                    (assign (boxV nid))
                    ((EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV nid))
                        (elaborateAnn assign body)).ren skipOneRen) := by
        refine eal_strat_ren_inj hwrap ?_ skipOneRen_inj
        intro i e hi
        cases i with
        | zero => exact hi
        | succ j => exact hi
      have huses0 : (EALTerm.letbox (.var 0)
                      ((EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV nid))
                          (elaborateAnn assign body)).ren skipOneRen)).uses 0 ≤ 1 := by
        have hzero : ((EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV nid))
                        (elaborateAnn assign body)).ren skipOneRen).uses 1 = 0 :=
          uses_ren_of_not_hit (fun j => by cases j <;> simp [skipOneRen]) _
        simp only [EALTerm.uses, beq_self_eq_true, ↓reduceIte, Nat.zero_add, hzero]
        omega
      exact .lam huses0 (.letbox (.var rfl rfl) hren)

-- Unboxed Surface Typing Judgment (zero `!` syntax in surface terms; levels inferred by `assign`!):
inductive SurfTyped (assign : Nat → Nat) : List (Nat × EALTy) → AnnTerm → EALTy → Prop
  | var  {Γ nid i uid T} :
           Γ[i]? = some (uid, T) →
           SurfTyped assign Γ (.var nid i) T
  | unit {Γ nid} : SurfTyped assign Γ (.unit nid) .unit
  | tag  {Γ nid k} : SurfTyped assign Γ (.tag nid k) .tag
  | pair {Γ nid a b A B} :
           SurfTyped assign Γ a A → SurfTyped assign Γ b B →
           SurfTyped assign Γ (.pair nid a b) (.prod A B)
  | fst  {Γ nid t A B} :
           SurfTyped assign Γ t (.prod A B) →
           SurfTyped assign Γ (.fst nid t) A
  | snd  {Γ nid t A B} :
           SurfTyped assign Γ t (.prod A B) →
           SurfTyped assign Γ (.snd nid t) B
  | lam  {Γ nid uid body A B} :
           SurfTyped assign ((uid, A) :: Γ) body B →
           SurfTyped assign Γ (.lam nid uid body)
             (.arr (if assign (boxV uid) == assign (boxV nid) then A else .bang A)
                   (EALTy.wrapBang (assign (boxV body.rootId) - assign (boxV nid)) B))
  | app  {Γ nid f x A B} :
           SurfTyped assign Γ f (.arr (EALTy.wrapBang (assign (boxV x.rootId) - assign (boxV nid)) A) B) →
           SurfTyped assign Γ x A →
           SurfTyped assign Γ (.app nid f x) B

theorem elaborateAnn_typed {assign : Nat → Nat} :
    ∀ {Γs : List (Nat × EALTy)} {Γ : List TypedEntry} {t : AnnTerm} {T : EALTy},
      SurfTyped assign Γs t T →
      (∀ (i : Nat) (uid : Nat) (U : EALTy), Γs[i]? = some (uid, U) →
        ∃ e : TypedEntry, Γ[i]? = some e ∧ e.ty = U ∧ e.lvl = assign (boxV uid)) →
      Satisfies assign (genAnnConstraints (Γs.map Prod.fst) t) →
      EALTyped Γ (assign (boxV t.rootId)) (elaborateAnn assign t) T := by
  intro Γs Γ t T ht
  induction ht generalizing Γ with
  | @var Γ0 nid i uid U hget =>
    intro henv hsat
    obtain ⟨e, he, hty, hlvl⟩ := henv i uid U hget
    have hmap : (Γ0.map Prod.fst)[i]? = some uid := by rw [List.getElem?_map, hget]; rfl
    simp only [genAnnConstraints, hmap] at hsat
    have heq := eqDiff_holds (satisfies_append hsat).1
    exact hty ▸ .var he (by simp only [AnnTerm.rootId]; rw [hlvl, ← heq])
  | unit => intro _ _; exact .unit
  | tag => intro _ _; exact .tag
  | pair _ _ iha ihb =>
    intro henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨h1, hsat⟩ := satisfies_append hsat
    obtain ⟨h2, hsat⟩ := satisfies_append hsat
    obtain ⟨_, hsat⟩ := satisfies_append hsat
    obtain ⟨hsa, hsb⟩ := satisfies_append hsat
    have ha := iha henv hsa
    have hb := ihb henv hsb
    rw [eqDiff_holds h1] at ha
    rw [eqDiff_holds h2] at hb
    exact .pair ha hb
  | fst _ ih =>
    intro henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨h1, hsat⟩ := satisfies_append hsat
    obtain ⟨_, hst⟩ := satisfies_append hsat
    have ht := ih henv hst
    rw [eqDiff_holds h1] at ht
    exact .fst ht
  | snd _ ih =>
    intro henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨h1, hsat⟩ := satisfies_append hsat
    obtain ⟨_, hst⟩ := satisfies_append hsat
    have ht := ih henv hst
    rw [eqDiff_holds h1] at ht
    exact .snd ht
  | @app Γ0 nid f x A B _ _ ihf ihx =>
    intro henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨h1, hsat⟩ := satisfies_append hsat
    obtain ⟨h2, hsat⟩ := satisfies_append hsat
    obtain ⟨_, hsat⟩ := satisfies_append hsat
    obtain ⟨hsf, hsx⟩ := satisfies_append hsat
    have hf := ihf henv hsf
    have hx := ihx henv hsx
    rw [eqDiff_holds h1] at hf
    have hge : assign (boxV nid) ≤ assign (boxV x.rootId) := by
      have hc := h2 (geDiff (boxV x.rootId) (boxV nid) 0) (by simp)
      simp [geDiff, DiffConstraint.holds] at hc; omega
    have hsum : assign (boxV nid) + (assign (boxV x.rootId) - assign (boxV nid)) = assign (boxV x.rootId) := by
      omega
    have hx' : EALTyped Γ (assign (boxV nid) + (assign (boxV x.rootId) - assign (boxV nid)))
                 (elaborateAnn assign x) A := by rw [hsum]; exact hx
    exact .app hf (eal_typed_wrapBoxes hx')
  | @lam Γ0 nid uid body A B _ ih =>
    intro henv hsat
    simp only [genAnnConstraints, List.append_assoc] at hsat
    obtain ⟨huseC, hsat⟩ := satisfies_append hsat
    obtain ⟨hbodyC, hsbody⟩ := satisfies_append hsat
    have hgeB : assign (boxV nid) ≤ assign (boxV body.rootId) := by
      have hc := hbodyC (geDiff (boxV body.rootId) (boxV nid) 0) (by simp)
      simp [geDiff, DiffConstraint.holds] at hc; omega
    have hsumB : assign (boxV nid) + (assign (boxV body.rootId) - assign (boxV nid)) = assign (boxV body.rootId) := by
      omega
    simp only [elaborateAnn, AnnTerm.rootId]
    by_cases heqU : assign (boxV uid) = assign (boxV nid)
    · have huses1 : body.uses 0 ≤ 1 := by
        by_cases h1 : body.uses 0 ≤ 1
        · exact h1
        · simp only [h1, ↓reduceIte] at huseC
          have hc := huseC (geDiff (boxV uid) (boxV nid) 1) (by simp)
          simp [geDiff, DiffConstraint.holds] at hc; omega
      simp only [heqU, beq_self_eq_true, ↓reduceIte]
      have hbodyT : EALTyped ({ ty := A, lvl := assign (boxV nid), mode := .aff } :: Γ)
                      (assign (boxV body.rootId)) (elaborateAnn assign body) B := by
        refine ih ?_ hsbody
        intro i u U hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨{ ty := A, lvl := assign (boxV nid), mode := .aff }, rfl, rfl, heqU.symm⟩
        | succ j => exact henv j u U hi
      have hbodyT' : EALTyped ({ ty := A, lvl := assign (boxV nid), mode := .aff } :: Γ)
                       (assign (boxV nid) + (assign (boxV body.rootId) - assign (boxV nid)))
                       (elaborateAnn assign body) B := by rw [hsumB]; exact hbodyT
      have hwrap := eal_typed_wrapBoxes hbodyT'
      have husesE : (EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV nid))
                      (elaborateAnn assign body)).uses 0 ≤ 1 := by
        rw [uses_wrapBoxes, elaborateAnn_uses]; exact huses1
      exact .lam husesE hwrap
    · have hne : (assign (boxV uid) == assign (boxV nid)) = false := beq_false_of_ne heqU
      have hsuccU : assign (boxV uid) = assign (boxV nid) + 1 := by
        by_cases hu : body.uses 0 ≤ 1
        · simp only [hu, ↓reduceIte] at huseC
          have hc1 := huseC (geDiff (boxV uid) (boxV nid) 0) (by simp)
          have hc2 := huseC (geDiff (boxV nid) (boxV uid) (-1)) (by simp)
          simp [geDiff, DiffConstraint.holds] at hc1 hc2; omega
        · simp only [hu, ↓reduceIte] at huseC
          have hc1 := huseC (geDiff (boxV uid) (boxV nid) 1) (by simp)
          have hc2 := huseC (geDiff (boxV nid) (boxV uid) (-1)) (by simp)
          simp [geDiff, DiffConstraint.holds] at hc1 hc2; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hbodyT : EALTyped ({ ty := A, lvl := assign (boxV nid) + 1, mode := .modal } :: Γ)
                      (assign (boxV body.rootId)) (elaborateAnn assign body) B := by
        refine ih ?_ hsbody
        intro i u U hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨{ ty := A, lvl := assign (boxV nid) + 1, mode := .modal }, rfl, rfl, hsuccU.symm⟩
        | succ j => exact henv j u U hi
      have hbodyT' : EALTyped ({ ty := A, lvl := assign (boxV nid) + 1, mode := .modal } :: Γ)
                       (assign (boxV nid) + (assign (boxV body.rootId) - assign (boxV nid)))
                       (elaborateAnn assign body) B := by rw [hsumB]; exact hbodyT
      have hwrap := eal_typed_wrapBoxes hbodyT'
      have hren : EALTyped ({ ty := A, lvl := assign (boxV nid) + 1, mode := .modal } ::
                            { ty := .bang A, lvl := assign (boxV nid), mode := .aff } :: Γ)
                    (assign (boxV nid))
                    ((EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV nid))
                        (elaborateAnn assign body)).ren skipOneRen)
                    (EALTy.wrapBang (assign (boxV body.rootId) - assign (boxV nid)) B) := by
        refine eal_typed_ren_inj hwrap ?_ skipOneRen_inj
        intro i e hi
        cases i with
        | zero => exact hi
        | succ j => exact hi
      have huses0 : (EALTerm.letbox (.var 0)
                      ((EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV nid))
                          (elaborateAnn assign body)).ren skipOneRen)).uses 0 ≤ 1 := by
        have hzero : ((EALTerm.wrapBoxes (assign (boxV body.rootId) - assign (boxV nid))
                        (elaborateAnn assign body)).ren skipOneRen).uses 1 = 0 :=
          uses_ren_of_not_hit (fun j => by cases j <;> simp [skipOneRen]) _
        simp only [EALTerm.uses, beq_self_eq_true, ↓reduceIte, Nat.zero_add, hzero]
        omega
      exact .lam huses0 (.letbox (.var (e := { ty := .bang A, lvl := assign (boxV nid), mode := .aff }) rfl rfl) hren)

-- Main Soundness Theorem of Automatic Box Inference (`solveBoxLevels_sound`):
theorem solveBoxLevels_sound {s : SurfTerm} {assign : Array Nat}
    (hcl : s.closed)
    (hsolve : solveBoxLevels (numLevelVars s) (genConstraints s) = some assign) :
    let f := fun i => assign.getD i 0
    Satisfies f (genConstraints s) ∧
    EALStrat [] 0 (elaborate s f) ∧
    EALSN (elaborate s f) ∧
    (∀ T, SurfTyped f [] (annotate s).1 T →
      EALTyped [] 0 (elaborate s f) (EALTy.wrapBang (f (boxV (annotate s).1.rootId)) T)) := by
  intro f
  have hsat : Satisfies f (genConstraints s) := solveBoxLevels_sound_constraints hsolve
  have hstrat0 : EALStrat [] (f (boxV (annotate s).1.rootId)) (elaborateAnn f (annotate s).1) :=
    elaborateAnn_strat (env := []) hcl (fun _ _ h => by simp at h) hsat
  have hstrat : EALStrat [] 0 (elaborate s f) := by
    unfold elaborate
    dsimp only
    exact eal_strat_wrapBoxes (by simpa using hstrat0)
  refine ⟨hsat, hstrat, eal_strat_strong_normalization hstrat, ?_⟩
  intro T hst
  unfold elaborate
  dsimp only
  have ht0 := elaborateAnn_typed hst (Γ := []) (fun _ _ _ h => by simp at h) hsat
  exact eal_typed_wrapBoxes (by simpa using ht0)

-- ============================================================================
-- 6.2 Executable Verification: Unboxed `map(f, xs)` Succeeds & `ω = λx. x x` Rejected!
-- ============================================================================

-- Unboxed Pythonish `map2(f, x, y) = (f(x), f(y))` — ZERO manual box/letbox annotations!
def surfMap2 : SurfTerm :=
  .lam (.lam (.lam (.pair (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0)))))

-- Unboxed Pythonish capturing closure `k => map2(x => (k, x))` — ZERO manual box/letbox annotations!
def surfCaptureMap : SurfTerm :=
  .lam (.app surfMap2 (.lam (.pair (.var 1) (.var 0))))

-- Unboxed Pythonish Church `map(f, xs) = λs. xs (λa. λacc. s (f a) acc)` — ZERO manual boxes!
def surfMapChurch : SurfTerm :=
  .lam (.lam (.lam (.app (.var 1) (.lam (.lam (.app (.app (.var 2) (.app (.var 4) (.var 1))) (.var 0)))))))

-- Unboxed illegal self-application `ω = λx. x x`!
def surfOmega : SurfTerm :=
  .lam (.app (.var 0) (.var 0))

-- Kernel-verified automatic box inference on unboxed `surfMap2`, `surfCaptureMap`, `surfMapChurch`,
-- AND kernel-verified rejection + explicit positive cycle witness on unboxed `surfOmega`!
set_option maxRecDepth 8192 in
theorem infer_map2_succeeds :
    (solveBoxLevels (numLevelVars surfMap2) (genConstraints surfMap2)).isSome = true := by
  decide

set_option maxRecDepth 8192 in
theorem infer_capture_map_succeeds :
    (solveBoxLevels (numLevelVars surfCaptureMap) (genConstraints surfCaptureMap)).isSome = true := by
  decide

set_option maxRecDepth 8192 in
theorem infer_map_church_succeeds :
    (solveBoxLevels (numLevelVars surfMapChurch) (genConstraints surfMapChurch)).isSome = true := by
  decide

theorem infer_omega_rejects :
    solveBoxLevels (numLevelVars surfOmega) (genConstraints surfOmega) = none := by
  decide

theorem infer_omega_cycle_verified :
    (match findPositiveCycle (numLevelVars surfOmega) (genConstraints surfOmega) with
     | some cyc => verifyPositiveCycle (genConstraints surfOmega) cyc
     | none     => false) = true := by
  decide

-- Combined executable theorem answering Taelin's ergonomics question:
-- `solveBoxLevels` automatically infers valid EAL boxes for unboxed `map` & capturing-closure `map`
-- (elaborating into genuinely `EALTyped` terms!) and rejects unboxed `ω = λx. x x`!
theorem infer_map_succeeds :
    (solveBoxLevels (numLevelVars surfMap2) (genConstraints surfMap2)).isSome = true ∧
    (solveBoxLevels (numLevelVars surfCaptureMap) (genConstraints surfCaptureMap)).isSome = true ∧
    (solveBoxLevels (numLevelVars surfMapChurch) (genConstraints surfMapChurch)).isSome = true ∧
    solveBoxLevels (numLevelVars surfOmega) (genConstraints surfOmega) = none :=
  ⟨infer_map2_succeeds, infer_capture_map_succeeds, infer_map_church_succeeds, infer_omega_rejects⟩

-- Verify that the automatically inferred `elaborate surfCaptureMap assign` is genuinely `EALTyped`!
set_option maxRecDepth 8192 in
theorem infer_capture_map_elaborated_typed :
    ∃ assign : Array Nat,
      solveBoxLevels (numLevelVars surfCaptureMap) (genConstraints surfCaptureMap) = some assign ∧
      EALTyped [] 0 (elaborate surfCaptureMap (fun i => assign.getD i 0))
        (.arr (.bang .tag) (.arr (.bang .tag) (.arr (.bang .tag)
          (.bang (.prod (.prod .tag .tag) (.prod .tag .tag)))))) := by
  cases h : solveBoxLevels (numLevelVars surfCaptureMap) (genConstraints surfCaptureMap) with
  | none =>
    have hs := infer_capture_map_succeeds
    rw [h] at hs; cases hs
  | some assign =>
    refine ⟨assign, rfl, ?_⟩
    have helab : elaborate surfCaptureMap (fun i => assign.getD i 0) =
        .lam (.letbox (.var 0)
          (.app
            (.lam (.letbox (.var 0)
              (.lam (.letbox (.var 0)
                (.lam (.letbox (.var 0)
                  (.box (.pair (.app (.var 4) (.var 2)) (.app (.var 4) (.var 0))))))))))
            (.box (.lam (.pair (.var 1) (.var 0)))))) := by
      have hcomp :
          (solveBoxLevels (numLevelVars surfCaptureMap) (genConstraints surfCaptureMap)).map
            (fun a => elaborate surfCaptureMap (fun i => a.getD i 0)) =
          some (.lam (.letbox (.var 0)
            (.app
              (.lam (.letbox (.var 0)
                (.lam (.letbox (.var 0)
                  (.lam (.letbox (.var 0)
                    (.box (.pair (.app (.var 4) (.var 2)) (.app (.var 4) (.var 0))))))))))
              (.box (.lam (.pair (.var 1) (.var 0))))))) := by
        decide
      rw [h] at hcomp
      simpa using hcomp
    rw [helab]
    refine .lam (by decide) (.letbox (.var (e := { ty := .bang .tag, lvl := 0, mode := .aff }) rfl rfl) ?_)
    refine .app (A := .bang (.arr .tag (.prod .tag .tag))) ?_ ?_
    · refine .lam (by decide) (.letbox (.var (e := { ty := .bang (.arr .tag (.prod .tag .tag)), lvl := 0, mode := .aff }) rfl rfl) ?_)
      refine .lam (by decide) (.letbox (.var (e := { ty := .bang .tag, lvl := 0, mode := .aff }) rfl rfl) ?_)
      refine .lam (by decide) (.letbox (.var (e := { ty := .bang .tag, lvl := 0, mode := .aff }) rfl rfl) ?_)
      refine .box (.pair
        (.app (.var (e := { ty := .arr .tag (.prod .tag .tag), lvl := 1, mode := .modal }) rfl rfl)
              (.var (e := { ty := .tag, lvl := 1, mode := .modal }) rfl rfl))
        (.app (.var (e := { ty := .arr .tag (.prod .tag .tag), lvl := 1, mode := .modal }) rfl rfl)
              (.var (e := { ty := .tag, lvl := 1, mode := .modal }) rfl rfl)))
    · refine .box (.lam (by decide) (.pair
        (.var (e := { ty := .tag, lvl := 1, mode := .modal }) rfl rfl)
        (.var (e := { ty := .tag, lvl := 1, mode := .aff }) rfl rfl)))

end Semantic.EAL


