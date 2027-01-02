namespace Semantic.SelfTypes

-- ============================================================================
-- 1. Minimal Dependent Self-Type Calculus (3 Core Type Formers: Π, θ, Type ℓ)
-- ============================================================================

-- Non-nested inductive AST: `self` (unindexed θ(X,x).T) and `selfIdx` (indexed θ(F,i,x).T)
-- represent the single self-type former θ, alongside dependent functions Π (`pi`) and universe `univ`.
inductive STerm where
  | var     (i : Nat)
  | univ    (lvl : Nat)
  | pi      (dom cod : STerm)
  | self    (body : STerm)
  | selfIdx (I idx body : STerm)
  | lam     (body : STerm)
  | app     (f a : STerm)
  | selfIn  (t : STerm)
  | selfOut (t : STerm)
  deriving DecidableEq, Repr, Inhabited

def STerm.star : STerm := .univ 0

def apps : STerm → List STerm → STerm
  | f, []      => f
  | f, a :: as => apps (.app f a) as

def splitAppsAux : STerm → List STerm → STerm × List STerm
  | .app f a, acc => splitAppsAux f (a :: acc)
  | t, acc        => (t, acc)

def splitApps (t : STerm) : STerm × List STerm := splitAppsAux t []

def Ren.up (r : Nat → Nat) : Nat → Nat
  | 0     => 0
  | i + 1 => r i + 1

def Ren.up2 (r : Nat → Nat) : Nat → Nat := Ren.up (Ren.up r)
def Ren.up3 (r : Nat → Nat) : Nat → Nat := Ren.up (Ren.up (Ren.up r))

def STerm.ren (r : Nat → Nat) : STerm → STerm
  | .var i          => .var (r i)
  | .univ l         => .univ l
  | .pi A B         => .pi (A.ren r) (B.ren (Ren.up r))
  | .self b         => .self (b.ren (Ren.up2 r))
  | .selfIdx I i b  => .selfIdx (I.ren r) (i.ren r) (b.ren (Ren.up3 r))
  | .lam b          => .lam (b.ren (Ren.up r))
  | .app f a        => .app (f.ren r) (a.ren r)
  | .selfIn t       => .selfIn (t.ren r)
  | .selfOut t      => .selfOut (t.ren r)

def Subst.up (σ : Nat → STerm) : Nat → STerm
  | 0     => .var 0
  | i + 1 => (σ i).ren Nat.succ

def Subst.up2 (σ : Nat → STerm) : Nat → STerm := Subst.up (Subst.up σ)
def Subst.up3 (σ : Nat → STerm) : Nat → STerm := Subst.up (Subst.up (Subst.up σ))

def STerm.sub (σ : Nat → STerm) : STerm → STerm
  | .var i          => σ i
  | .univ l         => .univ l
  | .pi A B         => .pi (A.sub σ) (B.sub (Subst.up σ))
  | .self b         => .self (b.sub (Subst.up2 σ))
  | .selfIdx I i b  => .selfIdx (I.sub σ) (i.sub σ) (b.sub (Subst.up3 σ))
  | .lam b          => .lam (b.sub (Subst.up σ))
  | .app f a        => .app (f.sub σ) (a.sub σ)
  | .selfIn t       => .selfIn (t.sub σ)
  | .selfOut t      => .selfOut (t.sub σ)

def STerm.inst1 (body a : STerm) : STerm :=
  body.sub fun
    | 0     => a
    | i + 1 => .var i

def STerm.inst2 (body a b : STerm) : STerm :=
  body.sub fun
    | 0     => a
    | 1     => b
    | i + 2 => .var i

def STerm.inst3 (body a b c : STerm) : STerm :=
  body.sub fun
    | 0     => a
    | 1     => b
    | 2     => c
    | i + 3 => .var i

def selfFam (I body : STerm) : STerm :=
  .lam (.selfIdx (I.ren Nat.succ) (.var 0) (body.ren (Ren.up3 Nat.succ)))

def STerm.tyArity : STerm → Option Nat
  | .univ _ => some 0
  | .pi _ B => B.tyArity.map (· + 1)
  | _       => none

def STerm.occurs (k : Nat) : STerm → Bool
  | .var j          => j == k
  | .univ _         => false
  | .pi A B         => A.occurs k || B.occurs (k + 1)
  | .self b         => b.occurs (k + 2)
  | .selfIdx I i b  => I.occurs k || i.occurs k || b.occurs (k + 3)
  | .lam b          => b.occurs (k + 1)
  | .app f a        => f.occurs k || a.occurs k
  | .selfIn t       => t.occurs k
  | .selfOut t      => t.occurs k

def STerm.closedBool (depth : Nat) : STerm → Bool
  | .var j          => j < depth
  | .univ _         => true
  | .pi A B         => A.closedBool depth && B.closedBool (depth + 1)
  | .self b         => b.closedBool (depth + 2)
  | .selfIdx I i b  => I.closedBool depth && i.closedBool depth && b.closedBool (depth + 3)
  | .lam b          => b.closedBool (depth + 1)
  | .app f a        => f.closedBool depth && a.closedBool depth
  | .selfIn t       => t.closedBool depth
  | .selfOut t      => t.closedBool depth

theorem apps_append (f : STerm) (xs ys : List STerm) :
    apps f (xs ++ ys) = apps (apps f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem apps_ren (r : Nat → Nat) (f : STerm) (xs : List STerm) :
    (apps f xs).ren r = apps (f.ren r) (xs.map (STerm.ren r)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem apps_sub (σ : Nat → STerm) (f : STerm) (xs : List STerm) :
    (apps f xs).sub σ = apps (f.sub σ) (xs.map (STerm.sub σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem splitAppsAux_apps (f : STerm) (xs acc : List STerm) :
    splitAppsAux (apps f xs) acc = splitAppsAux f (xs ++ acc) := by
  induction xs generalizing f acc with
  | nil => rfl
  | cons a as ih => exact ih (.app f a) acc

theorem splitApps_apps_var (i : Nat) (xs : List STerm) :
    splitApps (apps (.var i) xs) = (.var i, xs) := by
  simp [splitApps, splitAppsAux_apps, splitAppsAux]

theorem splitAppsAux_eq (t : STerm) (acc : List STerm) :
    apps (splitAppsAux t acc).1 (splitAppsAux t acc).2 = apps t acc := by
  induction t generalizing acc with
  | app f a ihf _ => exact ihf (a :: acc)
  | _ => rfl

theorem splitApps_eq (t : STerm) : apps (splitApps t).1 (splitApps t).2 = t :=
  splitAppsAux_eq t []

theorem ren_up_comp (r1 r2 : Nat → Nat) :
    Ren.up r2 ∘ Ren.up r1 = Ren.up (r2 ∘ r1) := by
  funext i; cases i <;> rfl

theorem ren_comp (r1 r2 : Nat → Nat) (t : STerm) :
    (t.ren r1).ren r2 = t.ren (r2 ∘ r1) := by
  induction t generalizing r1 r2 with
  | var _ | univ _ => rfl
  | pi A B ihA ihB => simp [STerm.ren, ihA, ihB, ren_up_comp]
  | self b ih => simp [STerm.ren, ih, Ren.up2, ren_up_comp]
  | selfIdx I i b ihI ihi ihb => simp [STerm.ren, ihI, ihi, ihb, Ren.up3, ren_up_comp]
  | lam b ih => simp [STerm.ren, ih, ren_up_comp]
  | app f a ihf iha => simp [STerm.ren, ihf, iha]
  | selfIn t ih | selfOut t ih => simp [STerm.ren, ih]

theorem ren_id (t : STerm) : t.ren id = t := by
  have hup : Ren.up id = id := by funext i; cases i <;> rfl
  have hup2 : Ren.up2 id = id := by simp [Ren.up2, hup]
  have hup3 : Ren.up3 id = id := by simp [Ren.up3, hup]
  induction t with
  | var _ | univ _ => rfl
  | pi A B ihA ihB => simp [STerm.ren, hup, ihA, ihB]
  | self b ih => simp [STerm.ren, hup2, ih]
  | selfIdx I i b ihI ihi ihb => simp [STerm.ren, hup3, ihI, ihi, ihb]
  | lam b ih => simp [STerm.ren, hup, ih]
  | app f a ihf iha => simp [STerm.ren, ihf, iha]
  | selfIn t ih | selfOut t ih => simp [STerm.ren, ih]

theorem ren_eq_sub (r : Nat → Nat) (t : STerm) :
    t.ren r = t.sub (fun i => .var (r i)) := by
  induction t generalizing r with
  | var _ | univ _ => rfl
  | pi A B ihA ihB =>
    simp only [STerm.ren, STerm.sub, ihA, ihB]
    congr 1; congr 1; funext i; cases i <;> rfl
  | self b ih =>
    simp only [STerm.ren, STerm.sub, ih]
    congr 1; congr 1; funext i
    cases i with | zero => rfl | succ j => cases j <;> rfl
  | selfIdx I i b ihI ihi ihb =>
    simp only [STerm.ren, STerm.sub, ihI, ihi, ihb]
    congr 1; congr 1; funext j
    cases j with
    | zero => rfl
    | succ k => cases k with | zero => rfl | succ m => cases m <;> rfl
  | lam b ih =>
    simp only [STerm.ren, STerm.sub, ih]
    congr 1; congr 1; funext i; cases i <;> rfl
  | app f a ihf iha => simp [STerm.ren, STerm.sub, ihf, iha]
  | selfIn t ih | selfOut t ih => simp [STerm.ren, STerm.sub, ih]

theorem sub_ren_up (σ : Nat → STerm) (r : Nat → Nat) :
    Subst.up σ ∘ Ren.up r = Subst.up (σ ∘ r) := by
  funext i; cases i <;> rfl

theorem sub_ren (σ : Nat → STerm) (r : Nat → Nat) (t : STerm) :
    (t.ren r).sub σ = t.sub (σ ∘ r) := by
  induction t generalizing σ r with
  | var _ | univ _ => rfl
  | pi A B ihA ihB => simp [STerm.ren, STerm.sub, ihA, ihB, sub_ren_up]
  | self b ih => simp [STerm.ren, STerm.sub, ih, Ren.up2, Subst.up2, sub_ren_up]
  | selfIdx I i b ihI ihi ihb => simp [STerm.ren, STerm.sub, ihI, ihi, ihb, Ren.up3, Subst.up3, sub_ren_up]
  | lam b ih => simp [STerm.ren, STerm.sub, ih, sub_ren_up]
  | app f a ihf iha => simp [STerm.ren, STerm.sub, ihf, iha]
  | selfIn t ih | selfOut t ih => simp [STerm.ren, STerm.sub, ih]

theorem ren_sub_up (r : Nat → Nat) (σ : Nat → STerm) :
    (fun i => (Subst.up σ i).ren (Ren.up r)) = Subst.up (fun i => (σ i).ren r) := by
  funext i; cases i with
  | zero => rfl
  | succ j => simp [Subst.up, ren_comp]; rfl

theorem ren_sub (r : Nat → Nat) (σ : Nat → STerm) (t : STerm) :
    (t.sub σ).ren r = t.sub (fun i => (σ i).ren r) := by
  induction t generalizing r σ with
  | var _ | univ _ => rfl
  | pi A B ihA ihB => simp [STerm.ren, STerm.sub, ihA, ihB, ren_sub_up]
  | self b ih => simp [STerm.ren, STerm.sub, ih, Ren.up2, Subst.up2, ren_sub_up]
  | selfIdx I i b ihI ihi ihb => simp [STerm.ren, STerm.sub, ihI, ihi, ihb, Ren.up3, Subst.up3, ren_sub_up]
  | lam b ih => simp [STerm.ren, STerm.sub, ih, ren_sub_up]
  | app f a ihf iha => simp [STerm.ren, STerm.sub, ihf, iha]
  | selfIn t ih | selfOut t ih => simp [STerm.ren, STerm.sub, ih]

theorem sub_sub_up (σ τ : Nat → STerm) :
    (fun i => (Subst.up τ i).sub (Subst.up σ)) = Subst.up (fun i => (τ i).sub σ) := by
  funext i; cases i with
  | zero => rfl
  | succ j => simp [Subst.up, sub_ren, ren_sub]; rfl

theorem sub_sub (σ τ : Nat → STerm) (t : STerm) :
    (t.sub τ).sub σ = t.sub (fun i => (τ i).sub σ) := by
  induction t generalizing σ τ with
  | var _ | univ _ => rfl
  | pi A B ihA ihB => simp [STerm.sub, ihA, ihB, sub_sub_up]
  | self b ih => simp [STerm.sub, ih, Subst.up2, sub_sub_up]
  | selfIdx I i b ihI ihi ihb => simp [STerm.sub, ihI, ihi, ihb, Subst.up3, sub_sub_up]
  | lam b ih => simp [STerm.sub, ih, sub_sub_up]
  | app f a ihf iha => simp [STerm.sub, ihf, iha]
  | selfIn t ih | selfOut t ih => simp [STerm.sub, ih]

theorem sub_var (t : STerm) : t.sub STerm.var = t := by
  have hup : Subst.up STerm.var = STerm.var := by funext i; cases i <;> rfl
  have hup2 : Subst.up2 STerm.var = STerm.var := by simp [Subst.up2, hup]
  have hup3 : Subst.up3 STerm.var = STerm.var := by simp [Subst.up3, hup]
  induction t with
  | var _ | univ _ => rfl
  | pi A B ihA ihB => simp [STerm.sub, hup, ihA, ihB]
  | self b ih => simp [STerm.sub, hup2, ih]
  | selfIdx I i b ihI ihi ihb => simp [STerm.sub, hup3, ihI, ihi, ihb]
  | lam b ih => simp [STerm.sub, hup, ih]
  | app f a ihf iha => simp [STerm.sub, ihf, iha]
  | selfIn t ih | selfOut t ih => simp [STerm.sub, ih]

theorem ren_succ_inst1 (t a : STerm) : (t.ren Nat.succ).inst1 a = t := by
  rw [STerm.inst1, sub_ren]
  exact sub_var t

theorem inst1_sub (b a : STerm) (σ : Nat → STerm) :
    (b.sub (Subst.up σ)).inst1 (a.sub σ) = (b.inst1 a).sub σ := by
  simp only [STerm.inst1, sub_sub]
  congr 1; funext i; cases i with
  | zero => rfl
  | succ j =>
    simp only [Subst.up, sub_ren]
    exact sub_var (σ j)

theorem inst1_eq_sub (b a : STerm) (σ : Nat → STerm) :
    (b.sub (Subst.up σ)).inst1 a = b.sub (fun | 0 => a | i + 1 => σ i) := by
  simp only [STerm.inst1, sub_sub]
  congr 1; funext i; cases i with
  | zero => rfl
  | succ j =>
    simp only [Subst.up, sub_ren]
    exact sub_var (σ j)

theorem closedBool_sub {t : STerm} {d : Nat} (h : t.closedBool d = true)
    {σ : Nat → STerm} (hσ : ∀ i, i < d → σ i = .var i) : t.sub σ = t := by
  induction t generalizing d σ with
  | var j =>
    simp only [STerm.closedBool, decide_eq_true_eq] at h
    exact hσ j h
  | univ _ => rfl
  | pi A B ihA ihB =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp only [STerm.sub, ihA h.1 hσ]
    congr 1; apply ihB h.2
    intro i hi; cases i with
    | zero => rfl
    | succ j => simp [Subst.up, hσ j (Nat.lt_of_succ_lt_succ hi), STerm.ren]
  | self b ih =>
    simp only [STerm.closedBool] at h
    simp only [STerm.sub]; congr 1; apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ m =>
        have hm : m < d := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
        simp [Subst.up2, Subst.up, hσ m hm, STerm.ren]
  | selfIdx I i0 b ihI ihi ihb =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp only [STerm.sub, ihI h.1.1 hσ, ihi h.1.2 hσ]
    congr 1; apply ihb h.2
    intro i hi; cases i with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ m => cases m with
        | zero => rfl
        | succ n =>
          have hn : n < d := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
          simp [Subst.up3, Subst.up, hσ n hn, STerm.ren]
  | lam b ih =>
    simp only [STerm.closedBool] at h
    simp only [STerm.sub]; congr 1; apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ j => simp [Subst.up, hσ j (Nat.lt_of_succ_lt_succ hi), STerm.ren]
  | app f a ihf iha =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp [STerm.sub, ihf h.1 hσ, iha h.2 hσ]
  | selfIn t ih => exact congrArg STerm.selfIn (ih h hσ)
  | selfOut t ih => exact congrArg STerm.selfOut (ih h hσ)

theorem closed_sub {t : STerm} (h : t.closedBool 0 = true) (σ : Nat → STerm) :
    t.sub σ = t :=
  closedBool_sub h (fun _ hi => absurd hi (Nat.not_lt_zero _))

theorem closed_ren {t : STerm} (h : t.closedBool 0 = true) (r : Nat → Nat) :
    t.ren r = t := by
  rw [ren_eq_sub]; exact closed_sub h _

theorem sub_ren_inst1 (t a : STerm) :
    (t.ren Nat.succ).sub (fun | 0 => a | i + 1 => .var i) = t :=
  ren_succ_inst1 t a

theorem closedBool_not_occurs {t : STerm} {d k : Nat} (h : t.closedBool d = true) (hd : d ≤ k) :
    t.occurs k = false := by
  induction t generalizing d k with
  | var v =>
    simp only [STerm.closedBool, decide_eq_true_eq] at h
    simp only [STerm.occurs, beq_eq_false_iff_ne]
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h hd)
  | univ _ => rfl
  | pi X Y ihX ihY =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp [STerm.occurs, ihX h.1 hd, ihY h.2 (Nat.add_le_add_right hd 1)]
  | self b ih => exact ih h (Nat.add_le_add_right hd 2)
  | selfIdx I i b ihI ihi ihb =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp [STerm.occurs, ihI h.1.1 hd, ihi h.1.2 hd, ihb h.2 (Nat.add_le_add_right hd 3)]
  | lam b ih => exact ih h (Nat.add_le_add_right hd 1)
  | app f a ihf iha =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp [STerm.occurs, ihf h.1 hd, iha h.2 hd]
  | selfIn t ih => exact ih h hd
  | selfOut t ih => exact ih h hd

theorem closedBool_mono {t : STerm} {d1 d2 : Nat} (hle : d1 ≤ d2)
    (h : t.closedBool d1 = true) : t.closedBool d2 = true := by
  induction t generalizing d1 d2 with
  | var j =>
    simp only [STerm.closedBool, decide_eq_true_eq] at h ⊢
    exact Nat.lt_of_lt_of_le h hle
  | univ _ => rfl
  | pi A B ihA ihB =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h ⊢
    exact ⟨ihA hle h.1, ihB (Nat.add_le_add_right hle 1) h.2⟩
  | self b ih => exact ih (Nat.add_le_add_right hle 2) h
  | selfIdx I i0 b ihI ihi ihb =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ihI hle h.1.1, ihi hle h.1.2⟩, ihb (Nat.add_le_add_right hle 3) h.2⟩
  | lam b ih => exact ih (Nat.add_le_add_right hle 1) h
  | app f a ihf iha =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h ⊢
    exact ⟨ihf hle h.1, iha hle h.2⟩
  | selfIn t ih => exact ih hle h
  | selfOut t ih => exact ih hle h

theorem sub_ext_closedBool {t : STerm} {d : Nat} (h : t.closedBool d = true)
    {σ1 σ2 : Nat → STerm} (hs : ∀ j, j < d → σ1 j = σ2 j) : t.sub σ1 = t.sub σ2 := by
  induction t generalizing d σ1 σ2 with
  | var j =>
    simp only [STerm.closedBool, decide_eq_true_eq] at h
    exact hs j h
  | univ _ => rfl
  | pi A B ihA ihB =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp only [STerm.sub, ihA h.1 hs]
    congr 1; apply ihB h.2
    intro j hj; cases j with
    | zero => rfl
    | succ m => simp [Subst.up, hs m (Nat.lt_of_succ_lt_succ hj)]
  | self b ih =>
    simp only [STerm.closedBool] at h
    simp only [STerm.sub]; congr 1; apply ih h
    intro j hj; cases j with
    | zero => rfl
    | succ m => cases m with
      | zero => rfl
      | succ k => simp [Subst.up2, Subst.up, hs k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))]
  | selfIdx I i0 b ihI ihi ihb =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp only [STerm.sub, ihI h.1.1 hs, ihi h.1.2 hs]
    congr 1; apply ihb h.2
    intro j hj; cases j with
    | zero => rfl
    | succ m => cases m with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ n =>
          simp [Subst.up3, Subst.up,
            hs n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))]
  | lam b ih =>
    simp only [STerm.closedBool] at h
    simp only [STerm.sub]; congr 1; apply ih h
    intro j hj; cases j with
    | zero => rfl
    | succ m => simp [Subst.up, hs m (Nat.lt_of_succ_lt_succ hj)]
  | app f a ihf iha =>
    simp only [STerm.closedBool, Bool.and_eq_true] at h
    simp [STerm.sub, ihf h.1 hs, iha h.2 hs]
  | selfIn t ih => exact congrArg STerm.selfIn (ih h hs)
  | selfOut t ih => exact congrArg STerm.selfOut (ih h hs)

theorem tyArity_ren (r : Nat → Nat) (t : STerm) : (t.ren r).tyArity = t.tyArity := by
  induction t generalizing r with
  | univ _ => rfl
  | pi _ B _ ihB => simp [STerm.ren, STerm.tyArity, ihB]
  | var _ | self _ | selfIdx _ _ _ | lam _ | app _ _ | selfIn _ | selfOut _ => rfl

theorem tyArity_sub (σ : Nat → STerm) (hσ : ∀ i, (σ i).tyArity = none) (t : STerm) :
    (t.sub σ).tyArity = t.tyArity := by
  induction t generalizing σ with
  | var i => exact hσ i
  | univ _ => rfl
  | pi _ B _ ihB =>
    simp only [STerm.sub, STerm.tyArity]
    rw [ihB (Subst.up σ) (fun i => by
      cases i with
      | zero => rfl
      | succ j => rw [Subst.up, tyArity_ren]; exact hσ j)]
  | self _ _ | selfIdx _ _ _ _ _ _ | lam _ _ | app _ _ _ _ | selfIn _ _ | selfOut _ _ => rfl

theorem sub_ext_not_occurs {t : STerm} {k : Nat} (h : t.occurs k = false)
    {σ1 σ2 : Nat → STerm} (heq : ∀ i, i ≠ k → σ1 i = σ2 i) :
    t.sub σ1 = t.sub σ2 := by
  induction t generalizing k σ1 σ2 with
  | var j =>
    simp only [STerm.occurs, beq_eq_false_iff_ne] at h
    exact heq j h
  | univ _ => rfl
  | pi A B ihA ihB =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at h
    simp only [STerm.sub, ihA h.1 heq]
    congr 1; apply ihB h.2
    intro i hi; cases i with
    | zero => rfl
    | succ j =>
      simp only [Subst.up]
      exact congrArg (STerm.ren Nat.succ) (heq j (fun h' => hi (congrArg Nat.succ h')))
  | self b ih =>
    simp only [STerm.occurs] at h
    simp only [STerm.sub]; congr 1; apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ m =>
        simp only [Subst.up2, Subst.up]
        exact congrArg (fun x => (x.ren Nat.succ).ren Nat.succ)
          (heq m (fun h' => hi (congrArg (· + 2) h')))
  | selfIdx I idx0 b ihI ihi ihb =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at h
    simp only [STerm.sub, ihI h.1.1 heq, ihi h.1.2 heq]
    congr 1; apply ihb h.2
    intro i hi; cases i with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ m => cases m with
        | zero => rfl
        | succ n =>
          simp only [Subst.up3, Subst.up]
          exact congrArg (fun x => ((x.ren Nat.succ).ren Nat.succ).ren Nat.succ)
            (heq n (fun h' => hi (congrArg (· + 3) h')))
  | lam b ih =>
    simp only [STerm.occurs] at h
    simp only [STerm.sub]; congr 1; apply ih h
    intro i hi; cases i with
    | zero => rfl
    | succ j =>
      simp only [Subst.up]
      exact congrArg (STerm.ren Nat.succ) (heq j (fun h' => hi (congrArg Nat.succ h')))
  | app f a ihf iha =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at h
    simp only [STerm.sub, ihf h.1 heq, iha h.2 heq]
  | selfIn t ih => exact congrArg STerm.selfIn (ih h heq)
  | selfOut t ih => exact congrArg STerm.selfOut (ih h heq)

-- Deterministic weak-head small-step β + self-β reduction.
inductive Step : STerm → STerm → Prop
  | beta     : Step (.app (.lam b) a) (b.inst1 a)
  | app_f    : Step f f' → Step (.app f a) (.app f' a)
  | selfBeta : Step (.selfOut (.selfIn t)) t
  | selfOut  : Step t t' → Step (.selfOut t) (.selfOut t')

inductive Steps : STerm → STerm → Prop
  | refl : Steps t t
  | step : Step t u → Steps u v → Steps t v

inductive StepsN : Nat → STerm → STerm → Prop
  | zero : StepsN 0 t t
  | succ : Step t u → StepsN n u v → StepsN (n + 1) t v

def Terminates (t : STerm) : Prop := Acc (fun u t => Step t u) t

def Normal (t : STerm) : Prop := ∀ u, ¬ Step t u

def Conv (a b : STerm) : Prop := ∃ c, Steps a c ∧ Steps b c

inductive ListConv : List STerm → List STerm → Prop
  | nil  : ListConv [] []
  | cons : Conv a b → ListConv as bs → ListConv (a :: as) (b :: bs)

theorem step_det {t u1 u2 : STerm} (h1 : Step t u1) (h2 : Step t u2) : u1 = u2 := by
  induction h1 generalizing u2 with
  | beta => cases h2 with | beta => rfl | app_f s => cases s
  | app_f s ih => cases h2 with | beta => cases s | app_f s2 => exact congrArg (STerm.app · _) (ih s2)
  | selfBeta => cases h2 with | selfBeta => rfl | selfOut s => cases s
  | selfOut s ih => cases h2 with | selfBeta => cases s | selfOut s2 => exact congrArg STerm.selfOut (ih s2)

theorem step_sub {t u : STerm} (h : Step t u) (σ : Nat → STerm) :
    Step (t.sub σ) (u.sub σ) := by
  induction h with
  | beta => rw [← inst1_sub]; exact .beta
  | app_f _ ih => exact .app_f ih
  | selfBeta => exact .selfBeta
  | selfOut _ ih => exact .selfOut ih

theorem step_ren {t u : STerm} (h : Step t u) (r : Nat → Nat) :
    Step (t.ren r) (u.ren r) := by
  rw [ren_eq_sub, ren_eq_sub]; exact step_sub h _

theorem steps_trans {a b c : STerm} (h1 : Steps a b) (h2 : Steps b c) : Steps a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem steps_single {a b : STerm} (h : Step a b) : Steps a b := .step h .refl

theorem steps_app_f {f f' a : STerm} (h : Steps f f') : Steps (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.app_f s) ih

theorem steps_apps_f {f f' : STerm} (xs : List STerm) (h : Steps f f') :
    Steps (apps f xs) (apps f' xs) := by
  induction xs generalizing f f' with
  | nil => exact h
  | cons a as ih => exact ih (steps_app_f h)

theorem steps_selfOut {t t' : STerm} (h : Steps t t') : Steps (.selfOut t) (.selfOut t') := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.selfOut s) ih

theorem steps_sub {t u : STerm} (h : Steps t u) (σ : Nat → STerm) :
    Steps (t.sub σ) (u.sub σ) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (step_sub s σ) ih

theorem steps_confluent {a b c : STerm} (h1 : Steps a b) (h2 : Steps a c) :
    ∃ d, Steps b d ∧ Steps c d := by
  induction h1 generalizing c with
  | refl => exact ⟨c, h2, .refl⟩
  | step s h1' ih =>
    cases h2 with
    | refl => exact ⟨_, .refl, .step s h1'⟩
    | step s2 h2' =>
      rw [step_det s2 s] at h2'
      exact ih h2'

theorem conv_refl (a : STerm) : Conv a a := ⟨a, .refl, .refl⟩

theorem conv_symm {a b : STerm} (h : Conv a b) : Conv b a :=
  let ⟨c, h1, h2⟩ := h; ⟨c, h2, h1⟩

theorem conv_trans {a b c : STerm} (h1 : Conv a b) (h2 : Conv b c) : Conv a c := by
  obtain ⟨m1, ha, hb1⟩ := h1
  obtain ⟨m2, hb2, hc⟩ := h2
  obtain ⟨d, hd1, hd2⟩ := steps_confluent hb1 hb2
  exact ⟨d, steps_trans ha hd1, steps_trans hc hd2⟩

theorem conv_of_steps {a b : STerm} (h : Steps a b) : Conv a b := ⟨b, h, .refl⟩

theorem conv_of_step {a b : STerm} (h : Step a b) : Conv a b := conv_of_steps (steps_single h)

theorem conv_sub {a b : STerm} (h : Conv a b) (σ : Nat → STerm) :
    Conv (a.sub σ) (b.sub σ) :=
  let ⟨c, h1, h2⟩ := h; ⟨c.sub σ, steps_sub h1 σ, steps_sub h2 σ⟩

theorem listConv_refl (xs : List STerm) : ListConv xs xs := by
  induction xs with
  | nil => exact .nil
  | cons a as ih => exact .cons (conv_refl a) ih

theorem listConv_sub {xs ys : List STerm} (h : ListConv xs ys) (σ : Nat → STerm) :
    ListConv (xs.map (STerm.sub σ)) (ys.map (STerm.sub σ)) := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (conv_sub h1 σ) ih

theorem normal_terminates {t : STerm} (h : Normal t) : Terminates t :=
  Acc.intro t fun u hs => absurd hs (h u)

theorem terminates_of_step {t u : STerm} (hs : Step t u) (hu : Terminates u) : Terminates t :=
  Acc.intro t fun v hv => by rw [step_det hv hs]; exact hu

theorem terminates_step_inv {t u : STerm} (hs : Step t u) (ht : Terminates t) : Terminates u :=
  ht.inv hs

theorem terminates_of_steps {t u : STerm} (hs : Steps t u) (hu : Terminates u) : Terminates t := by
  induction hs with
  | refl => exact hu
  | step s _ ih => exact terminates_of_step s (ih hu)

theorem normal_var (i : Nat) : Normal (.var i) := fun _ h => by cases h
theorem normal_univ (l : Nat) : Normal (.univ l) := fun _ h => by cases h
theorem normal_pi (A B : STerm) : Normal (.pi A B) := fun _ h => by cases h
theorem normal_self (b : STerm) : Normal (.self b) := fun _ h => by cases h
theorem normal_selfIdx (I i b : STerm) : Normal (.selfIdx I i b) := fun _ h => by cases h
theorem normal_lam (b : STerm) : Normal (.lam b) := fun _ h => by cases h
theorem normal_selfIn (t : STerm) : Normal (.selfIn t) := fun _ h => by cases h

theorem normal_apps_var (i : Nat) (xs : List STerm) : Normal (apps (.var i) xs) := by
  have aux : ∀ f, (∀ b, f ≠ .lam b) → Normal f → ∀ ys, Normal (apps f ys) := by
    intro f hnl hnf ys
    induction ys generalizing f with
    | nil => exact hnf
    | cons a as ih =>
      apply ih (.app f a) (fun _ h => by cases h)
      intro u hs
      cases hs with
      | beta => exact hnl _ rfl
      | app_f s => exact hnf _ s
  exact aux (.var i) (fun _ h => by cases h) (normal_var i) xs

theorem steps_normal_unique {t w1 w2 : STerm}
    (h1 : Steps t w1) (hw1 : Normal w1) (h2 : Steps t w2) (hw2 : Normal w2) : w1 = w2 := by
  obtain ⟨d, hd1, hd2⟩ := steps_confluent h1 h2
  cases hd1 with
  | refl =>
    cases hd2 with
    | refl => rfl
    | step s _ => exact absurd s (hw2 _)
  | step s _ => exact absurd s (hw1 _)

theorem conv_normal_eq {a b : STerm} (ha : Normal a) (hb : Normal b) (hc : Conv a b) : a = b := by
  obtain ⟨c, h1, h2⟩ := hc
  cases h1 with
  | refl =>
    cases h2 with
    | refl => rfl
    | step s _ => exact absurd s (hb _)
  | step s _ => exact absurd s (ha _)

theorem selfFam_beta (I body b : STerm) :
    Step (.app (selfFam I body) b) (.selfIdx I b body) := by
  have h1 : (I.ren Nat.succ).inst1 b = I := ren_succ_inst1 I b
  have h2 : (body.ren (Ren.up3 Nat.succ)).sub (Subst.up3 (fun | 0 => b | i + 1 => .var i)) = body := by
    rw [sub_ren]
    have hc : Subst.up3 (fun | 0 => b | i + 1 => .var i) ∘ Ren.up3 Nat.succ = STerm.var := by
      funext i
      cases i with
      | zero => rfl
      | succ j => cases j with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => rfl
    rw [hc, sub_var]
  have heq : (STerm.selfIdx (I.ren Nat.succ) (.var 0) (body.ren (Ren.up3 Nat.succ))).inst1 b =
      STerm.selfIdx I b body := by
    show STerm.selfIdx ((I.ren Nat.succ).inst1 b) b
      ((body.ren (Ren.up3 Nat.succ)).sub (Subst.up3 (fun | 0 => b | i + 1 => .var i))) = _
    rw [h1, h2]
  exact heq ▸ Step.beta

theorem selfFam_ren (r : Nat → Nat) (I body : STerm) :
    (selfFam I body).ren r = selfFam (I.ren r) (body.ren (Ren.up3 r)) := by
  simp only [selfFam, STerm.ren, ren_comp]
  have h1 : Ren.up r ∘ Nat.succ = Nat.succ ∘ r := funext fun _ => rfl
  have h2 : Ren.up3 (Ren.up r) ∘ Ren.up3 Nat.succ = Ren.up3 Nat.succ ∘ Ren.up3 r := by
    funext i
    cases i with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ _ => rfl
  rw [h1, h2]; rfl

theorem selfFam_sub (σ : Nat → STerm) (I body : STerm) :
    (selfFam I body).sub σ = selfFam (I.sub σ) (body.sub (Subst.up3 σ)) := by
  simp only [selfFam, STerm.sub, sub_ren]
  have h1 : (I.sub (Subst.up σ ∘ Nat.succ)) = (I.sub σ).ren Nat.succ := by
    rw [ren_sub]; congr 1
  have h2 : body.sub (Subst.up3 (Subst.up σ) ∘ Ren.up3 Nat.succ) =
      (body.sub (Subst.up3 σ)).ren (Ren.up3 Nat.succ) := by
    rw [ren_sub]
    congr 1; funext i
    cases i with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ m =>
          change STerm.ren Nat.succ (STerm.ren Nat.succ (STerm.ren Nat.succ (STerm.ren Nat.succ (σ m)))) =
                 STerm.ren (Ren.up3 Nat.succ) (STerm.ren Nat.succ (STerm.ren Nat.succ (STerm.ren Nat.succ (σ m))))
          simp only [ren_comp]; congr 1
  rw [h1, h2]; rfl

theorem step_beta_closed {T a : STerm} (hTc : T.closedBool 0 = true) :
    Step (.app (.lam T) a) T := by
  have h := Step.beta (b := T) (a := a)
  rw [STerm.inst1, closed_sub hTc] at h
  exact h

-- ============================================================================
-- 2. Exact Negative Counterexample: Unguarded Self-Types Diverge & Break Logic
-- ============================================================================

def SEmpty (ℓ : Nat) : STerm := .pi (.univ ℓ) (.var 0)

-- Explicit non-positive self-type `Bad := θX. (X → Empty)` (Taelin's higher-order trap).
def Bad : STerm := .self (.pi (.var 1) (SEmpty 0))

def badDelta : STerm := .lam (.app (.selfOut (.var 0)) (.var 0))
def badTerm  : STerm := .selfIn badDelta
def badOmega : STerm := .app badDelta badTerm

-- Unguarded self-type typing relation (admits self-types without positivity check).
inductive UnguardedTyped : List STerm → STerm → STerm → Prop
  | var     : Γ[i]? = some A → UnguardedTyped Γ (.var i) (A.ren (· + (i + 1)))
  | pi      : UnguardedTyped Γ A (.univ ℓ) → UnguardedTyped (A :: Γ) B (.univ ℓ) →
              UnguardedTyped Γ (.pi A B) (.univ ℓ)
  | lam     : UnguardedTyped (A :: Γ) b B → UnguardedTyped Γ (.lam b) (.pi A B)
  | app     : UnguardedTyped Γ f (.pi A B) → UnguardedTyped Γ a A →
              UnguardedTyped Γ (.app f a) (B.inst1 a)
  | selfIn  : UnguardedTyped Γ t (body.inst2 (.selfIn t) (.self body)) →
              UnguardedTyped Γ (.selfIn t) (.self body)
  | selfOut : UnguardedTyped Γ t (.self body) →
              UnguardedTyped Γ (.selfOut t) (body.inst2 t (.self body))

theorem badOmega_typed : UnguardedTyped [] badOmega (SEmpty 0) := by
  have hDelta : UnguardedTyped [] badDelta (.pi Bad (SEmpty 0)) := by
    apply UnguardedTyped.lam
    have hv0 : UnguardedTyped [Bad] (.var 0) Bad := by
      have hren : Bad.ren (· + 1) = Bad := rfl
      exact hren ▸ UnguardedTyped.var (Γ := [Bad]) (i := 0) (A := Bad) rfl
    have hout : UnguardedTyped [Bad] (.selfOut (.var 0)) (.pi Bad (SEmpty 0)) := by
      have hinst : (STerm.pi (.var 1) (SEmpty 0)).inst2 (.var 0) Bad = .pi Bad (SEmpty 0) := rfl
      exact hinst ▸ UnguardedTyped.selfOut hv0
    exact UnguardedTyped.app hout hv0
  have hTerm : UnguardedTyped [] badTerm Bad := by
    apply UnguardedTyped.selfIn
    have hinst : (STerm.pi (.var 1) (SEmpty 0)).inst2 badTerm Bad = .pi Bad (SEmpty 0) := rfl
    exact hinst ▸ hDelta
  exact UnguardedTyped.app hDelta hTerm

theorem badOmega_step1 : Step badOmega (.app (.selfOut badTerm) badTerm) := by
  have hi : (STerm.app (.selfOut (.var 0)) (.var 0)).inst1 badTerm =
      .app (.selfOut badTerm) badTerm := rfl
  exact hi ▸ Step.beta

theorem badOmega_step2_half : Step (.app (.selfOut badTerm) badTerm) badOmega :=
  Step.app_f Step.selfBeta

theorem badOmega_step2 : StepsN 2 badOmega badOmega :=
  .succ badOmega_step1 (.succ badOmega_step2_half .zero)

theorem unguarded_self_loops :
    (∀ n, ∃ t', StepsN n badOmega t') ∧ ¬ Terminates badOmega := by
  refine ⟨?_, ?_⟩
  · have aux : ∀ n,
        (∃ t', StepsN n badOmega t') ∧ (∃ t', StepsN n (.app (.selfOut badTerm) badTerm) t') := by
      intro n
      induction n with
      | zero => exact ⟨⟨badOmega, .zero⟩, ⟨_, .zero⟩⟩
      | succ k ih =>
        obtain ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ := ih
        exact ⟨⟨t2, .succ badOmega_step1 ht2⟩, ⟨t1, .succ badOmega_step2_half ht1⟩⟩
    exact fun n => (aux n).1
  · intro hacc
    have aux : ∀ t, Terminates t → t ≠ badOmega ∧ t ≠ .app (.selfOut badTerm) badTerm := by
      intro t ht
      induction ht with
      | intro x _ ih =>
        constructor
        · intro heq; subst heq
          exact (ih _ badOmega_step1).2 rfl
        · intro heq; subst heq
          exact (ih _ badOmega_step2_half).1 rfl
    exact (aux badOmega hacc).1 rfl

theorem unguarded_self_inconsistent : ∃ t, UnguardedTyped [] t (SEmpty 0) :=
  ⟨badOmega, badOmega_typed⟩

-- ============================================================================
-- 3. Strict Positivity & Stratified Realizability Model (SN + Consistency)
-- ============================================================================

-- Decidable strict-positivity checker (`isPos` / `isNeg`) and motive-index guard.
mutual
def isPos (k : Nat) : STerm → Bool
  | .var _          => true
  | .univ _         => true
  | .pi A B         => isNeg k A && isPos (k + 1) B
  | .app f a        => isPos k f && !a.occurs k
  | .self b         => isPos (k + 2) b
  | .selfIdx I i b  => !I.occurs k && !i.occurs k && isPos (k + 3) b
  | .lam b          => !b.occurs (k + 1)
  | .selfIn t       => !t.occurs k
  | .selfOut t      => !t.occurs k

def isNeg (k : Nat) : STerm → Bool
  | .var j          => j != k
  | .univ _         => true
  | .pi A B         => isPos k A && isNeg (k + 1) B
  | .app f a        => isNeg k f && !a.occurs k
  | .self b         => isNeg (k + 2) b
  | .selfIdx I i b  => !I.occurs k && !i.occurs k && isNeg (k + 3) b
  | .lam b          => !b.occurs (k + 1)
  | .selfIn t       => !t.occurs k
  | .selfOut t      => !t.occurs k
end

def argIdxOnly (k : Nat) : STerm → Bool
  | .var _ => true
  | t      => !t.occurs k

def isMotiveIdxOnly (k : Nat) : STerm → Bool
  | .univ _         => true
  | .pi A B         => !A.occurs k && isMotiveIdxOnly (k + 1) B
  | .self b         => isMotiveIdxOnly (k + 2) b
  | .selfIdx I i b  => !I.occurs k && argIdxOnly k i && isMotiveIdxOnly (k + 3) b
  | t => match splitApps t with
    | (.var j, args) => (j != k) && args.all (argIdxOnly k)
    | _              => !t.occurs k

theorem bad_rejected_by_positivity : isPos 1 (.pi (.var 1) (SEmpty 0)) = false := by decide

-- Reducibility candidates (saturated sets of terminating terms).
structure Cand where
  P       : STerm → Prop
  cr_term : ∀ t, P t → Terminates t
  cr_exp  : ∀ t u, Step t u → P u → P t
  cr_red  : ∀ t u, Step t u → P t → P u

def Cand.le (C1 C2 : Cand) : Prop := ∀ t, C1.P t → C2.P t

theorem Cand.le_refl (C : Cand) : Cand.le C C := fun _ h => h
theorem Cand.le_trans {A B C : Cand} (h1 : Cand.le A B) (h2 : Cand.le B C) : Cand.le A C :=
  fun t ht => h2 t (h1 t ht)

theorem Cand.ext {C1 C2 : Cand} (h : ∀ t, C1.P t ↔ C2.P t) : C1 = C2 := by
  cases C1; cases C2; simp only [Cand.mk.injEq]; funext t; exact propext (h t)

theorem Cand.cr_steps (C : Cand) {t u : STerm} (hs : Steps t u) (hu : C.P u) : C.P t := by
  induction hs with
  | refl => exact hu
  | step s _ ih => exact C.cr_exp _ _ s (ih hu)

theorem Cand.cr_steps_inv (C : Cand) {t u : STerm} (hs : Steps t u) (ht : C.P t) : C.P u := by
  induction hs with
  | refl => exact ht
  | step s _ ih => exact ih (C.cr_red _ _ s ht)

def Cand.empty : Cand where
  P _     := False
  cr_term := fun _ h => False.elim h
  cr_exp  := fun _ _ _ h => False.elim h
  cr_red  := fun _ _ _ h => False.elim h

def Cand.sn : Cand where
  P t     := Terminates t
  cr_term := fun _ h => h
  cr_exp  := fun _ _ s hu => terminates_of_step s hu
  cr_red  := fun _ _ s ht => terminates_step_inv s ht

-- Semantic type families of arbitrary arity (List STerm → Cand, Conv-invariant).
structure SemFam where
  fn   : List STerm → Cand
  conv : ∀ xs ys, ListConv xs ys → fn xs = fn ys

def SemFam.le (F1 F2 : SemFam) : Prop := ∀ xs, Cand.le (F1.fn xs) (F2.fn xs)

def SemFam.const (C : Cand) : SemFam where
  fn _ := C
  conv _ _ _ := rfl

def Cand.piVal (CA : Cand) (CB : STerm → Cand) : Cand where
  P f     := Terminates f ∧ ∀ x, CA.P x → (CB x).P (.app f x)
  cr_term := fun _ h => h.1
  cr_exp  := fun _ _ s ⟨ht, hf⟩ =>
    ⟨terminates_of_step s ht, fun x hx => (CB x).cr_exp _ _ (.app_f s) (hf x hx)⟩
  cr_red  := fun _ _ s ⟨ht, hf⟩ =>
    ⟨terminates_step_inv s ht, fun x hx => (CB x).cr_red _ _ (.app_f s) (hf x hx)⟩

def Cand.piFam (CA : Cand) (CB : STerm → SemFam → Cand) : Cand where
  P f     := Terminates f ∧ ∀ x, CA.P x → ∀ F : SemFam, (CB x F).P (.app f x)
  cr_term := fun _ h => h.1
  cr_exp  := fun _ _ s ⟨ht, hf⟩ =>
    ⟨terminates_of_step s ht, fun x hx F => (CB x F).cr_exp _ _ (.app_f s) (hf x hx F)⟩
  cr_red  := fun _ _ s ⟨ht, hf⟩ =>
    ⟨terminates_step_inv s ht, fun x hx F => (CB x F).cr_red _ _ (.app_f s) (hf x hx F)⟩

-- Knaster-Tarski Least Fixed Point for Strictly Positive Self-Types (non-indexed).
def Wrap0 (Φ : Cand → STerm → Cand)
    (hconv : ∀ X u u', Conv u u' → Φ X u = Φ X u') (X : Cand) : Cand where
  P u     := Terminates u ∧ (Φ X u).P (.selfOut u)
  cr_term := fun _ h => h.1
  cr_exp  := fun t u s ⟨ht, hΦ⟩ => by
    refine ⟨terminates_of_step s ht, ?_⟩
    rw [hconv X t u (conv_of_step s)]
    exact (Φ X u).cr_exp _ _ (.selfOut s) hΦ
  cr_red  := fun t u s ⟨ht, hΦ⟩ => by
    refine ⟨terminates_step_inv s ht, ?_⟩
    rw [← hconv X t u (conv_of_step s)]
    exact (Φ X t).cr_red _ _ (.selfOut s) hΦ

def LFP (G : Cand → Cand) : Cand where
  P u     := Terminates u ∧ ∀ X : Cand, Cand.le (G X) X → X.P u
  cr_term := fun _ h => h.1
  cr_exp  := fun t u s ⟨ht, hX⟩ =>
    ⟨terminates_of_step s ht, fun X hc => X.cr_exp t u s (hX X hc)⟩
  cr_red  := fun t u s ⟨ht, hX⟩ =>
    ⟨terminates_step_inv s ht, fun X hc => X.cr_red t u s (hX X hc)⟩

theorem lfp_fold {G : Cand → Cand} (hmono : ∀ X Y, Cand.le X Y → Cand.le (G X) (G Y)) :
    Cand.le (G (LFP G)) (LFP G) := by
  intro u hu
  refine ⟨(G (LFP G)).cr_term u hu, fun X hc => ?_⟩
  have hle : Cand.le (LFP G) X := fun t ht => ht.2 X hc
  exact hc u (hmono (LFP G) X hle u hu)

theorem lfp_unfold {G : Cand → Cand} (hmono : ∀ X Y, Cand.le X Y → Cand.le (G X) (G Y)) :
    Cand.le (LFP G) (G (LFP G)) := by
  intro u hu
  exact hu.2 (G (LFP G)) (hmono _ _ (lfp_fold hmono))

theorem lfp_mono {G1 G2 : Cand → Cand} (hle : ∀ X, Cand.le (G1 X) (G2 X)) :
    Cand.le (LFP G1) (LFP G2) := by
  intro u ⟨ht, hX⟩
  exact ⟨ht, fun X hc => hX X (Cand.le_trans (hle X) hc)⟩

theorem wrap0_mono {Φ : Cand → STerm → Cand}
    (hmono : ∀ X Y, Cand.le X Y → ∀ w, Cand.le (Φ X w) (Φ Y w))
    (hconv : ∀ X w w', Conv w w' → Φ X w = Φ X w') :
    ∀ X Y, Cand.le X Y → Cand.le (Wrap0 Φ hconv X) (Wrap0 Φ hconv Y) := by
  intro X Y hle u ⟨ht, hΦ⟩
  exact ⟨ht, hmono X Y hle u (.selfOut u) hΦ⟩

-- Knaster-Tarski Least Fixed Point for Indexed Self-Types (e.g., SEq).
def WrapIdx (Φ : SemFam → STerm → STerm → Cand)
    (hconv : ∀ F i i' u u', Conv i i' → Conv u u' → Φ F i u = Φ F i' u')
    (F : SemFam) : SemFam where
  fn xs := match xs with
    | [i] => {
        P u     := Terminates u ∧ (Φ F i u).P (.selfOut u)
        cr_term := fun _ h => h.1
        cr_exp  := fun t u s ⟨ht, hΦ⟩ => by
          refine ⟨terminates_of_step s ht, ?_⟩
          rw [hconv F i i t u (conv_refl i) (conv_of_step s)]
          exact (Φ F i u).cr_exp _ _ (.selfOut s) hΦ
        cr_red  := fun t u s ⟨ht, hΦ⟩ => by
          refine ⟨terminates_step_inv s ht, ?_⟩
          rw [← hconv F i i t u (conv_refl i) (conv_of_step s)]
          exact (Φ F i t).cr_red _ _ (.selfOut s) hΦ
      }
    | _ => Cand.sn
  conv xs ys hxy := by
    cases hxy with
    | nil => rfl
    | cons h1 hrest =>
      cases hrest with
      | nil =>
        apply Cand.ext; intro u
        simp only [hconv F _ _ u u h1 (conv_refl u)]
      | cons _ _ => rfl

def LFPFam (G : SemFam → SemFam) : SemFam where
  fn xs := {
    P u     := Terminates u ∧ ∀ X : SemFam, SemFam.le (G X) X → (X.fn xs).P u
    cr_term := fun _ h => h.1
    cr_exp  := fun t u s ⟨ht, hX⟩ =>
      ⟨terminates_of_step s ht, fun X hc => (X.fn xs).cr_exp t u s (hX X hc)⟩
    cr_red  := fun t u s ⟨ht, hX⟩ =>
      ⟨terminates_step_inv s ht, fun X hc => (X.fn xs).cr_red t u s (hX X hc)⟩
  }
  conv xs ys hxy := Cand.ext fun u => by
    constructor <;> rintro ⟨ht, hX⟩ <;> refine ⟨ht, fun X hc => ?_⟩
    · rw [← X.conv xs ys hxy]; exact hX X hc
    · rw [X.conv xs ys hxy]; exact hX X hc

theorem lfpFam_fold {G : SemFam → SemFam} (hmono : ∀ X Y, SemFam.le X Y → SemFam.le (G X) (G Y)) :
    SemFam.le (G (LFPFam G)) (LFPFam G) := by
  intro xs u hu
  refine ⟨((G (LFPFam G)).fn xs).cr_term u hu, fun X hc => ?_⟩
  have hle : SemFam.le (LFPFam G) X := fun ys t ht => ht.2 X hc
  exact hc xs u (hmono (LFPFam G) X hle xs u hu)

theorem lfpFam_unfold {G : SemFam → SemFam} (hmono : ∀ X Y, SemFam.le X Y → SemFam.le (G X) (G Y)) :
    SemFam.le (LFPFam G) (G (LFPFam G)) := by
  intro xs u hu
  exact hu.2 (G (LFPFam G)) (hmono _ _ (lfpFam_fold hmono))

theorem lfpFam_mono {G1 G2 : SemFam → SemFam} (hle : ∀ X, SemFam.le (G1 X) (G2 X)) :
    SemFam.le (LFPFam G1) (LFPFam G2) := by
  intro xs u ⟨ht, hX⟩
  exact ⟨ht, fun X hc => hX X (fun ys t ht' => hc ys t (hle X ys t ht'))⟩

theorem wrapIdx_mono {Φ : SemFam → STerm → STerm → Cand}
    (hmono : ∀ F1 F2, SemFam.le F1 F2 → ∀ i w, Cand.le (Φ F1 i w) (Φ F2 i w))
    (hconv : ∀ F i i' w w', Conv i i' → Conv w w' → Φ F i w = Φ F i' w') :
    ∀ F1 F2, SemFam.le F1 F2 → SemFam.le (WrapIdx Φ hconv F1) (WrapIdx Φ hconv F2) := by
  intro F1 F2 hle xs u hu
  cases xs with
  | nil => exact hu
  | cons i rest =>
    cases rest with
    | nil => exact ⟨hu.1, hmono F1 F2 hle i u (.selfOut u) hu.2⟩
    | cons _ _ => exact hu

-- Semantic Environment: maps each de Bruijn variable to (runtime term, optional SemFam).
structure SemEnv where
  term : Nat → STerm
  fam  : Nat → Option SemFam

def SemEnv.empty : SemEnv where
  term := STerm.var
  fam  := fun _ => none

def SemEnv.cons (E : SemEnv) (t : STerm) (f : Option SemFam) : SemEnv where
  term | 0 => t | i + 1 => E.term i
  fam  | 0 => f | i + 1 => E.fam i

def SemEnv.tail (E : SemEnv) : SemEnv where
  term i := E.term (i + 1)
  fam  i := E.fam (i + 1)

def isVarFamApp (E : SemEnv) (t : STerm) : Bool :=
  match (splitApps t).1 with
  | .var i => (E.fam i).isSome
  | _      => false

def isEvalHead (E : SemEnv) (t : STerm) : Prop :=
  match t with
  | .univ _        => False
  | .pi _ _        => False
  | .self _        => False
  | .selfIdx _ _ _ => False
  | _              => isVarFamApp E t = false

theorem isEvalHead_of_step_any (E : SemEnv) {T T' : STerm} (hs : Step T T') :
    isEvalHead E T := by
  cases T with
  | univ _ | pi _ _ | self _ | selfIdx _ _ _ | var _ | lam _ | selfIn _ => cases hs
  | app f a =>
    show isVarFamApp E (.app f a) = false
    unfold isVarFamApp
    cases hsp : (splitApps (.app f a)).1 with
    | var i =>
      have hnv : Normal (.app f a) := by
        have heq := splitApps_eq (.app f a)
        rw [← heq, hsp]
        exact normal_apps_var i _
      exact absurd hs (hnv _)
    | univ _ | pi _ _ | self _ | selfIdx _ _ _ | lam _ | app _ _ | selfIn _ | selfOut _ => rfl
  | selfOut t =>
    show isVarFamApp E (.selfOut t) = false
    simp [isVarFamApp, splitApps, splitAppsAux]

-- One level of the stratified realizability type interpretation relation.
-- Note: `varFam` uses an equality index `T = apps (.var i) args` for clean dependent elimination.
inductive TyRelStep {ℓ : Nat} (u : ∀ k, k < ℓ → Cand) : SemEnv → STerm → Cand → Prop
  | univ {E : SemEnv} (k : Nat) (hk : k < ℓ) :
      TyRelStep u E (.univ k) (u k hk)
  | varFam {E : SemEnv} {i : Nat} {args : List STerm} {F : SemFam} {T : STerm} :
      T = apps (.var i) args →
      E.fam i = some F →
      TyRelStep u E T (F.fn (args.map (STerm.sub E.term)))
  | piVal {E : SemEnv} {A B : STerm} {CA : Cand} {CB : STerm → Cand} :
      A.tyArity = none →
      TyRelStep u E A CA →
      (∀ x, CA.P x → TyRelStep u (E.cons x none) B (CB x)) →
      TyRelStep u E (.pi A B) (Cand.piVal CA CB)
  | piFam {E : SemEnv} {A B : STerm} {CA : Cand} {CB : STerm → SemFam → Cand} :
      A.tyArity.isSome = true →
      TyRelStep u E A CA →
      (∀ x, CA.P x → ∀ F : SemFam, TyRelStep u (E.cons x (some F)) B (CB x F)) →
      TyRelStep u E (.pi A B) (Cand.piFam CA CB)
  | self0 {E : SemEnv} {body : STerm} {Φ : Cand → STerm → Cand}
      (hmono : ∀ X Y, Cand.le X Y → ∀ w, Cand.le (Φ X w) (Φ Y w))
      (hconv : ∀ X w w', Conv w w' → Φ X w = Φ X w') :
      (∀ X w, TyRelStep u ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const X))).cons w none) body (Φ X w)) →
      TyRelStep u E (.self body) (LFP (Wrap0 Φ hconv))
  | selfIdx {E : SemEnv} {I idx body : STerm} {CI : Cand} {Φ : SemFam → STerm → STerm → Cand}
      (hmono : ∀ F1 F2, SemFam.le F1 F2 → ∀ i w, Cand.le (Φ F1 i w) (Φ F2 i w))
      (hconv : ∀ F i i' w w', Conv i i' → Conv w w' → Φ F i w = Φ F i' w') :
      TyRelStep u E I CI →
      (∀ F i w, TyRelStep u (((E.cons ((selfFam I body).sub E.term) (some F)).cons i none).cons w none) body (Φ F i w)) →
      TyRelStep u E (.selfIdx I idx body) ((LFPFam (WrapIdx Φ hconv)).fn [idx.sub E.term])
  | eval {E : SemEnv} {T W : STerm} {C : Cand} :
      isEvalHead E T →
      ¬ isEvalHead E W →
      Steps T W →
      Normal W →
      TyRelStep u E W C →
      TyRelStep u E T C

theorem tyRelStep_empty_term {ℓ : Nat} {u : ∀ k, k < ℓ → Cand} {T : STerm} {C : Cand}
    (h : TyRelStep u SemEnv.empty T C) : Terminates T := by
  cases h with
  | univ k _ => exact normal_terminates (normal_univ k)
  | varFam _ hfam => simp [SemEnv.empty] at hfam
  | piVal _ _ _ => exact normal_terminates (normal_pi _ _)
  | piFam _ _ _ => exact normal_terminates (normal_pi _ _)
  | self0 _ _ _ => exact normal_terminates (normal_self _)
  | selfIdx _ _ _ _ => exact normal_terminates (normal_selfIdx _ _ _)
  | eval _ _ hs hnw _ => exact terminates_of_steps hs (normal_terminates hnw)

theorem tyRelStep_exp {ℓ : Nat} {u : ∀ k, k < ℓ → Cand} {E : SemEnv} {T T' : STerm} {C : Cand}
    (hs : Step T T') (h : TyRelStep u E T' C) : TyRelStep u E T C := by
  have hev : isEvalHead E T := isEvalHead_of_step_any E hs
  cases h with
  | univ k hk =>
    exact TyRelStep.eval (W := .univ k) hev (fun h => h) (steps_single hs) (normal_univ k) (.univ k hk)
  | @varFam _ i args F _ heq hfam =>
    subst heq
    have hnw : ¬ isEvalHead E (apps (.var i) args) := by
      have hvf : isVarFamApp E (apps (.var i) args) = true := by
        simp [isVarFamApp, splitApps_apps_var, hfam]
      cases hcase : apps (.var i) args with
      | univ _ | pi _ _ | self _ | selfIdx _ _ _ => exact fun h => h
      | var _ | lam _ | app _ _ | selfIn _ | selfOut _ =>
        rw [hcase] at hvf; simp [isEvalHead, hvf]
    exact TyRelStep.eval (W := apps (.var i) args) hev hnw (steps_single hs) (normal_apps_var i args) (.varFam rfl hfam)
  | piVal ha hA hB =>
    exact TyRelStep.eval (W := .pi _ _) hev (fun h => h) (steps_single hs) (normal_pi _ _) (.piVal ha hA hB)
  | piFam ha hA hB =>
    exact TyRelStep.eval (W := .pi _ _) hev (fun h => h) (steps_single hs) (normal_pi _ _) (.piFam ha hA hB)
  | self0 hm hst hb =>
    exact TyRelStep.eval (W := .self _) hev (fun h => h) (steps_single hs) (normal_self _) (.self0 hm hst hb)
  | selfIdx hm hc hI hb =>
    exact TyRelStep.eval (W := .selfIdx _ _ _) hev (fun h => h) (steps_single hs) (normal_selfIdx _ _ _) (.selfIdx hm hc hI hb)
  | eval _ hnw hsteps hnW hW => exact .eval hev hnw (.step hs hsteps) hnW hW

theorem tyRelStep_red {ℓ : Nat} {u : ∀ k, k < ℓ → Cand} {E : SemEnv} {T T' : STerm} {C : Cand}
    (hs : Step T T') (h : TyRelStep u E T C) : TyRelStep u E T' C := by
  cases h with
  | univ _ _ => cases hs
  | varFam heq _ => subst heq; exact absurd hs (normal_apps_var _ _ _)
  | piVal _ _ _ => cases hs
  | piFam _ _ _ => cases hs
  | self0 _ _ _ => cases hs
  | selfIdx _ _ _ _ => cases hs
  | eval _ hnw hsteps hnW hW =>
    cases hsteps with
    | refl => exact absurd hs (hnW _)
    | step s1 hrest =>
      rw [step_det s1 hs] at hrest
      by_cases hev' : isEvalHead E T'
      · exact .eval hev' hnw hrest hnW hW
      · cases hrest with
        | refl => exact hW
        | step s2 _ => exact absurd (isEvalHead_of_step_any E s2) hev'

-- Stratified universe candidates defined by well-founded recursion on level `ℓ : Nat`.
noncomputable def levelCand : Nat → Cand :=
  WellFounded.fix Nat.lt_wfRel.wf fun _ ih => {
    P       := fun T => ∃ C, TyRelStep (fun k hk => ih k hk) SemEnv.empty T C
    cr_term := fun _ ⟨_, h⟩ => tyRelStep_empty_term h
    cr_exp  := fun _ _ hs ⟨C, h⟩ => ⟨C, tyRelStep_exp hs h⟩
    cr_red  := fun _ _ hs ⟨C, h⟩ => ⟨C, tyRelStep_red hs h⟩
  }

def TyRel (ℓ : Nat) : SemEnv → STerm → Cand → Prop :=
  TyRelStep (fun k (_ : k < ℓ) => levelCand k)

theorem levelCand_iff (ℓ : Nat) (T : STerm) :
    (levelCand ℓ).P T ↔ ∃ C, TyRel ℓ SemEnv.empty T C := by
  have heq : levelCand ℓ = {
      P       := fun T => ∃ C, TyRel ℓ SemEnv.empty T C
      cr_term := fun _ ⟨_, h⟩ => tyRelStep_empty_term h
      cr_exp  := fun _ _ hs ⟨C, h⟩ => ⟨C, tyRelStep_exp hs h⟩
      cr_red  := fun _ _ hs ⟨C, h⟩ => ⟨C, tyRelStep_red hs h⟩
    } := by
    unfold levelCand TyRel
    rw [WellFounded.fix_eq]
    rfl
  rw [heq]

theorem tyRel_steps_exp {ℓ : Nat} {E : SemEnv} {T T' : STerm} {C : Cand}
    (hs : Steps T T') (h : TyRel ℓ E T' C) : TyRel ℓ E T C := by
  induction hs with
  | refl => exact h
  | step s _ ih => exact tyRelStep_exp s (ih h)

theorem tyRel_steps_red {ℓ : Nat} {E : SemEnv} {T T' : STerm} {C : Cand}
    (hs : Steps T T') (h : TyRel ℓ E T C) : TyRel ℓ E T' C := by
  induction hs with
  | refl => exact h
  | step s _ ih => exact ih (tyRelStep_red s h)

theorem tyRelStep_unique {ℓ : Nat} {u : ∀ k, k < ℓ → Cand} {E : SemEnv} {T : STerm} {C1 C2 : Cand}
    (h1 : TyRelStep u E T C1) (h2 : TyRelStep u E T C2) : C1 = C2 := by
  induction h1 generalizing C2 with
  | univ k hk =>
    cases h2 with
    | univ _ _ => rfl
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
  | @varFam E i args F T heq hfam =>
    subst heq
    generalize hT : apps (.var i) args = T0 at h2
    cases h2 with
    | univ k _ =>
      have hsp := splitApps_apps_var i args
      rw [hT] at hsp; simp [splitApps, splitAppsAux] at hsp
    | @varFam _ i2 args2 F2 _ heq2 hfam2 =>
      have h1' := splitApps_apps_var i args
      have h2' := splitApps_apps_var i2 args2
      rw [hT, heq2] at h1'; rw [h1'] at h2'
      injection h2' with hv hargs
      injection hv with hi
      subst hi; subst hargs
      rw [hfam] at hfam2; injection hfam2 with hF; subst hF; rfl
    | piVal _ _ _ =>
      have hsp := splitApps_apps_var i args
      rw [hT] at hsp; simp [splitApps, splitAppsAux] at hsp
    | piFam _ _ _ =>
      have hsp := splitApps_apps_var i args
      rw [hT] at hsp; simp [splitApps, splitAppsAux] at hsp
    | self0 _ _ _ =>
      have hsp := splitApps_apps_var i args
      rw [hT] at hsp; simp [splitApps, splitAppsAux] at hsp
    | selfIdx _ _ _ _ =>
      have hsp := splitApps_apps_var i args
      rw [hT] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ =>
      rw [← hT] at hev
      have hvf : isVarFamApp E (apps (.var i) args) = true := by
        simp [isVarFamApp, splitApps_apps_var, hfam]
      cases hargs_case : apps (.var i) args with
      | univ _ =>
        have hsp := splitApps_apps_var i args; rw [hargs_case] at hsp; simp [splitApps, splitAppsAux] at hsp
      | pi _ _ =>
        have hsp := splitApps_apps_var i args; rw [hargs_case] at hsp; simp [splitApps, splitAppsAux] at hsp
      | self _ =>
        have hsp := splitApps_apps_var i args; rw [hargs_case] at hsp; simp [splitApps, splitAppsAux] at hsp
      | selfIdx _ _ _ =>
        have hsp := splitApps_apps_var i args; rw [hargs_case] at hsp; simp [splitApps, splitAppsAux] at hsp
      | var _ | lam _ | app _ _ | selfIn _ | selfOut _ =>
        rw [hargs_case] at hev hvf
        exact absurd hvf (by simp [isEvalHead] at hev; exact Bool.eq_false_iff.mp hev)
  | @piVal E A B CA CB ha hA hB ihA ihB =>
    cases h2 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | piVal _ hA2 hB2 =>
      have hCA := ihA hA2; subst hCA
      apply Cand.ext; intro f; simp only [Cand.piVal]
      constructor <;> rintro ⟨ht, hf⟩ <;> refine ⟨ht, fun x hx => ?_⟩
      · rw [← ihB x hx (hB2 x hx)]; exact hf x hx
      · rw [ihB x hx (hB2 x hx)]; exact hf x hx
    | piFam ha2 _ _ => simp [ha] at ha2
    | eval hev _ _ _ _ => exact False.elim hev
  | @piFam E A B CA CB ha hA hB ihA ihB =>
    cases h2 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | piVal ha2 _ _ => simp [ha2] at ha
    | piFam _ hA2 hB2 =>
      have hCA := ihA hA2; subst hCA
      apply Cand.ext; intro f; simp only [Cand.piFam]
      constructor <;> rintro ⟨ht, hf⟩ <;> refine ⟨ht, fun x hx F => ?_⟩
      · rw [← ihB x hx F (hB2 x hx F)]; exact hf x hx F
      · rw [ihB x hx F (hB2 x hx F)]; exact hf x hx F
    | eval hev _ _ _ _ => exact False.elim hev
  | @self0 E body Φ hm hst hb ihb =>
    cases h2 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | @self0 _ _ Φ2 hm2 hst2 hb2 =>
      have hΦ : Φ = Φ2 := by funext X w; exact ihb X w (hb2 X w)
      subst hΦ; rfl
    | eval hev _ _ _ _ => exact False.elim hev
  | @selfIdx E I idx body CI Φ hm hc hI hb ihI ihb =>
    cases h2 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | @selfIdx _ _ _ _ _ Φ2 hm2 hc2 hI2 hb2 =>
      have hΦ : Φ = Φ2 := by funext F i w; exact ihb F i w (hb2 F i w)
      subst hΦ; rfl
    | eval hev _ _ _ _ => exact False.elim hev
  | @eval E T W C hev hnw hs hnW hW ihW =>
    cases h2 with
    | univ _ _ => exact False.elim hev
    | piVal _ _ _ => exact False.elim hev
    | piFam _ _ _ => exact False.elim hev
    | self0 _ _ _ => exact False.elim hev
    | selfIdx _ _ _ _ => exact False.elim hev
    | @varFam _ i args F _ heq hfam =>
      subst heq
      have hvf : isVarFamApp E (apps (.var i) args) = true := by
        simp [isVarFamApp, splitApps_apps_var, hfam]
      cases hargs_case : apps (.var i) args with
      | univ _ =>
        have hsp := splitApps_apps_var i args; rw [hargs_case] at hsp; simp [splitApps, splitAppsAux] at hsp
      | pi _ _ =>
        have hsp := splitApps_apps_var i args; rw [hargs_case] at hsp; simp [splitApps, splitAppsAux] at hsp
      | self _ =>
        have hsp := splitApps_apps_var i args; rw [hargs_case] at hsp; simp [splitApps, splitAppsAux] at hsp
      | selfIdx _ _ _ =>
        have hsp := splitApps_apps_var i args; rw [hargs_case] at hsp; simp [splitApps, splitAppsAux] at hsp
      | var _ | lam _ | app _ _ | selfIn _ | selfOut _ =>
        rw [hargs_case] at hev hvf
        exact absurd hvf (by simp [isEvalHead] at hev; exact Bool.eq_false_iff.mp hev)
    | eval _ _ hs2 hnW2 hW2 =>
      have hWeq := steps_normal_unique hs hnW hs2 hnW2
      subst hWeq
      exact ihW hW2

theorem tyRel_unique {ℓ : Nat} {E : SemEnv} {T : STerm} {C1 C2 : Cand}
    (h1 : TyRel ℓ E T C1) (h2 : TyRel ℓ E T C2) : C1 = C2 :=
  tyRelStep_unique h1 h2

theorem tyRel_cumul {ℓ ℓ' : Nat} (hle : ℓ ≤ ℓ') {E : SemEnv} {T : STerm} {C : Cand}
    (h : TyRel ℓ E T C) : TyRel ℓ' E T C := by
  induction h with
  | univ k hk => exact .univ k (Nat.lt_of_lt_of_le hk hle)
  | varFam heq hfam => exact .varFam heq hfam
  | piVal ha _ _ ihA ihB => exact .piVal ha ihA ihB
  | piFam ha _ _ ihA ihB => exact .piFam ha ihA ihB
  | self0 hm hst _ ihb => exact .self0 hm hst ihb
  | selfIdx hm hc _ _ ihI ihb => exact .selfIdx hm hc ihI ihb
  | eval hev hnw hs hnW _ ihW => exact .eval hev hnw hs hnW ihW

theorem tyRel_unique_any {ℓ1 ℓ2 : Nat} {E : SemEnv} {T : STerm} {C1 C2 : Cand}
    (h1 : TyRel ℓ1 E T C1) (h2 : TyRel ℓ2 E T C2) : C1 = C2 := by
  rcases Nat.le_total ℓ1 ℓ2 with h | h
  · exact tyRel_unique (tyRel_cumul h h1) h2
  · exact tyRel_unique h1 (tyRel_cumul h h2)

-- Empty0 := θX. X (strictly positive empty self-type at level 0, inhabits levelCand ℓ for all ℓ).
def Empty0 : STerm := .self (.var 1)

theorem empty0_tyRel_zero :
    ∃ C, TyRel 0 SemEnv.empty Empty0 C ∧ C = Cand.empty := by
  let Φ : Cand → STerm → Cand := fun X _ => X
  have hmono : ∀ X Y, Cand.le X Y → ∀ w, Cand.le (Φ X w) (Φ Y w) := fun _ _ h _ => h
  have hconv : ∀ X w w', Conv w w' → Φ X w = Φ X w' := fun _ _ _ _ => rfl
  refine ⟨LFP (Wrap0 Φ hconv), ?_, ?_⟩
  · apply TyRelStep.self0 hmono hconv
    intro X w
    have hfam : ((SemEnv.empty.cons ((STerm.self (.var 1)).sub SemEnv.empty.term)
        (some (SemFam.const X))).cons w none).fam 1 = some (SemFam.const X) := rfl
    exact TyRelStep.varFam (args := []) rfl hfam
  · apply Cand.ext; intro u
    constructor
    · intro hu
      have hc : Cand.le (Wrap0 Φ hconv Cand.empty) Cand.empty := fun _ h => h.2
      exact hu.2 Cand.empty hc
    · intro h; exact False.elim h

theorem empty0_in_levelCand (ℓ : Nat) : (levelCand ℓ).P Empty0 := by
  obtain ⟨C, hC, _⟩ := empty0_tyRel_zero
  exact (levelCand_iff ℓ Empty0).mpr ⟨C, tyRel_cumul (Nat.zero_le ℓ) hC⟩

-- Syntactic Type Well-Formedness at Level `ℓ` with Positivity + Motive-Index Guard.
inductive TyWF (ℓ : Nat) : List (Option Nat) → STerm → Prop
  | univ {Δ : List (Option Nat)} {k : Nat} :
      k < ℓ → TyWF ℓ Δ (.univ k)
  | varFam {Δ : List (Option Nat)} {i n : Nat} {args : List STerm} :
      Δ[i]? = some (some n) → args.length = n → TyWF ℓ Δ (apps (.var i) args)
  | pi {Δ : List (Option Nat)} {A B : STerm} :
      TyWF ℓ Δ A → TyWF ℓ (A.tyArity :: Δ) B → TyWF ℓ Δ (.pi A B)
  | self0 {Δ : List (Option Nat)} {body : STerm} :
      isPos 1 body = true → isMotiveIdxOnly 0 body = true →
      TyWF ℓ (none :: some 0 :: Δ) body →
      TyWF ℓ Δ (.self body)
  | selfIdx {Δ : List (Option Nat)} {I idx body : STerm} :
      TyWF ℓ Δ I → isPos 2 body = true →
      isMotiveIdxOnly 0 body = true → isMotiveIdxOnly 1 body = true →
      TyWF ℓ (none :: none :: some 1 :: Δ) body →
      TyWF ℓ Δ (.selfIdx I idx body)
  | selfFamApp {Δ : List (Option Nat)} {I idx body : STerm} :
      TyWF ℓ Δ (.selfIdx I idx body) →
      TyWF ℓ Δ (.app (selfFam I body) idx)
  | constLamApp {Δ : List (Option Nat)} {T a : STerm} :
      TyWF ℓ Δ T → T.closedBool 0 = true →
      TyWF ℓ Δ (.app (.lam T) a)

theorem tyWF_self0_inv {ℓ : Nat} {Δ : List (Option Nat)} {body : STerm}
    (h : TyWF ℓ Δ (.self body)) :
    isPos 1 body = true ∧ isMotiveIdxOnly 0 body = true ∧ TyWF ℓ (none :: some 0 :: Δ) body := by
  generalize hT : STerm.self body = T at h
  cases h with
  | univ _ => cases hT
  | @varFam _ iv _ av _ _ =>
    have hsp := splitApps_apps_var iv av
    rw [← hT] at hsp; simp [splitApps, splitAppsAux] at hsp
  | pi _ _ => cases hT
  | self0 hp hm hb => cases hT; exact ⟨hp, hm, hb⟩
  | selfIdx _ _ _ _ _ => cases hT
  | selfFamApp _ => cases hT
  | constLamApp _ _ => cases hT

theorem tyWF_selfIdx_inv {ℓ : Nat} {Δ : List (Option Nat)} {I idx body : STerm}
    (h : TyWF ℓ Δ (.selfIdx I idx body)) :
    TyWF ℓ Δ I ∧ isPos 2 body = true ∧ isMotiveIdxOnly 0 body = true ∧
    isMotiveIdxOnly 1 body = true ∧ TyWF ℓ (none :: none :: some 1 :: Δ) body := by
  generalize hT : STerm.selfIdx I idx body = T at h
  cases h with
  | univ _ => cases hT
  | @varFam _ iv _ av _ _ =>
    have hsp := splitApps_apps_var iv av
    rw [← hT] at hsp; simp [splitApps, splitAppsAux] at hsp
  | pi _ _ => cases hT
  | self0 _ _ _ => cases hT
  | selfIdx hI hp hm0 hm1 hb => cases hT; exact ⟨hI, hp, hm0, hm1, hb⟩
  | selfFamApp _ => cases hT
  | constLamApp _ _ => cases hT

theorem tyWF_cumul {ℓ ℓ' : Nat} (hle : ℓ ≤ ℓ') {Δ : List (Option Nat)} {T : STerm}
    (h : TyWF ℓ Δ T) : TyWF ℓ' Δ T := by
  induction h with
  | univ hk => exact .univ (Nat.lt_of_lt_of_le hk hle)
  | varFam hi hl => exact .varFam hi hl
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | self0 hp hm _ ih => exact .self0 hp hm ih
  | selfIdx _ hp hm0 hm1 _ ihI ih => exact .selfIdx ihI hp hm0 hm1 ih
  | selfFamApp _ ih => exact .selfFamApp ih
  | constLamApp _ hTc ih => exact .constLamApp ih hTc

theorem tyWF_closed_weak {ℓ : Nat} {T : STerm} (h : TyWF ℓ [] T) (Δ : List (Option Nat)) :
    TyWF ℓ Δ T := by
  have aux : ∀ (Δ0 : List (Option Nat)) (U : STerm), TyWF ℓ Δ0 U → TyWF ℓ (Δ0 ++ Δ) U := by
    intro Δ0 U hu
    induction hu with
    | univ hk => exact .univ hk
    | @varFam Δ1 i n args hi hl =>
      have hlt : i < Δ1.length := (List.getElem?_eq_some_iff.mp hi).1
      have hi' : (Δ1 ++ Δ)[i]? = some (some n) := by rw [List.getElem?_append_left hlt]; exact hi
      exact .varFam hi' hl
    | pi _ _ ihA ihB => exact .pi ihA ihB
    | self0 hp hm _ ih => exact .self0 hp hm ih
    | selfIdx _ hp hm0 hm1 _ ihI ih => exact .selfIdx ihI hp hm0 hm1 ih
    | selfFamApp _ ih => exact .selfFamApp ih
    | constLamApp _ hTc ih => exact .constLamApp ih hTc
  exact aux [] T h

def EnvMatches (Δ : List (Option Nat)) (E : SemEnv) : Prop :=
  ∀ i,
    (∀ n, Δ[i]? = some (some n) → ∃ F, E.fam i = some F) ∧
    (Δ[i]? = some none → E.fam i = none)

theorem envMatches_nil (E : SemEnv) : EnvMatches [] E := by
  intro i; exact ⟨fun _ h => by simp at h, fun h => by simp at h⟩

theorem envMatches_cons_none {Δ : List (Option Nat)} {E : SemEnv}
    (h : EnvMatches Δ E) (t : STerm) : EnvMatches (none :: Δ) (E.cons t none) := by
  intro i; cases i with
  | zero => exact ⟨fun _ h => by simp at h, fun _ => rfl⟩
  | succ j => exact h j

theorem envMatches_cons_some {Δ : List (Option Nat)} {E : SemEnv}
    (h : EnvMatches Δ E) (t : STerm) (n : Nat) (F : SemFam) :
    EnvMatches (some n :: Δ) (E.cons t (some F)) := by
  intro i; cases i with
  | zero => exact ⟨fun _ _ => ⟨F, rfl⟩, fun h => by simp at h⟩
  | succ j => exact h j

def EnvFamLe (k : Nat) (E1 E2 : SemEnv) : Prop :=
  (∀ i, i ≠ k → E1.term i = E2.term i ∧ E1.fam i = E2.fam i) ∧
  (∃ F1 F2, E1.fam k = some F1 ∧ E2.fam k = some F2 ∧ SemFam.le F1 F2)

theorem envFamLe_cons {k : Nat} {E1 E2 : SemEnv} (h : EnvFamLe k E1 E2)
    (t : STerm) (f : Option SemFam) : EnvFamLe (k + 1) (E1.cons t f) (E2.cons t f) := by
  refine ⟨fun i hi => ?_, h.2⟩
  cases i with
  | zero => exact ⟨rfl, rfl⟩
  | succ j => exact h.1 j (fun hj => hi (congrArg Nat.succ hj))

def EnvTermConvAt (k : Nat) (E1 E2 : SemEnv) : Prop :=
  (∀ i, E1.fam i = E2.fam i) ∧
  (∀ i, i ≠ k → E1.term i = E2.term i) ∧
  Conv (E1.term k) (E2.term k)

theorem envTermConvAt_cons {k : Nat} {E1 E2 : SemEnv} (h : EnvTermConvAt k E1 E2)
    (t : STerm) (f : Option SemFam) : EnvTermConvAt (k + 1) (E1.cons t f) (E2.cons t f) := by
  refine ⟨fun i => ?_, fun i hi => ?_, h.2.2⟩
  · cases i with | zero => rfl | succ j => exact h.1 j
  · cases i with | zero => rfl | succ j => exact h.2.1 j (fun hj => hi (congrArg Nat.succ hj))

theorem argIdxOnly_conv {k : Nat} {a : STerm} (ha : argIdxOnly k a = true)
    {E1 E2 : SemEnv} (h : EnvTermConvAt k E1 E2) :
    Conv (a.sub E1.term) (a.sub E2.term) := by
  cases a with
  | var j =>
    by_cases hjk : j = k
    · subst hjk; exact h.2.2
    · rw [STerm.sub, STerm.sub, h.2.1 j hjk]; exact conv_refl _
  | univ _ | pi _ _ | self _ | selfIdx _ _ _ | lam _ | app _ _ | selfIn _ | selfOut _ =>
    simp only [argIdxOnly, Bool.not_eq_true'] at ha
    rw [sub_ext_not_occurs ha h.2.1]
    exact conv_refl _

theorem occurs_apps_var_all {k i : Nat} {args : List STerm}
    (h : (apps (.var i) args).occurs k = false) :
    args.all (fun a => !a.occurs k) = true := by
  have aux : ∀ f ys, (apps f ys).occurs k = false → ys.all (fun a => !a.occurs k) = true := by
    intro f ys hp
    induction ys generalizing f with
    | nil => rfl
    | cons a as ih =>
      have has := ih (.app f a) hp
      have hfa : ∀ g zs, (apps g zs).occurs k = false → g.occurs k = false := by
        intro g zs
        induction zs generalizing g with
        | nil => intro x; exact x
        | cons z zs ihz =>
          intro hz
          have h1 := ihz (.app g z) hz
          simp only [STerm.occurs, Bool.or_eq_false_iff] at h1
          exact h1.1
      have h1 := hfa (.app f a) as hp
      simp only [STerm.occurs, Bool.or_eq_false_iff] at h1
      simp [List.all_cons, h1.2, has]
  exact aux (.var i) args h

theorem isPos_apps_var {k i : Nat} {args : List STerm}
    (h : isPos k (apps (.var i) args) = true) :
    args.all (fun a => !a.occurs k) = true := by
  have hstep : ∀ g zs, isPos k (apps g zs) = true → isPos k g = true := by
    intro g zs
    induction zs generalizing g with
    | nil => intro x; exact x
    | cons z zs ihz =>
      intro hz
      have h1 := ihz (.app g z) hz
      simp only [isPos, Bool.and_eq_true] at h1
      exact h1.1
  have aux : ∀ f ys, isPos k (apps f ys) = true → ys.all (fun a => !a.occurs k) = true := by
    intro f ys hp
    induction ys generalizing f with
    | nil => rfl
    | cons a as ih =>
      have has := ih (.app f a) hp
      have hfa := hstep (.app f a) as hp
      simp only [isPos, Bool.and_eq_true] at hfa
      simp [List.all_cons, hfa.2, has]
  exact aux (.var i) args h

theorem isNeg_apps_var {k i : Nat} {args : List STerm}
    (h : isNeg k (apps (.var i) args) = true) :
    i ≠ k ∧ args.all (fun a => !a.occurs k) = true := by
  have hstep : ∀ g zs, isNeg k (apps g zs) = true → isNeg k g = true := by
    intro g zs
    induction zs generalizing g with
    | nil => intro x; exact x
    | cons z zs ihz =>
      intro hz
      have h1 := ihz (.app g z) hz
      simp only [isNeg, Bool.and_eq_true] at h1
      exact h1.1
  have hne : i ≠ k := by
    have hv := hstep (.var i) args h
    simp only [isNeg, bne_iff_ne] at hv
    exact hv
  have aux : ∀ f ys, isNeg k (apps f ys) = true → ys.all (fun a => !a.occurs k) = true := by
    intro f ys hp
    induction ys generalizing f with
    | nil => rfl
    | cons a as ih =>
      have has := ih (.app f a) hp
      have hfa := hstep (.app f a) as hp
      simp only [isNeg, Bool.and_eq_true] at hfa
      simp [List.all_cons, hfa.2, has]
  exact ⟨hne, aux (.var i) args h⟩

theorem map_sub_eq_of_all_not_occurs {k : Nat} {xs : List STerm}
    (h : xs.all (fun a => !a.occurs k) = true) {σ1 σ2 : Nat → STerm}
    (heq : ∀ i, i ≠ k → σ1 i = σ2 i) :
    xs.map (STerm.sub σ1) = xs.map (STerm.sub σ2) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.map_cons, sub_ext_not_occurs h.1 heq, ih h.2]

theorem occurs_ren_up {t : STerm} {r : Nat → Nat} {k : Nat}
    (h : t.occurs k = false) (hr : ∀ j, r j = k → False) :
    (t.ren r).occurs k = false := by
  -- Helper: specifically for `selfFam` where `r = Nat.succ` or `Ren.up3 Nat.succ`
  induction t generalizing r k with
  | var j =>
    simp only [STerm.ren, STerm.occurs, beq_eq_false_iff_ne]
    exact fun eq => hr j eq
  | univ _ => rfl
  | pi A B ihA ihB =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at h
    simp only [STerm.ren, STerm.occurs, Bool.or_eq_false_iff]
    exact ⟨ihA h.1 hr, ihB h.2 (fun j hj => by
      cases j with
      | zero => exact Nat.succ_ne_zero _ hj.symm
      | succ m => exact hr m (Nat.succ.inj hj))⟩
  | self b ih =>
    simp only [STerm.occurs] at h
    exact ih h (fun j hj => by
      cases j with
      | zero => exact Nat.succ_ne_zero _ hj.symm
      | succ m => cases m with
        | zero => exact Nat.succ_ne_zero _ (Nat.succ.inj hj).symm
        | succ n => exact hr n (Nat.succ.inj (Nat.succ.inj hj)))
  | selfIdx I i b ihI ihi ihb =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at h
    simp only [STerm.ren, STerm.occurs, Bool.or_eq_false_iff]
    exact ⟨⟨ihI h.1.1 hr, ihi h.1.2 hr⟩, ihb h.2 (fun j hj => by
      cases j with
      | zero => exact Nat.succ_ne_zero _ hj.symm
      | succ m => cases m with
        | zero => exact Nat.succ_ne_zero _ (Nat.succ.inj hj).symm
        | succ n => cases n with
          | zero => exact Nat.succ_ne_zero _ (Nat.succ.inj (Nat.succ.inj hj)).symm
          | succ p => exact hr p (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hj))))⟩
  | lam b ih =>
    simp only [STerm.occurs] at h
    exact ih h (fun j hj => by
      cases j with
      | zero => exact Nat.succ_ne_zero _ hj.symm
      | succ m => exact hr m (Nat.succ.inj hj))
  | app f a ihf iha =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at h
    simp only [STerm.ren, STerm.occurs, Bool.or_eq_false_iff]
    exact ⟨ihf h.1 hr, iha h.2 hr⟩
  | selfIn t ih => exact ih h hr
  | selfOut t ih => exact ih h hr

theorem occurs_ren_inj {t : STerm} {r : Nat → Nat} {k : Nat}
    (hr : ∀ j, r j = r k ↔ j = k) : (t.ren r).occurs (r k) = t.occurs k := by
  induction t generalizing r k with
  | var j =>
    by_cases h : j = k
    · subst h; simp [STerm.ren, STerm.occurs]
    · have hne : r j ≠ r k := fun eq => h ((hr j).mp eq)
      simp only [STerm.ren, STerm.occurs]
      rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
  | univ _ => rfl
  | pi A B ihA ihB =>
    simp only [STerm.ren, STerm.occurs]
    rw [ihA hr]
    have hru : ∀ j, Ren.up r j = Ren.up r (k + 1) ↔ j = k + 1 := by
      intro j; cases j with
      | zero => simp [Ren.up]
      | succ m => simp only [Ren.up, Nat.succ.injEq]; exact hr m
    rw [show r k + 1 = Ren.up r (k + 1) from rfl, ihB hru]
  | self b ih =>
    simp only [STerm.ren, STerm.occurs]
    have hru : ∀ j, Ren.up2 r j = Ren.up2 r (k + 2) ↔ j = k + 2 := by
      intro j; cases j with
      | zero => simp [Ren.up2, Ren.up]
      | succ m => cases m with
        | zero => simp [Ren.up2, Ren.up]
        | succ n => simp only [Ren.up2, Ren.up, Nat.succ.injEq]; exact hr n
    rw [show r k + 2 = Ren.up2 r (k + 2) from rfl, ih hru]
  | selfIdx I i b ihI ihi ihb =>
    simp only [STerm.ren, STerm.occurs]
    rw [ihI hr, ihi hr]
    have hru : ∀ j, Ren.up3 r j = Ren.up3 r (k + 3) ↔ j = k + 3 := by
      intro j; cases j with
      | zero => simp [Ren.up3, Ren.up]
      | succ m => cases m with
        | zero => simp [Ren.up3, Ren.up]
        | succ n => cases n with
          | zero => simp [Ren.up3, Ren.up]
          | succ p => simp only [Ren.up3, Ren.up, Nat.succ.injEq]; exact hr p
    rw [show r k + 3 = Ren.up3 r (k + 3) from rfl, ihb hru]
  | lam b ih =>
    simp only [STerm.ren, STerm.occurs]
    have hru : ∀ j, Ren.up r j = Ren.up r (k + 1) ↔ j = k + 1 := by
      intro j; cases j with
      | zero => simp [Ren.up]
      | succ m => simp only [Ren.up, Nat.succ.injEq]; exact hr m
    rw [show r k + 1 = Ren.up r (k + 1) from rfl, ih hru]
  | app f a ihf iha =>
    simp only [STerm.ren, STerm.occurs, ihf hr, iha hr]
  | selfIn t ih => exact ih hr
  | selfOut t ih => exact ih hr

theorem occurs_selfFam (I body : STerm) (k : Nat) :
    (selfFam I body).occurs k = (I.occurs k || body.occurs (k + 3)) := by
  simp only [selfFam, STerm.occurs]
  have h1 : (I.ren Nat.succ).occurs (k + 1) = I.occurs k :=
    occurs_ren_inj (r := Nat.succ) (k := k) (fun j => ⟨Nat.succ.inj, congrArg Nat.succ⟩)
  have h2 : (body.ren (Ren.up3 Nat.succ)).occurs (k + 1 + 3) = body.occurs (k + 3) := by
    have hru : ∀ j, Ren.up3 Nat.succ j = Ren.up3 Nat.succ (k + 3) ↔ j = k + 3 := by
      intro j; cases j with
      | zero => simp [Ren.up3, Ren.up]
      | succ m => cases m with
        | zero => simp [Ren.up3, Ren.up]
        | succ n => cases n with
          | zero => simp [Ren.up3, Ren.up]
          | succ p => simp [Ren.up3, Ren.up]
    exact occurs_ren_inj (r := Ren.up3 Nat.succ) (k := k + 3) hru
  have hzero : (0 == k + 1) = false := by simp
  simp [h1, h2, hzero]

theorem occurs_not_isPos_isNeg {u : STerm} {m : Nat} (hm : u.occurs m = false) :
    isPos m u = true ∧ isNeg m u = true := by
  induction u generalizing m with
  | var v => simp only [STerm.occurs, beq_eq_false_iff_ne] at hm; simp [isPos, isNeg, hm]
  | univ _ => exact ⟨rfl, rfl⟩
  | pi X Y ihX ihY =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at hm
    exact ⟨by simp [isPos, (ihX hm.1).2, (ihY hm.2).1],
           by simp [isNeg, (ihX hm.1).1, (ihY hm.2).2]⟩
  | self b ih => exact ⟨(ih hm).1, (ih hm).2⟩
  | selfIdx I i b ihI ihi ihb =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at hm
    exact ⟨by simp [isPos, hm.1.1, hm.1.2, (ihb hm.2).1],
           by simp [isNeg, hm.1.1, hm.1.2, (ihb hm.2).2]⟩
  | lam b _ => simp only [STerm.occurs] at hm; simp [isPos, isNeg, hm]
  | app f a ihf _ =>
    simp only [STerm.occurs, Bool.or_eq_false_iff] at hm
    exact ⟨by simp [isPos, (ihf hm.1).1, hm.2], by simp [isNeg, (ihf hm.1).2, hm.2]⟩
  | selfIn _ _ => simp only [STerm.occurs] at hm; simp [isPos, isNeg, hm]
  | selfOut _ _ => simp only [STerm.occurs] at hm; simp [isPos, isNeg, hm]

-- Fundamental Soundness of TyWF: Existence + Motive-Index Conv-Invariance + Positivity Monotonicity!
theorem tyWF_ind_props {ℓ : Nat} {Δ : List (Option Nat)} {T : STerm} (hwf : TyWF ℓ Δ T) :
    (∀ E, EnvMatches Δ E → ∃ C, TyRel ℓ E T C) ∧
    (∀ k E1 E2 C1 C2, EnvMatches Δ E1 → EnvMatches Δ E2 → EnvTermConvAt k E1 E2 →
      isMotiveIdxOnly k T = true → TyRel ℓ E1 T C1 → TyRel ℓ E2 T C2 → C1 = C2) ∧
    (∀ k E1 E2 C1 C2, EnvMatches Δ E1 → EnvMatches Δ E2 → EnvTermConvAt k E1 E2 →
      T.occurs k = false → TyRel ℓ E1 T C1 → TyRel ℓ E2 T C2 → C1 = C2) ∧
    (∀ k E1 E2 C1 C2, EnvMatches Δ E1 → EnvMatches Δ E2 → EnvFamLe k E1 E2 →
      TyRel ℓ E1 T C1 → TyRel ℓ E2 T C2 →
      (isPos k T = true → Cand.le C1 C2) ∧ (isNeg k T = true → Cand.le C2 C1)) := by
  induction hwf with
  | @univ Δ k hk =>
    refine ⟨fun _ _ => ⟨levelCand k, .univ k hk⟩, ?_, ?_, ?_⟩
    · intro _ _ _ C1 C2 _ _ _ _ h1 h2
      rw [tyRel_unique h1 (.univ k hk), tyRel_unique h2 (.univ k hk)]
    · intro _ _ _ C1 C2 _ _ _ _ h1 h2
      rw [tyRel_unique h1 (.univ k hk), tyRel_unique h2 (.univ k hk)]
    · intro _ _ _ C1 C2 _ _ _ h1 h2
      rw [tyRel_unique h1 (.univ k hk), tyRel_unique h2 (.univ k hk)]
      exact ⟨fun _ => Cand.le_refl _, fun _ => Cand.le_refl _⟩
  | @varFam Δ i n args hi _ =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨F, hF⟩ := (hE i).1 n hi
      exact ⟨F.fn (args.map (STerm.sub E.term)), .varFam rfl hF⟩
    · intro k E1 E2 C1 C2 hE1 _ hconv hm h1 h2
      obtain ⟨F1, hF1⟩ := (hE1 i).1 n hi
      have hF2 : E2.fam i = some F1 := by rw [← hconv.1 i]; exact hF1
      rw [tyRel_unique h1 (.varFam rfl hF1), tyRel_unique h2 (.varFam rfl hF2)]
      apply F1.conv
      have hall : args.all (argIdxOnly k) = true := by
        cases hcase : apps (.var i) args with
        | univ _ => have hsp := splitApps_apps_var i args; rw [hcase] at hsp; simp [splitApps, splitAppsAux] at hsp
        | pi _ _ => have hsp := splitApps_apps_var i args; rw [hcase] at hsp; simp [splitApps, splitAppsAux] at hsp
        | self _ => have hsp := splitApps_apps_var i args; rw [hcase] at hsp; simp [splitApps, splitAppsAux] at hsp
        | selfIdx _ _ _ => have hsp := splitApps_apps_var i args; rw [hcase] at hsp; simp [splitApps, splitAppsAux] at hsp
        | var _ | lam _ | app _ _ | selfIn _ | selfOut _ =>
          rw [hcase] at hm
          unfold isMotiveIdxOnly at hm
          rw [← hcase, splitApps_apps_var] at hm
          exact (Bool.and_eq_true _ _).mp hm |>.2
      have hlist : ∀ xs : List STerm, xs.all (argIdxOnly k) = true →
          ListConv (xs.map (STerm.sub E1.term)) (xs.map (STerm.sub E2.term)) := by
        intro xs hxs
        induction xs with
        | nil => exact .nil
        | cons a as ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hxs
          exact .cons (argIdxOnly_conv hxs.1 hconv) (ih hxs.2)
      exact hlist args hall
    · intro k E1 E2 C1 C2 hE1 _ hconv ho h1 h2
      obtain ⟨F1, hF1⟩ := (hE1 i).1 n hi
      have hF2 : E2.fam i = some F1 := by rw [← hconv.1 i]; exact hF1
      rw [tyRel_unique h1 (.varFam rfl hF1), tyRel_unique h2 (.varFam rfl hF2)]
      rw [map_sub_eq_of_all_not_occurs (occurs_apps_var_all ho) hconv.2.1]
    · intro k E1 E2 C1 C2 hE1 hE2 hle h1 h2
      obtain ⟨F1, hF1⟩ := (hE1 i).1 n hi
      obtain ⟨F2, hF2⟩ := (hE2 i).1 n hi
      rw [tyRel_unique h1 (.varFam rfl hF1), tyRel_unique h2 (.varFam rfl hF2)]
      constructor
      · intro hpos
        have hall := isPos_apps_var hpos
        rw [map_sub_eq_of_all_not_occurs hall (fun j hj => (hle.1 j hj).1)]
        by_cases hik : i = k
        · subst hik
          obtain ⟨G1, G2, hG1, hG2, hG⟩ := hle.2
          rw [hF1] at hG1; injection hG1 with e1; subst e1
          rw [hF2] at hG2; injection hG2 with e2; subst e2
          exact hG _
        · have heq := (hle.1 i hik).2
          rw [hF1, hF2] at heq; injection heq with e; subst e
          exact Cand.le_refl _
      · intro hneg
        obtain ⟨hne, hall⟩ := isNeg_apps_var hneg
        rw [map_sub_eq_of_all_not_occurs hall (fun j hj => (hle.1 j hj).1)]
        have heq := (hle.1 i hne).2
        rw [hF1, hF2] at heq; injection heq with e; subst e
        exact Cand.le_refl _
  | @pi Δ A B hA hB ihA ihB =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨CA, hCA⟩ := ihA.1 E hE
      cases ha : A.tyArity with
      | none =>
        have hBex : ∀ x, ∃ CB, TyRel ℓ (E.cons x none) B CB := fun x =>
          ihB.1 (E.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE x)
        exact ⟨Cand.piVal CA (fun x => Classical.choose (hBex x)),
          .piVal ha hCA (fun x _ => Classical.choose_spec (hBex x))⟩
      | some ar =>
        have hBex : ∀ x F, ∃ CB, TyRel ℓ (E.cons x (some F)) B CB := fun x F =>
          ihB.1 (E.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE x ar F)
        exact ⟨Cand.piFam CA (fun x F => Classical.choose (hBex x F)),
          .piFam (by simp [ha]) hCA (fun x _ F => Classical.choose_spec (hBex x F))⟩
    · intro k E1 E2 C1 C2 hE1 hE2 hconv hm h1 h2
      simp only [isMotiveIdxOnly, Bool.and_eq_true, Bool.not_eq_true'] at hm
      obtain ⟨CA1, hCA1⟩ := ihA.1 E1 hE1
      obtain ⟨CA2, hCA2⟩ := ihA.1 E2 hE2
      have hCAeq : CA1 = CA2 := ihA.2.2.1 k E1 E2 CA1 CA2 hE1 hE2 hconv hm.1 hCA1 hCA2
      subst hCAeq
      cases ha : A.tyArity with
      | none =>
        have hB1 : ∀ x, ∃ CB, TyRel ℓ (E1.cons x none) B CB := fun x =>
          ihB.1 (E1.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE1 x)
        have hB2 : ∀ x, ∃ CB, TyRel ℓ (E2.cons x none) B CB := fun x =>
          ihB.1 (E2.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE2 x)
        rw [tyRel_unique h1 (.piVal ha hCA1 (fun x _ => Classical.choose_spec (hB1 x)))]
        rw [tyRel_unique h2 (.piVal ha hCA2 (fun x _ => Classical.choose_spec (hB2 x)))]
        apply Cand.ext; intro f; simp only [Cand.piVal]
        have hCBeq : ∀ x, Classical.choose (hB1 x) = Classical.choose (hB2 x) := fun x =>
          ihB.2.1 (k + 1) (E1.cons x none) (E2.cons x none) _ _
            (by rw [ha] at *; exact envMatches_cons_none hE1 x)
            (by rw [ha] at *; exact envMatches_cons_none hE2 x)
            (envTermConvAt_cons hconv x none) hm.2
            (Classical.choose_spec (hB1 x)) (Classical.choose_spec (hB2 x))
        simp only [hCBeq]
      | some ar =>
        have hB1 : ∀ x F, ∃ CB, TyRel ℓ (E1.cons x (some F)) B CB := fun x F =>
          ihB.1 (E1.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
        have hB2 : ∀ x F, ∃ CB, TyRel ℓ (E2.cons x (some F)) B CB := fun x F =>
          ihB.1 (E2.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE2 x ar F)
        rw [tyRel_unique h1 (.piFam (by simp [ha]) hCA1 (fun x _ F => Classical.choose_spec (hB1 x F)))]
        rw [tyRel_unique h2 (.piFam (by simp [ha]) hCA2 (fun x _ F => Classical.choose_spec (hB2 x F)))]
        apply Cand.ext; intro f; simp only [Cand.piFam]
        have hCBeq : ∀ x F, Classical.choose (hB1 x F) = Classical.choose (hB2 x F) := fun x F =>
          ihB.2.1 (k + 1) (E1.cons x (some F)) (E2.cons x (some F)) _ _
            (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
            (by rw [ha] at *; exact envMatches_cons_some hE2 x ar F)
            (envTermConvAt_cons hconv x (some F)) hm.2
            (Classical.choose_spec (hB1 x F)) (Classical.choose_spec (hB2 x F))
        simp only [hCBeq]
    · intro k E1 E2 C1 C2 hE1 hE2 hconv ho h1 h2
      simp only [STerm.occurs, Bool.or_eq_false_iff] at ho
      obtain ⟨CA1, hCA1⟩ := ihA.1 E1 hE1
      obtain ⟨CA2, hCA2⟩ := ihA.1 E2 hE2
      have hCAeq : CA1 = CA2 := ihA.2.2.1 k E1 E2 CA1 CA2 hE1 hE2 hconv ho.1 hCA1 hCA2
      subst hCAeq
      cases ha : A.tyArity with
      | none =>
        have hB1 : ∀ x, ∃ CB, TyRel ℓ (E1.cons x none) B CB := fun x =>
          ihB.1 (E1.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE1 x)
        have hB2 : ∀ x, ∃ CB, TyRel ℓ (E2.cons x none) B CB := fun x =>
          ihB.1 (E2.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE2 x)
        rw [tyRel_unique h1 (.piVal ha hCA1 (fun x _ => Classical.choose_spec (hB1 x)))]
        rw [tyRel_unique h2 (.piVal ha hCA2 (fun x _ => Classical.choose_spec (hB2 x)))]
        apply Cand.ext; intro f; simp only [Cand.piVal]
        have hCBeq : ∀ x, Classical.choose (hB1 x) = Classical.choose (hB2 x) := fun x =>
          ihB.2.2.1 (k + 1) (E1.cons x none) (E2.cons x none) _ _
            (by rw [ha] at *; exact envMatches_cons_none hE1 x)
            (by rw [ha] at *; exact envMatches_cons_none hE2 x)
            (envTermConvAt_cons hconv x none) ho.2
            (Classical.choose_spec (hB1 x)) (Classical.choose_spec (hB2 x))
        simp only [hCBeq]
      | some ar =>
        have hB1 : ∀ x F, ∃ CB, TyRel ℓ (E1.cons x (some F)) B CB := fun x F =>
          ihB.1 (E1.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
        have hB2 : ∀ x F, ∃ CB, TyRel ℓ (E2.cons x (some F)) B CB := fun x F =>
          ihB.1 (E2.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE2 x ar F)
        rw [tyRel_unique h1 (.piFam (by simp [ha]) hCA1 (fun x _ F => Classical.choose_spec (hB1 x F)))]
        rw [tyRel_unique h2 (.piFam (by simp [ha]) hCA2 (fun x _ F => Classical.choose_spec (hB2 x F)))]
        apply Cand.ext; intro f; simp only [Cand.piFam]
        have hCBeq : ∀ x F, Classical.choose (hB1 x F) = Classical.choose (hB2 x F) := fun x F =>
          ihB.2.2.1 (k + 1) (E1.cons x (some F)) (E2.cons x (some F)) _ _
            (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
            (by rw [ha] at *; exact envMatches_cons_some hE2 x ar F)
            (envTermConvAt_cons hconv x (some F)) ho.2
            (Classical.choose_spec (hB1 x F)) (Classical.choose_spec (hB2 x F))
        simp only [hCBeq]
    · intro k E1 E2 C1 C2 hE1 hE2 hle h1 h2
      obtain ⟨CA1, hCA1⟩ := ihA.1 E1 hE1
      obtain ⟨CA2, hCA2⟩ := ihA.1 E2 hE2
      have hAmono := ihA.2.2.2 k E1 E2 CA1 CA2 hE1 hE2 hle hCA1 hCA2
      cases ha : A.tyArity with
      | none =>
        have hB1 : ∀ x, ∃ CB, TyRel ℓ (E1.cons x none) B CB := fun x =>
          ihB.1 (E1.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE1 x)
        have hB2 : ∀ x, ∃ CB, TyRel ℓ (E2.cons x none) B CB := fun x =>
          ihB.1 (E2.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE2 x)
        rw [tyRel_unique h1 (.piVal ha hCA1 (fun x _ => Classical.choose_spec (hB1 x)))]
        rw [tyRel_unique h2 (.piVal ha hCA2 (fun x _ => Classical.choose_spec (hB2 x)))]
        constructor
        · intro hpos f ⟨ht, hf⟩
          simp only [isPos, Bool.and_eq_true] at hpos
          refine ⟨ht, fun x hx2 => ?_⟩
          have hx1 := hAmono.2 hpos.1 x hx2
          exact (ihB.2.2.2 (k + 1) (E1.cons x none) (E2.cons x none) _ _
            (by rw [ha] at *; exact envMatches_cons_none hE1 x)
            (by rw [ha] at *; exact envMatches_cons_none hE2 x)
            (envFamLe_cons hle x none) (Classical.choose_spec (hB1 x)) (Classical.choose_spec (hB2 x))).1 hpos.2 _ (hf x hx1)
        · intro hneg f ⟨ht, hf⟩
          simp only [isNeg, Bool.and_eq_true] at hneg
          refine ⟨ht, fun x hx1 => ?_⟩
          have hx2 := hAmono.1 hneg.1 x hx1
          exact (ihB.2.2.2 (k + 1) (E1.cons x none) (E2.cons x none) _ _
            (by rw [ha] at *; exact envMatches_cons_none hE1 x)
            (by rw [ha] at *; exact envMatches_cons_none hE2 x)
            (envFamLe_cons hle x none) (Classical.choose_spec (hB1 x)) (Classical.choose_spec (hB2 x))).2 hneg.2 _ (hf x hx2)
      | some ar =>
        have hB1 : ∀ x F, ∃ CB, TyRel ℓ (E1.cons x (some F)) B CB := fun x F =>
          ihB.1 (E1.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
        have hB2 : ∀ x F, ∃ CB, TyRel ℓ (E2.cons x (some F)) B CB := fun x F =>
          ihB.1 (E2.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE2 x ar F)
        rw [tyRel_unique h1 (.piFam (by simp [ha]) hCA1 (fun x _ F => Classical.choose_spec (hB1 x F)))]
        rw [tyRel_unique h2 (.piFam (by simp [ha]) hCA2 (fun x _ F => Classical.choose_spec (hB2 x F)))]
        constructor
        · intro hpos f ⟨ht, hf⟩
          simp only [isPos, Bool.and_eq_true] at hpos
          refine ⟨ht, fun x hx2 F => ?_⟩
          have hx1 := hAmono.2 hpos.1 x hx2
          exact (ihB.2.2.2 (k + 1) (E1.cons x (some F)) (E2.cons x (some F)) _ _
            (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
            (by rw [ha] at *; exact envMatches_cons_some hE2 x ar F)
            (envFamLe_cons hle x (some F)) (Classical.choose_spec (hB1 x F)) (Classical.choose_spec (hB2 x F))).1 hpos.2 _ (hf x hx1 F)
        · intro hneg f ⟨ht, hf⟩
          simp only [isNeg, Bool.and_eq_true] at hneg
          refine ⟨ht, fun x hx1 F => ?_⟩
          have hx2 := hAmono.1 hneg.1 x hx1
          exact (ihB.2.2.2 (k + 1) (E1.cons x (some F)) (E2.cons x (some F)) _ _
            (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
            (by rw [ha] at *; exact envMatches_cons_some hE2 x ar F)
            (envFamLe_cons hle x (some F)) (Classical.choose_spec (hB1 x F)) (Classical.choose_spec (hB2 x F))).2 hneg.2 _ (hf x hx2 F)
  | @self0 Δ body hpos hm0 hb ihb =>
    have mkSelf : ∀ E, EnvMatches Δ E →
        ∃ (Φ : Cand → STerm → Cand)
          (hmono : ∀ X Y, Cand.le X Y → ∀ w, Cand.le (Φ X w) (Φ Y w))
          (hconv : ∀ X w w', Conv w w' → Φ X w = Φ X w'),
          (∀ X w, TyRel ℓ ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const X))).cons w none) body (Φ X w)) ∧
          TyRel ℓ E (.self body) (LFP (Wrap0 Φ hconv)) := by
      intro E hE
      have hex : ∀ X w, ∃ C, TyRel ℓ ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const X))).cons w none) body C :=
        fun X w => ihb.1 _ (envMatches_cons_none (envMatches_cons_some hE _ 0 (SemFam.const X)) w)
      let Φ : Cand → STerm → Cand := fun X w => Classical.choose (hex X w)
      have hspec : ∀ X w, TyRel ℓ ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const X))).cons w none) body (Φ X w) :=
        fun X w => Classical.choose_spec (hex X w)
      have hmono : ∀ X Y, Cand.le X Y → ∀ w, Cand.le (Φ X w) (Φ Y w) := by
        intro X Y hle w
        have hfl : EnvFamLe 1 ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const X))).cons w none)
                              ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const Y))).cons w none) := by
          refine ⟨fun i hi => ?_, SemFam.const X, SemFam.const Y, rfl, rfl, fun _ => hle⟩
          cases i with
          | zero => exact ⟨rfl, rfl⟩
          | succ j => cases j with | zero => exact absurd rfl hi | succ _ => exact ⟨rfl, rfl⟩
        exact (ihb.2.2.2 1 _ _ _ _
          (envMatches_cons_none (envMatches_cons_some hE _ 0 (SemFam.const X)) w)
          (envMatches_cons_none (envMatches_cons_some hE _ 0 (SemFam.const Y)) w)
          hfl (hspec X w) (hspec Y w)).1 hpos
      have hconv : ∀ X w w', Conv w w' → Φ X w = Φ X w' := by
        intro X w w' hww'
        have htc : EnvTermConvAt 0 ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const X))).cons w none)
                                   ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const X))).cons w' none) := by
          refine ⟨fun i => ?_, fun i hi => ?_, hww'⟩
          · cases i <;> rfl
          · cases i with | zero => exact absurd rfl hi | succ _ => rfl
        exact ihb.2.1 0 _ _ _ _
          (envMatches_cons_none (envMatches_cons_some hE _ 0 (SemFam.const X)) w)
          (envMatches_cons_none (envMatches_cons_some hE _ 0 (SemFam.const X)) w')
          htc hm0 (hspec X w) (hspec X w')
      exact ⟨Φ, hmono, hconv, hspec, .self0 hmono hconv hspec⟩
    have termInv : ∀ E (t1 t2 : STerm) X w C1 C2, EnvMatches Δ E →
        TyRel ℓ ((E.cons t1 (some (SemFam.const X))).cons w none) body C1 →
        TyRel ℓ ((E.cons t2 (some (SemFam.const X))).cons w none) body C2 →
        C1 = C2 := by
      intro E t1 t2 X w C1 C2 hE h1 h2
      have hfl1 : EnvFamLe 1 ((E.cons t1 (some (SemFam.const X))).cons w none)
                             ((E.cons t2 (some (SemFam.const X))).cons w none) := by
        refine ⟨fun i hi => ?_, SemFam.const X, SemFam.const X, rfl, rfl, fun _ => Cand.le_refl _⟩
        cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ j => cases j with | zero => exact absurd rfl hi | succ _ => exact ⟨rfl, rfl⟩
      have hfl2 : EnvFamLe 1 ((E.cons t2 (some (SemFam.const X))).cons w none)
                             ((E.cons t1 (some (SemFam.const X))).cons w none) := by
        refine ⟨fun i hi => ?_, SemFam.const X, SemFam.const X, rfl, rfl, fun _ => Cand.le_refl _⟩
        cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ j => cases j with | zero => exact absurd rfl hi | succ _ => exact ⟨rfl, rfl⟩
      have h12 := (ihb.2.2.2 1 _ _ C1 C2
        (envMatches_cons_none (envMatches_cons_some hE t1 0 (SemFam.const X)) w)
        (envMatches_cons_none (envMatches_cons_some hE t2 0 (SemFam.const X)) w)
        hfl1 h1 h2).1 hpos
      have h21 := (ihb.2.2.2 1 _ _ C2 C1
        (envMatches_cons_none (envMatches_cons_some hE t2 0 (SemFam.const X)) w)
        (envMatches_cons_none (envMatches_cons_some hE t1 0 (SemFam.const X)) w)
        hfl2 h2 h1).1 hpos
      exact Cand.ext fun u => ⟨h12 u, h21 u⟩
    refine ⟨fun E hE => let ⟨Φ, _, hconv, _, ht⟩ := mkSelf E hE; ⟨_, ht⟩, ?_, ?_, ?_⟩
    · intro k E1 E2 C1 C2 hE1 hE2 hconv hm h1 h2
      obtain ⟨Φ1, _, hc1, hs1, ht1⟩ := mkSelf E1 hE1
      obtain ⟨Φ2, _, hc2, hs2, ht2⟩ := mkSelf E2 hE2
      rw [tyRel_unique h1 ht1, tyRel_unique h2 ht2]
      have hΦ : Φ1 = Φ2 := by
        funext X w
        obtain ⟨Cmid, hmid⟩ := ihb.1 _ (envMatches_cons_none (envMatches_cons_some hE2 ((STerm.self body).sub E1.term) 0 (SemFam.const X)) w)
        have eq1 := ihb.2.1 (k + 2) _ _ _ Cmid
          (envMatches_cons_none (envMatches_cons_some hE1 _ 0 (SemFam.const X)) w)
          (envMatches_cons_none (envMatches_cons_some hE2 _ 0 (SemFam.const X)) w)
          (envTermConvAt_cons (envTermConvAt_cons hconv _ _) _ _) hm (hs1 X w) hmid
        exact eq1.trans (termInv E2 _ _ X w Cmid _ hE2 hmid (hs2 X w))
      subst hΦ; rfl
    · intro k E1 E2 C1 C2 hE1 hE2 hconv ho h1 h2
      obtain ⟨Φ1, _, hc1, hs1, ht1⟩ := mkSelf E1 hE1
      obtain ⟨Φ2, _, hc2, hs2, ht2⟩ := mkSelf E2 hE2
      rw [tyRel_unique h1 ht1, tyRel_unique h2 ht2]
      have hΦ : Φ1 = Φ2 := by
        funext X w
        obtain ⟨Cmid, hmid⟩ := ihb.1 _ (envMatches_cons_none (envMatches_cons_some hE2 ((STerm.self body).sub E1.term) 0 (SemFam.const X)) w)
        have eq1 := ihb.2.2.1 (k + 2) _ _ _ Cmid
          (envMatches_cons_none (envMatches_cons_some hE1 _ 0 (SemFam.const X)) w)
          (envMatches_cons_none (envMatches_cons_some hE2 _ 0 (SemFam.const X)) w)
          (envTermConvAt_cons (envTermConvAt_cons hconv _ _) _ _) ho (hs1 X w) hmid
        exact eq1.trans (termInv E2 _ _ X w Cmid _ hE2 hmid (hs2 X w))
      subst hΦ; rfl
    · intro k E1 E2 C1 C2 hE1 hE2 hle h1 h2
      obtain ⟨Φ1, _, hc1, hs1, ht1⟩ := mkSelf E1 hE1
      obtain ⟨Φ2, _, hc2, hs2, ht2⟩ := mkSelf E2 hE2
      rw [tyRel_unique h1 ht1, tyRel_unique h2 ht2]
      constructor
      · intro hp
        apply lfp_mono; intro X u ⟨ht, hΦ⟩
        obtain ⟨Cmid, hmid⟩ := ihb.1 _ (envMatches_cons_none (envMatches_cons_some hE2 ((STerm.self body).sub E1.term) 0 (SemFam.const X)) u)
        have hstep1 := (ihb.2.2.2 (k + 2) _ _ _ Cmid
          (envMatches_cons_none (envMatches_cons_some hE1 _ 0 (SemFam.const X)) u)
          (envMatches_cons_none (envMatches_cons_some hE2 _ 0 (SemFam.const X)) u)
          (envFamLe_cons (envFamLe_cons hle _ _) _ _) (hs1 X u) hmid).1 hp _ hΦ
        rw [termInv E2 _ _ X u Cmid _ hE2 hmid (hs2 X u)] at hstep1
        exact ⟨ht, hstep1⟩
      · intro hn
        apply lfp_mono; intro X u ⟨ht, hΦ⟩
        obtain ⟨Cmid, hmid⟩ := ihb.1 _ (envMatches_cons_none (envMatches_cons_some hE2 ((STerm.self body).sub E1.term) 0 (SemFam.const X)) u)
        have heq := termInv E2 _ _ X u Cmid _ hE2 hmid (hs2 X u)
        rw [← heq] at hΦ
        exact ⟨ht, (ihb.2.2.2 (k + 2) _ _ _ Cmid
          (envMatches_cons_none (envMatches_cons_some hE1 _ 0 (SemFam.const X)) u)
          (envMatches_cons_none (envMatches_cons_some hE2 _ 0 (SemFam.const X)) u)
          (envFamLe_cons (envFamLe_cons hle _ _) _ _) (hs1 X u) hmid).2 hn _ hΦ⟩
  | @selfIdx Δ I idx body hI hpos hm0 hm1 hb ihI ihb =>
    have mkSelf : ∀ E, EnvMatches Δ E →
        ∃ (CI : Cand) (Φ : SemFam → STerm → STerm → Cand)
          (hmono : ∀ F1 F2, SemFam.le F1 F2 → ∀ i w, Cand.le (Φ F1 i w) (Φ F2 i w))
          (hconv : ∀ F i i' w w', Conv i i' → Conv w w' → Φ F i w = Φ F i' w'),
          TyRel ℓ E I CI ∧
          (∀ F i w, TyRel ℓ (((E.cons ((selfFam I body).sub E.term) (some F)).cons i none).cons w none) body (Φ F i w)) ∧
          TyRel ℓ E (.selfIdx I idx body) ((LFPFam (WrapIdx Φ hconv)).fn [idx.sub E.term]) := by
      intro E hE
      obtain ⟨CI, hCI⟩ := ihI.1 E hE
      have hex : ∀ F i w, ∃ C, TyRel ℓ (((E.cons ((selfFam I body).sub E.term) (some F)).cons i none).cons w none) body C :=
        fun F i w => ihb.1 _ (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE _ 1 F) i) w)
      let Φ : SemFam → STerm → STerm → Cand := fun F i w => Classical.choose (hex F i w)
      have hspec : ∀ F i w, TyRel ℓ (((E.cons ((selfFam I body).sub E.term) (some F)).cons i none).cons w none) body (Φ F i w) :=
        fun F i w => Classical.choose_spec (hex F i w)
      have hmono : ∀ F1 F2, SemFam.le F1 F2 → ∀ i w, Cand.le (Φ F1 i w) (Φ F2 i w) := by
        intro F1 F2 hle i w
        have hfl : EnvFamLe 2 (((E.cons ((selfFam I body).sub E.term) (some F1)).cons i none).cons w none)
                              (((E.cons ((selfFam I body).sub E.term) (some F2)).cons i none).cons w none) := by
          refine ⟨fun j hj => ?_, F1, F2, rfl, rfl, hle⟩
          cases j with
          | zero => exact ⟨rfl, rfl⟩
          | succ m => cases m with | zero => exact ⟨rfl, rfl⟩ | succ n => cases n with | zero => exact absurd rfl hj | succ _ => exact ⟨rfl, rfl⟩
        exact (ihb.2.2.2 2 _ _ _ _
          (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE _ 1 F1) i) w)
          (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE _ 1 F2) i) w)
          hfl (hspec F1 i w) (hspec F2 i w)).1 hpos
      have hconv : ∀ F i i' w w', Conv i i' → Conv w w' → Φ F i w = Φ F i' w' := by
        intro F i i' w w' hii' hww'
        have h1 : Φ F i w = Φ F i' w := by
          have htc : EnvTermConvAt 1 (((E.cons ((selfFam I body).sub E.term) (some F)).cons i none).cons w none)
                                     (((E.cons ((selfFam I body).sub E.term) (some F)).cons i' none).cons w none) := by
            refine ⟨fun j => ?_, fun j hj => ?_, hii'⟩
            · cases j with | zero => rfl | succ m => cases m <;> rfl
            · cases j with | zero => rfl | succ m => cases m with | zero => exact absurd rfl hj | succ _ => rfl
          exact ihb.2.1 1 _ _ _ _
            (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE _ 1 F) i) w)
            (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE _ 1 F) i') w)
            htc hm1 (hspec F i w) (hspec F i' w)
        have h2 : Φ F i' w = Φ F i' w' := by
          have htc : EnvTermConvAt 0 (((E.cons ((selfFam I body).sub E.term) (some F)).cons i' none).cons w none)
                                     (((E.cons ((selfFam I body).sub E.term) (some F)).cons i' none).cons w' none) := by
            refine ⟨fun j => ?_, fun j hj => ?_, hww'⟩
            · cases j <;> rfl
            · cases j with | zero => exact absurd rfl hj | succ _ => rfl
          exact ihb.2.1 0 _ _ _ _
            (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE _ 1 F) i') w)
            (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE _ 1 F) i') w')
            htc hm0 (hspec F i' w) (hspec F i' w')
        exact h1.trans h2
      exact ⟨CI, Φ, hmono, hconv, hCI, hspec, .selfIdx hmono hconv hCI hspec⟩
    have termInv : ∀ E (t1 t2 : STerm) F i w C1 C2, EnvMatches Δ E →
        TyRel ℓ (((E.cons t1 (some F)).cons i none).cons w none) body C1 →
        TyRel ℓ (((E.cons t2 (some F)).cons i none).cons w none) body C2 →
        C1 = C2 := by
      intro E t1 t2 F i w C1 C2 hE h1 h2
      have hfl1 : EnvFamLe 2 (((E.cons t1 (some F)).cons i none).cons w none)
                             (((E.cons t2 (some F)).cons i none).cons w none) := by
        refine ⟨fun j hj => ?_, F, F, rfl, rfl, fun _ => Cand.le_refl _⟩
        cases j with
        | zero => exact ⟨rfl, rfl⟩
        | succ m => cases m with | zero => exact ⟨rfl, rfl⟩ | succ n => cases n with | zero => exact absurd rfl hj | succ _ => exact ⟨rfl, rfl⟩
      have hfl2 : EnvFamLe 2 (((E.cons t2 (some F)).cons i none).cons w none)
                             (((E.cons t1 (some F)).cons i none).cons w none) := by
        refine ⟨fun j hj => ?_, F, F, rfl, rfl, fun _ => Cand.le_refl _⟩
        cases j with
        | zero => exact ⟨rfl, rfl⟩
        | succ m => cases m with | zero => exact ⟨rfl, rfl⟩ | succ n => cases n with | zero => exact absurd rfl hj | succ _ => exact ⟨rfl, rfl⟩
      have h12 := (ihb.2.2.2 2 _ _ C1 C2
        (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE t1 1 F) i) w)
        (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE t2 1 F) i) w)
        hfl1 h1 h2).1 hpos
      have h21 := (ihb.2.2.2 2 _ _ C2 C1
        (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE t2 1 F) i) w)
        (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE t1 1 F) i) w)
        hfl2 h2 h1).1 hpos
      exact Cand.ext fun u => ⟨h12 u, h21 u⟩
    refine ⟨fun E hE => let ⟨_, _, _, _, _, _, ht⟩ := mkSelf E hE; ⟨_, ht⟩, ?_, ?_, ?_⟩
    · intro k E1 E2 C1 C2 hE1 hE2 hconv hm h1 h2
      simp only [isMotiveIdxOnly, Bool.and_eq_true, Bool.not_eq_true'] at hm
      obtain ⟨_, Φ1, _, hc1, _, hs1, ht1⟩ := mkSelf E1 hE1
      obtain ⟨_, Φ2, _, hc2, _, hs2, ht2⟩ := mkSelf E2 hE2
      rw [tyRel_unique h1 ht1, tyRel_unique h2 ht2]
      have hΦ : Φ1 = Φ2 := by
        funext F i w
        obtain ⟨Cmid, hmid⟩ := ihb.1 _ (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE2 ((selfFam I body).sub E1.term) 1 F) i) w)
        have eq1 := ihb.2.1 (k + 3) _ _ _ Cmid
          (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE1 _ 1 F) i) w)
          (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE2 _ 1 F) i) w)
          (envTermConvAt_cons (envTermConvAt_cons (envTermConvAt_cons hconv _ _) _ _) _ _)
          hm.2 (hs1 F i w) hmid
        exact eq1.trans (termInv E2 _ _ F i w Cmid _ hE2 hmid (hs2 F i w))
      subst hΦ
      exact (LFPFam (WrapIdx Φ1 hc1)).conv [idx.sub E1.term] [idx.sub E2.term]
        (.cons (argIdxOnly_conv hm.1.2 hconv) .nil)
    · intro k E1 E2 C1 C2 hE1 hE2 hconv ho h1 h2
      simp only [STerm.occurs, Bool.or_eq_false_iff] at ho
      obtain ⟨_, Φ1, _, hc1, _, hs1, ht1⟩ := mkSelf E1 hE1
      obtain ⟨_, Φ2, _, hc2, _, hs2, ht2⟩ := mkSelf E2 hE2
      rw [tyRel_unique h1 ht1, tyRel_unique h2 ht2]
      have hΦ : Φ1 = Φ2 := by
        funext F i w
        obtain ⟨Cmid, hmid⟩ := ihb.1 _ (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE2 ((selfFam I body).sub E1.term) 1 F) i) w)
        have eq1 := ihb.2.2.1 (k + 3) _ _ _ Cmid
          (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE1 _ 1 F) i) w)
          (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE2 _ 1 F) i) w)
          (envTermConvAt_cons (envTermConvAt_cons (envTermConvAt_cons hconv _ _) _ _) _ _)
          ho.2 (hs1 F i w) hmid
        exact eq1.trans (termInv E2 _ _ F i w Cmid _ hE2 hmid (hs2 F i w))
      subst hΦ
      rw [sub_ext_not_occurs ho.1.2 hconv.2.1]
    · intro k E1 E2 C1 C2 hE1 hE2 hle h1 h2
      obtain ⟨_, Φ1, _, hc1, _, hs1, ht1⟩ := mkSelf E1 hE1
      obtain ⟨_, Φ2, _, hc2, _, hs2, ht2⟩ := mkSelf E2 hE2
      rw [tyRel_unique h1 ht1, tyRel_unique h2 ht2]
      constructor
      · intro hp
        simp only [isPos, Bool.and_eq_true, Bool.not_eq_true'] at hp
        rw [sub_ext_not_occurs hp.1.2 (fun j hj => (hle.1 j hj).1)]
        apply lfpFam_mono; intro F xs u hu
        cases xs with
        | nil => exact hu
        | cons i rest =>
          cases rest with
          | nil =>
            obtain ⟨Cmid, hmid⟩ := ihb.1 _ (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE2 ((selfFam I body).sub E1.term) 1 F) i) u)
            have hstep1 := (ihb.2.2.2 (k + 3) _ _ _ Cmid
              (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE1 _ 1 F) i) u)
              (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE2 _ 1 F) i) u)
              (envFamLe_cons (envFamLe_cons (envFamLe_cons hle _ _) _ _) _ _)
              (hs1 F i u) hmid).1 hp.2 _ hu.2
            rw [termInv E2 _ _ F i u Cmid _ hE2 hmid (hs2 F i u)] at hstep1
            exact ⟨hu.1, hstep1⟩
          | cons _ _ => exact hu
      · intro hn
        simp only [isNeg, Bool.and_eq_true, Bool.not_eq_true'] at hn
        rw [sub_ext_not_occurs hn.1.2 (fun j hj => (hle.1 j hj).1)]
        apply lfpFam_mono; intro F xs u hu
        cases xs with
        | nil => exact hu
        | cons i rest =>
          cases rest with
          | nil =>
            obtain ⟨Cmid, hmid⟩ := ihb.1 _ (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE2 ((selfFam I body).sub E1.term) 1 F) i) u)
            have heq := termInv E2 _ _ F i u Cmid _ hE2 hmid (hs2 F i u)
            have hu2 := hu.2
            rw [← heq] at hu2
            exact ⟨hu.1, (ihb.2.2.2 (k + 3) _ _ _ Cmid
              (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE1 _ 1 F) i) u)
              (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE2 _ 1 F) i) u)
              (envFamLe_cons (envFamLe_cons (envFamLe_cons hle _ _) _ _) _ _)
              (hs1 F i u) hmid).2 hn.2 _ hu2⟩
          | cons _ _ => exact hu
  | @selfFamApp Δ I idx body _ ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨C, hC⟩ := ih.1 E hE
      exact ⟨C, tyRelStep_exp (selfFam_beta I body idx) hC⟩
    · intro k E1 E2 C1 C2 hE1 hE2 hconv hm h1 h2
      have h1' := tyRelStep_red (selfFam_beta I body idx) h1
      have h2' := tyRelStep_red (selfFam_beta I body idx) h2
      have ho : (STerm.app (selfFam I body) idx).occurs k = false := by
        have hsp : splitApps (.app (selfFam I body) idx) = (selfFam I body, [idx]) := rfl
        unfold isMotiveIdxOnly at hm
        rw [hsp] at hm
        simp only [selfFam, Bool.not_eq_true'] at hm
        exact hm
      simp only [STerm.occurs, occurs_selfFam, Bool.or_eq_false_iff] at ho
      exact ih.2.2.1 k E1 E2 C1 C2 hE1 hE2 hconv (by simp [STerm.occurs, ho]) h1' h2'
    · intro k E1 E2 C1 C2 hE1 hE2 hconv ho h1 h2
      have h1' := tyRelStep_red (selfFam_beta I body idx) h1
      have h2' := tyRelStep_red (selfFam_beta I body idx) h2
      simp only [STerm.occurs, occurs_selfFam, Bool.or_eq_false_iff] at ho
      exact ih.2.2.1 k E1 E2 C1 C2 hE1 hE2 hconv (by simp [STerm.occurs, ho]) h1' h2'
    · intro k E1 E2 C1 C2 hE1 hE2 hle h1 h2
      have h1' := tyRelStep_red (selfFam_beta I body idx) h1
      have h2' := tyRelStep_red (selfFam_beta I body idx) h2
      constructor
      · intro hp
        simp only [isPos, selfFam, STerm.occurs, Bool.and_eq_true, Bool.not_eq_true'] at hp
        have ho : (selfFam I body).occurs k = false := hp.1
        rw [occurs_selfFam, Bool.or_eq_false_iff] at ho
        have hp' : isPos k (.selfIdx I idx body) = true := by
          simp [isPos, ho.1, hp.2, (occurs_not_isPos_isNeg ho.2).1]
        exact (ih.2.2.2 k E1 E2 C1 C2 hE1 hE2 hle h1' h2').1 hp'
      · intro hn
        simp only [isNeg, selfFam, STerm.occurs, Bool.and_eq_true, Bool.not_eq_true'] at hn
        have ho : (selfFam I body).occurs k = false := hn.1
        rw [occurs_selfFam, Bool.or_eq_false_iff] at ho
        have hn' : isNeg k (.selfIdx I idx body) = true := by
          simp [isNeg, ho.1, hn.2, (occurs_not_isPos_isNeg ho.2).2]
        exact (ih.2.2.2 k E1 E2 C1 C2 hE1 hE2 hle h1' h2').2 hn'
  | @constLamApp Δ T a _ hTc ih =>
    have hstep : Step (.app (.lam T) a) T := step_beta_closed hTc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨C, hC⟩ := ih.1 E hE
      exact ⟨C, tyRelStep_exp hstep hC⟩
    · intro k E1 E2 C1 C2 hE1 hE2 hconv _ h1 h2
      exact ih.2.2.1 k E1 E2 C1 C2 hE1 hE2 hconv (closedBool_not_occurs hTc (Nat.zero_le k))
        (tyRelStep_red hstep h1) (tyRelStep_red hstep h2)
    · intro k E1 E2 C1 C2 hE1 hE2 hconv _ h1 h2
      exact ih.2.2.1 k E1 E2 C1 C2 hE1 hE2 hconv (closedBool_not_occurs hTc (Nat.zero_le k))
        (tyRelStep_red hstep h1) (tyRelStep_red hstep h2)
    · intro k E1 E2 C1 C2 hE1 hE2 hle h1 h2
      have hpn := occurs_not_isPos_isNeg (closedBool_not_occurs hTc (Nat.zero_le k))
      have hres := ih.2.2.2 k E1 E2 C1 C2 hE1 hE2 hle (tyRelStep_red hstep h1) (tyRelStep_red hstep h2)
      exact ⟨fun _ => hres.1 hpn.1, fun _ => hres.2 hpn.2⟩

theorem tyWF_sound {ℓ : Nat} {Δ : List (Option Nat)} {T : STerm}
    (hwf : TyWF ℓ Δ T) (E : SemEnv) (hE : EnvMatches Δ E) :
    ∃ C, TyRel ℓ E T C :=
  (tyWF_ind_props hwf).1 E hE

-- General Renaming & Kripke Substitution Lemmas for TyWF.
def EnvRen (r : Nat → Nat) (E1 E2 : SemEnv) : Prop :=
  ∀ i, E2.term (r i) = E1.term i ∧ E2.fam (r i) = E1.fam i

theorem envRen_id (E : SemEnv) : EnvRen id E E := fun _ => ⟨rfl, rfl⟩

theorem envRen_comp {r1 r2 : Nat → Nat} {E1 E2 E3 : SemEnv}
    (h1 : EnvRen r1 E1 E2) (h2 : EnvRen r2 E2 E3) : EnvRen (r2 ∘ r1) E1 E3 :=
  fun i => ⟨(h2 (r1 i)).1.trans (h1 i).1, (h2 (r1 i)).2.trans (h1 i).2⟩

theorem envRen_up {r : Nat → Nat} {E1 E2 : SemEnv} (h : EnvRen r E1 E2)
    (t : STerm) (f : Option SemFam) : EnvRen (Ren.up r) (E1.cons t f) (E2.cons t f) := by
  intro i; cases i with
  | zero => exact ⟨rfl, rfl⟩
  | succ j => exact h j

theorem envRen_succ (E : SemEnv) (t : STerm) (f : Option SemFam) :
    EnvRen Nat.succ E (E.cons t f) :=
  fun _ => ⟨rfl, rfl⟩

theorem tyWF_ren {ℓ : Nat} {Δ : List (Option Nat)} {T : STerm} (hwf : TyWF ℓ Δ T)
    {r : Nat → Nat} {E1 E2 : SemEnv} {C : Cand}
    (hr : EnvRen r E1 E2) (h1 : TyRel ℓ E1 T C) (hE1 : EnvMatches Δ E1) :
    TyRel ℓ E2 (T.ren r) C := by
  induction hwf generalizing r E1 E2 C with
  | @univ Δ k hk =>
    rw [tyRel_unique h1 (.univ k hk)]; exact .univ k hk
  | @varFam Δ i n args hi _ =>
    obtain ⟨F, hF⟩ := (hE1 i).1 n hi
    rw [tyRel_unique h1 (.varFam rfl hF), apps_ren]
    have hF2 : E2.fam (r i) = some F := by rw [(hr i).2]; exact hF
    have hmap : (args.map (STerm.ren r)).map (STerm.sub E2.term) = args.map (STerm.sub E1.term) := by
      rw [List.map_map]; apply List.map_congr_left; intro a _
      simp only [Function.comp, sub_ren]
      congr 1; funext j; exact (hr j).1
    rw [← hmap]; exact .varFam rfl hF2
  | @pi Δ A B hA hB ihA ihB =>
    obtain ⟨CA, hCA⟩ := tyWF_sound hA E1 hE1
    cases ha : A.tyArity with
    | none =>
      have hB1 : ∀ x, ∃ CB, TyRel ℓ (E1.cons x none) B CB := fun x =>
        tyWF_sound hB (E1.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE1 x)
      rw [tyRel_unique h1 (.piVal ha hCA (fun x _ => Classical.choose_spec (hB1 x)))]
      exact .piVal (by rw [tyArity_ren, ha]) (ihA hr hCA hE1)
        (fun x _ => ihB (envRen_up hr x none) (Classical.choose_spec (hB1 x))
          (by rw [ha] at *; exact envMatches_cons_none hE1 x))
    | some ar =>
      have hB1 : ∀ x F, ∃ CB, TyRel ℓ (E1.cons x (some F)) B CB := fun x F =>
        tyWF_sound hB (E1.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
      rw [tyRel_unique h1 (.piFam (by simp [ha]) hCA (fun x _ F => Classical.choose_spec (hB1 x F)))]
      exact .piFam (by rw [tyArity_ren]; simp [ha]) (ihA hr hCA hE1)
        (fun x _ F => ihB (envRen_up hr x (some F)) (Classical.choose_spec (hB1 x F))
          (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F))
  | @self0 Δ body hpos hm0 hb ihb =>
    cases h1 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | self0 hm hc hs =>
      have hsub : ((STerm.self (body.ren (Ren.up2 r))).sub E2.term) =
          (STerm.self body).sub E1.term := by
        change ((STerm.self body).ren r).sub E2.term = _
        rw [sub_ren]; congr 1; funext j; exact (hr j).1
      apply TyRelStep.self0 hm hc
      intro X w
      rw [hsub]
      exact ihb (envRen_up (envRen_up hr _ _) _ _) (hs X w)
        (envMatches_cons_none (envMatches_cons_some hE1 _ 0 (SemFam.const X)) w)
  | @selfIdx Δ I idx body hI hpos hm0 hm1 hb ihI ihb =>
    cases h1 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | selfIdx hm hc hI1 hs =>
      have hidx : (idx.ren r).sub E2.term = idx.sub E1.term := by
        rw [sub_ren]; congr 1; funext j; exact (hr j).1
      have hsf : (selfFam (I.ren r) (body.ren (Ren.up3 r))).sub E2.term = (selfFam I body).sub E1.term := by
        rw [← selfFam_ren, sub_ren]; congr 1; funext j; exact (hr j).1
      rw [← hidx]
      apply TyRelStep.selfIdx hm hc (ihI hr hI1 hE1)
      intro F i w
      rw [hsf]
      exact ihb (envRen_up (envRen_up (envRen_up hr _ _) _ _) _ _) (hs F i w)
        (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE1 _ 1 F) i) w)
  | @selfFamApp Δ I idx body _ ih =>
    simp only [STerm.ren, selfFam_ren]
    exact tyRelStep_exp (selfFam_beta (I.ren r) (body.ren (Ren.up3 r)) (idx.ren r))
      (ih hr (tyRelStep_red (selfFam_beta I body idx) h1) hE1)
  | @constLamApp Δ T a _ hTc ih =>
    have hstep : Step (.app (.lam T) a) T := step_beta_closed hTc
    have hstep2 : Step (.app (.lam T) (a.ren r)) T := step_beta_closed hTc
    have hTren : T.ren (Ren.up r) = T := closed_ren hTc _
    have hTren0 : T.ren r = T := closed_ren hTc _
    simp only [STerm.ren, hTren]
    exact tyRelStep_exp hstep2 (hTren0 ▸ ih hr (tyRelStep_red hstep h1) hE1)

theorem tyWF_agree_below {ℓ : Nat} {Δ : List (Option Nat)} {T : STerm} (hwf : TyWF ℓ Δ T)
    (hc : T.closedBool Δ.length = true) {E1 E2 : SemEnv} {C : Cand}
    (hag : ∀ i, i < Δ.length → E1.term i = E2.term i ∧ E1.fam i = E2.fam i)
    (h1 : TyRel ℓ E1 T C) (hE1 : EnvMatches Δ E1) : TyRel ℓ E2 T C := by
  induction hwf generalizing E1 E2 C with
  | @univ Δ k hk =>
    rw [tyRel_unique h1 (.univ k hk)]; exact .univ k hk
  | @varFam Δ i n args hi _ =>
    obtain ⟨F, hF⟩ := (hE1 i).1 n hi
    have hilt : i < Δ.length := (List.getElem?_eq_some_iff.mp hi).1
    have hF2 : E2.fam i = some F := by rw [← (hag i hilt).2]; exact hF
    rw [tyRel_unique h1 (.varFam rfl hF)]
    have hargs_cb : ∀ f ys, (apps f ys).closedBool Δ.length = true →
        ys.all (STerm.closedBool Δ.length) = true := by
      intro f ys hys
      induction ys generalizing f with
      | nil => rfl
      | cons a as ih =>
        have has := ih (.app f a) hys
        have hstep : ∀ g zs, (apps g zs).closedBool Δ.length = true → g.closedBool Δ.length = true := by
          intro g zs
          induction zs generalizing g with
          | nil => intro x; exact x
          | cons z zs ihz =>
            intro hz
            have h1 := ihz (.app g z) hz
            simp only [STerm.closedBool, Bool.and_eq_true] at h1
            exact h1.1
        have hfa := hstep (.app f a) as hys
        simp only [STerm.closedBool, Bool.and_eq_true] at hfa
        simp [List.all_cons, hfa.2, has]
    have hmap : args.map (STerm.sub E1.term) = args.map (STerm.sub E2.term) := by
      have hall := hargs_cb (.var i) args hc
      have aux : ∀ xs : List STerm, xs.all (STerm.closedBool Δ.length) = true →
          xs.map (STerm.sub E1.term) = xs.map (STerm.sub E2.term) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hxs
          simp [List.map_cons, sub_ext_closedBool hxs.1 (fun j hj => (hag j hj).1), ih hxs.2]
      exact aux args hall
    rw [hmap]; exact .varFam rfl hF2
  | @pi Δ A B hA hB ihA ihB =>
    simp only [STerm.closedBool, Bool.and_eq_true] at hc
    obtain ⟨CA, hCA⟩ := tyWF_sound hA E1 hE1
    cases ha : A.tyArity with
    | none =>
      have hB1 : ∀ x, ∃ CB, TyRel ℓ (E1.cons x none) B CB := fun x =>
        tyWF_sound hB (E1.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE1 x)
      rw [tyRel_unique h1 (.piVal ha hCA (fun x _ => Classical.choose_spec (hB1 x)))]
      refine .piVal ha (ihA hc.1 hag hCA hE1) (fun x _ => ihB hc.2 (fun i hi => ?_)
        (Classical.choose_spec (hB1 x)) (by rw [ha] at *; exact envMatches_cons_none hE1 x))
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ j => exact hag j (Nat.lt_of_succ_lt_succ hi)
    | some ar =>
      have hB1 : ∀ x F, ∃ CB, TyRel ℓ (E1.cons x (some F)) B CB := fun x F =>
        tyWF_sound hB (E1.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
      rw [tyRel_unique h1 (.piFam (by simp [ha]) hCA (fun x _ F => Classical.choose_spec (hB1 x F)))]
      refine .piFam (by simp [ha]) (ihA hc.1 hag hCA hE1) (fun x _ F => ihB hc.2 (fun i hi => ?_)
        (Classical.choose_spec (hB1 x F)) (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F))
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ j => exact hag j (Nat.lt_of_succ_lt_succ hi)
  | @self0 Δ body hpos hm0 hb ihb =>
    cases h1 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | self0 hm hcv hs =>
      have hsub : (STerm.self body).sub E1.term = (STerm.self body).sub E2.term :=
        sub_ext_closedBool hc (fun j hj => (hag j hj).1)
      apply TyRelStep.self0 hm hcv
      intro X w
      rw [← hsub]
      refine ihb hc (fun i hi => ?_) (hs X w)
        (envMatches_cons_none (envMatches_cons_some hE1 _ 0 (SemFam.const X)) w)
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ j => cases j with
        | zero => exact ⟨rfl, rfl⟩
        | succ m => exact hag m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
  | @selfIdx Δ I idx body hI hpos hm0 hm1 hb ihI ihb =>
    simp only [STerm.closedBool, Bool.and_eq_true] at hc
    cases h1 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | selfIdx hm hcv hI1 hs =>
      have hidx : idx.sub E1.term = idx.sub E2.term :=
        sub_ext_closedBool hc.1.2 (fun j hj => (hag j hj).1)
      have hsf : (selfFam I body).sub E1.term = (selfFam I body).sub E2.term := by
        rw [selfFam_sub, selfFam_sub, sub_ext_closedBool hc.1.1 (fun j hj => (hag j hj).1)]
        congr 1
        apply sub_ext_closedBool hc.2
        intro j hj; cases j with
        | zero => rfl
        | succ m => cases m with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ n =>
              simp [Subst.up3, Subst.up,
                (hag n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))).1]
      rw [hidx]
      apply TyRelStep.selfIdx hm hcv (ihI hc.1.1 hag hI1 hE1)
      intro F i w
      rw [← hsf]
      refine ihb hc.2 (fun j hj => ?_) (hs F i w)
        (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE1 _ 1 F) i) w)
      cases j with
      | zero => exact ⟨rfl, rfl⟩
      | succ m => cases m with
        | zero => exact ⟨rfl, rfl⟩
        | succ k => cases k with
          | zero => exact ⟨rfl, rfl⟩
          | succ n => exact hag n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  | @selfFamApp Δ I idx body _ ih =>
    simp only [STerm.closedBool, selfFam, Bool.and_eq_true] at hc
    have hcb : (STerm.selfIdx I idx body).closedBool Δ.length = true := by
      have aux_ren : ∀ (t : STerm) (r : Nat → Nat) (d1 d2 : Nat),
          (t.ren r).closedBool d2 = true → (∀ j, r j < d2 → j < d1) → t.closedBool d1 = true := by
        intro t
        induction t with
        | var j =>
          intro r d1 d2 h hr
          simp only [STerm.ren, STerm.closedBool, decide_eq_true_eq] at h ⊢
          exact hr j h
        | univ _ => intro _ _ _ _ _; rfl
        | pi A B ihA ihB =>
          intro r d1 d2 h hr
          simp only [STerm.ren, STerm.closedBool, Bool.and_eq_true] at h ⊢
          exact ⟨ihA r d1 d2 h.1 hr, ihB (Ren.up r) (d1 + 1) (d2 + 1) h.2 (fun j hj => by
            cases j with
            | zero => exact Nat.zero_lt_succ _
            | succ m => exact Nat.succ_lt_succ (hr m (Nat.lt_of_succ_lt_succ hj)))⟩
        | self b ih =>
          intro r d1 d2 h hr
          exact ih (Ren.up2 r) (d1 + 2) (d2 + 2) h (fun j hj => by
            cases j with
            | zero => exact Nat.zero_lt_succ _
            | succ m => cases m with
              | zero => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
              | succ n => exact Nat.succ_lt_succ (Nat.succ_lt_succ (hr n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
        | selfIdx I0 i0 b0 ihI ihi ihb =>
          intro r d1 d2 h hr
          simp only [STerm.ren, STerm.closedBool, Bool.and_eq_true] at h ⊢
          exact ⟨⟨ihI r d1 d2 h.1.1 hr, ihi r d1 d2 h.1.2 hr⟩, ihb (Ren.up3 r) (d1 + 3) (d2 + 3) h.2 (fun j hj => by
            cases j with
            | zero => exact Nat.zero_lt_succ _
            | succ m => cases m with
              | zero => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
              | succ n => cases n with
                | zero => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                | succ p => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (hr p (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))))⟩
        | lam b ih =>
          intro r d1 d2 h hr
          exact ih (Ren.up r) (d1 + 1) (d2 + 1) h (fun j hj => by
            cases j with
            | zero => exact Nat.zero_lt_succ _
            | succ m => exact Nat.succ_lt_succ (hr m (Nat.lt_of_succ_lt_succ hj)))
        | app f a ihf iha =>
          intro r d1 d2 h hr
          simp only [STerm.ren, STerm.closedBool, Bool.and_eq_true] at h ⊢
          exact ⟨ihf r d1 d2 h.1 hr, iha r d1 d2 h.2 hr⟩
        | selfIn t ih => intro r d1 d2 h hr; exact ih r d1 d2 h hr
        | selfOut t ih => intro r d1 d2 h hr; exact ih r d1 d2 h hr
      have hIc : I.closedBool Δ.length = true :=
        aux_ren I Nat.succ Δ.length (Δ.length + 1) hc.1.1.1 (fun _ hj => Nat.lt_of_succ_lt_succ hj)
      have hbc : body.closedBool (Δ.length + 3) = true :=
        aux_ren body (Ren.up3 Nat.succ) (Δ.length + 3) (Δ.length + 1 + 3) hc.1.2 (fun j hj => by
          cases j with
          | zero => omega
          | succ m => cases m with
            | zero => omega
            | succ n => cases n with
              | zero => omega
              | succ p =>
                simp only [Ren.up3, Ren.up] at hj
                omega)
      simp [STerm.closedBool, hIc, hc.2, hbc]
    exact tyRelStep_exp (selfFam_beta I body idx) (ih hcb hag (tyRelStep_red (selfFam_beta I body idx) h1) hE1)
  | @constLamApp Δ T a _ hTc ih =>
    have hstep : Step (.app (.lam T) a) T := step_beta_closed hTc
    exact tyRelStep_exp hstep (ih (closedBool_mono (Nat.zero_le _) hTc) hag (tyRelStep_red hstep h1) hE1)

theorem tyWF_closed_any_env {ℓ : Nat} {T : STerm} (hwf : TyWF ℓ [] T) (hc : T.closedBool 0 = true)
    {C : Cand} (h : TyRel ℓ SemEnv.empty T C) (E : SemEnv) : TyRel ℓ E T C :=
  tyWF_agree_below hwf hc (fun _ hi => absurd hi (Nat.not_lt_zero _)) h (envMatches_nil SemEnv.empty)

-- Kripke Semantic Substitution Agreement for TyWF.
def KripkeSub (ℓ : Nat) (Δ : List (Option Nat)) (τ : Nat → STerm) (E1 E2 : SemEnv) : Prop :=
  (∀ i, (τ i).tyArity = none) ∧
  (∀ i, (τ i).sub E2.term = E1.term i) ∧
  (∀ i n F, Δ[i]? = some (some n) → E1.fam i = some F →
    ∀ (r : Nat → Nat) (E2' : SemEnv) (args : List STerm),
      EnvRen r E2 E2' → args.length = n →
      TyRel ℓ E2' (apps ((τ i).ren r) args) (F.fn (args.map (STerm.sub E2'.term))))

theorem kripkeSub_up {ℓ : Nat} {Δ : List (Option Nat)} {τ : Nat → STerm} {E1 E2 : SemEnv}
    (h : KripkeSub ℓ Δ τ E1 E2) (a : Option Nat) (t : STerm) (f : Option SemFam) :
    KripkeSub ℓ (a :: Δ) (Subst.up τ) (E1.cons t f) (E2.cons t f) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i n F hΔ hfam r E2' args hr hlen => ?_⟩
  · cases i with
    | zero => rfl
    | succ j => rw [Subst.up, tyArity_ren]; exact h.1 j
  · cases i with
    | zero => rfl
    | succ j => simp only [Subst.up, sub_ren]; exact h.2.1 j
  · cases i with
    | zero =>
      simp only [Subst.up, STerm.ren]
      have hF' : E2'.fam (r 0) = some F := by rw [(hr 0).2]; exact hfam
      exact .varFam rfl hF'
    | succ j =>
      simp only [Subst.up, ren_comp]
      exact h.2.2 j n F hΔ hfam (r ∘ Nat.succ) E2' args (envRen_comp (envRen_succ E2 t f) hr) hlen

theorem tyWF_sub {ℓ : Nat} {Δ : List (Option Nat)} {T : STerm} (hwf : TyWF ℓ Δ T)
    {τ : Nat → STerm} {E1 E2 : SemEnv} {C : Cand}
    (hsub : KripkeSub ℓ Δ τ E1 E2) (h1 : TyRel ℓ E1 T C) (hE1 : EnvMatches Δ E1) :
    TyRel ℓ E2 (T.sub τ) C := by
  induction hwf generalizing τ E1 E2 C with
  | @univ Δ k hk =>
    rw [tyRel_unique h1 (.univ k hk)]; exact .univ k hk
  | @varFam Δ i n args hi hlen =>
    obtain ⟨F, hF⟩ := (hE1 i).1 n hi
    rw [tyRel_unique h1 (.varFam rfl hF), apps_sub]
    have hmap : (args.map (STerm.sub τ)).map (STerm.sub E2.term) = args.map (STerm.sub E1.term) := by
      rw [List.map_map]; apply List.map_congr_left; intro a _
      simp only [Function.comp, sub_sub]; congr 1; funext j; exact hsub.2.1 j
    rw [← hmap]
    have hmain := hsub.2.2 i n F hi hF id E2 (args.map (STerm.sub τ)) (envRen_id E2) (by simp [hlen])
    rw [ren_id] at hmain
    exact hmain
  | @pi Δ A B hA hB ihA ihB =>
    obtain ⟨CA, hCA⟩ := tyWF_sound hA E1 hE1
    have htyA : (A.sub τ).tyArity = A.tyArity := tyArity_sub τ hsub.1 A
    cases ha : A.tyArity with
    | none =>
      have hB1 : ∀ x, ∃ CB, TyRel ℓ (E1.cons x none) B CB := fun x =>
        tyWF_sound hB (E1.cons x none) (by rw [ha] at *; exact envMatches_cons_none hE1 x)
      rw [tyRel_unique h1 (.piVal ha hCA (fun x _ => Classical.choose_spec (hB1 x)))]
      exact .piVal (by rw [htyA, ha]) (ihA hsub hCA hE1)
        (fun x _ => ihB (kripkeSub_up hsub A.tyArity x none) (Classical.choose_spec (hB1 x))
          (by rw [ha] at *; exact envMatches_cons_none hE1 x))
    | some ar =>
      have hB1 : ∀ x F, ∃ CB, TyRel ℓ (E1.cons x (some F)) B CB := fun x F =>
        tyWF_sound hB (E1.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F)
      rw [tyRel_unique h1 (.piFam (by simp [ha]) hCA (fun x _ F => Classical.choose_spec (hB1 x F)))]
      exact .piFam (by rw [htyA]; simp [ha]) (ihA hsub hCA hE1)
        (fun x _ F => ihB (kripkeSub_up hsub A.tyArity x (some F)) (Classical.choose_spec (hB1 x F))
          (by rw [ha] at *; exact envMatches_cons_some hE1 x ar F))
  | @self0 Δ body hpos hm0 hb ihb =>
    cases h1 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | self0 hm hc hs =>
      have hterm : ((STerm.self (body.sub (Subst.up2 τ))).sub E2.term) =
          (STerm.self body).sub E1.term := by
        change ((STerm.self body).sub τ).sub E2.term = _
        rw [sub_sub]; congr 1; funext j; exact hsub.2.1 j
      apply TyRelStep.self0 hm hc
      intro X w
      rw [hterm]
      exact ihb (kripkeSub_up (kripkeSub_up hsub (some 0) _ (some (SemFam.const X))) none w none)
        (hs X w) (envMatches_cons_none (envMatches_cons_some hE1 _ 0 (SemFam.const X)) w)
  | @selfIdx Δ I idx body hI hpos hm0 hm1 hb ihI ihb =>
    cases h1 with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | selfIdx hm hc hI1 hs =>
      have hidx : (idx.sub τ).sub E2.term = idx.sub E1.term := by
        rw [sub_sub]; congr 1; funext j; exact hsub.2.1 j
      have hsf : (selfFam (I.sub τ) (body.sub (Subst.up3 τ))).sub E2.term = (selfFam I body).sub E1.term := by
        rw [← selfFam_sub, sub_sub]; congr 1; funext j; exact hsub.2.1 j
      rw [← hidx]
      apply TyRelStep.selfIdx hm hc (ihI hsub hI1 hE1)
      intro F i w
      rw [hsf]
      exact ihb (kripkeSub_up (kripkeSub_up (kripkeSub_up hsub (some 1) _ (some F)) none i none) none w none)
        (hs F i w) (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE1 _ 1 F) i) w)
  | @selfFamApp Δ I idx body _ ih =>
    simp only [STerm.sub, selfFam_sub]
    exact tyRelStep_exp (selfFam_beta (I.sub τ) (body.sub (Subst.up3 τ)) (idx.sub τ))
      (ih hsub (tyRelStep_red (selfFam_beta I body idx) h1) hE1)
  | @constLamApp Δ T a _ hTc ih =>
    have hstep : Step (.app (.lam T) a) T := step_beta_closed hTc
    have hstep2 : Step (.app (.lam T) (a.sub τ)) T := step_beta_closed hTc
    have hTsub : T.sub (Subst.up τ) = T := closed_sub hTc _
    have hTsub0 : T.sub τ = T := closed_sub hTc _
    simp only [STerm.sub, hTsub]
    exact tyRelStep_exp hstep2 (hTsub0 ▸ ih hsub (tyRelStep_red hstep h1) hE1)

-- Concrete KripkeSub instances.
theorem kripkeSub_inst1_val {ℓ : Nat} {Δ : List (Option Nat)} {E : SemEnv} {a : STerm}
    (ha : a.tyArity = none) :
    KripkeSub ℓ (none :: Δ) (fun | 0 => a | i + 1 => .var i) (E.cons (a.sub E.term) none) E := by
  refine ⟨fun i => by cases i with | zero => exact ha | succ _ => rfl,
          fun i => by cases i <;> rfl,
          fun i n F hΔ hfam r E2' args hr _ => ?_⟩
  cases i with
  | zero => simp at hΔ
  | succ j =>
    have hF' : E2'.fam (r j) = some F := by rw [(hr j).2]; exact hfam
    exact .varFam rfl hF'

theorem kripkeSub_inst1_famVar {ℓ : Nat} {Δ : List (Option Nat)} {E : SemEnv} {j ar : Nat} {F : SemFam}
    (hF : E.fam j = some F) :
    KripkeSub ℓ (some ar :: Δ) (fun | 0 => .var j | i + 1 => .var i) (E.cons (E.term j) (some F)) E := by
  refine ⟨fun i => by cases i <;> rfl,
          fun i => by cases i <;> rfl,
          fun i n G hΔ hfam r E2' args hr _ => ?_⟩
  cases i with
  | zero =>
    simp only [SemEnv.cons] at hfam
    injection hfam with e; subst e
    have hF' : E2'.fam (r j) = some F := by rw [(hr j).2]; exact hF
    exact .varFam rfl hF'
  | succ k =>
    have hG' : E2'.fam (r k) = some G := by rw [(hr k).2]; exact hfam
    exact .varFam rfl hG'

theorem kripkeSub_inst1_fam0 {ℓ : Nat} {Δ : List (Option Nat)} {E : SemEnv} {T : STerm} {CT : Cand}
    (hTa : T.tyArity = none) (hTc : T.closedBool 0 = true)
    (hTrel : ∀ E2', TyRel ℓ E2' T CT) :
    KripkeSub ℓ (some 0 :: Δ) (fun | 0 => T | i + 1 => .var i)
      (E.cons T (some (SemFam.const CT))) E := by
  refine ⟨fun i => by cases i with | zero => exact hTa | succ _ => rfl,
          fun i => by cases i with | zero => exact closed_sub hTc E.term | succ _ => rfl,
          fun i n G hΔ hfam r E2' args hr hlen => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero] at hΔ
    injection hΔ with e1; injection e1 with hn; subst hn
    simp only [SemEnv.cons] at hfam
    injection hfam with eG; subst eG
    cases args with
    | nil => rw [closed_ren hTc r]; exact hTrel E2'
    | cons _ _ => simp at hlen
  | succ k =>
    have hG' : E2'.fam (r k) = some G := by rw [(hr k).2]; exact hfam
    exact .varFam rfl hG'

theorem kripkeSub_inst1_constFam {ℓ : Nat} {Δ : List (Option Nat)} {E : SemEnv} {T : STerm} {CT : Cand}
    (hTc : T.closedBool 0 = true)
    (hTrel : ∀ E2', TyRel ℓ E2' T CT) :
    KripkeSub ℓ (some 1 :: Δ) (fun | 0 => .lam T | i + 1 => .var i)
      (E.cons (.lam T) (some (SemFam.const CT))) E := by
  have hlamc : (STerm.lam T).closedBool 0 = true := by
    show T.closedBool 1 = true; exact closedBool_mono (Nat.zero_le 1) hTc
  refine ⟨fun i => by cases i <;> rfl,
          fun i => by cases i with | zero => exact closed_sub hlamc E.term | succ _ => rfl,
          fun i n G hΔ hfam r E2' args hr hlen => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero] at hΔ
    injection hΔ with e1; injection e1 with hn; subst hn
    simp only [SemEnv.cons] at hfam
    injection hfam with eG; subst eG
    cases args with
    | nil => simp at hlen
    | cons x rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        rw [closed_ren hlamc r]
        simp only [apps, SemFam.const]
        have hstep : Step (.app (.lam T) x) T := step_beta_closed hTc
        exact tyRelStep_exp hstep (hTrel E2')
  | succ k =>
    have hG' : E2'.fam (r k) = some G := by rw [(hr k).2]; exact hfam
    exact .varFam rfl hG'

theorem kripkeSub_inst2_self0 {ℓ : Nat} {Δ : List (Option Nat)} {E : SemEnv} {body u : STerm} {Fix : Cand}
    (hu : u.tyArity = none)
    (hwf : TyWF ℓ Δ (.self body))
    (hE : EnvMatches Δ E)
    (hFix : TyRel ℓ E (.self body) Fix) :
    KripkeSub ℓ (none :: some 0 :: Δ)
      (fun | 0 => u | 1 => .self body | i + 2 => .var i)
      ((E.cons ((STerm.self body).sub E.term) (some (SemFam.const Fix))).cons (u.sub E.term) none) E := by
  refine ⟨fun i => by cases i with | zero => exact hu | succ j => cases j <;> rfl,
          fun i => by cases i with | zero => rfl | succ j => cases j <;> rfl,
          fun i n G hΔ hfam r E2' args hr hlen => ?_⟩
  cases i with
  | zero => simp at hΔ
  | succ j =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hΔ
      injection hΔ with e1; injection e1 with hn; subst hn
      cases args with
      | nil =>
        simp only [SemEnv.cons] at hfam
        injection hfam with eG; subst eG
        exact tyWF_ren hwf hr hFix hE
      | cons _ _ => simp at hlen
    | succ k =>
      have hG' : E2'.fam (r k) = some G := by rw [(hr k).2]; exact hfam
      exact .varFam rfl hG'

theorem kripkeSub_inst3_selfIdx {ℓ : Nat} {Δ : List (Option Nat)} {E : SemEnv}
    {I idx body u : STerm} {CI : Cand} {Φ : SemFam → STerm → STerm → Cand}
    (hu : u.tyArity = none) (hidx : idx.tyArity = none)
    (hIwf : TyWF ℓ Δ I) (_hpos : isPos 2 body = true)
    (_hm0 : isMotiveIdxOnly 0 body = true) (_hm1 : isMotiveIdxOnly 1 body = true)
    (hb : TyWF ℓ (none :: none :: some 1 :: Δ) body)
    (hE : EnvMatches Δ E)
    (hmono : ∀ F1 F2, SemFam.le F1 F2 → ∀ i w, Cand.le (Φ F1 i w) (Φ F2 i w))
    (hconv : ∀ F i i' w w', Conv i i' → Conv w w' → Φ F i w = Φ F i' w')
    (hCI : TyRel ℓ E I CI)
    (hbody : ∀ F i w, TyRel ℓ (((E.cons ((selfFam I body).sub E.term) (some F)).cons i none).cons w none) body (Φ F i w)) :
    KripkeSub ℓ (none :: none :: some 1 :: Δ)
      (fun | 0 => u | 1 => idx | 2 => selfFam I body | i + 3 => .var i)
      (((E.cons ((selfFam I body).sub E.term) (some (LFPFam (WrapIdx Φ hconv)))).cons (idx.sub E.term) none).cons (u.sub E.term) none) E := by
  refine ⟨fun i => by
            cases i with
            | zero => exact hu
            | succ j => cases j with | zero => exact hidx | succ k => cases k <;> rfl,
          fun i => by
            cases i with
            | zero => rfl
            | succ j => cases j with | zero => rfl | succ k => cases k <;> rfl,
          fun i n G hΔ hfam r E2' args hr hlen => ?_⟩
  cases i with
  | zero => simp at hΔ
  | succ j =>
    cases j with
    | zero => simp at hΔ
    | succ k =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hΔ
        injection hΔ with e1; injection e1 with hn; subst hn
        cases args with
        | nil => simp at hlen
        | cons z rest =>
          cases rest with
          | cons _ _ => simp at hlen
          | nil =>
            simp only [SemEnv.cons] at hfam
            injection hfam with eG; subst eG
            simp only [apps, List.map_cons, List.map_nil]
            have hself : TyRel ℓ E2' (.selfIdx (I.ren r) z (body.ren (Ren.up3 r)))
                ((LFPFam (WrapIdx Φ hconv)).fn [z.sub E2'.term]) := by
              have hI' : TyRel ℓ E2' (I.ren r) CI := tyWF_ren hIwf hr hCI hE
              have hsf_eq : (selfFam (I.ren r) (body.ren (Ren.up3 r))).sub E2'.term = (selfFam I body).sub E.term := by
                rw [← selfFam_ren, sub_ren]; congr 1; funext m; exact (hr m).1
              apply TyRelStep.selfIdx hmono hconv hI'
              intro F i w
              rw [hsf_eq]
              exact tyWF_ren hb (envRen_up (envRen_up (envRen_up hr _ _) _ _) _ _) (hbody F i w)
                (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hE _ 1 F) i) w)
            rw [selfFam_ren]
            exact tyRelStep_exp (selfFam_beta (I.ren r) (body.ren (Ren.up3 r)) z) hself
      | succ m =>
        have hG' : E2'.fam (r m) = some G := by rw [(hr m).2]; exact hfam
        exact .varFam rfl hG'

-- ============================================================================
-- 3B. Syntactic Stratified Positive Self-Type System & Soundness / SN / Consistency
-- ============================================================================

def ctxKinds (Γ : List STerm) : List (Option Nat) := Γ.map STerm.tyArity

inductive CtxSat : List STerm → SemEnv → Prop
  | nil {E : SemEnv} : CtxSat [] E
  | cons {Γ : List STerm} {E : SemEnv} {ℓ : Nat} {A : STerm} {CA : Cand} :
      CtxSat Γ E.tail →
      TyWF ℓ (ctxKinds Γ) A →
      TyRel ℓ E.tail A CA →
      CA.P (E.term 0) →
      (∀ n, A.tyArity = some n → ∃ F, E.fam 0 = some F) →
      (A.tyArity = none → E.fam 0 = none) →
      CtxSat (A :: Γ) E

theorem ctxSat_envMatches {Γ : List STerm} {E : SemEnv} (h : CtxSat Γ E) :
    EnvMatches (ctxKinds Γ) E := by
  induction h with
  | nil => exact envMatches_nil _
  | @cons Γ E ℓ A CA _ _ _ _ hsome hnone ih =>
    intro i; cases i with
    | zero =>
      simp only [ctxKinds, List.map_cons, List.getElem?_cons_zero]
      exact ⟨fun n hn => hsome n (Option.some.inj hn), fun hn => hnone (Option.some.inj hn)⟩
    | succ j => exact ih j

theorem ctxSat_lookup_ren {Γ : List STerm} {E : SemEnv} (h : CtxSat Γ E) {i : Nat} {A : STerm}
    (hi : Γ[i]? = some A) {r : Nat → Nat} {E' : SemEnv} (hr : EnvRen r E E') :
    ∃ ℓ CA, TyRel ℓ E' (A.ren (fun m => r (m + (i + 1)))) CA ∧ CA.P (E.term i) := by
  induction h generalizing i A r E' with
  | nil => simp at hi
  | @cons Γ E ℓ B CB hsat hwf hrel hterm _ _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at hi
      injection hi with e; subst e
      have hr' : EnvRen (fun m => r (m + 1)) E.tail E' := fun m => hr (m + 1)
      exact ⟨ℓ, CB, tyWF_ren hwf hr' hrel (ctxSat_envMatches hsat), hterm⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      have hr' : EnvRen (fun m => r (m + 1)) E.tail E' := fun m => hr (m + 1)
      exact ih hi hr'

theorem ctxSat_lookup {Γ : List STerm} {E : SemEnv} (h : CtxSat Γ E) {i : Nat} {A : STerm}
    (hi : Γ[i]? = some A) :
    ∃ ℓ CA, TyRel ℓ E (A.ren (· + (i + 1))) CA ∧ CA.P (E.term i) :=
  ctxSat_lookup_ren h hi (envRen_id E)

def SemTyped (Γ : List STerm) (t A : STerm) : Prop :=
  ∀ E : SemEnv, CtxSat Γ E → ∃ ℓ CA, TyRel ℓ E A CA ∧ CA.P (t.sub E.term)

-- Purely Syntactic Stratified Positive Self-Type Typing Judgment (`StratTyped`).
-- Every self-type is guarded by strict positivity (`isPos`), motive-index-only (`isMotiveIdxOnly`),
-- and stratified universe levels (`TyWF ℓ`). Zero negative self-types can ever be formed!
inductive StratTyped : List STerm → STerm → STerm → Prop
  | var {Γ : List STerm} {i : Nat} {A : STerm} :
      Γ[i]? = some A →
      StratTyped Γ (.var i) (A.ren (· + (i + 1)))
  | tyWF {Γ : List STerm} {ℓ : Nat} {T : STerm} :
      TyWF ℓ [] T →
      T.closedBool 0 = true →
      StratTyped Γ T (.univ ℓ)
  | cumul {Γ : List STerm} {A : STerm} {ℓ : Nat} :
      StratTyped Γ A (.univ ℓ) →
      StratTyped Γ A (.univ (ℓ + 1))
  | lam {Γ : List STerm} {ℓ : Nat} {A B b : STerm} :
      TyWF ℓ (ctxKinds Γ) A →
      TyWF ℓ (A.tyArity :: ctxKinds Γ) B →
      StratTyped (A :: Γ) b B →
      StratTyped Γ (.lam b) (.pi A B)
  | appVal {Γ : List STerm} {ℓ : Nat} {A B f a : STerm} :
      A.tyArity = none →
      a.tyArity = none →
      StratTyped Γ f (.pi A B) →
      StratTyped Γ a A →
      TyWF ℓ (none :: ctxKinds Γ) B →
      StratTyped Γ (.app f a) (B.inst1 a)
  | appFamVar {Γ : List STerm} {ℓ ar j : Nat} {A B f : STerm} :
      A.tyArity = some ar →
      StratTyped Γ f (.pi A B) →
      StratTyped Γ (.var j) A →
      (ctxKinds Γ)[j]? = some (some ar) →
      TyWF ℓ (some ar :: ctxKinds Γ) B →
      StratTyped Γ (.app f (.var j)) (B.inst1 (.var j))
  | appFam0 {Γ : List STerm} {k ℓ : Nat} {A B f T : STerm} :
      A.tyArity = some 0 →
      T.tyArity = none →
      T.closedBool 0 = true →
      TyWF k [] T →
      k ≤ ℓ →
      StratTyped Γ f (.pi A B) →
      StratTyped Γ T A →
      TyWF ℓ (some 0 :: ctxKinds Γ) B →
      StratTyped Γ (.app f T) (B.inst1 T)
  | appFamConst {Γ : List STerm} {k ℓ : Nat} {A B f T : STerm} :
      A.tyArity = some 1 →
      T.closedBool 0 = true →
      TyWF k [] T →
      k ≤ ℓ →
      StratTyped Γ f (.pi A B) →
      StratTyped Γ (.lam T) A →
      TyWF ℓ (some 1 :: ctxKinds Γ) B →
      StratTyped Γ (.app f (.lam T)) (B.inst1 (.lam T))
  | appFamDisj {Γ : List STerm} {ℓ : Nat} {A c1 c2 d1 d2 T1 T2 f a : STerm} :
      A.tyArity = some 2 →
      Normal c1 → Normal c2 → c1 ≠ c2 →
      c1.closedBool 0 = true → c2.closedBool 0 = true →
      TyWF ℓ [] T1 → T1.closedBool 0 = true →
      TyWF ℓ [] T2 → T2.closedBool 0 = true →
      T1.tyArity = none →
      StratTyped Γ f (.pi A (.pi (.app (.app (.var 0) c1) d1) (.app (.app (.var 1) c2) d2))) →
      StratTyped Γ a A →
      StratTyped Γ (.app f a) (.pi T1 T2)
  | selfIn0 {Γ : List STerm} {ℓ : Nat} {body t : STerm} :
      t.tyArity = none →
      TyWF ℓ (ctxKinds Γ) (.self body) →
      StratTyped Γ t (body.inst2 (.selfIn t) (.self body)) →
      StratTyped Γ (.selfIn t) (.self body)
  | selfOut0 {Γ : List STerm} {ℓ : Nat} {body t : STerm} :
      t.tyArity = none →
      TyWF ℓ (ctxKinds Γ) (.self body) →
      StratTyped Γ t (.self body) →
      StratTyped Γ (.selfOut t) (body.inst2 t (.self body))
  | selfInIdx {Γ : List STerm} {ℓ : Nat} {I idx body t : STerm} :
      t.tyArity = none →
      idx.tyArity = none →
      TyWF ℓ (ctxKinds Γ) (.selfIdx I idx body) →
      StratTyped Γ t (body.inst3 (.selfIn t) idx (selfFam I body)) →
      StratTyped Γ (.selfIn t) (.selfIdx I idx body)
  | selfOutIdx {Γ : List STerm} {ℓ : Nat} {I idx body t : STerm} :
      t.tyArity = none →
      idx.tyArity = none →
      TyWF ℓ (ctxKinds Γ) (.selfIdx I idx body) →
      StratTyped Γ t (.selfIdx I idx body) →
      StratTyped Γ (.selfOut t) (body.inst3 t idx (selfFam I body))
  | convSteps {Γ : List STerm} {t A B : STerm} :
      StratTyped Γ t A →
      Steps A B →
      StratTyped Γ t B
  | convStepsBack {Γ : List STerm} {t A B : STerm} :
      StratTyped Γ t B →
      Steps A B →
      StratTyped Γ t A
  | convVarFam {Γ : List STerm} {t : STerm} {i n : Nat} {xs ys : List STerm} :
      StratTyped Γ t (apps (.var i) xs) →
      (ctxKinds Γ)[i]? = some (some n) →
      xs.length = n →
      ListConv xs ys →
      StratTyped Γ t (apps (.var i) ys)

-- Fundamental Theorem of Stratified Self-Types (Logical Relations Soundness).
theorem stratified_self_sound {Γ : List STerm} {t A : STerm}
    (ht : StratTyped Γ t A) : SemTyped Γ t A := by
  induction ht with
  | var hi =>
    intro E hsat
    exact ctxSat_lookup hsat hi
  | @tyWF Γ ℓ T hwf hc =>
    intro E _
    obtain ⟨CT, hCT⟩ := tyWF_sound hwf SemEnv.empty (envMatches_nil _)
    refine ⟨ℓ + 1, levelCand ℓ, .univ ℓ (Nat.lt_succ_self ℓ), ?_⟩
    rw [closed_sub hc, levelCand_iff]
    exact ⟨CT, hCT⟩
  | @cumul Γ A ℓ _ ih =>
    intro E hsat
    obtain ⟨m, CU, hU, hA⟩ := ih E hsat
    have hU' : TyRel (ℓ + 1) E (.univ ℓ) (levelCand ℓ) := .univ ℓ (Nat.lt_succ_self ℓ)
    rw [tyRel_unique_any hU hU', levelCand_iff] at hA
    obtain ⟨C, hC⟩ := hA
    refine ⟨ℓ + 2, levelCand (ℓ + 1), .univ (ℓ + 1) (Nat.lt_succ_self (ℓ + 1)), ?_⟩
    rw [levelCand_iff]
    exact ⟨C, tyRel_cumul (Nat.le_succ ℓ) hC⟩
  | @lam Γ ℓ A B b hA hB _ ihb =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨CA, hCA⟩ := tyWF_sound hA E hEm
    cases ha : A.tyArity with
    | none =>
      have hBex : ∀ x, ∃ CB, TyRel ℓ (E.cons x none) B CB := fun x =>
        tyWF_sound hB (E.cons x none) (by rw [ha] at *; exact envMatches_cons_none hEm x)
      refine ⟨ℓ, Cand.piVal CA (fun x => Classical.choose (hBex x)),
        .piVal ha hCA (fun x _ => Classical.choose_spec (hBex x)),
        normal_terminates (normal_lam _), fun x hx => ?_⟩
      have hsat' : CtxSat (A :: Γ) (E.cons x none) :=
        .cons hsat hA hCA hx (fun _ h => by simp [ha] at h) (fun _ => rfl)
      obtain ⟨m, CB', hCB', hbP⟩ := ihb (E.cons x none) hsat'
      rw [tyRel_unique_any hCB' (Classical.choose_spec (hBex x))] at hbP
      have hbeta : Step (.app (.lam (b.sub (Subst.up E.term))) x) (b.sub (E.cons x none).term) := by
        change Step (.app (.lam (b.sub (Subst.up E.term))) x) (b.sub (fun | 0 => x | i + 1 => E.term i))
        rw [← inst1_eq_sub]; exact .beta
      exact (Classical.choose (hBex x)).cr_exp _ _ hbeta hbP
    | some ar =>
      have hBex : ∀ x F, ∃ CB, TyRel ℓ (E.cons x (some F)) B CB := fun x F =>
        tyWF_sound hB (E.cons x (some F)) (by rw [ha] at *; exact envMatches_cons_some hEm x ar F)
      refine ⟨ℓ, Cand.piFam CA (fun x F => Classical.choose (hBex x F)),
        .piFam (by simp [ha]) hCA (fun x _ F => Classical.choose_spec (hBex x F)),
        normal_terminates (normal_lam _), fun x hx F => ?_⟩
      have hsat' : CtxSat (A :: Γ) (E.cons x (some F)) :=
        .cons hsat hA hCA hx (fun _ _ => ⟨F, rfl⟩) (fun h => by simp [ha] at h)
      obtain ⟨m, CB', hCB', hbP⟩ := ihb (E.cons x (some F)) hsat'
      rw [tyRel_unique_any hCB' (Classical.choose_spec (hBex x F))] at hbP
      have hbeta : Step (.app (.lam (b.sub (Subst.up E.term))) x) (b.sub (E.cons x (some F)).term) := by
        change Step (.app (.lam (b.sub (Subst.up E.term))) x) (b.sub (fun | 0 => x | i + 1 => E.term i))
        rw [← inst1_eq_sub]; exact .beta
      exact (Classical.choose (hBex x F)).cr_exp _ _ hbeta hbP
  | @appVal Γ ℓ A B f a hAa ha _ _ hB ihf iha =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨mf, CPi, hPi, hfP⟩ := ihf E hsat
    obtain ⟨ma, CA', hA', haP⟩ := iha E hsat
    cases hPi with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | piFam hsome _ _ => simp [hAa] at hsome
    | piVal _ hA hBrel =>
      rw [tyRel_unique_any hA' hA] at haP
      have hres := hfP.2 (a.sub E.term) haP
      have hB1 := hBrel (a.sub E.term) haP
      obtain ⟨CB2, hB2⟩ := tyWF_sound hB (E.cons (a.sub E.term) none) (envMatches_cons_none hEm _)
      rw [tyRel_unique_any hB1 hB2] at hres
      exact ⟨ℓ, CB2, tyWF_sub hB (kripkeSub_inst1_val ha) hB2 (envMatches_cons_none hEm _), hres⟩
  | @appFamVar Γ ℓ ar j A B f hAa _ _ hj hB ihf iha =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨mf, CPi, hPi, hfP⟩ := ihf E hsat
    obtain ⟨ma, CA', hA', haP⟩ := iha E hsat
    obtain ⟨F, hF⟩ := (hEm j).1 ar hj
    cases hPi with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | piVal hnone _ _ => simp [hAa] at hnone
    | piFam _ hA hBrel =>
      rw [tyRel_unique_any hA' hA] at haP
      have hres := hfP.2 (E.term j) haP F
      have hB1 := hBrel (E.term j) haP F
      obtain ⟨CB2, hB2⟩ := tyWF_sound hB (E.cons (E.term j) (some F)) (envMatches_cons_some hEm _ ar F)
      rw [tyRel_unique_any hB1 hB2] at hres
      exact ⟨ℓ, CB2, tyWF_sub hB (kripkeSub_inst1_famVar hF) hB2 (envMatches_cons_some hEm _ ar F), hres⟩
  | @appFam0 Γ k ℓ A B f T hAa hTa hTc hTwf hkle _ _ hB ihf iha =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨mf, CPi, hPi, hfP⟩ := ihf E hsat
    obtain ⟨ma, CA', hA', haP⟩ := iha E hsat
    obtain ⟨CT, hCT0⟩ := tyWF_sound hTwf SemEnv.empty (envMatches_nil _)
    have hCTall : ∀ E2', TyRel ℓ E2' T CT := fun E2' =>
      tyRel_cumul hkle (tyWF_closed_any_env hTwf hTc hCT0 E2')
    cases hPi with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | piVal hnone _ _ => simp [hAa] at hnone
    | piFam _ hA hBrel =>
      rw [tyRel_unique_any hA' hA, closed_sub hTc] at haP
      have hres := hfP.2 T haP (SemFam.const CT)
      have hB1 := hBrel T haP (SemFam.const CT)
      obtain ⟨CB2, hB2⟩ := tyWF_sound hB (E.cons T (some (SemFam.const CT))) (envMatches_cons_some hEm _ 0 _)
      rw [tyRel_unique_any hB1 hB2] at hres
      refine ⟨ℓ, CB2, tyWF_sub hB (kripkeSub_inst1_fam0 hTa hTc hCTall) hB2 (envMatches_cons_some hEm _ 0 _), ?_⟩
      simpa [STerm.sub, closed_sub hTc] using hres
  | @appFamConst Γ k ℓ A B f T hAa hTc hTwf hkle _ _ hB ihf iha =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨mf, CPi, hPi, hfP⟩ := ihf E hsat
    obtain ⟨ma, CA', hA', haP⟩ := iha E hsat
    obtain ⟨CT, hCT0⟩ := tyWF_sound hTwf SemEnv.empty (envMatches_nil _)
    have hCTall : ∀ E2', TyRel ℓ E2' T CT := fun E2' =>
      tyRel_cumul hkle (tyWF_closed_any_env hTwf hTc hCT0 E2')
    have hlamc : (STerm.lam T).closedBool 0 = true := by
      show T.closedBool 1 = true; exact closedBool_mono (Nat.zero_le 1) hTc
    cases hPi with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | piVal hnone _ _ => simp [hAa] at hnone
    | piFam _ hA hBrel =>
      rw [tyRel_unique_any hA' hA, closed_sub hlamc] at haP
      have hres := hfP.2 (.lam T) haP (SemFam.const CT)
      have hB1 := hBrel (.lam T) haP (SemFam.const CT)
      obtain ⟨CB2, hB2⟩ := tyWF_sound hB (E.cons (.lam T) (some (SemFam.const CT))) (envMatches_cons_some hEm _ 1 _)
      rw [tyRel_unique_any hB1 hB2] at hres
      refine ⟨ℓ, CB2, tyWF_sub hB (kripkeSub_inst1_constFam hTc hCTall) hB2 (envMatches_cons_some hEm _ 1 _), ?_⟩
      have hTs : T.sub (Subst.up E.term) = T := closed_sub hTc _
      simpa [STerm.sub, hTs] using hres
  | @appFamDisj Γ ℓ A c1 c2 d1 d2 T1 T2 f a hAa hnc1 hnc2 hne hc1 hc2 hT1wf hcT1 hT2wf hcT2 hT1a _ _ ihf iha =>
    intro E hsat
    obtain ⟨mf, CPi, hPi, hfP⟩ := ihf E hsat
    obtain ⟨ma, CA', hA', haP⟩ := iha E hsat
    obtain ⟨CT1, hCT1⟩ := tyWF_sound hT1wf SemEnv.empty (envMatches_nil _)
    obtain ⟨CT2, hCT2⟩ := tyWF_sound hT2wf SemEnv.empty (envMatches_nil _)
    have hCT1E : TyRel ℓ E T1 CT1 := tyWF_closed_any_env hT1wf hcT1 hCT1 E
    have hCT2E : ∀ x, TyRel ℓ (E.cons x none) T2 CT2 := fun x =>
      tyWF_closed_any_env hT2wf hcT2 hCT2 (E.cons x none)
    let F : SemFam := {
      fn := fun xs => match xs with
        | [y, _] => @ite Cand (Conv y c1) (Classical.propDecidable _) CT1 CT2
        | _      => Cand.sn
      conv := fun xs ys hxy => by
        cases hxy with
        | nil => rfl
        | @cons x1 y1 _ _ h1 hr1 =>
          cases hr1 with
          | nil => rfl
          | cons _ hr2 =>
            cases hr2 with
            | nil =>
              by_cases hx : Conv x1 c1
              · have hy : Conv y1 c1 := conv_trans (conv_symm h1) hx
                simp [hx, hy]
              · have hy : ¬ Conv y1 c1 := fun hy => hx (conv_trans h1 hy)
                simp [hx, hy]
            | cons _ _ => rfl
    }
    cases hPi with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | piVal hnone _ _ => simp [hAa] at hnone
    | piFam _ hA hBrel =>
      rw [tyRel_unique_any hA' hA] at haP
      have hres := hfP.2 (a.sub E.term) haP F
      have hB1 := hBrel (a.sub E.term) haP F
      have hBexp : TyRel mf (E.cons (a.sub E.term) (some F))
          (.pi (.app (.app (.var 0) c1) d1) (.app (.app (.var 1) c2) d2))
          (Cand.piVal CT1 (fun _ => CT2)) := by
        have hdom : TyRel mf (E.cons (a.sub E.term) (some F)) (.app (.app (.var 0) c1) d1) CT1 := by
          have hvf := TyRelStep.varFam (ℓ := mf) (u := fun k (_ : k < mf) => levelCand k)
            (E := E.cons (a.sub E.term) (some F)) (i := 0) (args := [c1, d1]) (F := F) rfl rfl
          simp only [apps, List.map_cons, List.map_nil, closed_sub hc1, F, conv_refl, ↓reduceIte] at hvf
          exact hvf
        refine .piVal rfl hdom (fun x _ => ?_)
        have hvf2 := TyRelStep.varFam (ℓ := mf) (u := fun k (_ : k < mf) => levelCand k)
          (E := (E.cons (a.sub E.term) (some F)).cons x none) (i := 1) (args := [c2, d2]) (F := F) rfl rfl
        have hnc : ¬ Conv c2 c1 := fun hc => hne (conv_normal_eq hnc2 hnc1 hc).symm
        simp only [apps, List.map_cons, List.map_nil, closed_sub hc2, F, hnc, ↓reduceIte] at hvf2
        exact hvf2
      rw [tyRel_unique hB1 hBexp] at hres
      exact ⟨ℓ, Cand.piVal CT1 (fun _ => CT2), .piVal hT1a hCT1E (fun x _ => hCT2E x), hres⟩
  | @selfIn0 Γ ℓ body t ht hwf _ iht =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨Fix, hFix⟩ := tyWF_sound hwf E hEm
    cases hFix with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | @self0 _ _ Φ hmono hconv hbody =>
      have hFixSelf : TyRel ℓ E (.self body) (LFP (Wrap0 Φ hconv)) := .self0 hmono hconv hbody
      obtain ⟨mt, Cbody, hCbody, htP⟩ := iht E hsat
      obtain ⟨hp, hm, hbwf⟩ := tyWF_self0_inv hwf
      have hsub := tyWF_sub hbwf (kripkeSub_inst2_self0 (u := .selfIn t) rfl hwf hEm hFixSelf)
        (hbody (LFP (Wrap0 Φ hconv)) (.selfIn (t.sub E.term)))
        (envMatches_cons_none (envMatches_cons_some hEm _ 0 _) _)
      rw [tyRel_unique_any hCbody hsub] at htP
      refine ⟨ℓ, LFP (Wrap0 Φ hconv), hFixSelf, ?_⟩
      apply lfp_fold (wrap0_mono hmono hconv)
      refine ⟨normal_terminates (normal_selfIn _), ?_⟩
      exact (Φ (LFP (Wrap0 Φ hconv)) (.selfIn (t.sub E.term))).cr_exp _ _ Step.selfBeta htP
  | @selfOut0 Γ ℓ body t ht hwf _ iht =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨Fix, hFix⟩ := tyWF_sound hwf E hEm
    cases hFix with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | @self0 _ _ Φ hmono hconv hbody =>
      have hFixSelf : TyRel ℓ E (.self body) (LFP (Wrap0 Φ hconv)) := .self0 hmono hconv hbody
      obtain ⟨mt, Cself, hCself, htP⟩ := iht E hsat
      rw [tyRel_unique_any hCself hFixSelf] at htP
      have hunf := (lfp_unfold (wrap0_mono hmono hconv) _ htP).2
      obtain ⟨hp, hm, hbwf⟩ := tyWF_self0_inv hwf
      have hsub := tyWF_sub hbwf (kripkeSub_inst2_self0 (u := t) ht hwf hEm hFixSelf)
        (hbody (LFP (Wrap0 Φ hconv)) (t.sub E.term))
        (envMatches_cons_none (envMatches_cons_some hEm _ 0 _) _)
      exact ⟨ℓ, _, hsub, hunf⟩
  | @selfInIdx Γ ℓ I idx body t ht hidx hwf _ iht =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨FixI, hFixI⟩ := tyWF_sound hwf E hEm
    cases hFixI with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | @selfIdx _ _ _ _ CI Φ hmono hconv hCI hbody =>
      have hSelfRel : TyRel ℓ E (.selfIdx I idx body) ((LFPFam (WrapIdx Φ hconv)).fn [idx.sub E.term]) :=
        .selfIdx hmono hconv hCI hbody
      obtain ⟨mt, Cbody, hCbody, htP⟩ := iht E hsat
      obtain ⟨hIwf, hp, hm0, hm1, hbwf⟩ := tyWF_selfIdx_inv hwf
      have hsub := tyWF_sub hbwf
        (kripkeSub_inst3_selfIdx (u := .selfIn t) rfl hidx hIwf hp hm0 hm1 hbwf hEm hmono hconv hCI hbody)
        (hbody (LFPFam (WrapIdx Φ hconv)) (idx.sub E.term) (.selfIn (t.sub E.term)))
        (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hEm _ 1 _) _) _)
      rw [tyRel_unique_any hCbody hsub] at htP
      refine ⟨ℓ, (LFPFam (WrapIdx Φ hconv)).fn [idx.sub E.term], hSelfRel, ?_⟩
      apply lfpFam_fold (wrapIdx_mono hmono hconv) [idx.sub E.term]
      refine ⟨normal_terminates (normal_selfIn _), ?_⟩
      exact (Φ (LFPFam (WrapIdx Φ hconv)) (idx.sub E.term) (.selfIn (t.sub E.term))).cr_exp _ _ Step.selfBeta htP
  | @selfOutIdx Γ ℓ I idx body t ht hidx hwf _ iht =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨FixI, hFixI⟩ := tyWF_sound hwf E hEm
    cases hFixI with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | @selfIdx _ _ _ _ CI Φ hmono hconv hCI hbody =>
      have hSelfRel : TyRel ℓ E (.selfIdx I idx body) ((LFPFam (WrapIdx Φ hconv)).fn [idx.sub E.term]) :=
        .selfIdx hmono hconv hCI hbody
      obtain ⟨mt, Cself, hCself, htP⟩ := iht E hsat
      rw [tyRel_unique_any hCself hSelfRel] at htP
      have hunf := (lfpFam_unfold (wrapIdx_mono hmono hconv) [idx.sub E.term] _ htP).2
      obtain ⟨hIwf, hp, hm0, hm1, hbwf⟩ := tyWF_selfIdx_inv hwf
      have hsub := tyWF_sub hbwf
        (kripkeSub_inst3_selfIdx (u := t) ht hidx hIwf hp hm0 hm1 hbwf hEm hmono hconv hCI hbody)
        (hbody (LFPFam (WrapIdx Φ hconv)) (idx.sub E.term) (t.sub E.term))
        (envMatches_cons_none (envMatches_cons_none (envMatches_cons_some hEm _ 1 _) _) _)
      exact ⟨ℓ, _, hsub, hunf⟩
  | @convSteps Γ t A B _ hs ih =>
    intro E hsat
    obtain ⟨ℓ, CA, hA, htP⟩ := ih E hsat
    exact ⟨ℓ, CA, tyRel_steps_red hs hA, htP⟩
  | @convStepsBack Γ t A B _ hs ih =>
    intro E hsat
    obtain ⟨ℓ, CB, hB, htP⟩ := ih E hsat
    exact ⟨ℓ, CB, tyRel_steps_exp hs hB, htP⟩
  | @convVarFam Γ t i n xs ys _ hi _ hlc ih =>
    intro E hsat
    have hEm := ctxSat_envMatches hsat
    obtain ⟨F, hF⟩ := (hEm i).1 n hi
    obtain ⟨ℓ, CA, hA, htP⟩ := ih E hsat
    rw [tyRel_unique_any hA (.varFam (ℓ := 0) rfl hF)] at htP
    rw [F.conv (xs.map (STerm.sub E.term)) (ys.map (STerm.sub E.term)) (listConv_sub hlc E.term)] at htP
    exact ⟨0, F.fn (ys.map (STerm.sub E.term)), .varFam rfl hF, htP⟩

-- Assumption-Free Strong Normalization (Termination) for Stratified Positive Self-Types!
theorem stratified_self_terminates {t A : STerm} (ht : StratTyped [] t A) : Terminates t := by
  obtain ⟨ℓ, CA, _, hP⟩ := stratified_self_sound ht SemEnv.empty .nil
  rw [show SemEnv.empty.term = STerm.var from rfl, sub_var] at hP
  exact CA.cr_term t hP

-- Assumption-Free Logical Consistency: No closed term inhabits `SEmpty ℓ := ∀ P : Type ℓ, P`!
theorem stratified_self_consistent {ℓ : Nat} : ¬ ∃ t, StratTyped [] t (SEmpty ℓ) := by
  rintro ⟨t, ht⟩
  obtain ⟨m, CA, hCA, hP⟩ := stratified_self_sound ht SemEnv.empty .nil
  rw [show SemEnv.empty.term = STerm.var from rfl, sub_var] at hP
  have hEmptyRel : TyRel (ℓ + 1) SemEnv.empty (SEmpty ℓ)
      (Cand.piFam (levelCand ℓ) (fun _ F => F.fn [])) :=
    .piFam rfl (.univ ℓ (Nat.lt_succ_self ℓ)) (fun _ _ F => .varFam (args := []) rfl rfl)
  rw [tyRel_unique_any hCA hEmptyRel] at hP
  exact hP.2 Empty0 (empty0_in_levelCand ℓ) (SemFam.const Cand.empty)

-- ============================================================================
-- 4. Full Derivation of Bend's 6 Primitives From ONLY `(Π, θ)`
-- ============================================================================

-- ----------------------------------------------------------------------------
-- 4.1 SEmpty + exfalso
-- ----------------------------------------------------------------------------
def sExfalso : STerm := .lam (.lam (.app (.var 0) (.var 1)))

theorem sEmpty_tyWF (ℓ : Nat) : TyWF (ℓ + 1) [] (SEmpty ℓ) :=
  .pi (.univ (Nat.lt_succ_self ℓ)) (.varFam (i := 0) (n := 0) (args := []) rfl rfl)

theorem sEmpty_closed (ℓ : Nat) : (SEmpty ℓ).closedBool 0 = true := by
  simp [SEmpty, STerm.closedBool]

theorem sExfalso_typed (ℓ : Nat) :
    StratTyped [] sExfalso (.pi (.univ ℓ) (.pi (SEmpty ℓ) (.var 1))) := by
  have hEmptyW : TyWF (ℓ + 1) [some 0] (SEmpty ℓ) := tyWF_closed_weak (sEmpty_tyWF ℓ) [some 0]
  have hCod : TyWF (ℓ + 1) [some 0] (.pi (SEmpty ℓ) (.var 1)) :=
    .pi hEmptyW (.varFam (i := 1) (n := 0) (args := []) rfl rfl)
  refine .lam (.univ (Nat.lt_succ_self ℓ)) hCod ?_
  refine .lam hEmptyW (.varFam (i := 1) (n := 0) (args := []) rfl rfl) ?_
  have hv0 : StratTyped [SEmpty ℓ, .univ ℓ] (.var 0) (SEmpty ℓ) := by
    have hr : (SEmpty ℓ).ren (· + 1) = SEmpty ℓ := closed_ren (sEmpty_closed ℓ) _
    exact hr ▸ StratTyped.var (Γ := [SEmpty ℓ, .univ ℓ]) (i := 0) rfl
  have hv1 : StratTyped [SEmpty ℓ, .univ ℓ] (.var 1) (.univ ℓ) :=
    StratTyped.var (Γ := [SEmpty ℓ, .univ ℓ]) (i := 1) rfl
  exact StratTyped.appFamVar (ar := 0) (ℓ := ℓ + 1) rfl hv0 hv1 rfl
    (.varFam (i := 0) (n := 0) (args := []) rfl rfl)

-- ----------------------------------------------------------------------------
-- 4.2 SUnit + SUnit.ind (Unit η-induction — impossible in plain CoC!)
-- ----------------------------------------------------------------------------
def sUnit : STerm := .selfIn (.lam (.lam (.var 0)))
def SUnitBody (ℓ : Nat) : STerm :=
  .pi (.pi (.var 1) (.univ ℓ)) (.pi (.app (.var 0) sUnit) (.app (.var 1) (.var 2)))
def SUnit (ℓ : Nat) : STerm := .self (SUnitBody ℓ)
def sUnitInd : STerm := .lam (.lam (.lam (.app (.app (.selfOut (.var 0)) (.var 2)) (.var 1))))

theorem sUnit_pos (ℓ : Nat) : isPos 1 (SUnitBody ℓ) = true := by
  simp [SUnitBody, isPos, isNeg, STerm.occurs, sUnit]

theorem sUnit_motive (ℓ : Nat) : isMotiveIdxOnly 0 (SUnitBody ℓ) = true := by
  simp [SUnitBody, isMotiveIdxOnly, argIdxOnly, STerm.occurs, sUnit, splitApps, splitAppsAux]

theorem sUnit_tyWF (ℓ : Nat) : TyWF (ℓ + 1) [] (SUnit ℓ) := by
  refine .self0 (sUnit_pos ℓ) (sUnit_motive ℓ) ?_
  refine .pi (.pi (.varFam (i := 1) (n := 0) (args := []) rfl rfl) (.univ (Nat.lt_succ_self ℓ))) ?_
  exact .pi (.varFam (i := 0) (n := 1) (args := [sUnit]) rfl rfl)
            (.varFam (i := 1) (n := 1) (args := [.var 2]) rfl rfl)

theorem sUnit_closed (ℓ : Nat) : (SUnit ℓ).closedBool 0 = true := by
  simp [SUnit, SUnitBody, sUnit, STerm.closedBool]

theorem sUnit_typed_ctx (ℓ : Nat) (Γ : List STerm) : StratTyped Γ sUnit (SUnit ℓ) := by
  refine .selfIn0 rfl (tyWF_closed_weak (sUnit_tyWF ℓ) _) ?_
  have hinst : (SUnitBody ℓ).inst2 sUnit (SUnit ℓ) =
      .pi (.pi (SUnit ℓ) (.univ ℓ)) (.pi (.app (.var 0) sUnit) (.app (.var 1) sUnit)) := by
    simp [SUnitBody, STerm.inst2, STerm.sub, Subst.up, STerm.ren, Ren.up, sUnit]
  change StratTyped Γ (.lam (.lam (.var 0))) ((SUnitBody ℓ).inst2 sUnit (SUnit ℓ))
  rw [hinst]
  have hP : TyWF (ℓ + 1) (ctxKinds Γ) (.pi (SUnit ℓ) (.univ ℓ)) :=
    .pi (tyWF_closed_weak (sUnit_tyWF ℓ) _) (.univ (Nat.lt_succ_self ℓ))
  refine .lam hP (.pi (.varFam (i := 0) (n := 1) (args := [sUnit]) rfl rfl)
                      (.varFam (i := 1) (n := 1) (args := [sUnit]) rfl rfl)) ?_
  refine .lam (ℓ := ℓ + 1) (.varFam (i := 0) (n := 1) (args := [sUnit]) rfl rfl)
              (.varFam (i := 1) (n := 1) (args := [sUnit]) rfl rfl) ?_
  have hv0 : StratTyped (.app (.var 0) sUnit :: .pi (SUnit ℓ) (.univ ℓ) :: Γ) (.var 0) (.app (.var 1) sUnit) := by
    have hr : (STerm.app (.var 0) sUnit).ren (· + 1) = .app (.var 1) sUnit := rfl
    exact hr ▸ StratTyped.var (i := 0) rfl
  exact hv0

theorem sUnit_typed (ℓ : Nat) : StratTyped [] sUnit (SUnit ℓ) :=
  sUnit_typed_ctx ℓ []

theorem sUnitInd_typed (ℓ : Nat) :
    StratTyped [] sUnitInd
      (.pi (.pi (SUnit ℓ) (.univ ℓ)) (.pi (.app (.var 0) sUnit) (.pi (SUnit ℓ) (.app (.var 2) (.var 0))))) := by
  have hU0 := sUnit_tyWF ℓ
  have hP0 : TyWF (ℓ + 1) [] (.pi (SUnit ℓ) (.univ ℓ)) := .pi hU0 (.univ (Nat.lt_succ_self ℓ))
  have hU2 := tyWF_closed_weak hU0 [none, some 1]
  have hU3 := tyWF_closed_weak hU0 [none, none, some 1]
  refine .lam hP0 (.pi (.varFam (i := 0) (n := 1) (args := [sUnit]) rfl rfl)
                       (.pi hU2 (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl))) ?_
  refine .lam (.varFam (i := 0) (n := 1) (args := [sUnit]) rfl rfl)
              (.pi hU2 (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl)) ?_
  refine .lam hU2 (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl) ?_
  let Γ := [SUnit ℓ, .app (.var 0) sUnit, .pi (SUnit ℓ) (.univ ℓ)]
  have hv0 : StratTyped Γ (.var 0) (SUnit ℓ) := by
    have hr : (SUnit ℓ).ren (· + 1) = SUnit ℓ := closed_ren (sUnit_closed ℓ) _
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 0) rfl
  have hv1 : StratTyped Γ (.var 1) (.app (.var 2) sUnit) := by
    have hr : (STerm.app (.var 0) sUnit).ren (· + 2) = .app (.var 2) sUnit := rfl
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 1) rfl
  have hv2 : StratTyped Γ (.var 2) (.pi (SUnit ℓ) (.univ ℓ)) := by
    have hr : (STerm.pi (SUnit ℓ) (.univ ℓ)).ren (· + 3) = .pi (SUnit ℓ) (.univ ℓ) := by
      simp [STerm.ren, closed_ren (sUnit_closed ℓ)]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 2) rfl
  have hout : StratTyped Γ (.selfOut (.var 0))
      (.pi (.pi (SUnit ℓ) (.univ ℓ)) (.pi (.app (.var 0) sUnit) (.app (.var 1) (.var 2)))) := by
    have hinst : (SUnitBody ℓ).inst2 (.var 0) (SUnit ℓ) =
        .pi (.pi (SUnit ℓ) (.univ ℓ)) (.pi (.app (.var 0) sUnit) (.app (.var 1) (.var 2))) := by
      simp [SUnitBody, STerm.inst2, STerm.sub, Subst.up, STerm.ren, sUnit]
    exact hinst ▸ StratTyped.selfOut0 (ℓ := ℓ + 1) rfl hU3 hv0
  have ha1 : StratTyped Γ (.app (.selfOut (.var 0)) (.var 2))
      (.pi (.app (.var 2) sUnit) (.app (.var 3) (.var 1))) := by
    have hinst : (STerm.pi (.app (.var 0) sUnit) (.app (.var 1) (.var 2))).inst1 (.var 2) =
        .pi (.app (.var 2) sUnit) (.app (.var 3) (.var 1)) := rfl
    exact hinst ▸ StratTyped.appFamVar (ar := 1) (ℓ := ℓ + 1) rfl hout hv2 rfl
      (.pi (.varFam (i := 0) (n := 1) (args := [sUnit]) rfl rfl)
           (.varFam (i := 1) (n := 1) (args := [.var 2]) rfl rfl))
  have ha2 : StratTyped Γ (.app (.app (.selfOut (.var 0)) (.var 2)) (.var 1)) (.app (.var 2) (.var 0)) := by
    have hinst : (STerm.app (.var 3) (.var 1)).inst1 (.var 1) = .app (.var 2) (.var 0) := rfl
    exact hinst ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl ha1 hv1
      (.varFam (i := 3) (n := 1) (args := [.var 1]) rfl rfl)
  exact ha2

theorem sUnitInd_beta (P h : STerm) :
    Steps (.app (.app (.app sUnitInd P) h) sUnit) h := by
  have s1 : Step (.app (.app (.app sUnitInd P) h) sUnit)
      (.app (.app (.lam (.lam (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) (.var 1)))) h) sUnit) := by
    refine .app_f (.app_f ?_)
    have hi : (STerm.lam (.lam (.app (.app (.selfOut (.var 0)) (.var 2)) (.var 1)))).inst1 P =
        .lam (.lam (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) (.var 1))) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren]
    exact hi ▸ Step.beta
  have s2 : Step (.app (.app (.lam (.lam (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) (.var 1)))) h) sUnit)
      (.app (.lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (h.ren Nat.succ))) sUnit) := by
    refine .app_f ?_
    have hi : (STerm.lam (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) (.var 1))).inst1 h =
        .lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (h.ren Nat.succ)) := by
      simp only [STerm.inst1, STerm.sub, Subst.up, sub_ren]
      congr 1; congr 1; congr 1
      have hc : (Subst.up (fun | 0 => h | i + 1 => STerm.var i) ∘ Nat.succ) ∘ Nat.succ =
          fun i => STerm.var (i + 1) := funext fun _ => rfl
      simp only [hc, ← ren_eq_sub]
    exact hi ▸ Step.beta
  have s3 : Step (.app (.lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (h.ren Nat.succ))) sUnit)
      (.app (.app (.selfOut sUnit) P) h) := by
    have hi : (STerm.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (h.ren Nat.succ)).inst1 sUnit =
        .app (.app (.selfOut sUnit) P) h := by
      simp [STerm.inst1, STerm.sub, sub_ren_inst1]
    exact hi ▸ Step.beta
  have s4 : Step (.app (.app (.selfOut sUnit) P) h) (.app (.app (.lam (.lam (.var 0))) P) h) :=
    .app_f (.app_f Step.selfBeta)
  have s5 : Step (.app (.app (.lam (.lam (.var 0))) P) h) (.app (.lam (.var 0)) h) := by
    refine .app_f ?_
    have hi : (STerm.lam (.var 0)).inst1 P = .lam (.var 0) := rfl
    exact hi ▸ Step.beta
  have s6 : Step (.app (.lam (.var 0)) h) h := Step.beta
  exact .step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.step s6 .refl)))))

-- ----------------------------------------------------------------------------
-- 4.3 SBool (`sTrue`, `sFalse`), `SBool.ind`, β-rules & Disjointness (`sTrue ≠ sFalse`)
-- ----------------------------------------------------------------------------
def sTrue  : STerm := .selfIn (.lam (.lam (.lam (.var 1))))
def sFalse : STerm := .selfIn (.lam (.lam (.lam (.var 0))))
def SBoolBody (ℓ : Nat) : STerm :=
  .pi (.pi (.var 1) (.univ ℓ)) (.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) (.var 3))))
def SBool (ℓ : Nat) : STerm := .self (SBoolBody ℓ)
def sBoolInd : STerm :=
  .lam (.lam (.lam (.lam (.app (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2)) (.var 1)))))

theorem sBool_pos (ℓ : Nat) : isPos 1 (SBoolBody ℓ) = true := by
  simp [SBoolBody, isPos, isNeg, STerm.occurs, sTrue, sFalse]

theorem sBool_motive (ℓ : Nat) : isMotiveIdxOnly 0 (SBoolBody ℓ) = true := by
  simp [SBoolBody, isMotiveIdxOnly, argIdxOnly, STerm.occurs, sTrue, sFalse, splitApps, splitAppsAux]

theorem sBool_tyWF (ℓ : Nat) : TyWF (ℓ + 1) [] (SBool ℓ) := by
  refine .self0 (sBool_pos ℓ) (sBool_motive ℓ) ?_
  refine .pi (.pi (.varFam (i := 1) (n := 0) (args := []) rfl rfl) (.univ (Nat.lt_succ_self ℓ))) ?_
  refine .pi (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl) ?_
  exact .pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
            (.varFam (i := 2) (n := 1) (args := [.var 3]) rfl rfl)

theorem sBool_closed (ℓ : Nat) : (SBool ℓ).closedBool 0 = true := by
  simp [SBool, SBoolBody, sTrue, sFalse, STerm.closedBool]

theorem sTrue_typed (ℓ : Nat) : StratTyped [] sTrue (SBool ℓ) := by
  refine .selfIn0 rfl (sBool_tyWF ℓ) ?_
  have hinst : (SBoolBody ℓ).inst2 sTrue (SBool ℓ) =
      .pi (.pi (SBool ℓ) (.univ ℓ)) (.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) sTrue))) := by
    simp [SBoolBody, STerm.inst2, STerm.sub, Subst.up, STerm.ren, Ren.up, sTrue, sFalse]
  change StratTyped [] (.lam (.lam (.lam (.var 1)))) ((SBoolBody ℓ).inst2 sTrue (SBool ℓ))
  rw [hinst]
  have hP : TyWF (ℓ + 1) [] (.pi (SBool ℓ) (.univ ℓ)) := .pi (sBool_tyWF ℓ) (.univ (Nat.lt_succ_self ℓ))
  refine .lam hP (.pi (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl)
                      (.pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
                           (.varFam (i := 2) (n := 1) (args := [sTrue]) rfl rfl))) ?_
  refine .lam (ℓ := ℓ + 1) (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl)
              (.pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
                   (.varFam (i := 2) (n := 1) (args := [sTrue]) rfl rfl)) ?_
  refine .lam (ℓ := ℓ + 1) (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
              (.varFam (i := 2) (n := 1) (args := [sTrue]) rfl rfl) ?_
  have hv1 : StratTyped [.app (.var 1) sFalse, .app (.var 0) sTrue, .pi (SBool ℓ) (.univ ℓ)]
      (.var 1) (.app (.var 2) sTrue) := by
    have hr : (STerm.app (.var 0) sTrue).ren (· + 2) = .app (.var 2) sTrue := rfl
    exact hr ▸ StratTyped.var (i := 1) rfl
  exact hv1

theorem sFalse_typed (ℓ : Nat) : StratTyped [] sFalse (SBool ℓ) := by
  refine .selfIn0 rfl (sBool_tyWF ℓ) ?_
  have hinst : (SBoolBody ℓ).inst2 sFalse (SBool ℓ) =
      .pi (.pi (SBool ℓ) (.univ ℓ)) (.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) sFalse))) := by
    simp [SBoolBody, STerm.inst2, STerm.sub, Subst.up, STerm.ren, Ren.up, sTrue, sFalse]
  change StratTyped [] (.lam (.lam (.lam (.var 0)))) ((SBoolBody ℓ).inst2 sFalse (SBool ℓ))
  rw [hinst]
  have hP : TyWF (ℓ + 1) [] (.pi (SBool ℓ) (.univ ℓ)) := .pi (sBool_tyWF ℓ) (.univ (Nat.lt_succ_self ℓ))
  refine .lam hP (.pi (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl)
                      (.pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
                           (.varFam (i := 2) (n := 1) (args := [sFalse]) rfl rfl))) ?_
  refine .lam (ℓ := ℓ + 1) (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl)
              (.pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
                   (.varFam (i := 2) (n := 1) (args := [sFalse]) rfl rfl)) ?_
  refine .lam (ℓ := ℓ + 1) (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
              (.varFam (i := 2) (n := 1) (args := [sFalse]) rfl rfl) ?_
  have hv0 : StratTyped [.app (.var 1) sFalse, .app (.var 0) sTrue, .pi (SBool ℓ) (.univ ℓ)]
      (.var 0) (.app (.var 2) sFalse) := by
    have hr : (STerm.app (.var 1) sFalse).ren (· + 1) = .app (.var 2) sFalse := rfl
    exact hr ▸ StratTyped.var (i := 0) rfl
  exact hv0

theorem sBoolInd_typed (ℓ : Nat) :
    StratTyped [] sBoolInd
      (.pi (.pi (SBool ℓ) (.univ ℓ))
        (.pi (.app (.var 0) sTrue)
          (.pi (.app (.var 1) sFalse)
            (.pi (SBool ℓ) (.app (.var 3) (.var 0)))))) := by
  have hB0 := sBool_tyWF ℓ
  have hP0 : TyWF (ℓ + 1) [] (.pi (SBool ℓ) (.univ ℓ)) := .pi hB0 (.univ (Nat.lt_succ_self ℓ))
  have hB3 := tyWF_closed_weak hB0 [none, none, some 1]
  have hB4 := tyWF_closed_weak hB0 [none, none, none, some 1]
  refine .lam hP0 (.pi (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl)
                       (.pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
                            (.pi hB3 (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl)))) ?_
  refine .lam (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl)
              (.pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
                   (.pi hB3 (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl))) ?_
  refine .lam (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
              (.pi hB3 (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl)) ?_
  refine .lam hB3 (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl) ?_
  let Γ := [SBool ℓ, .app (.var 1) sFalse, .app (.var 0) sTrue, .pi (SBool ℓ) (.univ ℓ)]
  have hv0 : StratTyped Γ (.var 0) (SBool ℓ) := by
    have hr : (SBool ℓ).ren (· + 1) = SBool ℓ := closed_ren (sBool_closed ℓ) _
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 0) rfl
  have hv1 : StratTyped Γ (.var 1) (.app (.var 3) sFalse) := by
    have hr : (STerm.app (.var 1) sFalse).ren (· + 2) = .app (.var 3) sFalse := rfl
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 1) rfl
  have hv2 : StratTyped Γ (.var 2) (.app (.var 3) sTrue) := by
    have hr : (STerm.app (.var 0) sTrue).ren (· + 3) = .app (.var 3) sTrue := rfl
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 2) rfl
  have hv3 : StratTyped Γ (.var 3) (.pi (SBool ℓ) (.univ ℓ)) := by
    have hr : (STerm.pi (SBool ℓ) (.univ ℓ)).ren (· + 4) = .pi (SBool ℓ) (.univ ℓ) := by
      simp [STerm.ren, closed_ren (sBool_closed ℓ)]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 3) rfl
  have hout : StratTyped Γ (.selfOut (.var 0))
      (.pi (.pi (SBool ℓ) (.univ ℓ)) (.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) (.var 3))))) := by
    have hinst : (SBoolBody ℓ).inst2 (.var 0) (SBool ℓ) =
        .pi (.pi (SBool ℓ) (.univ ℓ)) (.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) (.var 3)))) := by
      simp [SBoolBody, STerm.inst2, STerm.sub, Subst.up, STerm.ren, sTrue, sFalse]
    exact hinst ▸ StratTyped.selfOut0 (ℓ := ℓ + 1) rfl hB4 hv0
  have ha1 : StratTyped Γ (.app (.selfOut (.var 0)) (.var 3))
      (.pi (.app (.var 3) sTrue) (.pi (.app (.var 4) sFalse) (.app (.var 5) (.var 2)))) := by
    have hinst : (STerm.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) (.var 3)))).inst1 (.var 3) =
        .pi (.app (.var 3) sTrue) (.pi (.app (.var 4) sFalse) (.app (.var 5) (.var 2))) := rfl
    exact hinst ▸ StratTyped.appFamVar (ar := 1) (ℓ := ℓ + 1) rfl hout hv3 rfl
      (.pi (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl)
           (.pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
                (.varFam (i := 2) (n := 1) (args := [.var 3]) rfl rfl)))
  have ha2 : StratTyped Γ (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2))
      (.pi (.app (.var 3) sFalse) (.app (.var 4) (.var 1))) := by
    have hinst : (STerm.pi (.app (.var 4) sFalse) (.app (.var 5) (.var 2))).inst1 (.var 2) =
        .pi (.app (.var 3) sFalse) (.app (.var 4) (.var 1)) := rfl
    exact hinst ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl ha1 hv2
      (.pi (.varFam (i := 4) (n := 1) (args := [sFalse]) rfl rfl)
           (.varFam (i := 5) (n := 1) (args := [.var 2]) rfl rfl))
  have ha3 : StratTyped Γ (.app (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2)) (.var 1))
      (.app (.var 3) (.var 0)) := by
    have hinst : (STerm.app (.var 4) (.var 1)).inst1 (.var 1) = .app (.var 3) (.var 0) := rfl
    exact hinst ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl ha2 hv1
      (.varFam (i := 4) (n := 1) (args := [.var 1]) rfl rfl)
  exact ha3

-- Helper for reducing 4-arg eliminator `λ P a b x. (selfOut x) P a b`.
theorem elim4_steps (P a b x : STerm) :
    Steps (.app (.app (.app (.app sBoolInd P) a) b) x) (.app (.app (.app (.selfOut x) P) a) b) := by
  have s1 : Step (.app (.app (.app (.app sBoolInd P) a) b) x)
      (.app (.app (.app (.lam (.lam (.lam (.app (.app (.app (.selfOut (.var 0)) (((P.ren Nat.succ).ren Nat.succ).ren Nat.succ)) (.var 2)) (.var 1))))) a) b) x) := by
    refine .app_f (.app_f (.app_f ?_))
    have hi : (STerm.lam (.lam (.lam (.app (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2)) (.var 1))))).inst1 P =
        .lam (.lam (.lam (.app (.app (.app (.selfOut (.var 0)) (((P.ren Nat.succ).ren Nat.succ).ren Nat.succ)) (.var 2)) (.var 1)))) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren]
    exact hi ▸ Step.beta
  have s2 : Step (.app (.app (.app (.lam (.lam (.lam (.app (.app (.app (.selfOut (.var 0)) (((P.ren Nat.succ).ren Nat.succ).ren Nat.succ)) (.var 2)) (.var 1))))) a) b) x)
      (.app (.app (.lam (.lam (.app (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) ((a.ren Nat.succ).ren Nat.succ)) (.var 1)))) b) x) := by
    refine .app_f (.app_f ?_)
    have hi : (STerm.lam (.lam (.app (.app (.app (.selfOut (.var 0)) (((P.ren Nat.succ).ren Nat.succ).ren Nat.succ)) (.var 2)) (.var 1)))).inst1 a =
        .lam (.lam (.app (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) ((a.ren Nat.succ).ren Nat.succ)) (.var 1))) := by
      simp only [STerm.inst1, STerm.sub, Subst.up, sub_ren]
      congr 1; congr 1; congr 1; congr 1; congr 1
      have hc : ((Subst.up (Subst.up (fun | 0 => a | i + 1 => STerm.var i)) ∘ Nat.succ) ∘ Nat.succ) ∘ Nat.succ =
          fun i => STerm.var (i + 2) := funext fun _ => rfl
      rw [hc, ← ren_eq_sub, ren_comp]; rfl
    exact hi ▸ Step.beta
  have s3 : Step (.app (.app (.lam (.lam (.app (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) ((a.ren Nat.succ).ren Nat.succ)) (.var 1)))) b) x)
      (.app (.lam (.app (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (a.ren Nat.succ)) (b.ren Nat.succ))) x) := by
    refine .app_f ?_
    have hi : (STerm.lam (.app (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) ((a.ren Nat.succ).ren Nat.succ)) (.var 1))).inst1 b =
        .lam (.app (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (a.ren Nat.succ)) (b.ren Nat.succ)) := by
      simp only [STerm.inst1, STerm.sub, Subst.up, sub_ren]
      have hc : (Subst.up (fun | 0 => b | i + 1 => STerm.var i) ∘ Nat.succ) ∘ Nat.succ =
          fun i => STerm.var (i + 1) := funext fun _ => rfl
      simp only [hc, ← ren_eq_sub]
    exact hi ▸ Step.beta
  have s4 : Step (.app (.lam (.app (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (a.ren Nat.succ)) (b.ren Nat.succ))) x)
      (.app (.app (.app (.selfOut x) P) a) b) := by
    have hi : (STerm.app (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (a.ren Nat.succ)) (b.ren Nat.succ)).inst1 x =
        .app (.app (.app (.selfOut x) P) a) b := by
      simp [STerm.inst1, STerm.sub, sub_ren_inst1]
    exact hi ▸ Step.beta
  exact .step s1 (.step s2 (.step s3 (.step s4 .refl)))

theorem sBoolInd_true (P t f : STerm) :
    Steps (.app (.app (.app (.app sBoolInd P) t) f) sTrue) t := by
  refine steps_trans (elim4_steps P t f sTrue) ?_
  have s1 : Step (.app (.app (.app (.selfOut sTrue) P) t) f)
      (.app (.app (.app (.lam (.lam (.lam (.var 1)))) P) t) f) :=
    .app_f (.app_f (.app_f Step.selfBeta))
  have s2 : Step (.app (.app (.app (.lam (.lam (.lam (.var 1)))) P) t) f)
      (.app (.app (.lam (.lam (.var 1))) t) f) := by
    refine .app_f (.app_f ?_)
    have hi : (STerm.lam (.lam (.var 1))).inst1 P = .lam (.lam (.var 1)) := rfl
    exact hi ▸ Step.beta
  have s3 : Step (.app (.app (.lam (.lam (.var 1))) t) f)
      (.app (.lam (t.ren Nat.succ)) f) := by
    refine .app_f ?_
    have hi : (STerm.lam (.var 1)).inst1 t = .lam (t.ren Nat.succ) := rfl
    exact hi ▸ Step.beta
  have s4 : Step (.app (.lam (t.ren Nat.succ)) f) t := by
    have h := Step.beta (b := t.ren Nat.succ) (a := f)
    rw [ren_succ_inst1] at h; exact h
  exact .step s1 (.step s2 (.step s3 (.step s4 .refl)))

theorem sBoolInd_false (P t f : STerm) :
    Steps (.app (.app (.app (.app sBoolInd P) t) f) sFalse) f := by
  refine steps_trans (elim4_steps P t f sFalse) ?_
  have s1 : Step (.app (.app (.app (.selfOut sFalse) P) t) f)
      (.app (.app (.app (.lam (.lam (.lam (.var 0)))) P) t) f) :=
    .app_f (.app_f (.app_f Step.selfBeta))
  have s2 : Step (.app (.app (.app (.lam (.lam (.lam (.var 0)))) P) t) f)
      (.app (.app (.lam (.lam (.var 0))) t) f) := by
    refine .app_f (.app_f ?_)
    have hi : (STerm.lam (.lam (.var 0))).inst1 P = .lam (.lam (.var 0)) := rfl
    exact hi ▸ Step.beta
  have s3 : Step (.app (.app (.lam (.lam (.var 0))) t) f)
      (.app (.lam (.var 0)) f) := by
    refine .app_f ?_
    have hi : (STerm.lam (.var 0)).inst1 t = .lam (.var 0) := rfl
    exact hi ▸ Step.beta
  have s4 : Step (.app (.lam (.var 0)) f) f := Step.beta (b := .var 0) (a := f)
  exact .step s1 (.step s2 (.step s3 (.step s4 .refl)))

-- ----------------------------------------------------------------------------
-- 4.4 SSigma (Dependent Pair) + SSigma.ind + β-rule
-- ----------------------------------------------------------------------------
def sPair : STerm := .lam (.lam (.selfIn (.lam (.lam (.app (.app (.var 0) (.var 3)) (.var 2))))))
def SSigmaBody (ℓ : Nat) (A B : STerm) : STerm :=
  .pi (.pi (.var 1) (.univ ℓ))
    (.pi (.pi A (.pi B (.app (.var 2) (.app (.app sPair (.var 1)) (.var 0)))))
         (.app (.var 1) (.var 2)))
def SSigma (ℓ : Nat) (A B : STerm) : STerm := .self (SSigmaBody ℓ A B)
def sSigmaInd : STerm := .lam (.lam (.lam (.app (.app (.selfOut (.var 0)) (.var 2)) (.var 1))))

theorem sPair_closed : sPair.closedBool 0 = true := by decide

theorem sSigma_tyWF {ℓ : Nat} {A B : STerm}
    (hAwf : TyWF (ℓ + 1) [] A) (hAc : A.closedBool 0 = true) (hAa : A.tyArity = none)
    (hBwf : TyWF (ℓ + 1) [none] B) (hBc : B.closedBool 1 = true) (hBa : B.tyArity = none) :
    TyWF (ℓ + 1) [] (SSigma ℓ A B) := by
  have hpos : isPos 1 (SSigmaBody ℓ A B) = true := by
    simp [SSigmaBody, isPos, isNeg,
      (occurs_not_isPos_isNeg (closedBool_not_occurs hAc (Nat.zero_le 2))).1,
      (occurs_not_isPos_isNeg (closedBool_not_occurs hBc (by decide : 1 ≤ 3))).1,
      STerm.occurs, sPair]
  have hm0 : isMotiveIdxOnly 0 (SSigmaBody ℓ A B) = true := by
    simp [SSigmaBody, isMotiveIdxOnly, argIdxOnly, STerm.occurs,
      closedBool_not_occurs hAc (Nat.zero_le 1),
      closedBool_not_occurs hBc (by decide : 1 ≤ 2),
      sPair, splitApps, splitAppsAux]
  refine .self0 hpos hm0 ?_
  refine .pi (.pi (.varFam (i := 1) (n := 0) (args := []) rfl rfl) (.univ (Nat.lt_succ_self ℓ))) ?_
  have hAw := tyWF_closed_weak hAwf [some 1, none, some 0]
  have hBw : TyWF (ℓ + 1) (A.tyArity :: some 1 :: none :: some 0 :: []) B := by
    rw [hAa]
    have aux : ∀ (Δ0 : List (Option Nat)) (U : STerm), TyWF (ℓ + 1) Δ0 U → TyWF (ℓ + 1) (Δ0 ++ [some 1, none, some 0]) U := by
      intro Δ0 U hu
      induction hu with
      | univ hk => exact .univ hk
      | @varFam Δ1 i n args hi hl =>
        have hlt : i < Δ1.length := (List.getElem?_eq_some_iff.mp hi).1
        exact .varFam (by rw [List.getElem?_append_left hlt]; exact hi) hl
      | pi _ _ ihA ihB => exact .pi ihA ihB
      | self0 hp hm _ ih => exact .self0 hp hm ih
      | selfIdx _ hp hm0 hm1 _ ihI ih => exact .selfIdx ihI hp hm0 hm1 ih
      | selfFamApp _ ih => exact .selfFamApp ih
      | constLamApp _ hTc ih => exact .constLamApp ih hTc
    exact aux [none] B hBwf
  have hF : TyWF (ℓ + 1) [some 1, none, some 0]
      (.pi A (.pi B (.app (.var 2) (.app (.app sPair (.var 1)) (.var 0))))) := by
    refine .pi hAw (.pi hBw ?_)
    rw [hAa, hBa]
    exact .varFam (i := 2) (n := 1) (args := [.app (.app sPair (.var 1)) (.var 0)]) rfl rfl
  exact .pi hF (.varFam (i := 1) (n := 1) (args := [.var 2]) rfl rfl)

theorem sPair_typed {ℓ : Nat} {A B : STerm}
    (hAwf : TyWF (ℓ + 1) [] A) (hAc : A.closedBool 0 = true) (hAa : A.tyArity = none)
    (hBwf : TyWF (ℓ + 1) [none] B) (hBc : B.closedBool 1 = true) (hBa : B.tyArity = none) :
    StratTyped [] sPair (.pi A (.pi B (SSigma ℓ A B))) := by
  have hS0 := sSigma_tyWF hAwf hAc hAa hBwf hBc hBa
  have hS2 := tyWF_closed_weak hS0 [none, none]
  refine .lam hAwf (by rw [hAa]; exact .pi hBwf (by rw [hBa]; exact hS2)) ?_
  refine .lam (ℓ := ℓ + 1) (by simp only [ctxKinds, List.map_cons, List.map_nil, hAa]; exact hBwf)
              (by simp only [ctxKinds, List.map_cons, List.map_nil, hBa, hAa]; exact hS2) ?_
  have hS2' : TyWF (ℓ + 1) (ctxKinds [B, A]) (SSigma ℓ A B) := by
    simp only [ctxKinds, List.map_cons, List.map_nil, hBa, hAa]; exact hS2
  refine .selfIn0 (body := SSigmaBody ℓ A B) rfl hS2' ?_
  let bodyP := STerm.lam (.lam (.app (.app (.var 0) (.var 3)) (.var 2)))
  let selfShiftedP := STerm.selfIn (.lam (.lam (.app (.app (.var 0) (.var 5)) (.var 4))))
  let Fty := STerm.pi A (.pi B (.app (.var 2) (.app (.app sPair (.var 1)) (.var 0))))
  have hsubA : A.sub (Subst.up (fun | 0 => STerm.selfIn bodyP | 1 => SSigma ℓ A B | i + 2 => STerm.var i)) = A :=
    closed_sub hAc _
  have hsubB : B.sub (Subst.up (Subst.up (fun | 0 => STerm.selfIn bodyP | 1 => SSigma ℓ A B | i + 2 => STerm.var i))) = B :=
    closedBool_sub hBc (fun i hi => by cases i with | zero => rfl | succ j => omega)
  have hsubP : sPair.sub (Subst.up (Subst.up (Subst.up (fun | 0 => STerm.selfIn bodyP | 1 => SSigma ℓ A B | i + 2 => STerm.var i)))) = sPair :=
    closed_sub sPair_closed _
  have hinst : (SSigmaBody ℓ A B).inst2 (.selfIn bodyP) (SSigma ℓ A B) =
      .pi (.pi (SSigma ℓ A B) (.univ ℓ)) (.pi Fty (.app (.var 1) selfShiftedP)) := by
    simp [SSigmaBody, Fty, bodyP, selfShiftedP, STerm.inst2, STerm.sub, Subst.up, STerm.ren, Ren.up,
      hsubA, hsubB, hsubP]
  change StratTyped [B, A] bodyP ((SSigmaBody ℓ A B).inst2 (.selfIn bodyP) (SSigma ℓ A B))
  rw [hinst]
  have hP2 : TyWF (ℓ + 1) [none, none] (.pi (SSigma ℓ A B) (.univ ℓ)) := .pi hS2 (.univ (Nat.lt_succ_self ℓ))
  have hF2 : TyWF (ℓ + 1) [some 1, none, none] Fty := by
    have hAw' := tyWF_closed_weak hAwf [some 1, none, none]
    have hBw' : TyWF (ℓ + 1) (A.tyArity :: some 1 :: none :: none :: []) B := by
      rw [hAa]
      have aux : ∀ (Δ0 : List (Option Nat)) (U : STerm), TyWF (ℓ + 1) Δ0 U → TyWF (ℓ + 1) (Δ0 ++ [some 1, none, none]) U := by
        intro Δ0 U hu
        induction hu with
        | univ hk => exact .univ hk
        | @varFam Δ1 i n args hi hl =>
          have hlt : i < Δ1.length := (List.getElem?_eq_some_iff.mp hi).1
          exact .varFam (by rw [List.getElem?_append_left hlt]; exact hi) hl
        | pi _ _ ihA ihB => exact .pi ihA ihB
        | self0 hp hm _ ih => exact .self0 hp hm ih
        | selfIdx _ hp hm0 hm1 _ ihI ih => exact .selfIdx ihI hp hm0 hm1 ih
        | selfFamApp _ ih => exact .selfFamApp ih
        | constLamApp _ hTc ih => exact .constLamApp ih hTc
      exact aux [none] B hBwf
    refine .pi hAw' (.pi hBw' ?_)
    rw [hAa, hBa]
    exact .varFam (i := 2) (n := 1) (args := [.app (.app sPair (.var 1)) (.var 0)]) rfl rfl
  have hFa : Fty.tyArity = none := rfl
  refine .lam (ℓ := ℓ + 1) (by simp only [ctxKinds, List.map_cons, List.map_nil, hAa, hBa]; exact hP2)
              (by simp only [ctxKinds, List.map_cons, List.map_nil, hAa, hBa]; exact .pi hF2 (by rw [hFa]; exact .varFam (i := 1) (n := 1) (args := [selfShiftedP]) rfl rfl)) ?_
  refine .lam (ℓ := ℓ + 1) (by simp only [ctxKinds, List.map_cons, List.map_nil, hAa, hBa]; exact hF2)
              (by simp only [ctxKinds, List.map_cons, List.map_nil, hAa, hBa, hFa]; exact .varFam (i := 1) (n := 1) (args := [selfShiftedP]) rfl rfl) ?_
  let Γ := [Fty, .pi (SSigma ℓ A B) (.univ ℓ), B, A]
  have hv3 : StratTyped Γ (.var 3) A := by
    have hr : A.ren (· + 4) = A := closed_ren hAc _
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 3) rfl
  have hv2 : StratTyped Γ (.var 2) (B.ren (· + 3)) := StratTyped.var (Γ := Γ) (i := 2) rfl
  have hv0 : StratTyped Γ (.var 0) (.pi A (.pi B (.app (.var 3) (.app (.app sPair (.var 1)) (.var 0))))) := by
    have hrA : A.ren (· + 1) = A := closed_ren hAc _
    have hrB : B.ren (Ren.up (· + 1)) = B := by
      rw [ren_eq_sub]; exact closedBool_sub hBc (fun i hi => by cases i with | zero => rfl | succ j => omega)
    have hrP : sPair.ren (Ren.up (Ren.up (· + 1))) = sPair := closed_ren sPair_closed _
    have hr : Fty.ren (· + 1) = .pi A (.pi B (.app (.var 3) (.app (.app sPair (.var 1)) (.var 0)))) := by
      simp [Fty, STerm.ren, hrA, hrB, hrP, Ren.up]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 0) rfl
  have hBwf_Γ : TyWF (ℓ + 1) (none :: ctxKinds Γ) B := by
    have aux : ∀ (Δ0 : List (Option Nat)) (U : STerm), TyWF (ℓ + 1) Δ0 U → TyWF (ℓ + 1) (Δ0 ++ ctxKinds Γ) U := by
      intro Δ0 U hu
      induction hu with
      | univ hk => exact .univ hk
      | @varFam Δ1 i n args hi hl =>
        have hlt : i < Δ1.length := (List.getElem?_eq_some_iff.mp hi).1
        exact .varFam (by rw [List.getElem?_append_left hlt]; exact hi) hl
      | pi _ _ ihA ihB => exact .pi ihA ihB
      | self0 hp hm _ ih => exact .self0 hp hm ih
      | selfIdx _ hp hm0 hm1 _ ihI ih => exact .selfIdx ihI hp hm0 hm1 ih
      | selfFamApp _ ih => exact .selfFamApp ih
      | constLamApp _ hTc ih => exact .constLamApp ih hTc
    exact aux [none] B hBwf
  have hf_a : StratTyped Γ (.app (.var 0) (.var 3))
      (.pi (B.inst1 (.var 3)) (.app (.var 2) (.app (.app sPair (.var 4)) (.var 0)))) := by
    have hsubP' : sPair.sub (Subst.up (fun | 0 => STerm.var 3 | i + 1 => STerm.var i)) = sPair := closed_sub sPair_closed _
    have hinst' : (STerm.pi B (.app (.var 3) (.app (.app sPair (.var 1)) (.var 0)))).inst1 (.var 3) =
        .pi (B.inst1 (.var 3)) (.app (.var 2) (.app (.app sPair (.var 4)) (.var 0))) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren, hsubP']
    exact hinst' ▸ StratTyped.appVal (ℓ := ℓ + 1) hAa rfl hv0 hv3
      (.pi hBwf_Γ (by rw [hBa]; exact .varFam (i := 3) (n := 1) (args := [.app (.app sPair (.var 1)) (.var 0)]) rfl rfl))
  have hBinst : B.inst1 (.var 3) = B.ren (· + 3) := by
    rw [STerm.inst1, ren_eq_sub]
    exact sub_ext_closedBool hBc (fun j hj => by cases j with | zero => rfl | succ m => omega)
  rw [hBinst] at hf_a
  have hfab : StratTyped Γ (.app (.app (.var 0) (.var 3)) (.var 2))
      (.app (.var 1) (.app (.app sPair (.var 3)) (.var 2))) := by
    have hsubP' : sPair.sub (fun | 0 => STerm.var 2 | i + 1 => STerm.var i) = sPair := closed_sub sPair_closed _
    have hinst' : (STerm.app (.var 2) (.app (.app sPair (.var 4)) (.var 0))).inst1 (.var 2) =
        .app (.var 1) (.app (.app sPair (.var 3)) (.var 2)) := by
      simp [STerm.inst1, STerm.sub, hsubP']
    exact hinst' ▸ StratTyped.appVal (ℓ := ℓ + 1) (by rw [tyArity_ren, hBa]) rfl hf_a hv2
      (.varFam (i := 2) (n := 1) (args := [.app (.app sPair (.var 4)) (.var 0)]) rfl rfl)
  have hsteps_pair : Steps (.app (.app sPair (.var 3)) (.var 2)) selfShiftedP := by
    have p1 : Step (.app (.app sPair (.var 3)) (.var 2))
        (.app (.lam (.selfIn (.lam (.lam (.app (.app (.var 0) (.var 6)) (.var 2)))))) (.var 2)) := by
      refine .app_f ?_
      have hi : (STerm.lam (.selfIn (.lam (.lam (.app (.app (.var 0) (.var 3)) (.var 2)))))).inst1 (.var 3) =
          .lam (.selfIn (.lam (.lam (.app (.app (.var 0) (.var 6)) (.var 2))))) := rfl
      exact hi ▸ Step.beta
    have p2 : Step (.app (.lam (.selfIn (.lam (.lam (.app (.app (.var 0) (.var 6)) (.var 2)))))) (.var 2))
        selfShiftedP := by
      have hi : (STerm.selfIn (.lam (.lam (.app (.app (.var 0) (.var 6)) (.var 2))))).inst1 (.var 2) =
          selfShiftedP := rfl
      exact hi ▸ Step.beta
    exact .step p1 (.step p2 .refl)
  exact StratTyped.convVarFam (i := 1) (n := 1) (xs := [.app (.app sPair (.var 3)) (.var 2)])
    (ys := [selfShiftedP]) hfab rfl rfl (.cons (conv_of_steps hsteps_pair) .nil)

theorem sSigmaInd_typed {ℓ : Nat} {A B : STerm}
    (hAwf : TyWF (ℓ + 1) [] A) (hAc : A.closedBool 0 = true) (hAa : A.tyArity = none)
    (hBwf : TyWF (ℓ + 1) [none] B) (hBc : B.closedBool 1 = true) (hBa : B.tyArity = none)
    (hSclosed : (SSigma ℓ A B).closedBool 0 = true) :
    StratTyped [] sSigmaInd
      (.pi (.pi (SSigma ℓ A B) (.univ ℓ))
        (.pi (.pi A (.pi B (.app (.var 2) (.app (.app sPair (.var 1)) (.var 0)))))
          (.pi (SSigma ℓ A B) (.app (.var 2) (.var 0))))) := by
  have hS0 := sSigma_tyWF hAwf hAc hAa hBwf hBc hBa
  have hP0 : TyWF (ℓ + 1) [] (.pi (SSigma ℓ A B) (.univ ℓ)) := .pi hS0 (.univ (Nat.lt_succ_self ℓ))
  have hAw1 := tyWF_closed_weak hAwf [some 1]
  have hBw1 : TyWF (ℓ + 1) (A.tyArity :: some 1 :: []) B := by
    rw [hAa]
    have aux : ∀ (Δ0 : List (Option Nat)) (U : STerm), TyWF (ℓ + 1) Δ0 U → TyWF (ℓ + 1) (Δ0 ++ [some 1]) U := by
      intro Δ0 U hu
      induction hu with
      | univ hk => exact .univ hk
      | @varFam Δ1 i n args hi hl =>
        have hlt : i < Δ1.length := (List.getElem?_eq_some_iff.mp hi).1
        exact .varFam (by rw [List.getElem?_append_left hlt]; exact hi) hl
      | pi _ _ ihA ihB => exact .pi ihA ihB
      | self0 hp hm _ ih => exact .self0 hp hm ih
      | selfIdx _ hp hm0 hm1 _ ihI ih => exact .selfIdx ihI hp hm0 hm1 ih
      | selfFamApp _ ih => exact .selfFamApp ih
      | constLamApp _ hTc ih => exact .constLamApp ih hTc
    exact aux [none] B hBwf
  have hF1 : TyWF (ℓ + 1) [some 1]
      (.pi A (.pi B (.app (.var 2) (.app (.app sPair (.var 1)) (.var 0))))) := by
    refine .pi hAw1 (.pi hBw1 ?_)
    rw [hAa, hBa]
    exact .varFam (i := 2) (n := 1) (args := [.app (.app sPair (.var 1)) (.var 0)]) rfl rfl
  have hS2 := tyWF_closed_weak hS0 [none, some 1]
  have hS3 := tyWF_closed_weak hS0 [none, none, some 1]
  have hFa : (STerm.pi A (.pi B (.app (.var 2) (.app (.app sPair (.var 1)) (.var 0))))).tyArity = none := rfl
  refine .lam hP0 (.pi hF1 (by rw [hFa]; exact .pi hS2 (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl))) ?_
  refine .lam hF1 (by rw [hFa]; exact .pi hS2 (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl)) ?_
  refine .lam hS2 (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl) ?_
  let Fty := STerm.pi A (.pi B (.app (.var 2) (.app (.app sPair (.var 1)) (.var 0))))
  let Γ := [SSigma ℓ A B, Fty, .pi (SSigma ℓ A B) (.univ ℓ)]
  have hv0 : StratTyped Γ (.var 0) (SSigma ℓ A B) := by
    have hr : (SSigma ℓ A B).ren (· + 1) = SSigma ℓ A B := closed_ren hSclosed _
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 0) rfl
  have hv1 : StratTyped Γ (.var 1) (.pi A (.pi B (.app (.var 4) (.app (.app sPair (.var 1)) (.var 0))))) := by
    have hrA : A.ren (· + 2) = A := closed_ren hAc _
    have hrB : B.ren (Ren.up (· + 2)) = B := by
      rw [ren_eq_sub]; exact closedBool_sub hBc (fun i hi => by cases i with | zero => rfl | succ j => omega)
    have hrP : sPair.ren (Ren.up (Ren.up (· + 2))) = sPair := closed_ren sPair_closed _
    have hr : Fty.ren (· + 2) = .pi A (.pi B (.app (.var 4) (.app (.app sPair (.var 1)) (.var 0)))) := by
      simp [Fty, STerm.ren, hrA, hrB, hrP, Ren.up]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 1) rfl
  have hv2 : StratTyped Γ (.var 2) (.pi (SSigma ℓ A B) (.univ ℓ)) := by
    have hr : (STerm.pi (SSigma ℓ A B) (.univ ℓ)).ren (· + 3) = .pi (SSigma ℓ A B) (.univ ℓ) := by
      simp [STerm.ren, closed_ren hSclosed]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 2) rfl
  have hout : StratTyped Γ (.selfOut (.var 0))
      (.pi (.pi (SSigma ℓ A B) (.univ ℓ)) (.pi Fty (.app (.var 1) (.var 2)))) := by
    have hsubA : A.sub (Subst.up (fun | 0 => STerm.var 0 | 1 => SSigma ℓ A B | i + 2 => STerm.var i)) = A :=
      closed_sub hAc _
    have hsubB : B.sub (Subst.up (Subst.up (fun | 0 => STerm.var 0 | 1 => SSigma ℓ A B | i + 2 => STerm.var i))) = B :=
      closedBool_sub hBc (fun i hi => by cases i with | zero => rfl | succ j => omega)
    have hsubP : sPair.sub (Subst.up (Subst.up (Subst.up (fun | 0 => STerm.var 0 | 1 => SSigma ℓ A B | i + 2 => STerm.var i)))) = sPair :=
      closed_sub sPair_closed _
    have hinst : (SSigmaBody ℓ A B).inst2 (.var 0) (SSigma ℓ A B) =
        .pi (.pi (SSigma ℓ A B) (.univ ℓ)) (.pi Fty (.app (.var 1) (.var 2))) := by
      simp [SSigmaBody, Fty, STerm.inst2, STerm.sub, Subst.up, STerm.ren, hsubA, hsubB, hsubP]
    exact hinst ▸ StratTyped.selfOut0 (ℓ := ℓ + 1) rfl hS3 hv0
  have hF_ctx : TyWF (ℓ + 1) [some 1, none, none, some 1] Fty := by
    have hAw' := tyWF_closed_weak hAwf [some 1, none, none, some 1]
    have hBw' : TyWF (ℓ + 1) (A.tyArity :: some 1 :: none :: none :: some 1 :: []) B := by
      rw [hAa]
      have aux : ∀ (Δ0 : List (Option Nat)) (U : STerm), TyWF (ℓ + 1) Δ0 U →
          TyWF (ℓ + 1) (Δ0 ++ [some 1, none, none, some 1]) U := by
        intro Δ0 U hu
        induction hu with
        | univ hk => exact .univ hk
        | @varFam Δ1 i n args hi hl =>
          have hlt : i < Δ1.length := (List.getElem?_eq_some_iff.mp hi).1
          exact .varFam (by rw [List.getElem?_append_left hlt]; exact hi) hl
        | pi _ _ ihA ihB => exact .pi ihA ihB
        | self0 hp hm _ ih => exact .self0 hp hm ih
        | selfIdx _ hp hm0 hm1 _ ihI ih => exact .selfIdx ihI hp hm0 hm1 ih
        | selfFamApp _ ih => exact .selfFamApp ih
        | constLamApp _ hTc ih => exact .constLamApp ih hTc
      exact aux [none] B hBwf
    refine .pi hAw' (.pi hBw' ?_)
    rw [hAa, hBa]
    exact .varFam (i := 2) (n := 1) (args := [.app (.app sPair (.var 1)) (.var 0)]) rfl rfl
  have ha1 : StratTyped Γ (.app (.selfOut (.var 0)) (.var 2))
      (.pi (.pi A (.pi B (.app (.var 4) (.app (.app sPair (.var 1)) (.var 0))))) (.app (.var 3) (.var 1))) := by
    have hsubA : A.sub (fun | 0 => STerm.var 2 | i + 1 => STerm.var i) = A := closed_sub hAc _
    have hsubB : B.sub (Subst.up (fun | 0 => STerm.var 2 | i + 1 => STerm.var i)) = B :=
      closedBool_sub hBc (fun i hi => by cases i with | zero => rfl | succ j => omega)
    have hsubP : sPair.sub (Subst.up (Subst.up (fun | 0 => STerm.var 2 | i + 1 => STerm.var i))) = sPair :=
      closed_sub sPair_closed _
    have hinst : (STerm.pi Fty (.app (.var 1) (.var 2))).inst1 (.var 2) =
        .pi (.pi A (.pi B (.app (.var 4) (.app (.app sPair (.var 1)) (.var 0))))) (.app (.var 3) (.var 1)) := by
      simp [Fty, STerm.inst1, STerm.sub, Subst.up, STerm.ren, hsubA, hsubB, hsubP]
    exact hinst ▸ StratTyped.appFamVar (ar := 1) (ℓ := ℓ + 1) rfl hout hv2 rfl
      (.pi hF_ctx (by rw [hFa]; exact .varFam (i := 1) (n := 1) (args := [.var 2]) rfl rfl))
  have ha2 : StratTyped Γ (.app (.app (.selfOut (.var 0)) (.var 2)) (.var 1)) (.app (.var 2) (.var 0)) := by
    have hinst : (STerm.app (.var 3) (.var 1)).inst1 (.var 1) = .app (.var 2) (.var 0) := rfl
    exact hinst ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl ha1 hv1
      (.varFam (i := 3) (n := 1) (args := [.var 1]) rfl rfl)
  exact ha2

theorem sSigmaInd_beta (P f a b : STerm) :
    Steps (.app (.app (.app sSigmaInd P) f) (.app (.app sPair a) b)) (.app (.app f a) b) := by
  have hInd : Steps (.app (.app (.app sSigmaInd P) f) (.app (.app sPair a) b))
      (.app (.app (.selfOut (.app (.app sPair a) b)) P) f) := by
    have s1 : Step (.app (.app (.app sSigmaInd P) f) (.app (.app sPair a) b))
        (.app (.app (.lam (.lam (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) (.var 1)))) f) (.app (.app sPair a) b)) := by
      refine .app_f (.app_f ?_)
      have hi : (STerm.lam (.lam (.app (.app (.selfOut (.var 0)) (.var 2)) (.var 1)))).inst1 P =
          .lam (.lam (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) (.var 1))) := by
        simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren]
      exact hi ▸ Step.beta
    have s2 : Step (.app (.app (.lam (.lam (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) (.var 1)))) f) (.app (.app sPair a) b))
        (.app (.lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (f.ren Nat.succ))) (.app (.app sPair a) b)) := by
      refine .app_f ?_
      have hi : (STerm.lam (.app (.app (.selfOut (.var 0)) ((P.ren Nat.succ).ren Nat.succ)) (.var 1))).inst1 f =
          .lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (f.ren Nat.succ)) := by
        simp only [STerm.inst1, STerm.sub, Subst.up, sub_ren]
        congr 1; congr 1; congr 1
        have hc : (Subst.up (fun | 0 => f | i + 1 => STerm.var i) ∘ Nat.succ) ∘ Nat.succ =
            fun i => STerm.var (i + 1) := funext fun _ => rfl
        simp only [hc, ← ren_eq_sub]
      exact hi ▸ Step.beta
    have s3 : Step (.app (.lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (f.ren Nat.succ))) (.app (.app sPair a) b))
        (.app (.app (.selfOut (.app (.app sPair a) b)) P) f) := by
      have hi : (STerm.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (f.ren Nat.succ)).inst1 (.app (.app sPair a) b) =
          .app (.app (.selfOut (.app (.app sPair a) b)) P) f := by
        simp [STerm.inst1, STerm.sub, sub_ren_inst1]
      exact hi ▸ Step.beta
    exact .step s1 (.step s2 (.step s3 .refl))
  have hPair : Steps (.app (.app sPair a) b)
      (.selfIn (.lam (.lam (.app (.app (.var 0) ((a.ren Nat.succ).ren Nat.succ)) ((b.ren Nat.succ).ren Nat.succ))))) := by
    have p1 : Step (.app (.app sPair a) b)
        (.app (.lam (.selfIn (.lam (.lam (.app (.app (.var 0) (((a.ren Nat.succ).ren Nat.succ).ren Nat.succ)) (.var 2)))))) b) := by
      refine .app_f ?_
      have hi : (STerm.lam (.selfIn (.lam (.lam (.app (.app (.var 0) (.var 3)) (.var 2)))))).inst1 a =
          .lam (.selfIn (.lam (.lam (.app (.app (.var 0) (((a.ren Nat.succ).ren Nat.succ).ren Nat.succ)) (.var 2))))) := by
        simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren]
      exact hi ▸ Step.beta
    have p2 : Step (.app (.lam (.selfIn (.lam (.lam (.app (.app (.var 0) (((a.ren Nat.succ).ren Nat.succ).ren Nat.succ)) (.var 2)))))) b)
        (.selfIn (.lam (.lam (.app (.app (.var 0) ((a.ren Nat.succ).ren Nat.succ)) ((b.ren Nat.succ).ren Nat.succ))))) := by
      have hi : (STerm.selfIn (.lam (.lam (.app (.app (.var 0) (((a.ren Nat.succ).ren Nat.succ).ren Nat.succ)) (.var 2))))).inst1 b =
          .selfIn (.lam (.lam (.app (.app (.var 0) ((a.ren Nat.succ).ren Nat.succ)) ((b.ren Nat.succ).ren Nat.succ)))) := by
        simp only [STerm.inst1, STerm.sub, Subst.up, sub_ren]
        congr 1; congr 1; congr 1; congr 1; congr 1
        have hc : ((Subst.up (Subst.up (fun | 0 => b | i + 1 => STerm.var i)) ∘ Nat.succ) ∘ Nat.succ) ∘ Nat.succ =
            fun i => STerm.var (i + 2) := funext fun _ => rfl
        rw [hc, ← ren_eq_sub, ren_comp]; rfl
      exact hi ▸ Step.beta
    exact .step p1 (.step p2 .refl)
  refine steps_trans hInd (steps_trans (steps_app_f (steps_app_f (steps_selfOut hPair))) ?_)
  have e1 : Step (.app (.app (.selfOut (.selfIn (.lam (.lam (.app (.app (.var 0) ((a.ren Nat.succ).ren Nat.succ)) ((b.ren Nat.succ).ren Nat.succ)))))) P) f)
      (.app (.app (.lam (.lam (.app (.app (.var 0) ((a.ren Nat.succ).ren Nat.succ)) ((b.ren Nat.succ).ren Nat.succ)))) P) f) :=
    .app_f (.app_f Step.selfBeta)
  have e2 : Step (.app (.app (.lam (.lam (.app (.app (.var 0) ((a.ren Nat.succ).ren Nat.succ)) ((b.ren Nat.succ).ren Nat.succ)))) P) f)
      (.app (.lam (.app (.app (.var 0) (a.ren Nat.succ)) (b.ren Nat.succ))) f) := by
    refine .app_f ?_
    have hi : (STerm.lam (.app (.app (.var 0) ((a.ren Nat.succ).ren Nat.succ)) ((b.ren Nat.succ).ren Nat.succ))).inst1 P =
        .lam (.app (.app (.var 0) (a.ren Nat.succ)) (b.ren Nat.succ)) := by
      simp only [STerm.inst1, STerm.sub, Subst.up, sub_ren]
      have hc : (Subst.up (fun | 0 => P | i + 1 => STerm.var i) ∘ Nat.succ) ∘ Nat.succ =
          fun i => STerm.var (i + 1) := funext fun _ => rfl
      simp only [hc, ← ren_eq_sub]
    exact hi ▸ Step.beta
  have e3 : Step (.app (.lam (.app (.app (.var 0) (a.ren Nat.succ)) (b.ren Nat.succ))) f)
      (.app (.app f a) b) := by
    have hi : (STerm.app (.app (.var 0) (a.ren Nat.succ)) (b.ren Nat.succ)).inst1 f =
        .app (.app f a) b := by
      simp [STerm.inst1, STerm.sub, sub_ren_inst1]
    exact hi ▸ Step.beta
  exact .step e1 (.step e2 (.step e3 .refl))

-- ----------------------------------------------------------------------------
-- 4.5 SNat (`sZero`, `sSucc`), `SNat.ind` & Both β-Computation Rules!
-- ----------------------------------------------------------------------------
def sNatInd : STerm :=
  .lam (.lam (.lam (.lam (.app (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2)) (.var 1)))))
def sZero : STerm := .selfIn (.lam (.lam (.lam (.var 1))))
def sSucc : STerm :=
  .lam (.selfIn (.lam (.lam (.lam
    (.app (.app (.var 0) (.var 3))
      (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) (.var 3)))))))

def SNatBody (ℓ : Nat) : STerm :=
  .pi (.pi (.var 1) (.univ ℓ))
    (.pi (.app (.var 0) sZero)
      (.pi (.pi (.var 3) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1)))))
        (.app (.var 2) (.var 3))))
def SNat (ℓ : Nat) : STerm := .self (SNatBody ℓ)

theorem sNat_pos (ℓ : Nat) : isPos 1 (SNatBody ℓ) = true := by
  simp [SNatBody, isPos, isNeg, STerm.occurs, sZero, sSucc, sNatInd]

theorem sNat_motive (ℓ : Nat) : isMotiveIdxOnly 0 (SNatBody ℓ) = true := by
  simp [SNatBody, isMotiveIdxOnly, argIdxOnly, STerm.occurs, sZero, sSucc, sNatInd, splitApps, splitAppsAux]

theorem sNat_tyWF (ℓ : Nat) : TyWF (ℓ + 1) [] (SNat ℓ) := by
  refine .self0 (sNat_pos ℓ) (sNat_motive ℓ) ?_
  refine .pi (.pi (.varFam (i := 1) (n := 0) (args := []) rfl rfl) (.univ (Nat.lt_succ_self ℓ))) ?_
  refine .pi (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl) ?_
  refine .pi (.pi (.varFam (i := 3) (n := 0) (args := []) rfl rfl)
                  (.pi (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl)
                       (.varFam (i := 3) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl))) ?_
  exact .varFam (i := 2) (n := 1) (args := [.var 3]) rfl rfl

theorem sNat_closed (ℓ : Nat) : (SNat ℓ).closedBool 0 = true := by
  simp [SNat, SNatBody, sZero, sSucc, sNatInd, STerm.closedBool]

theorem sNatInd_closed : sNatInd.closedBool 0 = true := by decide
theorem sSucc_closed : sSucc.closedBool 0 = true := by decide

theorem sZero_typed (ℓ : Nat) : StratTyped [] sZero (SNat ℓ) := by
  refine .selfIn0 rfl (sNat_tyWF ℓ) ?_
  have hinst : (SNatBody ℓ).inst2 sZero (SNat ℓ) =
      .pi (.pi (SNat ℓ) (.univ ℓ))
        (.pi (.app (.var 0) sZero)
          (.pi (.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1)))))
            (.app (.var 2) sZero))) := by
    simp [SNatBody, STerm.inst2, STerm.sub, Subst.up, STerm.ren, Ren.up, sZero, closed_sub sSucc_closed,
      closed_ren (sNat_closed ℓ)]
  change StratTyped [] (.lam (.lam (.lam (.var 1)))) ((SNatBody ℓ).inst2 sZero (SNat ℓ))
  rw [hinst]
  have hN0 := sNat_tyWF ℓ
  have hP0 : TyWF (ℓ + 1) [] (.pi (SNat ℓ) (.univ ℓ)) := .pi hN0 (.univ (Nat.lt_succ_self ℓ))
  have hN2 := tyWF_closed_weak hN0 [none, some 1]
  have hStep : TyWF (ℓ + 1) [none, some 1]
      (.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1))))) :=
    .pi hN2 (.pi (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl)
                 (.varFam (i := 3) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl))
  refine .lam hP0 (.pi (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl)
                       (.pi hStep (.varFam (i := 2) (n := 1) (args := [sZero]) rfl rfl))) ?_
  refine .lam (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl)
              (.pi hStep (.varFam (i := 2) (n := 1) (args := [sZero]) rfl rfl)) ?_
  refine .lam hStep (.varFam (i := 2) (n := 1) (args := [sZero]) rfl rfl) ?_
  have hv1 : StratTyped [.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1)))),
                         .app (.var 0) sZero, .pi (SNat ℓ) (.univ ℓ)]
      (.var 1) (.app (.var 2) sZero) := by
    have hr : (STerm.app (.var 0) sZero).ren (· + 2) = .app (.var 2) sZero := rfl
    exact hr ▸ StratTyped.var (i := 1) rfl
  exact hv1

theorem sNatInd_typed_ctx (ℓ : Nat) (Γ : List STerm) :
    StratTyped Γ sNatInd
      (.pi (.pi (SNat ℓ) (.univ ℓ))
        (.pi (.app (.var 0) sZero)
          (.pi (.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1)))))
            (.pi (SNat ℓ) (.app (.var 3) (.var 0)))))) := by
  have hN0 := sNat_tyWF ℓ
  let Sty := STerm.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1))))
  have hP0 : TyWF (ℓ + 1) (ctxKinds Γ) (.pi (SNat ℓ) (.univ ℓ)) :=
    .pi (tyWF_closed_weak hN0 _) (.univ (Nat.lt_succ_self ℓ))
  have hStep : TyWF (ℓ + 1) (none :: some 1 :: ctxKinds Γ) Sty :=
    .pi (tyWF_closed_weak hN0 _)
        (.pi (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl)
             (.varFam (i := 3) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl))
  refine .lam hP0 (.pi (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl)
                       (.pi hStep (.pi (tyWF_closed_weak hN0 _) (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl)))) ?_
  refine .lam (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl)
              (.pi hStep (.pi (tyWF_closed_weak hN0 _) (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl))) ?_
  refine .lam hStep (.pi (tyWF_closed_weak hN0 _) (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl)) ?_
  refine .lam (tyWF_closed_weak hN0 _) (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl) ?_
  let Γ2 := SNat ℓ :: Sty :: .app (.var 0) sZero :: .pi (SNat ℓ) (.univ ℓ) :: Γ
  have hv0 : StratTyped Γ2 (.var 0) (SNat ℓ) := by
    have hr : (SNat ℓ).ren (· + 1) = SNat ℓ := closed_ren (sNat_closed ℓ) _
    exact hr ▸ StratTyped.var (Γ := Γ2) (i := 0) rfl
  have hv1 : StratTyped Γ2 (.var 1)
      (.pi (SNat ℓ) (.pi (.app (.var 4) (.var 0)) (.app (.var 5) (.app sSucc (.var 1))))) := by
    have hr : Sty.ren (· + 2) =
        .pi (SNat ℓ) (.pi (.app (.var 4) (.var 0)) (.app (.var 5) (.app sSucc (.var 1)))) := by
      simp [Sty, STerm.ren, Ren.up, closed_ren (sNat_closed ℓ), closed_ren sSucc_closed]
    exact hr ▸ StratTyped.var (Γ := Γ2) (i := 1) rfl
  have hv2 : StratTyped Γ2 (.var 2) (.app (.var 3) sZero) := by
    have hr : (STerm.app (.var 0) sZero).ren (· + 3) = .app (.var 3) sZero := rfl
    exact hr ▸ StratTyped.var (Γ := Γ2) (i := 2) rfl
  have hv3 : StratTyped Γ2 (.var 3) (.pi (SNat ℓ) (.univ ℓ)) := by
    have hr : (STerm.pi (SNat ℓ) (.univ ℓ)).ren (· + 4) = .pi (SNat ℓ) (.univ ℓ) := by
      simp [STerm.ren, closed_ren (sNat_closed ℓ)]
    exact hr ▸ StratTyped.var (Γ := Γ2) (i := 3) rfl
  have hout : StratTyped Γ2 (.selfOut (.var 0))
      (.pi (.pi (SNat ℓ) (.univ ℓ)) (.pi (.app (.var 0) sZero) (.pi Sty (.app (.var 2) (.var 3))))) := by
    have hinst : (SNatBody ℓ).inst2 (.var 0) (SNat ℓ) =
        .pi (.pi (SNat ℓ) (.univ ℓ)) (.pi (.app (.var 0) sZero) (.pi Sty (.app (.var 2) (.var 3)))) := by
      simp [SNatBody, Sty, STerm.inst2, STerm.sub, Subst.up, STerm.ren, sZero, closed_sub sSucc_closed,
        closed_ren (sNat_closed ℓ)]
    exact hinst ▸ StratTyped.selfOut0 (ℓ := ℓ + 1) rfl (tyWF_closed_weak hN0 _) hv0
  have ha1 : StratTyped Γ2 (.app (.selfOut (.var 0)) (.var 3))
      (.pi (.app (.var 3) sZero)
        (.pi (.pi (SNat ℓ) (.pi (.app (.var 5) (.var 0)) (.app (.var 6) (.app sSucc (.var 1)))))
          (.app (.var 5) (.var 2)))) := by
    have hinst : (STerm.pi (.app (.var 0) sZero) (.pi Sty (.app (.var 2) (.var 3)))).inst1 (.var 3) =
        .pi (.app (.var 3) sZero)
          (.pi (.pi (SNat ℓ) (.pi (.app (.var 5) (.var 0)) (.app (.var 6) (.app sSucc (.var 1)))))
            (.app (.var 5) (.var 2))) := by
      simp [Sty, STerm.inst1, STerm.sub, Subst.up, STerm.ren, sZero, closed_sub (sNat_closed ℓ), closed_sub sSucc_closed]
    exact hinst ▸ StratTyped.appFamVar (ar := 1) (ℓ := ℓ + 1) rfl hout hv3 rfl
      (.pi (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl)
           (.pi (.pi (tyWF_closed_weak hN0 _) (.pi (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl)
                (.varFam (i := 3) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl)))
                (.varFam (i := 2) (n := 1) (args := [.var 3]) rfl rfl)))
  have ha2 : StratTyped Γ2 (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2))
      (.pi (.pi (SNat ℓ) (.pi (.app (.var 4) (.var 0)) (.app (.var 5) (.app sSucc (.var 1)))))
        (.app (.var 4) (.var 1))) := by
    have hinst : (STerm.pi (.pi (SNat ℓ) (.pi (.app (.var 5) (.var 0)) (.app (.var 6) (.app sSucc (.var 1)))))
        (.app (.var 5) (.var 2))).inst1 (.var 2) =
        .pi (.pi (SNat ℓ) (.pi (.app (.var 4) (.var 0)) (.app (.var 5) (.app sSucc (.var 1)))))
          (.app (.var 4) (.var 1)) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren, closed_sub (sNat_closed ℓ), closed_sub sSucc_closed]
    exact hinst ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl ha1 hv2
      (.pi (.pi (tyWF_closed_weak hN0 _) (.pi (.varFam (i := 5) (n := 1) (args := [.var 0]) rfl rfl)
           (.varFam (i := 6) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl)))
           (.varFam (i := 5) (n := 1) (args := [.var 2]) rfl rfl))
  have ha3 : StratTyped Γ2 (.app (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2)) (.var 1))
      (.app (.var 3) (.var 0)) := by
    have hinst : (STerm.app (.var 4) (.var 1)).inst1 (.var 1) = .app (.var 3) (.var 0) := rfl
    exact hinst ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl ha2 hv1
      (.varFam (i := 4) (n := 1) (args := [.var 1]) rfl rfl)
  exact ha3

theorem sNatInd_typed (ℓ : Nat) :
    StratTyped [] sNatInd
      (.pi (.pi (SNat ℓ) (.univ ℓ))
        (.pi (.app (.var 0) sZero)
          (.pi (.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1)))))
            (.pi (SNat ℓ) (.app (.var 3) (.var 0)))))) :=
  sNatInd_typed_ctx ℓ []

-- Both β-computation rules for `SNat.ind`!
theorem sNatInd_zero (P z s : STerm) :
    Steps (.app (.app (.app (.app sNatInd P) z) s) sZero) z :=
  sBoolInd_true P z s

theorem sNatInd_succ (P z s n : STerm) :
    Steps (.app (.app (.app (.app sNatInd P) z) s) (.app sSucc n))
          (.app (.app s n) (.app (.app (.app (.app sNatInd P) z) s) n)) := by
  refine steps_trans (elim4_steps P z s (.app sSucc n)) ?_
  let n3 := ((n.ren Nat.succ).ren Nat.succ).ren Nat.succ
  let n2 := (n.ren Nat.succ).ren Nat.succ
  let P2 := (P.ren Nat.succ).ren Nat.succ
  have hsn : Step (.app sSucc n)
      (.selfIn (.lam (.lam (.lam
        (.app (.app (.var 0) n3)
          (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) n3)))))) := by
    have hi : (STerm.selfIn (.lam (.lam (.lam
        (.app (.app (.var 0) (.var 3))
          (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) (.var 3))))))).inst1 n =
        .selfIn (.lam (.lam (.lam
          (.app (.app (.var 0) n3)
            (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) n3))))) := by
      simp [n3, STerm.inst1, STerm.sub, Subst.up, STerm.ren, closed_sub sNatInd_closed]
    exact hi ▸ Step.beta
  have s1 : Step (.app (.app (.app (.selfOut (.app sSucc n)) P) z) s)
      (.app (.app (.app (.selfOut (.selfIn (.lam (.lam (.lam
        (.app (.app (.var 0) n3)
          (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) n3))))))) P) z) s) :=
    .app_f (.app_f (.app_f (.selfOut hsn)))
  have s2 : Step (.app (.app (.app (.selfOut (.selfIn (.lam (.lam (.lam
        (.app (.app (.var 0) n3)
          (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) n3))))))) P) z) s)
      (.app (.app (.app (.lam (.lam (.lam
        (.app (.app (.var 0) n3)
          (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) n3))))) P) z) s) :=
    .app_f (.app_f (.app_f Step.selfBeta))
  have s3 : Step (.app (.app (.app (.lam (.lam (.lam
        (.app (.app (.var 0) n3)
          (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) n3))))) P) z) s)
      (.app (.app (.lam (.lam
        (.app (.app (.var 0) n2)
          (.app (.app (.app (.app sNatInd P2) (.var 1)) (.var 0)) n2)))) z) s) := by
    refine .app_f (.app_f ?_)
    have hi : (STerm.lam (.lam
        (.app (.app (.var 0) n3)
          (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) n3)))).inst1 P =
        .lam (.lam
          (.app (.app (.var 0) n2)
            (.app (.app (.app (.app sNatInd P2) (.var 1)) (.var 0)) n2))) := by
      simp only [n3, n2, P2, STerm.inst1, STerm.sub, Subst.up, sub_ren, closed_sub sNatInd_closed]
      have hc : ((Subst.up (Subst.up (fun | 0 => P | i + 1 => STerm.var i)) ∘ Nat.succ) ∘ Nat.succ) ∘ Nat.succ =
          fun i => STerm.var (i + 2) := funext fun _ => rfl
      simp only [hc, ← ren_eq_sub, ren_comp]; rfl
    exact hi ▸ Step.beta
  have s4 : Step (.app (.app (.lam (.lam
        (.app (.app (.var 0) n2)
          (.app (.app (.app (.app sNatInd P2) (.var 1)) (.var 0)) n2)))) z) s)
      (.app (.lam
        (.app (.app (.var 0) (n.ren Nat.succ))
          (.app (.app (.app (.app sNatInd (P.ren Nat.succ)) (z.ren Nat.succ)) (.var 0)) (n.ren Nat.succ)))) s) := by
    refine .app_f ?_
    have hi : (STerm.lam
        (.app (.app (.var 0) n2)
          (.app (.app (.app (.app sNatInd P2) (.var 1)) (.var 0)) n2))).inst1 z =
        .lam (.app (.app (.var 0) (n.ren Nat.succ))
          (.app (.app (.app (.app sNatInd (P.ren Nat.succ)) (z.ren Nat.succ)) (.var 0)) (n.ren Nat.succ))) := by
      simp only [n2, P2, STerm.inst1, STerm.sub, Subst.up, sub_ren, closed_sub sNatInd_closed]
      have hc : (Subst.up (fun | 0 => z | i + 1 => STerm.var i) ∘ Nat.succ) ∘ Nat.succ =
          fun i => STerm.var (i + 1) := funext fun _ => rfl
      simp only [hc, ← ren_eq_sub]
    exact hi ▸ Step.beta
  have s5 : Step (.app (.lam
        (.app (.app (.var 0) (n.ren Nat.succ))
          (.app (.app (.app (.app sNatInd (P.ren Nat.succ)) (z.ren Nat.succ)) (.var 0)) (n.ren Nat.succ)))) s)
      (.app (.app s n) (.app (.app (.app (.app sNatInd P) z) s) n)) := by
    have hi : (STerm.app (.app (.var 0) (n.ren Nat.succ))
        (.app (.app (.app (.app sNatInd (P.ren Nat.succ)) (z.ren Nat.succ)) (.var 0)) (n.ren Nat.succ))).inst1 s =
        .app (.app s n) (.app (.app (.app (.app sNatInd P) z) s) n) := by
      simp [STerm.inst1, STerm.sub, sub_ren_inst1, closed_sub sNatInd_closed]
    exact hi ▸ Step.beta
  exact .step s1 (.step s2 (.step s3 (.step s4 (.step s5 .refl))))

-- `sSucc : SNat ℓ → SNat ℓ` well-typed in `StratTyped`!
theorem sSucc_typed (ℓ : Nat) : StratTyped [] sSucc (.pi (SNat ℓ) (SNat ℓ)) := by
  have hN0 := sNat_tyWF ℓ
  have hN1 := tyWF_closed_weak hN0 [none]
  refine .lam hN0 hN1 ?_
  refine .selfIn0 rfl hN1 ?_
  let bodySucc := STerm.lam (.lam (.lam
    (.app (.app (.var 0) (.var 3))
      (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) (.var 3)))))
  let selfShifted := STerm.selfIn (.lam (.lam (.lam
    (.app (.app (.var 0) (.var 6))
      (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) (.var 6))))))
  let Sty := STerm.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1))))
  have hinst : (SNatBody ℓ).inst2 (.selfIn bodySucc) (SNat ℓ) =
      .pi (.pi (SNat ℓ) (.univ ℓ)) (.pi (.app (.var 0) sZero) (.pi Sty (.app (.var 2) selfShifted))) := by
    simp [SNatBody, Sty, bodySucc, selfShifted, STerm.inst2, STerm.sub, Subst.up, STerm.ren, Ren.up,
      sZero, closed_sub sSucc_closed, closed_ren sNatInd_closed, closed_ren (sNat_closed ℓ)]
  change StratTyped [SNat ℓ] bodySucc ((SNatBody ℓ).inst2 (.selfIn bodySucc) (SNat ℓ))
  rw [hinst]
  have hP1 : TyWF (ℓ + 1) [none] (.pi (SNat ℓ) (.univ ℓ)) := .pi hN1 (.univ (Nat.lt_succ_self ℓ))
  have hStep : TyWF (ℓ + 1) [none, some 1, none] Sty :=
    .pi (tyWF_closed_weak hN0 _)
        (.pi (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl)
             (.varFam (i := 3) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl))
  refine .lam hP1 (.pi (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl)
                       (.pi hStep (.varFam (i := 2) (n := 1) (args := [selfShifted]) rfl rfl))) ?_
  refine .lam (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl)
              (.pi hStep (.varFam (i := 2) (n := 1) (args := [selfShifted]) rfl rfl)) ?_
  refine .lam hStep (.varFam (i := 2) (n := 1) (args := [selfShifted]) rfl rfl) ?_
  let Γ := [Sty, .app (.var 0) sZero, .pi (SNat ℓ) (.univ ℓ), SNat ℓ]
  have hv0 : StratTyped Γ (.var 0)
      (.pi (SNat ℓ) (.pi (.app (.var 3) (.var 0)) (.app (.var 4) (.app sSucc (.var 1))))) := by
    have hr : Sty.ren (· + 1) =
        .pi (SNat ℓ) (.pi (.app (.var 3) (.var 0)) (.app (.var 4) (.app sSucc (.var 1)))) := by
      simp [Sty, STerm.ren, Ren.up, closed_ren (sNat_closed ℓ), closed_ren sSucc_closed]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 0) rfl
  have hv1 : StratTyped Γ (.var 1) (.app (.var 2) sZero) := by
    have hr : (STerm.app (.var 0) sZero).ren (· + 2) = .app (.var 2) sZero := rfl
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 1) rfl
  have hv2 : StratTyped Γ (.var 2) (.pi (SNat ℓ) (.univ ℓ)) := by
    have hr : (STerm.pi (SNat ℓ) (.univ ℓ)).ren (· + 3) = .pi (SNat ℓ) (.univ ℓ) := by
      simp [STerm.ren, closed_ren (sNat_closed ℓ)]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 2) rfl
  have hv3 : StratTyped Γ (.var 3) (SNat ℓ) := by
    have hr : (SNat ℓ).ren (· + 4) = SNat ℓ := closed_ren (sNat_closed ℓ) _
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 3) rfl
  have hind0 := sNatInd_typed_ctx ℓ Γ
  have hind1 : StratTyped Γ (.app sNatInd (.var 2))
      (.pi (.app (.var 2) sZero)
        (.pi (.pi (SNat ℓ) (.pi (.app (.var 4) (.var 0)) (.app (.var 5) (.app sSucc (.var 1)))))
          (.pi (SNat ℓ) (.app (.var 5) (.var 0))))) := by
    have hi : (STerm.pi (.app (.var 0) sZero)
        (.pi (.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1)))))
          (.pi (SNat ℓ) (.app (.var 3) (.var 0))))).inst1 (.var 2) =
        .pi (.app (.var 2) sZero)
          (.pi (.pi (SNat ℓ) (.pi (.app (.var 4) (.var 0)) (.app (.var 5) (.app sSucc (.var 1)))))
            (.pi (SNat ℓ) (.app (.var 5) (.var 0)))) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren, sZero, closed_sub (sNat_closed ℓ), closed_sub sSucc_closed]
    exact hi ▸ StratTyped.appFamVar (ar := 1) (ℓ := ℓ + 1) rfl hind0 hv2 rfl
      (.pi (.varFam (i := 0) (n := 1) (args := [sZero]) rfl rfl)
           (.pi (.pi (tyWF_closed_weak hN0 _) (.pi (.varFam (i := 2) (n := 1) (args := [.var 0]) rfl rfl)
                (.varFam (i := 3) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl)))
                (.pi (tyWF_closed_weak hN0 _) (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl))))
  have hind2 : StratTyped Γ (.app (.app sNatInd (.var 2)) (.var 1))
      (.pi (.pi (SNat ℓ) (.pi (.app (.var 3) (.var 0)) (.app (.var 4) (.app sSucc (.var 1)))))
        (.pi (SNat ℓ) (.app (.var 4) (.var 0)))) := by
    have hi : (STerm.pi (.pi (SNat ℓ) (.pi (.app (.var 4) (.var 0)) (.app (.var 5) (.app sSucc (.var 1)))))
        (.pi (SNat ℓ) (.app (.var 5) (.var 0)))).inst1 (.var 1) =
        .pi (.pi (SNat ℓ) (.pi (.app (.var 3) (.var 0)) (.app (.var 4) (.app sSucc (.var 1)))))
          (.pi (SNat ℓ) (.app (.var 4) (.var 0))) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren, closed_sub (sNat_closed ℓ), closed_sub sSucc_closed]
    exact hi ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl hind1 hv1
      (.pi (.pi (tyWF_closed_weak hN0 _) (.pi (.varFam (i := 4) (n := 1) (args := [.var 0]) rfl rfl)
           (.varFam (i := 5) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl)))
           (.pi (tyWF_closed_weak hN0 _) (.varFam (i := 5) (n := 1) (args := [.var 0]) rfl rfl)))
  have hind3 : StratTyped Γ (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0))
      (.pi (SNat ℓ) (.app (.var 3) (.var 0))) := by
    have hi : (STerm.pi (SNat ℓ) (.app (.var 4) (.var 0))).inst1 (.var 0) =
        .pi (SNat ℓ) (.app (.var 3) (.var 0)) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren, closed_sub (sNat_closed ℓ)]
    exact hi ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl hind2 hv0
      (.pi (tyWF_closed_weak hN0 _) (.varFam (i := 4) (n := 1) (args := [.var 0]) rfl rfl))
  have hih : StratTyped Γ (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) (.var 3))
      (.app (.var 2) (.var 3)) := by
    have hi : (STerm.app (.var 3) (.var 0)).inst1 (.var 3) = .app (.var 2) (.var 3) := rfl
    exact hi ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl hind3 hv3
      (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl)
  have hs1 : StratTyped Γ (.app (.var 0) (.var 3))
      (.pi (.app (.var 2) (.var 3)) (.app (.var 3) (.app sSucc (.var 4)))) := by
    have hi : (STerm.pi (.app (.var 3) (.var 0)) (.app (.var 4) (.app sSucc (.var 1)))).inst1 (.var 3) =
        .pi (.app (.var 2) (.var 3)) (.app (.var 3) (.app sSucc (.var 4))) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren, closed_sub sSucc_closed]
    exact hi ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl hv0 hv3
      (.pi (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl)
           (.varFam (i := 4) (n := 1) (args := [.app sSucc (.var 1)]) rfl rfl))
  have hs2 : StratTyped Γ
      (.app (.app (.var 0) (.var 3)) (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) (.var 3)))
      (.app (.var 2) (.app sSucc (.var 3))) := by
    have hi : (STerm.app (.var 3) (.app sSucc (.var 4))).inst1
        (.app (.app (.app (.app sNatInd (.var 2)) (.var 1)) (.var 0)) (.var 3)) =
        .app (.var 2) (.app sSucc (.var 3)) := by
      simp [STerm.inst1, STerm.sub, closed_sub sSucc_closed]
    exact hi ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl hs1 hih
      (.varFam (i := 3) (n := 1) (args := [.app sSucc (.var 4)]) rfl rfl)
  have hstep_succ : Step (.app sSucc (.var 3)) selfShifted := by
    have hi : (STerm.selfIn bodySucc).inst1 (.var 3) = selfShifted := by
      simp [bodySucc, selfShifted, STerm.inst1, STerm.sub, Subst.up, STerm.ren, closed_sub sNatInd_closed]
    exact hi ▸ Step.beta
  exact StratTyped.convVarFam (i := 2) (n := 1) (xs := [.app sSucc (.var 3)]) (ys := [selfShifted])
    hs2 rfl rfl (.cons (conv_of_steps (steps_single hstep_succ)) .nil)

-- ----------------------------------------------------------------------------
-- 4.6 SEq (`sRefl`) + Full Dependent `SEq.J` + β-rule + `sTrue ≠ sFalse`!
-- ----------------------------------------------------------------------------
def sRefl : STerm := .selfIn (.lam (.lam (.var 0)))
def SEqBody (ℓ : Nat) (A a : STerm) : STerm :=
  .pi (.pi A (.pi (.app (.var 3) (.var 0)) (.univ ℓ)))
    (.pi (.app (.app (.var 0) a) sRefl) (.app (.app (.var 1) (.var 3)) (.var 2)))
def SEq (ℓ : Nat) (A a b : STerm) : STerm := .selfIdx A b (SEqBody ℓ A a)
def SEqFam (ℓ : Nat) (A a : STerm) : STerm := selfFam A (SEqBody ℓ A a)
def sEqJ : STerm :=
  .lam (.lam (.lam (.lam (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2)))))

theorem sRefl_closed : sRefl.closedBool 0 = true := by decide

theorem sEq_tyWF_ctx {ℓ k : Nat} {A a b : STerm} (Δ : List (Option Nat))
    (hAwf : TyWF k [] A) (hk : k ≤ ℓ + 1)
    (hAc : A.closedBool 0 = true) (hAa : A.tyArity = none)
    (hac : a.closedBool 0 = true) :
    TyWF (ℓ + 1) Δ (SEq ℓ A a b) := by
  have hno : ∀ (t : STerm) (m : Nat), t.closedBool 0 = true → t.occurs m = false := by
    intro t m ht
    have aux : ∀ (u : STerm) (d j : Nat), u.closedBool d = true → d ≤ j → u.occurs j = false := by
      intro u
      induction u with
      | var v =>
        intro d j hv hd; simp only [STerm.closedBool, decide_eq_true_eq] at hv
        simp only [STerm.occurs, beq_eq_false_iff_ne]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hd)
      | univ _ => intro _ _ _ _; rfl
      | pi X Y ihX ihY =>
        intro d j hv hd; simp only [STerm.closedBool, Bool.and_eq_true] at hv
        simp [STerm.occurs, ihX d j hv.1 hd, ihY (d + 1) (j + 1) hv.2 (Nat.add_le_add_right hd 1)]
      | self b ih => intro d j hv hd; exact ih (d + 2) (j + 2) hv (Nat.add_le_add_right hd 2)
      | selfIdx I i b ihI ihi ihb =>
        intro d j hv hd; simp only [STerm.closedBool, Bool.and_eq_true] at hv
        simp [STerm.occurs, ihI d j hv.1.1 hd, ihi d j hv.1.2 hd, ihb (d + 3) (j + 3) hv.2 (Nat.add_le_add_right hd 3)]
      | lam b ih => intro d j hv hd; exact ih (d + 1) (j + 1) hv (Nat.add_le_add_right hd 1)
      | app f a ihf iha =>
        intro d j hv hd; simp only [STerm.closedBool, Bool.and_eq_true] at hv
        simp [STerm.occurs, ihf d j hv.1 hd, iha d j hv.2 hd]
      | selfIn t ih => intro d j hv hd; exact ih d j hv hd
      | selfOut t ih => intro d j hv hd; exact ih d j hv hd
    exact aux t 0 m ht (Nat.zero_le m)
  have hpos : isPos 2 (SEqBody ℓ A a) = true := by
    simp [SEqBody, isPos, isNeg, (occurs_not_isPos_isNeg (hno A 2 hAc)).1, hno a 3 hac, STerm.occurs, sRefl]
  have hm0 : isMotiveIdxOnly 0 (SEqBody ℓ A a) = true := by
    simp [SEqBody, isMotiveIdxOnly, argIdxOnly, hno A 0 hAc, hno a 1 hac, STerm.occurs, sRefl, splitApps, splitAppsAux]
  have hm1 : isMotiveIdxOnly 1 (SEqBody ℓ A a) = true := by
    simp [SEqBody, isMotiveIdxOnly, argIdxOnly, hno A 1 hAc, hno a 2 hac, STerm.occurs, sRefl, splitApps, splitAppsAux]
  have hA' : TyWF (ℓ + 1) [] A := tyWF_cumul hk hAwf
  refine .selfIdx (tyWF_closed_weak hA' Δ) hpos hm0 hm1 ?_
  refine .pi (.pi (tyWF_closed_weak hA' _) (by
    rw [hAa]
    exact .pi (.varFam (i := 3) (n := 1) (args := [.var 0]) rfl rfl) (.univ (Nat.lt_succ_self ℓ)))) ?_
  have hPar : (STerm.pi A (.pi (.app (.var 3) (.var 0)) (.univ ℓ))).tyArity = some 2 := rfl
  rw [hPar]
  exact .pi (.varFam (i := 0) (n := 2) (args := [a, sRefl]) rfl rfl)
            (.varFam (i := 1) (n := 2) (args := [.var 3, .var 2]) rfl rfl)

theorem sEq_tyWF {ℓ k : Nat} {A a b : STerm}
    (hAwf : TyWF k [] A) (hk : k ≤ ℓ + 1)
    (hAc : A.closedBool 0 = true) (hAa : A.tyArity = none)
    (hac : a.closedBool 0 = true) :
    TyWF (ℓ + 1) [] (SEq ℓ A a b) :=
  sEq_tyWF_ctx [] hAwf hk hAc hAa hac

theorem sEq_closed {ℓ : Nat} {A a b : STerm}
    (hAc : A.closedBool 0 = true) (hac : a.closedBool 0 = true) (hbc : b.closedBool 0 = true) :
    (SEq ℓ A a b).closedBool 0 = true := by
  have hA3 : A.closedBool 3 = true := closedBool_mono (Nat.zero_le 3) hAc
  have ha4 : a.closedBool 4 = true := closedBool_mono (Nat.zero_le 4) hac
  simp [SEq, SEqBody, STerm.closedBool, hAc, hbc, hA3, ha4, sRefl]

theorem sEqFam_closed {ℓ : Nat} {A a : STerm}
    (hAc : A.closedBool 0 = true) (hac : a.closedBool 0 = true) :
    (SEqFam ℓ A a).closedBool 0 = true := by
  have hA3 : A.closedBool 3 = true := closedBool_mono (Nat.zero_le 3) hAc
  have ha4 : a.closedBool 4 = true := closedBool_mono (Nat.zero_le 4) hac
  have hAb : (SEqBody ℓ A a).closedBool 3 = true := by simp [SEqBody, STerm.closedBool, hA3, ha4, sRefl]
  have hA1 : (A.ren Nat.succ).closedBool 1 = true := by rw [closed_ren hAc]; exact closedBool_mono (Nat.zero_le 1) hAc
  have hB4 : ((SEqBody ℓ A a).ren (Ren.up3 Nat.succ)).closedBool 4 = true := by
    have : (SEqBody ℓ A a).ren (Ren.up3 Nat.succ) = SEqBody ℓ A a := by
      rw [ren_eq_sub]; exact closedBool_sub hAb (fun i hi => by
        cases i with | zero => rfl | succ j => cases j with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega)
    rw [this]; exact closedBool_mono (by decide) hAb
  simp [SEqFam, selfFam, STerm.closedBool, hA1, hB4]

theorem sRefl_typed {ℓ k : Nat} {A a : STerm}
    (hAwf : TyWF k [] A) (hk : k ≤ ℓ + 1)
    (hAc : A.closedBool 0 = true) (hAa : A.tyArity = none)
    (hac : a.closedBool 0 = true) (haa : a.tyArity = none) :
    StratTyped [] sRefl (SEq ℓ A a a) := by
  have hEq0 := sEq_tyWF (b := a) hAwf hk hAc hAa hac
  have hsf_c := sEqFam_closed (ℓ := ℓ) hAc hac
  refine .selfInIdx rfl haa hEq0 ?_
  have hinst : (SEqBody ℓ A a).inst3 sRefl a (SEqFam ℓ A a) =
      .pi (.pi A (.pi (.app (SEqFam ℓ A a) (.var 0)) (.univ ℓ)))
          (.pi (.app (.app (.var 0) a) sRefl) (.app (.app (.var 1) a) sRefl)) := by
    simp [SEqBody, STerm.inst3, STerm.sub, Subst.up, STerm.ren,
      closed_sub hAc, closed_sub hac, closed_sub sRefl_closed,
      closed_ren hac, closed_ren sRefl_closed, closed_ren hsf_c]
  change StratTyped [] (.lam (.lam (.var 0))) ((SEqBody ℓ A a).inst3 sRefl a (SEqFam ℓ A a))
  rw [hinst]
  have hPwf : TyWF (ℓ + 1) [] (.pi A (.pi (.app (SEqFam ℓ A a) (.var 0)) (.univ ℓ))) := by
    refine .pi (tyWF_cumul hk hAwf) (by
      rw [hAa]
      exact .pi (.selfFamApp (sEq_tyWF_ctx [none] hAwf hk hAc hAa hac)) (.univ (Nat.lt_succ_self ℓ)))
  have hPar : (STerm.pi A (.pi (.app (SEqFam ℓ A a) (.var 0)) (.univ ℓ))).tyArity = some 2 := rfl
  refine .lam (ℓ := ℓ + 1) hPwf (by rw [hPar]; exact .pi (.varFam (i := 0) (n := 2) (args := [a, sRefl]) rfl rfl)
                                            (.varFam (i := 1) (n := 2) (args := [a, sRefl]) rfl rfl)) ?_
  refine .lam (ℓ := ℓ + 1) (by simp only [ctxKinds, List.map_cons, List.map_nil, hPar]; exact .varFam (i := 0) (n := 2) (args := [a, sRefl]) rfl rfl)
              (by simp only [ctxKinds, List.map_cons, List.map_nil, hPar]; exact .varFam (i := 1) (n := 2) (args := [a, sRefl]) rfl rfl) ?_
  have hv0 : StratTyped [.app (.app (.var 0) a) sRefl, .pi A (.pi (.app (SEqFam ℓ A a) (.var 0)) (.univ ℓ))]
      (.var 0) (.app (.app (.var 1) a) sRefl) := by
    have hr : (STerm.app (.app (.var 0) a) sRefl).ren (· + 1) = .app (.app (.var 1) a) sRefl := by
      simp [STerm.ren, closed_ren hac, closed_ren sRefl_closed]
    exact hr ▸ StratTyped.var (i := 0) rfl
  exact hv0

theorem sEqJ_typed {ℓ k : Nat} {A a : STerm}
    (hAwf : TyWF k [] A) (hk : k ≤ ℓ + 1)
    (hAc : A.closedBool 0 = true) (hAa : A.tyArity = none)
    (hac : a.closedBool 0 = true) :
    StratTyped [] sEqJ
      (.pi (.pi A (.pi (.app (SEqFam ℓ A a) (.var 0)) (.univ ℓ)))
        (.pi (.app (.app (.var 0) a) sRefl)
          (.pi A (.pi (SEq ℓ A a (.var 0)) (.app (.app (.var 3) (.var 1)) (.var 0)))))) := by
  have hsf_c := sEqFam_closed (ℓ := ℓ) hAc hac
  have hA' := tyWF_cumul hk hAwf
  have hPwf : TyWF (ℓ + 1) [] (.pi A (.pi (.app (SEqFam ℓ A a) (.var 0)) (.univ ℓ))) :=
    .pi hA' (by rw [hAa]; exact .pi (.selfFamApp (sEq_tyWF_ctx [none] hAwf hk hAc hAa hac)) (.univ (Nat.lt_succ_self ℓ)))
  have hPar : (STerm.pi A (.pi (.app (SEqFam ℓ A a) (.var 0)) (.univ ℓ))).tyArity = some 2 := rfl
  have hEqB : TyWF (ℓ + 1) [none, none, some 2] (SEq ℓ A a (.var 0)) := sEq_tyWF_ctx _ hAwf hk hAc hAa hac
  have hEqB4 : TyWF (ℓ + 1) [none, none, none, some 2] (SEq ℓ A a (.var 1)) := sEq_tyWF_ctx _ hAwf hk hAc hAa hac
  refine .lam (ℓ := ℓ + 1) hPwf (by rw [hPar]; exact .pi (.varFam (i := 0) (n := 2) (args := [a, sRefl]) rfl rfl) (.pi (tyWF_closed_weak hA' _) (by rw [hAa]; exact .pi hEqB (.varFam (i := 3) (n := 2) (args := [.var 1, .var 0]) rfl rfl)))) ?_
  refine .lam (ℓ := ℓ + 1) (by simp only [ctxKinds, List.map_cons, List.map_nil, hPar]; exact .varFam (i := 0) (n := 2) (args := [a, sRefl]) rfl rfl)
    (by simp only [ctxKinds, List.map_cons, List.map_nil, hPar]; exact .pi (tyWF_closed_weak hA' _) (by rw [hAa]; exact .pi hEqB (.varFam (i := 3) (n := 2) (args := [.var 1, .var 0]) rfl rfl))) ?_
  refine .lam (by simp only [ctxKinds, List.map_cons, List.map_nil, hPar]; exact tyWF_closed_weak hA' _)
    (by simp only [ctxKinds, List.map_cons, List.map_nil, hPar, hAa]; exact .pi hEqB (.varFam (i := 3) (n := 2) (args := [.var 1, .var 0]) rfl rfl)) ?_
  refine .lam (by simp only [ctxKinds, List.map_cons, List.map_nil, hPar, hAa]; exact hEqB)
    (by simp only [ctxKinds, List.map_cons, List.map_nil, hPar, hAa]; exact .varFam (i := 3) (n := 2) (args := [.var 1, .var 0]) rfl rfl) ?_
  let Pty := STerm.pi A (.pi (.app (SEqFam ℓ A a) (.var 0)) (.univ ℓ))
  let Γ := [SEq ℓ A a (.var 0), A, .app (.app (.var 0) a) sRefl, Pty]
  have hv0 : StratTyped Γ (.var 0) (SEq ℓ A a (.var 1)) := by
    have hr : (SEq ℓ A a (.var 0)).ren (· + 1) = SEq ℓ A a (.var 1) := by
      have hA3 : A.closedBool 3 = true := closedBool_mono (Nat.zero_le 3) hAc
      have ha4 : a.closedBool 4 = true := closedBool_mono (Nat.zero_le 4) hac
      have hAb : (SEqBody ℓ A a).closedBool 3 = true := by simp [SEqBody, STerm.closedBool, hA3, ha4, sRefl]
      have hbr : (SEqBody ℓ A a).ren (Ren.up3 (· + 1)) = SEqBody ℓ A a := by
        rw [ren_eq_sub]; exact closedBool_sub hAb (fun i hi => by
          cases i with | zero => rfl | succ j => cases j with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega)
      simp [SEq, STerm.ren, closed_ren hAc, hbr]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 0) rfl
  have hv2 : StratTyped Γ (.var 2) (.app (.app (.var 3) a) sRefl) := by
    have hr : (STerm.app (.app (.var 0) a) sRefl).ren (· + 3) = .app (.app (.var 3) a) sRefl := by
      simp [STerm.ren, closed_ren hac, closed_ren sRefl_closed]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 2) rfl
  have hv3 : StratTyped Γ (.var 3) Pty := by
    have hr : Pty.ren (· + 4) = Pty := by
      simp [Pty, STerm.ren, Ren.up, closed_ren hAc, closed_ren hsf_c]
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 3) rfl
  have hout : StratTyped Γ (.selfOut (.var 0))
      (.pi Pty (.pi (.app (.app (.var 0) a) sRefl) (.app (.app (.var 1) (.var 3)) (.var 2)))) := by
    have hinst : (SEqBody ℓ A a).inst3 (.var 0) (.var 1) (SEqFam ℓ A a) =
        .pi Pty (.pi (.app (.app (.var 0) a) sRefl) (.app (.app (.var 1) (.var 3)) (.var 2))) := by
      simp [SEqBody, Pty, STerm.inst3, STerm.sub, Subst.up, STerm.ren,
        closed_sub hAc, closed_sub hac, closed_sub sRefl_closed, closed_ren hsf_c]
    exact hinst ▸ StratTyped.selfOutIdx (ℓ := ℓ + 1) rfl rfl (by
      simp only [Γ, Pty, ctxKinds, List.map, SEq, STerm.tyArity, hAa]; exact hEqB4) hv0
  have ha1 : StratTyped Γ (.app (.selfOut (.var 0)) (.var 3))
      (.pi (.app (.app (.var 3) a) sRefl) (.app (.app (.var 4) (.var 2)) (.var 1))) := by
    have hinst : (STerm.pi (.app (.app (.var 0) a) sRefl) (.app (.app (.var 1) (.var 3)) (.var 2))).inst1 (.var 3) =
        .pi (.app (.app (.var 3) a) sRefl) (.app (.app (.var 4) (.var 2)) (.var 1)) := by
      simp [STerm.inst1, STerm.sub, Subst.up, STerm.ren, closed_sub hac, closed_sub sRefl_closed]
    exact hinst ▸ StratTyped.appFamVar (ar := 2) (ℓ := ℓ + 1) hPar hout hv3 (by
      simp [Γ, Pty, ctxKinds, hPar])
      (.pi (.varFam (i := 0) (n := 2) (args := [a, sRefl]) rfl rfl)
           (.varFam (i := 1) (n := 2) (args := [.var 3, .var 2]) rfl rfl))
  have ha2 : StratTyped Γ (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2))
      (.app (.app (.var 3) (.var 1)) (.var 0)) := by
    have hinst : (STerm.app (.app (.var 4) (.var 2)) (.var 1)).inst1 (.var 2) =
        .app (.app (.var 3) (.var 1)) (.var 0) := rfl
    exact hinst ▸ StratTyped.appVal (ℓ := ℓ + 1) rfl rfl ha1 hv2
      (.varFam (i := 4) (n := 2) (args := [.var 2, .var 1]) rfl rfl)
  exact ha2

theorem sEqJ_refl (P h a : STerm) :
    Steps (.app (.app (.app (.app sEqJ P) h) a) sRefl) h := by
  let P3 := ((P.ren Nat.succ).ren Nat.succ).ren Nat.succ
  let P2 := (P.ren Nat.succ).ren Nat.succ
  let h2 := (h.ren Nat.succ).ren Nat.succ
  have s1 : Step (.app (.app (.app (.app sEqJ P) h) a) sRefl)
      (.app (.app (.app (.lam (.lam (.lam (.app (.app (.selfOut (.var 0)) P3) (.var 2))))) h) a) sRefl) := by
    refine .app_f (.app_f (.app_f ?_))
    have hi : (STerm.lam (.lam (.lam (.app (.app (.selfOut (.var 0)) (.var 3)) (.var 2))))).inst1 P =
        .lam (.lam (.lam (.app (.app (.selfOut (.var 0)) P3) (.var 2)))) := by
      simp [P3, STerm.inst1, STerm.sub, Subst.up, STerm.ren]
    exact hi ▸ Step.beta
  have s2 : Step (.app (.app (.app (.lam (.lam (.lam (.app (.app (.selfOut (.var 0)) P3) (.var 2))))) h) a) sRefl)
      (.app (.app (.lam (.lam (.app (.app (.selfOut (.var 0)) P2) h2))) a) sRefl) := by
    refine .app_f (.app_f ?_)
    have hi : (STerm.lam (.lam (.app (.app (.selfOut (.var 0)) P3) (.var 2)))).inst1 h =
        .lam (.lam (.app (.app (.selfOut (.var 0)) P2) h2)) := by
      simp only [P3, P2, h2, STerm.inst1, STerm.sub, Subst.up, sub_ren]
      congr 1; congr 1; congr 1; congr 1
      have hc : ((Subst.up (Subst.up (fun | 0 => h | i + 1 => STerm.var i)) ∘ Nat.succ) ∘ Nat.succ) ∘ Nat.succ =
          fun i => STerm.var (i + 2) := funext fun _ => rfl
      simp only [hc, ← ren_eq_sub, ren_comp]; rfl
    exact hi ▸ Step.beta
  have s3 : Step (.app (.app (.lam (.lam (.app (.app (.selfOut (.var 0)) P2) h2))) a) sRefl)
      (.app (.lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (h.ren Nat.succ))) sRefl) := by
    refine .app_f ?_
    have hi : (STerm.lam (.app (.app (.selfOut (.var 0)) P2) h2)).inst1 a =
        .lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (h.ren Nat.succ)) := by
      simp only [P2, h2, STerm.inst1, STerm.sub, Subst.up, sub_ren]
      have hc : (Subst.up (fun | 0 => a | i + 1 => STerm.var i) ∘ Nat.succ) ∘ Nat.succ =
          fun i => STerm.var (i + 1) := funext fun _ => rfl
      simp only [hc, ← ren_eq_sub]
    exact hi ▸ Step.beta
  have s4 : Step (.app (.lam (.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (h.ren Nat.succ))) sRefl)
      (.app (.app (.selfOut sRefl) P) h) := by
    have hi : (STerm.app (.app (.selfOut (.var 0)) (P.ren Nat.succ)) (h.ren Nat.succ)).inst1 sRefl =
        .app (.app (.selfOut sRefl) P) h := by
      simp [STerm.inst1, STerm.sub, sub_ren_inst1]
    exact hi ▸ Step.beta
  have s5 : Step (.app (.app (.selfOut sRefl) P) h) (.app (.app (.lam (.lam (.var 0))) P) h) :=
    .app_f (.app_f Step.selfBeta)
  have s6 : Step (.app (.app (.lam (.lam (.var 0))) P) h) (.app (.lam (.var 0)) h) := by
    refine .app_f ?_
    have hi : (STerm.lam (.var 0)).inst1 P = .lam (.var 0) := rfl
    exact hi ▸ Step.beta
  have s7 : Step (.app (.lam (.var 0)) h) h := Step.beta (b := .var 0) (a := h)
  exact .step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.step s6 (.step s7 .refl))))))

-- ----------------------------------------------------------------------------
-- 4.7 Disjointness of SBool (`sTrue ≠ sFalse` — impossible in plain CoC!)
-- ----------------------------------------------------------------------------
def disjMotive : STerm :=
  .lam (.app (.app (.app (.selfOut (.var 0)) (.lam (.univ 1))) (SUnit 0)) (SEmpty 0))

theorem disjMotive_typed_ctx (Γ : List STerm) : StratTyped Γ disjMotive (.pi (SBool 2) (.univ 1)) := by
  have hB2 := sBool_tyWF 2
  refine .lam (tyWF_closed_weak hB2 _) (.univ (by decide)) ?_
  let Γ1 := SBool 2 :: Γ
  have hv0 : StratTyped Γ1 (.var 0) (SBool 2) := by
    have hr : (SBool 2).ren (· + 1) = SBool 2 := closed_ren (sBool_closed 2) _
    exact hr ▸ StratTyped.var (Γ := Γ1) (i := 0) rfl
  have hout : StratTyped Γ1 (.selfOut (.var 0))
      (.pi (.pi (SBool 2) (.univ 2)) (.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) (.var 3))))) := by
    have hi : (SBoolBody 2).inst2 (.var 0) (SBool 2) =
        .pi (.pi (SBool 2) (.univ 2)) (.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) (.var 3)))) := by
      simp [SBoolBody, STerm.inst2, STerm.sub, Subst.up, STerm.ren, sTrue, sFalse]
    exact hi ▸ StratTyped.selfOut0 (ℓ := 3) rfl (tyWF_closed_weak hB2 _) hv0
  have hConst : StratTyped Γ1 (.lam (.univ 1)) (.pi (SBool 2) (.univ 2)) :=
    .lam (tyWF_closed_weak hB2 _) (.univ (by decide)) (.tyWF (.univ (by decide)) rfl)
  have ha1 : StratTyped Γ1 (.app (.selfOut (.var 0)) (.lam (.univ 1)))
      (.pi (.app (.lam (.univ 1)) sTrue) (.pi (.app (.lam (.univ 1)) sFalse) (.app (.lam (.univ 1)) (.var 2)))) := by
    have hi : (STerm.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.app (.var 2) (.var 3)))).inst1 (.lam (.univ 1)) =
        .pi (.app (.lam (.univ 1)) sTrue) (.pi (.app (.lam (.univ 1)) sFalse) (.app (.lam (.univ 1)) (.var 2))) := rfl
    exact hi ▸ StratTyped.appFamConst (k := 2) (ℓ := 3) rfl rfl (.univ (by decide)) (by decide) hout hConst
      (.pi (.varFam (i := 0) (n := 1) (args := [sTrue]) rfl rfl)
           (.pi (.varFam (i := 1) (n := 1) (args := [sFalse]) rfl rfl)
                (.varFam (i := 2) (n := 1) (args := [.var 3]) rfl rfl)))
  have hU_t : StratTyped Γ1 (SUnit 0) (.app (.lam (.univ 1)) sTrue) :=
    .convStepsBack (.tyWF (sUnit_tyWF 0) (sUnit_closed 0)) (steps_single Step.beta)
  have hE_f : StratTyped Γ1 (SEmpty 0) (.app (.lam (.univ 1)) sFalse) :=
    .convStepsBack (.tyWF (sEmpty_tyWF 0) (sEmpty_closed 0)) (steps_single Step.beta)
  have ha2 : StratTyped Γ1 (.app (.app (.selfOut (.var 0)) (.lam (.univ 1))) (SUnit 0))
      (.pi (.app (.lam (.univ 1)) sFalse) (.app (.lam (.univ 1)) (.var 1))) := by
    have hi : (STerm.pi (.app (.lam (.univ 1)) sFalse) (.app (.lam (.univ 1)) (.var 2))).inst1 (SUnit 0) =
        .pi (.app (.lam (.univ 1)) sFalse) (.app (.lam (.univ 1)) (.var 1)) := rfl
    exact hi ▸ StratTyped.appVal (ℓ := 3) rfl rfl ha1 hU_t
      (.pi (.constLamApp (.univ (by decide)) rfl) (.constLamApp (.univ (by decide)) rfl))
  have ha3 : StratTyped Γ1 (.app (.app (.app (.selfOut (.var 0)) (.lam (.univ 1))) (SUnit 0)) (SEmpty 0))
      (.app (.lam (.univ 1)) (.var 0)) := by
    have hi : (STerm.app (.lam (.univ 1)) (.var 1)).inst1 (SEmpty 0) = .app (.lam (.univ 1)) (.var 0) := rfl
    exact hi ▸ StratTyped.appVal (ℓ := 3) rfl rfl ha2 hE_f
      (.constLamApp (.univ (by decide)) rfl)
  exact .convSteps ha3 (steps_single Step.beta)

theorem disjMotive_typed : StratTyped [] disjMotive (.pi (SBool 2) (.univ 1)) :=
  disjMotive_typed_ctx []

def sTrue_ne_sFalse : STerm :=
  .lam (.app (.app (.selfOut (.var 0)) (.lam (.lam (.app disjMotive (.var 1))))) sUnit)

theorem sTrue_ne_sFalse_typed :
    StratTyped [] sTrue_ne_sFalse (.pi (SEq 2 (SBool 2) sTrue sFalse) (SEmpty 0)) := by
  have hB2 := sBool_tyWF 2
  have hB2c := sBool_closed 2
  have htc : sTrue.closedBool 0 = true := by decide
  have hfc : sFalse.closedBool 0 = true := by decide
  have hEq : TyWF 3 [] (SEq 2 (SBool 2) sTrue sFalse) :=
    sEq_tyWF hB2 (Nat.le_refl 3) hB2c rfl htc
  have hEqc : (SEq 2 (SBool 2) sTrue sFalse).closedBool 0 = true :=
    sEq_closed hB2c htc hfc
  have hsf_c := sEqFam_closed (ℓ := 2) hB2c htc
  refine .lam hEq (tyWF_cumul (by decide) (tyWF_closed_weak (sEmpty_tyWF 0) [none])) ?_
  let Γ := [SEq 2 (SBool 2) sTrue sFalse]
  have hv0 : StratTyped Γ (.var 0) (SEq 2 (SBool 2) sTrue sFalse) := by
    have hr : (SEq 2 (SBool 2) sTrue sFalse).ren (· + 1) = SEq 2 (SBool 2) sTrue sFalse :=
      closed_ren hEqc _
    exact hr ▸ StratTyped.var (Γ := Γ) (i := 0) rfl
  let Pty := STerm.pi (SBool 2) (.pi (.app (SEqFam 2 (SBool 2) sTrue) (.var 0)) (.univ 2))
  have hout : StratTyped Γ (.selfOut (.var 0))
      (.pi Pty (.pi (.app (.app (.var 0) sTrue) sRefl) (.app (.app (.var 1) sFalse) (.var 2)))) := by
    have hinst : (SEqBody 2 (SBool 2) sTrue).inst3 (.var 0) sFalse (SEqFam 2 (SBool 2) sTrue) =
        .pi Pty (.pi (.app (.app (.var 0) sTrue) sRefl) (.app (.app (.var 1) sFalse) (.var 2))) := by
      simp [SEqBody, Pty, STerm.inst3, STerm.sub, Subst.up, STerm.ren,
        closed_sub hB2c, closed_sub htc, closed_sub sRefl_closed,
        closed_ren hfc, closed_ren hsf_c]
    exact hinst ▸ StratTyped.selfOutIdx (ℓ := 3) rfl rfl (tyWF_closed_weak hEq [none]) hv0
  have hMotive : StratTyped Γ (.lam (.lam (.app disjMotive (.var 1)))) Pty := by
    have hEqApp : TyWF 3 [none, none] (.app (SEqFam 2 (SBool 2) sTrue) (.var 0)) :=
      .selfFamApp (sEq_tyWF_ctx [none, none] hB2 (Nat.le_refl 3) hB2c rfl htc)
    refine .lam (tyWF_closed_weak hB2 _) (.pi hEqApp (.univ (by decide))) ?_
    refine .lam hEqApp (.univ (by decide)) ?_
    let Γ2 := [.app (SEqFam 2 (SBool 2) sTrue) (.var 0), SBool 2, SEq 2 (SBool 2) sTrue sFalse]
    have hv1 : StratTyped Γ2 (.var 1) (SBool 2) := by
      have hr : (SBool 2).ren (· + 2) = SBool 2 := closed_ren hB2c _
      exact hr ▸ StratTyped.var (Γ := Γ2) (i := 1) rfl
    have happ : StratTyped Γ2 (.app disjMotive (.var 1)) (.univ 1) :=
      StratTyped.appVal (ℓ := 2) rfl rfl (disjMotive_typed_ctx Γ2) hv1 (.univ (by decide))
    exact StratTyped.cumul happ
  have ha1 : StratTyped Γ (.app (.selfOut (.var 0)) (.lam (.lam (.app disjMotive (.var 1)))))
      (.pi (SUnit 0) (SEmpty 0)) :=
    StratTyped.appFamDisj (ℓ := 1) rfl (normal_selfIn _) (normal_selfIn _) (by decide)
      htc hfc (sUnit_tyWF 0) (sUnit_closed 0) (sEmpty_tyWF 0) (sEmpty_closed 0) rfl hout hMotive
  have hu : StratTyped Γ sUnit (SUnit 0) := sUnit_typed_ctx 0 Γ
  have ha2 : StratTyped Γ (.app (.app (.selfOut (.var 0)) (.lam (.lam (.app disjMotive (.var 1))))) sUnit)
      (SEmpty 0) := by
    have hi : (SEmpty 0).inst1 sUnit = SEmpty 0 := closed_sub (sEmpty_closed 0) _
    exact hi ▸ StratTyped.appVal (ℓ := 1) rfl rfl ha1 hu (tyWF_closed_weak (sEmpty_tyWF 0) _)
  exact ha2

-- Unconditional semantic disjointness: NO closed well-typed term witnesses `sTrue = sFalse`!
theorem sTrue_ne_sFalse_no_eq : ¬ ∃ e, StratTyped [] e (SEq 2 (SBool 2) sTrue sFalse) := by
  rintro ⟨e, he⟩
  obtain ⟨mf, CPi, hPi, hfn⟩ := stratified_self_sound sTrue_ne_sFalse_typed SemEnv.empty .nil
  obtain ⟨me, CEq', hEq', heP⟩ := stratified_self_sound he SemEnv.empty .nil
  change CPi.P (sTrue_ne_sFalse.sub STerm.var) at hfn
  change CEq'.P (e.sub STerm.var) at heP
  rw [sub_var] at hfn heP
  cases hPi with
  | @varFam _ iv av _ _ heq _ =>
    have hsp := splitApps_apps_var iv av
    rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
  | eval hev _ _ _ _ => exact False.elim hev
  | piFam hsome _ _ => simp [SEq, STerm.tyArity] at hsome
  | @piVal _ _ _ _ CB _ hEq hEmp =>
    rw [tyRel_unique_any hEq' hEq] at heP
    have hres := hfn.2 e heP
    have hEmpE := hEmp e heP
    generalize hC : CB e = C0 at hEmpE hres
    cases hEmpE with
    | @varFam _ iv av _ _ heq _ =>
      have hsp := splitApps_apps_var iv av
      rw [← heq] at hsp; simp [SEmpty, splitApps, splitAppsAux] at hsp
    | eval hev _ _ _ _ => exact False.elim hev
    | piVal hnone _ _ => simp [STerm.tyArity] at hnone
    | @piFam _ _ _ CA _ _ hU hV =>
      have hU0 : TyRel mf (SemEnv.empty.cons e none) (.univ 0) (levelCand 0) := by
        generalize hCU : CA = CU0 at hU
        cases hU with
        | univ _ hk => exact .univ 0 hk
        | @varFam _ iv av _ _ heq _ =>
          have hsp := splitApps_apps_var iv av
          rw [← heq] at hsp; simp [splitApps, splitAppsAux] at hsp
        | eval hev _ _ _ _ => exact False.elim hev
      have hCAeq : CA = levelCand 0 := tyRel_unique hU hU0
      subst hCAeq
      have happ := hres.2 Empty0 (empty0_in_levelCand 0) (SemFam.const Cand.empty)
      have hV0 := hV Empty0 (empty0_in_levelCand 0) (SemFam.const Cand.empty)
      have hVempty : TyRel mf ((SemEnv.empty.cons e none).cons Empty0 (some (SemFam.const Cand.empty)))
          (.var 0) Cand.empty :=
        TyRelStep.varFam (i := 0) (args := []) (F := SemFam.const Cand.empty) rfl rfl
      rw [tyRel_unique hV0 hVempty] at happ
      exact happ

-- ============================================================================
-- 5. Quantified Minimal-Core Theorem (6 Bend 2 Primitives → 2 Core Formers + *)
-- ============================================================================

inductive Bend2Primitive where
  | emp | uni | bit | tup | fun_ | eql
  deriving DecidableEq, Repr

inductive SelfCorePrimitive where
  | pi | self
  deriving DecidableEq, Repr

def bend2Primitives : List Bend2Primitive := [.emp, .uni, .bit, .tup, .fun_, .eql]
def selfCorePrimitives : List SelfCorePrimitive := [.pi, .self]

theorem kernel_primitive_reduction :
    bend2Primitives.length = 6 ∧
    selfCorePrimitives.length = 2 ∧
    bend2Primitives.length - selfCorePrimitives.length = 4 ∧
    -- All 6 primitives derived with induction/eliminators & β-rules from (Π, θ) alone:
    (∀ ℓ, StratTyped [] sExfalso (.pi (.univ ℓ) (.pi (SEmpty ℓ) (.var 1)))) ∧
    (∀ ℓ, StratTyped [] sUnit (SUnit ℓ) ∧
          StratTyped [] sUnitInd (.pi (.pi (SUnit ℓ) (.univ ℓ)) (.pi (.app (.var 0) sUnit) (.pi (SUnit ℓ) (.app (.var 2) (.var 0))))) ∧
          (∀ P h, Steps (.app (.app (.app sUnitInd P) h) sUnit) h)) ∧
    (∀ ℓ, StratTyped [] sTrue (SBool ℓ) ∧ StratTyped [] sFalse (SBool ℓ) ∧
          StratTyped [] sBoolInd (.pi (.pi (SBool ℓ) (.univ ℓ)) (.pi (.app (.var 0) sTrue) (.pi (.app (.var 1) sFalse) (.pi (SBool ℓ) (.app (.var 3) (.var 0)))))) ∧
          (∀ P t f, Steps (.app (.app (.app (.app sBoolInd P) t) f) sTrue) t) ∧
          (∀ P t f, Steps (.app (.app (.app (.app sBoolInd P) t) f) sFalse) f)) ∧
    (¬ ∃ e, StratTyped [] e (SEq 2 (SBool 2) sTrue sFalse)) ∧
    (∀ P f a b, Steps (.app (.app (.app sSigmaInd P) f) (.app (.app sPair a) b)) (.app (.app f a) b)) ∧
    (∀ ℓ, StratTyped [] sZero (SNat ℓ) ∧ StratTyped [] sSucc (.pi (SNat ℓ) (SNat ℓ)) ∧
          StratTyped [] sNatInd (.pi (.pi (SNat ℓ) (.univ ℓ)) (.pi (.app (.var 0) sZero) (.pi (.pi (SNat ℓ) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app sSucc (.var 1))))) (.pi (SNat ℓ) (.app (.var 3) (.var 0)))))) ∧
          (∀ P z s, Steps (.app (.app (.app (.app sNatInd P) z) s) sZero) z) ∧
          (∀ P z s n, Steps (.app (.app (.app (.app sNatInd P) z) s) (.app sSucc n)) (.app (.app s n) (.app (.app (.app (.app sNatInd P) z) s) n)))) ∧
    (∀ P h a, Steps (.app (.app (.app (.app sEqJ P) h) a) sRefl) h) ∧
    -- Exact metatheoretic trade-off: positive stratified self-types terminate & are consistent,
    -- while unguarded negative self-types diverge & break consistency!
    (∀ t A, StratTyped [] t A → Terminates t) ∧
    (∀ ℓ, ¬ ∃ t, StratTyped [] t (SEmpty ℓ)) ∧
    ((∀ n, ∃ t', StepsN n badOmega t') ∧ ¬ Terminates badOmega) ∧
    (∃ t, UnguardedTyped [] t (SEmpty 0)) :=
  ⟨rfl, rfl, rfl,
   sExfalso_typed,
   fun ℓ => ⟨sUnit_typed ℓ, sUnitInd_typed ℓ, sUnitInd_beta⟩,
   fun ℓ => ⟨sTrue_typed ℓ, sFalse_typed ℓ, sBoolInd_typed ℓ, sBoolInd_true, sBoolInd_false⟩,
   sTrue_ne_sFalse_no_eq,
   sSigmaInd_beta,
   fun ℓ => ⟨sZero_typed ℓ, sSucc_typed ℓ, sNatInd_typed ℓ, sNatInd_zero, sNatInd_succ⟩,
   sEqJ_refl,
   fun _ _ h => stratified_self_terminates h,
   fun ℓ => stratified_self_consistent (ℓ := ℓ),
   unguarded_self_loops,
   unguarded_self_inconsistent⟩

end Semantic.SelfTypes
