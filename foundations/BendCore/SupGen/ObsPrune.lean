import BendCore.SupGen.Superposition

namespace SupGen.ObsPrune

open SupGen.Superposition

abbrev Input := Env

def sig (fuel : Nat) (inputs : List Input) (t : STerm) : List Val :=
  inputs.map (fun env => eval fuel env t)

def obsEq (fuel : Nat) (inputs : List Input) (t1 t2 : STerm) : Prop :=
  sig fuel inputs t1 = sig fuel inputs t2

def astSize : STerm → Nat
  | .var _              => 1
  | .lit _              => 1
  | .nil                => 1
  | .lam body           => 1 + astSize body
  | .add a b            => 1 + astSize a + astSize b
  | .sub a b            => 1 + astSize a + astSize b
  | .cons h t           => 1 + astSize h + astSize t
  | .app f a            => 1 + astSize f + astSize a
  | .ifz c t e          => 1 + astSize c + astSize t + astSize e
  | .matchList xs nc cc => 1 + astSize xs + astSize nc + astSize cc

theorem astSize_pos : ∀ t : STerm, 1 ≤ astSize t
  | .var _ | .lit _ | .nil => Nat.le_refl 1
  | .lam _ | .add _ _ | .sub _ _ | .cons _ _ | .app _ _ | .ifz _ _ _ | .matchList _ _ _ => by
      simp only [astSize]; omega

theorem obsEq_refl (fuel : Nat) (inputs : List Input) (t : STerm) :
    obsEq fuel inputs t t := rfl

theorem obsEq_symm {fuel : Nat} {inputs : List Input} {t1 t2 : STerm}
    (h : obsEq fuel inputs t1 t2) : obsEq fuel inputs t2 t1 := h.symm

theorem obsEq_trans {fuel : Nat} {inputs : List Input} {t1 t2 t3 : STerm}
    (h12 : obsEq fuel inputs t1 t2) (h23 : obsEq fuel inputs t2 t3) :
    obsEq fuel inputs t1 t3 := h12.trans h23

theorem obsEq_equiv (fuel : Nat) (inputs : List Input) :
    Equivalence (obsEq fuel inputs) where
  refl  := obsEq_refl fuel inputs
  symm  := fun h => obsEq_symm h
  trans := fun h1 h2 => obsEq_trans h1 h2

inductive PureCtx where
  | hole1
  | hole2
  | const (t : STerm)
  | add (c1 c2 : PureCtx)
  | sub (c1 c2 : PureCtx)
  | cons (c1 c2 : PureCtx)
  | app (c1 c2 : PureCtx)
  | ifz (cc ct ce : PureCtx)
  deriving DecidableEq, Repr

def PureCtx.plug : PureCtx → STerm → STerm → STerm
  | .hole1, a, _         => a
  | .hole2, _, b         => b
  | .const t, _, _       => t
  | .add c1 c2, a, b     => .add (c1.plug a b) (c2.plug a b)
  | .sub c1 c2, a, b     => .sub (c1.plug a b) (c2.plug a b)
  | .cons c1 c2, a, b    => .cons (c1.plug a b) (c2.plug a b)
  | .app c1 c2, a, b     => .app (c1.plug a b) (c2.plug a b)
  | .ifz cc ct ce, a, b  => .ifz (cc.plug a b) (ct.plug a b) (ce.plug a b)

private theorem eval_plug_congr (fuel : Nat) (env : Input) (C : PureCtx)
    {a1 a2 b1 b2 : STerm}
    (ha : eval fuel env a1 = eval fuel env a2)
    (hb : eval fuel env b1 = eval fuel env b2) :
    eval fuel env (C.plug a1 b1) = eval fuel env (C.plug a2 b2) := by
  induction C with
  | hole1 => exact ha
  | hole2 => exact hb
  | const _ => rfl
  | add c1 c2 ih1 ih2 =>
      cases fuel <;> simp only [PureCtx.plug, eval, evalAux] at ih1 ih2 ⊢ <;> rw [ih1, ih2]
  | sub c1 c2 ih1 ih2 =>
      cases fuel <;> simp only [PureCtx.plug, eval, evalAux] at ih1 ih2 ⊢ <;> rw [ih1, ih2]
  | cons c1 c2 ih1 ih2 =>
      cases fuel <;> simp only [PureCtx.plug, eval, evalAux] at ih1 ih2 ⊢ <;> rw [ih1, ih2]
  | app c1 c2 ih1 ih2 =>
      cases fuel <;> simp only [PureCtx.plug, eval, evalAux] at ih1 ih2 ⊢ <;> rw [ih1, ih2]
  | ifz cc ct ce ihc iht ihe =>
      cases fuel <;> simp only [PureCtx.plug, eval, evalAux] at ihc iht ihe ⊢ <;>
        rw [ihc, iht, ihe]

private theorem map_eq_forall {α β : Type} {f g : α → β} :
    ∀ {xs : List α}, xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, h => nomatch h
  | x :: xs, heq, y, hy => by
      simp only [List.map_cons, List.cons.injEq] at heq
      cases List.mem_cons.mp hy with
      | inl hxy => exact hxy ▸ heq.1
      | inr hys => exact map_eq_forall heq.2 y hys

theorem obsEq_congruence (fuel : Nat) (inputs : List Input)
    (C : PureCtx) {a1 a2 b1 b2 : STerm}
    (ha : obsEq fuel inputs a1 a2) (hb : obsEq fuel inputs b1 b2) :
    obsEq fuel inputs (C.plug a1 b1) (C.plug a2 b2) := by
  unfold obsEq sig at ha hb ⊢
  apply List.map_congr_left
  intro env henv
  exact eval_plug_congr fuel env C (map_eq_forall ha env henv) (map_eq_forall hb env henv)

def insertPruned (fuel : Nat) (inputs : List Input) (t : STerm) : List STerm → List STerm
  | [] => [t]
  | r :: rs =>
      if sig fuel inputs t == sig fuel inputs r then
        if astSize t < astSize r then t :: rs else r :: rs
      else
        r :: insertPruned fuel inputs t rs

def pruneBank (fuel : Nat) (inputs : List Input) (bank : List STerm) : List STerm :=
  bank.foldl (fun acc t => insertPruned fuel inputs t acc) []

private theorem mem_insertPruned_subset (fuel : Nat) (inputs : List Input) (t : STerm) :
    ∀ (acc : List STerm) (u : STerm),
      u ∈ insertPruned fuel inputs t acc → u = t ∨ u ∈ acc
  | [], u, hu => by
      simp only [insertPruned, List.mem_singleton] at hu
      exact Or.inl hu
  | r :: rs, u, hu => by
      simp only [insertPruned] at hu
      split at hu
      · split at hu
        · cases List.mem_cons.mp hu with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (List.mem_cons_of_mem r h)
        · exact Or.inr hu
      · cases List.mem_cons.mp hu with
        | inl h => exact Or.inr (h ▸ List.mem_cons_self)
        | inr h =>
          cases mem_insertPruned_subset fuel inputs t rs u h with
          | inl hut => exact Or.inl hut
          | inr hrs => exact Or.inr (List.mem_cons_of_mem r hrs)

private theorem insertPruned_preserves_old (fuel : Nat) (inputs : List Input) (t : STerm) :
    ∀ (acc : List STerm) (u : STerm), u ∈ acc →
      ∃ r ∈ insertPruned fuel inputs t acc,
        obsEq fuel inputs r u ∧ astSize r ≤ astSize u
  | [], _, hu => nomatch hu
  | r :: rs, u, hu => by
      simp only [insertPruned]
      split
      · rename_i heq
        have hsig : obsEq fuel inputs t r := beq_iff_eq.mp heq
        cases List.mem_cons.mp hu with
        | inl hur =>
          subst hur
          split
          · rename_i hlt
            exact ⟨t, List.mem_cons_self, hsig, Nat.le_of_lt hlt⟩
          · exact ⟨u, List.mem_cons_self, rfl, Nat.le_refl _⟩
        | inr hurs =>
          split
          · exact ⟨u, List.mem_cons_of_mem t hurs, rfl, Nat.le_refl _⟩
          · exact ⟨u, List.mem_cons_of_mem r hurs, rfl, Nat.le_refl _⟩
      · cases List.mem_cons.mp hu with
        | inl hur =>
          subst hur
          exact ⟨u, List.mem_cons_self, rfl, Nat.le_refl _⟩
        | inr hurs =>
          rcases insertPruned_preserves_old fuel inputs t rs u hurs with ⟨w, hw, hob, hsz⟩
          exact ⟨w, List.mem_cons_of_mem r hw, hob, hsz⟩

private theorem insertPruned_contains_new (fuel : Nat) (inputs : List Input) (t : STerm) :
    ∀ (acc : List STerm),
      ∃ r ∈ insertPruned fuel inputs t acc,
        obsEq fuel inputs r t ∧ astSize r ≤ astSize t
  | [] => ⟨t, List.mem_singleton.mpr rfl, rfl, Nat.le_refl _⟩
  | r :: rs => by
      simp only [insertPruned]
      split
      · rename_i heq
        have hsig : obsEq fuel inputs t r := beq_iff_eq.mp heq
        split
        · exact ⟨t, List.mem_cons_self, rfl, Nat.le_refl _⟩
        · rename_i hnotlt
          exact ⟨r, List.mem_cons_self, hsig.symm, Nat.le_of_not_lt hnotlt⟩
      · rcases insertPruned_contains_new fuel inputs t rs with ⟨w, hw, hob, hsz⟩
        exact ⟨w, List.mem_cons_of_mem r hw, hob, hsz⟩

private theorem foldl_insertPruned_subset (fuel : Nat) (inputs : List Input) :
    ∀ (bank acc : List STerm) (u : STerm),
      u ∈ bank.foldl (fun a t => insertPruned fuel inputs t a) acc →
      u ∈ bank ∨ u ∈ acc
  | [], _, _, hu => Or.inr hu
  | t :: ts, acc, u, hu => by
      simp only [List.foldl_cons] at hu
      cases foldl_insertPruned_subset fuel inputs ts (insertPruned fuel inputs t acc) u hu with
      | inl hts => exact Or.inl (List.mem_cons_of_mem t hts)
      | inr hins =>
        cases mem_insertPruned_subset fuel inputs t acc u hins with
        | inl hut => exact Or.inl (hut ▸ List.mem_cons_self)
        | inr hacc => exact Or.inr hacc

private theorem foldl_insertPruned_rep (fuel : Nat) (inputs : List Input) :
    ∀ (bank acc : List STerm),
      (∀ u ∈ acc, ∃ r ∈ bank.foldl (fun a t => insertPruned fuel inputs t a) acc,
        obsEq fuel inputs r u ∧ astSize r ≤ astSize u) ∧
      (∀ u ∈ bank, ∃ r ∈ bank.foldl (fun a t => insertPruned fuel inputs t a) acc,
        obsEq fuel inputs r u ∧ astSize r ≤ astSize u)
  | [], acc =>
      ⟨fun u hu => ⟨u, hu, rfl, Nat.le_refl _⟩, fun _ hu => nomatch hu⟩
  | t :: ts, acc => by
      simp only [List.foldl_cons]
      have ⟨ihAcc, ihTs⟩ := foldl_insertPruned_rep fuel inputs ts (insertPruned fuel inputs t acc)
      constructor
      · intro u hu
        rcases insertPruned_preserves_old fuel inputs t acc u hu with ⟨w, hw, hob1, hsz1⟩
        rcases ihAcc w hw with ⟨r, hr, hob2, hsz2⟩
        exact ⟨r, hr, hob2.trans hob1, Nat.le_trans hsz2 hsz1⟩
      · intro u hu
        cases List.mem_cons.mp hu with
        | inl hut =>
          subst hut
          rcases insertPruned_contains_new fuel inputs u acc with ⟨w, hw, hob1, hsz1⟩
          rcases ihAcc w hw with ⟨r, hr, hob2, hsz2⟩
          exact ⟨r, hr, hob2.trans hob1, Nat.le_trans hsz2 hsz1⟩
        | inr huts =>
          exact ihTs u huts

def SigDistinct (fuel : Nat) (inputs : List Input) (xs : List STerm) : Prop :=
  (xs.map (sig fuel inputs)).Nodup

private theorem sigDistinct_eq_of_obsEq {fuel : Nat} {inputs : List Input} {xs : List STerm}
    (hnd : SigDistinct fuel inputs xs) {a b : STerm}
    (ha : a ∈ xs) (hb : b ∈ xs) (hob : obsEq fuel inputs a b) : a = b := by
  induction xs with
  | nil => exact nomatch ha
  | cons hd tl ih =>
    simp only [SigDistinct, List.map_cons, List.nodup_cons, List.mem_map] at hnd
    cases List.mem_cons.mp ha with
    | inl hahd =>
      subst hahd
      cases List.mem_cons.mp hb with
      | inl hbhd => exact hbhd.symm
      | inr hbtl => exact absurd ⟨b, hbtl, hob.symm⟩ hnd.1
    | inr hatl =>
      cases List.mem_cons.mp hb with
      | inl hbhd =>
        subst hbhd
        exact absurd ⟨a, hatl, hob⟩ hnd.1
      | inr hbtl => exact ih hnd.2 hatl hbtl

private theorem insertPruned_sigDistinct (fuel : Nat) (inputs : List Input) (x : STerm) :
    ∀ (acc : List STerm), SigDistinct fuel inputs acc →
      SigDistinct fuel inputs (insertPruned fuel inputs x acc)
  | [], _ => by
      simp [SigDistinct, insertPruned]
  | head :: rs, hnd => by
      simp only [SigDistinct, List.map_cons, List.nodup_cons, List.mem_map] at hnd
      simp only [insertPruned]
      split
      · rename_i heq
        have hsig : sig fuel inputs x = sig fuel inputs head := beq_iff_eq.mp heq
        split
        · simp only [SigDistinct, List.map_cons, hsig, List.nodup_cons, List.mem_map]
          exact hnd
        · simp only [SigDistinct, List.map_cons, List.nodup_cons, List.mem_map]
          exact hnd
      · rename_i hne
        have hneq : sig fuel inputs x ≠ sig fuel inputs head := fun h => hne (beq_iff_eq.mpr h)
        simp only [SigDistinct, List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, insertPruned_sigDistinct fuel inputs x rs hnd.2⟩
        rintro ⟨u, hu, husig⟩
        cases mem_insertPruned_subset fuel inputs x rs u hu with
        | inl hux => exact hneq (hux ▸ husig)
        | inr hurs => exact hnd.1 ⟨u, hurs, husig⟩

private theorem foldl_insertPruned_min (fuel : Nat) (inputs : List Input) :
    ∀ (bank acc : List STerm), SigDistinct fuel inputs acc →
      SigDistinct fuel inputs (bank.foldl (fun a t => insertPruned fuel inputs t a) acc) ∧
      (∀ r ∈ bank.foldl (fun a t => insertPruned fuel inputs t a) acc,
        (∀ u ∈ bank, obsEq fuel inputs u r → astSize r ≤ astSize u) ∧
        (∀ u ∈ acc, obsEq fuel inputs u r → astSize r ≤ astSize u))
  | [], acc, hnd => by
      refine ⟨hnd, fun r hr => ⟨(fun _ hu => nomatch hu), (fun u hu hob => ?_)⟩⟩
      have heq := sigDistinct_eq_of_obsEq hnd hu hr hob
      subst heq; exact Nat.le_refl _
  | t :: ts, acc, hnd => by
      simp only [List.foldl_cons]
      have hnd1 := insertPruned_sigDistinct fuel inputs t acc hnd
      have ⟨hnd2, hmin2⟩ := foldl_insertPruned_min fuel inputs ts (insertPruned fuel inputs t acc) hnd1
      refine ⟨hnd2, fun r hr => ?_⟩
      have ⟨hmints, hminins⟩ := hmin2 r hr
      refine ⟨fun u hu hob => ?_, fun u hu hob => ?_⟩
      · cases List.mem_cons.mp hu with
        | inl hut =>
          subst hut
          rcases insertPruned_contains_new fuel inputs u acc with ⟨w, hw, hobw, hszw⟩
          have hle := hminins w hw (hobw.trans hob)
          exact Nat.le_trans hle hszw
        | inr huts => exact hmints u huts hob
      · rcases insertPruned_preserves_old fuel inputs t acc u hu with ⟨w, hw, hobw, hszw⟩
        have hle := hminins w hw (hobw.trans hob)
        exact Nat.le_trans hle hszw

theorem pruneBank_sigDistinct (fuel : Nat) (inputs : List Input) (bank : List STerm) :
    SigDistinct fuel inputs (pruneBank fuel inputs bank) :=
  (foldl_insertPruned_min fuel inputs bank [] (by simp [SigDistinct])).1

theorem pruneBank_sound (fuel : Nat) (inputs : List Input) (bank : List STerm) :
    ∀ t' ∈ pruneBank fuel inputs bank,
      t' ∈ bank ∧ (∀ t ∈ bank, obsEq fuel inputs t t' → astSize t' ≤ astSize t) := by
  intro t' ht'
  have hmem : t' ∈ bank := by
    cases foldl_insertPruned_subset fuel inputs bank [] t' ht' with
    | inl h => exact h
    | inr h => exact nomatch h
  have hmin := (foldl_insertPruned_min fuel inputs bank [] (by simp [SigDistinct])).2 t' ht'
  exact ⟨hmem, hmin.1⟩

theorem pruneBank_exists_min_rep (fuel : Nat) (inputs : List Input) (bank : List STerm) :
    ∀ t ∈ bank, ∃ t' ∈ pruneBank fuel inputs bank,
      obsEq fuel inputs t' t ∧ astSize t' ≤ astSize t :=
  (foldl_insertPruned_rep fuel inputs bank []).2

inductive Compositional (atoms : List STerm) : STerm → Prop where
  | atom {t : STerm} (h : t ∈ atoms) : Compositional atoms t
  | add {a b : STerm} (ha : Compositional atoms a) (hb : Compositional atoms b) :
      Compositional atoms (.add a b)
  | sub {a b : STerm} (ha : Compositional atoms a) (hb : Compositional atoms b) :
      Compositional atoms (.sub a b)
  | cons {h t : STerm} (hh : Compositional atoms h) (ht : Compositional atoms t) :
      Compositional atoms (.cons h t)
  | app {f a : STerm} (hf : Compositional atoms f) (ha : Compositional atoms a) :
      Compositional atoms (.app f a)
  | ifz {c t e : STerm}
      (hc : Compositional atoms c) (ht : Compositional atoms t) (he : Compositional atoms e) :
      Compositional atoms (.ifz c t e)

def stepBankBounded (K : Nat) (atoms bank : List STerm) : List STerm :=
  let binOps :=
    bank.flatMap fun a =>
      bank.flatMap fun b =>
        [.add a b, .sub a b, .cons a b, .app a b]
  let triOps :=
    bank.flatMap fun c =>
      bank.flatMap fun t =>
        bank.map fun e => .ifz c t e
  (atoms ++ bank ++ binOps ++ triOps).filter (fun t => decide (astSize t ≤ K))

def prunedBottomUp (fuel : Nat) (inputs : List Input) (atoms : List STerm) (K : Nat) :
    Nat → List STerm
  | 0     => pruneBank fuel inputs (atoms.filter (fun t => decide (astSize t ≤ K)))
  | d + 1 => pruneBank fuel inputs (stepBankBounded K atoms (prunedBottomUp fuel inputs atoms K d))

theorem prunedBottomUp_size_bound (fuel : Nat) (inputs : List Input)
    (atoms : List STerm) (K : Nat) :
    ∀ d t, t ∈ prunedBottomUp fuel inputs atoms K d → astSize t ≤ K
  | 0, t, ht => by
      have hmem := (pruneBank_sound fuel inputs _ t ht).1
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
  | d + 1, t, ht => by
      have hmem := (pruneBank_sound fuel inputs _ t ht).1
      exact of_decide_eq_true (List.mem_filter.mp hmem).2

private theorem prunedBottomUp_step_mono (fuel : Nat) (inputs : List Input)
    (atoms : List STerm) (K d : Nat) {t : STerm}
    (ht : t ∈ prunedBottomUp fuel inputs atoms K d) :
    ∃ t' ∈ prunedBottomUp fuel inputs atoms K (d + 1),
      obsEq fuel inputs t' t ∧ astSize t' ≤ astSize t := by
  have hsz : astSize t ≤ K := prunedBottomUp_size_bound fuel inputs atoms K d t ht
  have hin : t ∈ stepBankBounded K atoms (prunedBottomUp fuel inputs atoms K d) := by
    simp only [stepBankBounded, List.mem_filter, List.mem_append, decide_eq_true_eq]
    exact ⟨Or.inl (Or.inl (Or.inr ht)), hsz⟩
  exact pruneBank_exists_min_rep fuel inputs _ t hin

private theorem prunedBottomUp_mono (fuel : Nat) (inputs : List Input)
    (atoms : List STerm) (K : Nat) :
    ∀ {d1 d2 : Nat}, d1 ≤ d2 → ∀ {t : STerm},
      t ∈ prunedBottomUp fuel inputs atoms K d1 →
      ∃ t' ∈ prunedBottomUp fuel inputs atoms K d2,
        obsEq fuel inputs t' t ∧ astSize t' ≤ astSize t := by
  intro d1 d2 hle
  induction hle with
  | refl =>
    intro t ht
    exact ⟨t, ht, rfl, Nat.le_refl _⟩
  | step _ ih =>
    intro t ht
    rcases ih ht with ⟨u, hu, hob1, hsz1⟩
    rcases prunedBottomUp_step_mono fuel inputs atoms K _ hu with ⟨v, hv, hob2, hsz2⟩
    exact ⟨v, hv, hob2.trans hob1, Nat.le_trans hsz2 hsz1⟩

private theorem prunedBottomUp_complete_depth (fuel : Nat) (inputs : List Input)
    (atoms : List STerm) (K : Nat) :
    ∀ {t : STerm}, Compositional atoms t → astSize t ≤ K →
      ∃ t' ∈ prunedBottomUp fuel inputs atoms K (astSize t),
        obsEq fuel inputs t' t ∧ astSize t' ≤ astSize t := by
  intro t hcomp hK
  induction hcomp with
  | @atom u hatom =>
    have hin0 : u ∈ atoms.filter (fun w => decide (astSize w ≤ K)) := by
      simp [List.mem_filter, hatom, hK]
    rcases pruneBank_exists_min_rep fuel inputs _ u hin0 with ⟨t0, ht0, hob0, hsz0⟩
    rcases prunedBottomUp_mono fuel inputs atoms K (Nat.zero_le (astSize u)) ht0 with
      ⟨t', ht', hob1, hsz1⟩
    exact ⟨t', ht', hob1.trans hob0, Nat.le_trans hsz1 hsz0⟩
  | @add a b ha hb iha ihb =>
    have hK' : 1 + astSize a + astSize b ≤ K := by simpa [astSize] using hK
    rcases iha (by omega) with ⟨a0, ha0, hoba0, hsza0⟩
    rcases ihb (by omega) with ⟨b0, hb0, hobb0, hszb0⟩
    let d := astSize a + astSize b
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize a ≤ d) ha0 with
      ⟨a1, ha1, hoba1, hsza1⟩
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize b ≤ d) hb0 with
      ⟨b1, hb1, hobb1, hszb1⟩
    have hszAdd : astSize (.add a1 b1) ≤ K := by
      simp only [astSize]; omega
    have hinStep : .add a1 b1 ∈ stepBankBounded K atoms (prunedBottomUp fuel inputs atoms K d) := by
      simp only [stepBankBounded, List.mem_filter, List.mem_append, List.mem_flatMap,
        decide_eq_true_eq]
      refine ⟨Or.inl (Or.inr ⟨a1, ha1, b1, hb1, by simp⟩), hszAdd⟩
    have hEqSize : astSize (.add a b) = d + 1 := by simp only [astSize, d]; omega
    rw [hEqSize]
    rcases pruneBank_exists_min_rep fuel inputs _ (.add a1 b1) hinStep with ⟨t', ht', hob', hsz'⟩
    have hcong := obsEq_congruence fuel inputs (.add .hole1 .hole2)
      (hoba1.trans hoba0) (hobb1.trans hobb0)
    refine ⟨t', ht', hob'.trans hcong, ?_⟩
    simp only [astSize] at hsz' ⊢; omega
  | @sub a b ha hb iha ihb =>
    have hK' : 1 + astSize a + astSize b ≤ K := by simpa [astSize] using hK
    rcases iha (by omega) with ⟨a0, ha0, hoba0, hsza0⟩
    rcases ihb (by omega) with ⟨b0, hb0, hobb0, hszb0⟩
    let d := astSize a + astSize b
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize a ≤ d) ha0 with
      ⟨a1, ha1, hoba1, hsza1⟩
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize b ≤ d) hb0 with
      ⟨b1, hb1, hobb1, hszb1⟩
    have hszSub : astSize (.sub a1 b1) ≤ K := by
      simp only [astSize]; omega
    have hinStep : .sub a1 b1 ∈ stepBankBounded K atoms (prunedBottomUp fuel inputs atoms K d) := by
      simp only [stepBankBounded, List.mem_filter, List.mem_append, List.mem_flatMap,
        decide_eq_true_eq]
      refine ⟨Or.inl (Or.inr ⟨a1, ha1, b1, hb1, by simp⟩), hszSub⟩
    have hEqSize : astSize (.sub a b) = d + 1 := by simp only [astSize, d]; omega
    rw [hEqSize]
    rcases pruneBank_exists_min_rep fuel inputs _ (.sub a1 b1) hinStep with ⟨t', ht', hob', hsz'⟩
    have hcong := obsEq_congruence fuel inputs (.sub .hole1 .hole2)
      (hoba1.trans hoba0) (hobb1.trans hobb0)
    refine ⟨t', ht', hob'.trans hcong, ?_⟩
    simp only [astSize] at hsz' ⊢; omega
  | @cons h tl hh htl ihh ihtl =>
    have hK' : 1 + astSize h + astSize tl ≤ K := by simpa [astSize] using hK
    rcases ihh (by omega) with ⟨a0, ha0, hoba0, hsza0⟩
    rcases ihtl (by omega) with ⟨b0, hb0, hobb0, hszb0⟩
    let d := astSize h + astSize tl
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize h ≤ d) ha0 with
      ⟨a1, ha1, hoba1, hsza1⟩
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize tl ≤ d) hb0 with
      ⟨b1, hb1, hobb1, hszb1⟩
    have hszCons : astSize (.cons a1 b1) ≤ K := by
      simp only [astSize]; omega
    have hinStep : .cons a1 b1 ∈ stepBankBounded K atoms (prunedBottomUp fuel inputs atoms K d) := by
      simp only [stepBankBounded, List.mem_filter, List.mem_append, List.mem_flatMap,
        decide_eq_true_eq]
      refine ⟨Or.inl (Or.inr ⟨a1, ha1, b1, hb1, by simp⟩), hszCons⟩
    have hEqSize : astSize (.cons h tl) = d + 1 := by simp only [astSize, d]; omega
    rw [hEqSize]
    rcases pruneBank_exists_min_rep fuel inputs _ (.cons a1 b1) hinStep with ⟨t', ht', hob', hsz'⟩
    have hcong := obsEq_congruence fuel inputs (.cons .hole1 .hole2)
      (hoba1.trans hoba0) (hobb1.trans hobb0)
    refine ⟨t', ht', hob'.trans hcong, ?_⟩
    simp only [astSize] at hsz' ⊢; omega
  | @app f a hf ha ihf iha =>
    have hK' : 1 + astSize f + astSize a ≤ K := by simpa [astSize] using hK
    rcases ihf (by omega) with ⟨a0, ha0, hoba0, hsza0⟩
    rcases iha (by omega) with ⟨b0, hb0, hobb0, hszb0⟩
    let d := astSize f + astSize a
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize f ≤ d) ha0 with
      ⟨a1, ha1, hoba1, hsza1⟩
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize a ≤ d) hb0 with
      ⟨b1, hb1, hobb1, hszb1⟩
    have hszApp : astSize (.app a1 b1) ≤ K := by
      simp only [astSize]; omega
    have hinStep : .app a1 b1 ∈ stepBankBounded K atoms (prunedBottomUp fuel inputs atoms K d) := by
      simp only [stepBankBounded, List.mem_filter, List.mem_append, List.mem_flatMap,
        decide_eq_true_eq]
      refine ⟨Or.inl (Or.inr ⟨a1, ha1, b1, hb1, by simp⟩), hszApp⟩
    have hEqSize : astSize (.app f a) = d + 1 := by simp only [astSize, d]; omega
    rw [hEqSize]
    rcases pruneBank_exists_min_rep fuel inputs _ (.app a1 b1) hinStep with ⟨t', ht', hob', hsz'⟩
    have hcong := obsEq_congruence fuel inputs (.app .hole1 .hole2)
      (hoba1.trans hoba0) (hobb1.trans hobb0)
    refine ⟨t', ht', hob'.trans hcong, ?_⟩
    simp only [astSize] at hsz' ⊢; omega
  | @ifz c brt bre hc ht he ihc iht ihe =>
    have hK' : 1 + astSize c + astSize brt + astSize bre ≤ K := by simpa [astSize] using hK
    rcases ihc (by omega) with ⟨c0, hc0, hobc0, hszc0⟩
    rcases iht (by omega) with ⟨t0, ht0, hobt0, hszt0⟩
    rcases ihe (by omega) with ⟨e0, he0, hobe0, hsze0⟩
    let d := astSize c + astSize brt + astSize bre
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize c ≤ d) hc0 with
      ⟨c1, hc1, hobc1, hszc1⟩
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize brt ≤ d) ht0 with
      ⟨t1, ht1, hobt1, hszt1⟩
    rcases prunedBottomUp_mono fuel inputs atoms K (by omega : astSize bre ≤ d) he0 with
      ⟨e1, he1, hobe1, hsze1⟩
    have hszIfz : astSize (.ifz c1 t1 e1) ≤ K := by
      simp only [astSize]; omega
    have hinStep : .ifz c1 t1 e1 ∈ stepBankBounded K atoms (prunedBottomUp fuel inputs atoms K d) := by
      simp only [stepBankBounded, List.mem_filter, List.mem_append, List.mem_flatMap,
        List.mem_map, decide_eq_true_eq]
      refine ⟨Or.inr ⟨c1, hc1, t1, ht1, e1, he1, rfl⟩, hszIfz⟩
    have hEqSize : astSize (.ifz c brt bre) = d + 1 := by simp only [astSize, d]; omega
    rw [hEqSize]
    rcases pruneBank_exists_min_rep fuel inputs _ (.ifz c1 t1 e1) hinStep with ⟨t', ht', hob', hsz'⟩
    have hcong1 := obsEq_congruence fuel inputs (.ifz .hole1 .hole2 (.const e1))
      (hobc1.trans hobc0) (hobt1.trans hobt0)
    have hcong2 := obsEq_congruence fuel inputs (.ifz (.const c) (.const brt) .hole1)
      (hobe1.trans hobe0) (obsEq_refl fuel inputs c)
    have hcong : obsEq fuel inputs (.ifz c1 t1 e1) (.ifz c brt bre) :=
      hcong1.trans hcong2
    refine ⟨t', ht', hob'.trans hcong, ?_⟩
    simp only [astSize] at hsz' ⊢; omega

theorem pruneBank_complete_min_size (fuel : Nat) (inputs : List Input)
    (atoms : List STerm) (K : Nat) (spec : List Val)
    {t : STerm} (hcomp : Compositional atoms t) (hK : astSize t ≤ K)
    (hspec : sig fuel inputs t = spec) :
    ∃ t' ∈ prunedBottomUp fuel inputs atoms K K,
      sig fuel inputs t' = spec ∧ astSize t' ≤ astSize t ∧ astSize t' ≤ K := by
  rcases prunedBottomUp_complete_depth fuel inputs atoms K hcomp hK with ⟨u, hu, hob1, hsz1⟩
  rcases prunedBottomUp_mono fuel inputs atoms K hK hu with ⟨t', ht', hob2, hsz2⟩
  exact ⟨t', ht', (hob2.trans hob1).trans hspec, Nat.le_trans hsz2 hsz1,
    Nat.le_trans (Nat.le_trans hsz2 hsz1) hK⟩

def BoundedTerm (varMax litMax : Nat) : STerm → Prop
  | .var i              => i < varMax
  | .lit n              => n < litMax
  | .nil                => True
  | .lam body           => BoundedTerm varMax litMax body
  | .add a b            => BoundedTerm varMax litMax a ∧ BoundedTerm varMax litMax b
  | .sub a b            => BoundedTerm varMax litMax a ∧ BoundedTerm varMax litMax b
  | .cons h t           => BoundedTerm varMax litMax h ∧ BoundedTerm varMax litMax t
  | .app f a            => BoundedTerm varMax litMax f ∧ BoundedTerm varMax litMax a
  | .ifz c t e          =>
      BoundedTerm varMax litMax c ∧ BoundedTerm varMax litMax t ∧ BoundedTerm varMax litMax e
  | .matchList xs nc cc =>
      BoundedTerm varMax litMax xs ∧ BoundedTerm varMax litMax nc ∧ BoundedTerm varMax litMax cc

def termsOfExactSize (varMax litMax : Nat) : Nat → List STerm
  | 0 => []
  | 1 =>
      (List.range varMax).map .var ++
      (List.range litMax).map .lit ++
      [.nil]
  | n + 2 =>
      let prev := termsOfExactSize varMax litMax (n + 1)
      let lams := prev.map .lam
      let binPairs : List (STerm × STerm) :=
        (List.finRange (n + 1)).flatMap fun i =>
          let s1 := i.val + 1
          let s2 := (n + 1) - s1
          (termsOfExactSize varMax litMax s1).flatMap fun a =>
            (termsOfExactSize varMax litMax s2).map fun b => (a, b)
      let adds := binPairs.map fun p => .add p.1 p.2
      let subs := binPairs.map fun p => .sub p.1 p.2
      let conss := binPairs.map fun p => .cons p.1 p.2
      let apps := binPairs.map fun p => .app p.1 p.2
      let triTriples : List (STerm × STerm × STerm) :=
        (List.finRange (n + 1)).flatMap fun i =>
          (List.finRange (n + 1)).flatMap fun j =>
            let s1 := i.val + 1
            let s2 := j.val + 1
            if s1 + s2 < n + 2 then
              let s3 := (n + 1) - (s1 + s2)
              (termsOfExactSize varMax litMax s1).flatMap fun a =>
                (termsOfExactSize varMax litMax s2).flatMap fun b =>
                  (termsOfExactSize varMax litMax s3).map fun c => (a, b, c)
            else []
      let ifzs := triTriples.map fun p => .ifz p.1 p.2.1 p.2.2
      let mls := triTriples.map fun p => .matchList p.1 p.2.1 p.2.2
      lams ++ adds ++ subs ++ conss ++ apps ++ ifzs ++ mls
termination_by n => n

def allBoundedTerms (varMax litMax K : Nat) : List STerm :=
  (List.range (K + 1)).flatMap (termsOfExactSize varMax litMax)

private theorem mem_binPairs {varMax litMax n : Nat} {a b : STerm}
    (ha : a ∈ termsOfExactSize varMax litMax (astSize a))
    (hb : b ∈ termsOfExactSize varMax litMax (astSize b))
    (hsum : astSize a + astSize b = n + 1) :
    (a, b) ∈ (List.finRange (n + 1)).flatMap fun i =>
      let s1 := i.val + 1
      let s2 := (n + 1) - s1
      (termsOfExactSize varMax litMax s1).flatMap fun x =>
        (termsOfExactSize varMax litMax s2).map fun y => (x, y) := by
  have ha1 := astSize_pos a
  have hb1 := astSize_pos b
  let idx : Fin (n + 1) := ⟨astSize a - 1, by omega⟩
  rw [List.mem_flatMap]
  refine ⟨idx, List.mem_finRange idx, ?_⟩
  have hs1 : idx.val + 1 = astSize a := by simp [idx]; omega
  have hs2 : n + 1 - astSize a = astSize b := by omega
  simp only [hs1, hs2, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, rfl⟩

private theorem mem_triTriples {varMax litMax n : Nat} {a b c : STerm}
    (ha : a ∈ termsOfExactSize varMax litMax (astSize a))
    (hb : b ∈ termsOfExactSize varMax litMax (astSize b))
    (hc : c ∈ termsOfExactSize varMax litMax (astSize c))
    (hsum : astSize a + astSize b + astSize c = n + 1) :
    (a, b, c) ∈ (List.finRange (n + 1)).flatMap fun i =>
      (List.finRange (n + 1)).flatMap fun j =>
        let s1 := i.val + 1
        let s2 := j.val + 1
        if s1 + s2 < n + 2 then
          let s3 := (n + 1) - (s1 + s2)
          (termsOfExactSize varMax litMax s1).flatMap fun x =>
            (termsOfExactSize varMax litMax s2).flatMap fun y =>
              (termsOfExactSize varMax litMax s3).map fun z => (x, y, z)
        else [] := by
  have ha1 := astSize_pos a
  have hb1 := astSize_pos b
  have hc1 := astSize_pos c
  let idx1 : Fin (n + 1) := ⟨astSize a - 1, by omega⟩
  let idx2 : Fin (n + 1) := ⟨astSize b - 1, by omega⟩
  rw [List.mem_flatMap]
  refine ⟨idx1, List.mem_finRange idx1, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨idx2, List.mem_finRange idx2, ?_⟩
  have hs1 : idx1.val + 1 = astSize a := by simp [idx1]; omega
  have hs2 : idx2.val + 1 = astSize b := by simp [idx2]; omega
  have hlt : astSize a + astSize b < n + 2 := by omega
  have hs3 : n + 1 - (astSize a + astSize b) = astSize c := by omega
  simp only [hs1, hs2, hlt, ↓reduceIte, hs3, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, c, hc, rfl⟩

theorem mem_termsOfExactSize (varMax litMax : Nat) :
    ∀ t : STerm, BoundedTerm varMax litMax t →
      t ∈ termsOfExactSize varMax litMax (astSize t) := by
  intro t hbt
  induction t with
  | var i =>
    simp only [astSize, termsOfExactSize, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨i, hbt, rfl⟩)
  | lit n =>
    simp only [astSize, termsOfExactSize, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨n, hbt, rfl⟩)
  | nil =>
    simp [astSize, termsOfExactSize]
  | lam body ih =>
    have hb1 := astSize_pos body
    obtain ⟨m, hm⟩ : ∃ m, astSize body = m + 1 := ⟨astSize body - 1, by omega⟩
    have hsz : astSize (.lam body) = m + 2 := by simp only [astSize]; omega
    rw [hsz, termsOfExactSize]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨body, hm ▸ ih hbt, rfl⟩)))))
  | add a b iha ihb =>
    have ha1 := astSize_pos a
    have hb1 := astSize_pos b
    obtain ⟨m, hm⟩ : ∃ m, astSize a + astSize b = m + 1 := ⟨astSize a + astSize b - 1, by omega⟩
    have hsz : astSize (.add a b) = m + 2 := by simp only [astSize]; omega
    rw [hsz, termsOfExactSize]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨(a, b), mem_binPairs (iha hbt.1) (ihb hbt.2) hm, rfl⟩)))))
  | sub a b iha ihb =>
    have ha1 := astSize_pos a
    have hb1 := astSize_pos b
    obtain ⟨m, hm⟩ : ∃ m, astSize a + astSize b = m + 1 := ⟨astSize a + astSize b - 1, by omega⟩
    have hsz : astSize (.sub a b) = m + 2 := by simp only [astSize]; omega
    rw [hsz, termsOfExactSize]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨(a, b), mem_binPairs (iha hbt.1) (ihb hbt.2) hm, rfl⟩))))
  | cons h tl ihh ihtl =>
    have hh1 := astSize_pos h
    have ht1 := astSize_pos tl
    obtain ⟨m, hm⟩ : ∃ m, astSize h + astSize tl = m + 1 := ⟨astSize h + astSize tl - 1, by omega⟩
    have hsz : astSize (.cons h tl) = m + 2 := by simp only [astSize]; omega
    rw [hsz, termsOfExactSize]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr
      ⟨(h, tl), mem_binPairs (ihh hbt.1) (ihtl hbt.2) hm, rfl⟩)))
  | app f a ihf iha =>
    have hf1 := astSize_pos f
    have ha1 := astSize_pos a
    obtain ⟨m, hm⟩ : ∃ m, astSize f + astSize a = m + 1 := ⟨astSize f + astSize a - 1, by omega⟩
    have hsz : astSize (.app f a) = m + 2 := by simp only [astSize]; omega
    rw [hsz, termsOfExactSize]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr
      ⟨(f, a), mem_binPairs (ihf hbt.1) (iha hbt.2) hm, rfl⟩))
  | ifz c brt bre ihc iht ihe =>
    have hc1 := astSize_pos c
    have ht1 := astSize_pos brt
    have he1 := astSize_pos bre
    obtain ⟨m, hm⟩ : ∃ m, astSize c + astSize brt + astSize bre = m + 1 :=
      ⟨astSize c + astSize brt + astSize bre - 1, by omega⟩
    have hsz : astSize (.ifz c brt bre) = m + 2 := by simp only [astSize]; omega
    rw [hsz, termsOfExactSize]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr
      ⟨(c, brt, bre), mem_triTriples (ihc hbt.1) (iht hbt.2.1) (ihe hbt.2.2) hm, rfl⟩)
  | matchList xs nc cc ihx ihn ihc =>
    have hx1 := astSize_pos xs
    have hn1 := astSize_pos nc
    have hc1 := astSize_pos cc
    obtain ⟨m, hm⟩ : ∃ m, astSize xs + astSize nc + astSize cc = m + 1 :=
      ⟨astSize xs + astSize nc + astSize cc - 1, by omega⟩
    have hsz : astSize (.matchList xs nc cc) = m + 2 := by simp only [astSize]; omega
    rw [hsz, termsOfExactSize]
    simp only [List.mem_append, List.mem_map]
    exact Or.inr
      ⟨(xs, nc, cc), mem_triTriples (ihx hbt.1) (ihn hbt.2.1) (ihc hbt.2.2) hm, rfl⟩

theorem mem_allBoundedTerms {varMax litMax K : Nat} {t : STerm}
    (hb : BoundedTerm varMax litMax t) (hK : astSize t ≤ K) :
    t ∈ allBoundedTerms varMax litMax K := by
  simp only [allBoundedTerms, List.mem_flatMap, List.mem_range]
  exact ⟨astSize t, Nat.lt_succ_of_le hK, mem_termsOfExactSize varMax litMax t hb⟩

private theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
      have hxin : x ∈ ys := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := by
        intro y hy
        have hne : y ≠ x := fun h => hxnot (h ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem x hy))
      have ih := nodup_length_le_of_subset hxsnd hsub'
      have herase : (ys.erase x).length + 1 = ys.length := by
        rw [List.length_erase_of_mem hxin]
        have hpos : 0 < ys.length := List.length_pos_of_mem hxin
        omega
      simp only [List.length_cons]
      omega

def encodeNat : Nat → List Bool
  | 0     => [false]
  | n + 1 => true :: encodeNat n

theorem encodeNat_length : ∀ n, (encodeNat n).length = n + 1
  | 0     => rfl
  | n + 1 => by simp [encodeNat, encodeNat_length n]

private theorem encodeNat_prefix_inj :
    ∀ {m n : Nat} {r1 r2 : List Bool},
      encodeNat m ++ r1 = encodeNat n ++ r2 → m = n ∧ r1 = r2
  | 0, 0, _, _, h => by simpa [encodeNat] using h
  | 0, _ + 1, _, _, h => by simp [encodeNat] at h
  | _ + 1, 0, _, _, h => by simp [encodeNat] at h
  | m + 1, n + 1, r1, r2, h => by
      simp only [encodeNat, List.cons_append, List.cons.injEq] at h
      have ⟨hmn, hr⟩ := encodeNat_prefix_inj h.2
      exact ⟨congrArg Nat.succ hmn, hr⟩

def encodeTerm : STerm → List Bool
  | .var i              => [false, false, false, false] ++ encodeNat i
  | .lit n              => [false, false, false, true]  ++ encodeNat n
  | .nil                => [false, false, true,  false]
  | .lam body           => [false, false, true,  true]  ++ encodeTerm body
  | .add a b            => [false, true,  false, false] ++ encodeTerm a ++ encodeTerm b
  | .sub a b            => [false, true,  false, true]  ++ encodeTerm a ++ encodeTerm b
  | .cons h t           => [false, true,  true,  false] ++ encodeTerm h ++ encodeTerm t
  | .app f a            => [false, true,  true,  true]  ++ encodeTerm f ++ encodeTerm a
  | .ifz c t e          => [true,  false, false, false] ++ encodeTerm c ++ encodeTerm t ++ encodeTerm e
  | .matchList xs nc cc => [true,  false, false, true]  ++ encodeTerm xs ++ encodeTerm nc ++ encodeTerm cc

private theorem encodeTerm_prefix_inj :
    ∀ {t1 t2 : STerm} {r1 r2 : List Bool},
      encodeTerm t1 ++ r1 = encodeTerm t2 ++ r2 → t1 = t2 ∧ r1 = r2
  | .var i, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, false_and, and_false] at h
      have ⟨hi, hr⟩ := encodeNat_prefix_inj h.2.2.2.2
      exact ⟨congrArg STerm.var hi, hr⟩
  | .lit n, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      have ⟨hn, hr⟩ := encodeNat_prefix_inj h.2.2.2.2
      exact ⟨congrArg STerm.lit hn, hr⟩
  | .nil, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      exact ⟨rfl, h.2.2.2.2⟩
  | .lam b1, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      have ⟨hb, hr⟩ := encodeTerm_prefix_inj h.2.2.2.2
      exact ⟨congrArg STerm.lam hb, hr⟩
  | .add a1 b1, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      have ⟨ha, hr1⟩ := encodeTerm_prefix_inj h.2.2.2.2
      have ⟨hb, hr2⟩ := encodeTerm_prefix_inj hr1
      subst ha; subst hb; exact ⟨rfl, hr2⟩
  | .sub a1 b1, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      have ⟨ha, hr1⟩ := encodeTerm_prefix_inj h.2.2.2.2
      have ⟨hb, hr2⟩ := encodeTerm_prefix_inj hr1
      subst ha; subst hb; exact ⟨rfl, hr2⟩
  | .cons h1 t1, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      have ⟨hh, hr1⟩ := encodeTerm_prefix_inj h.2.2.2.2
      have ⟨ht, hr2⟩ := encodeTerm_prefix_inj hr1
      subst hh; subst ht; exact ⟨rfl, hr2⟩
  | .app f1 a1, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      have ⟨hf, hr1⟩ := encodeTerm_prefix_inj h.2.2.2.2
      have ⟨ha, hr2⟩ := encodeTerm_prefix_inj hr1
      subst hf; subst ha; exact ⟨rfl, hr2⟩
  | .ifz c1 br1 e1, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      have ⟨hc, hr1⟩ := encodeTerm_prefix_inj h.2.2.2.2
      have ⟨hb, hr2⟩ := encodeTerm_prefix_inj hr1
      have ⟨he, hr3⟩ := encodeTerm_prefix_inj hr2
      subst hc; subst hb; subst he; exact ⟨rfl, hr3⟩
  | .matchList x1 n1 c1, t2, r1, r2, h => by
      cases t2 <;> simp only [encodeTerm, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
      have ⟨hx, hr1⟩ := encodeTerm_prefix_inj h.2.2.2.2
      have ⟨hn, hr2⟩ := encodeTerm_prefix_inj hr1
      have ⟨hc, hr3⟩ := encodeTerm_prefix_inj hr2
      subst hx; subst hn; subst hc; exact ⟨rfl, hr3⟩

theorem encodeTerm_injective {t1 t2 : STerm} (h : encodeTerm t1 = encodeTerm t2) : t1 = t2 := by
  have h' : encodeTerm t1 ++ [] = encodeTerm t2 ++ [] := by simpa using h
  exact (encodeTerm_prefix_inj h').1

theorem encodeTerm_length_bound (varMax litMax : Nat) :
    ∀ {t : STerm}, BoundedTerm varMax litMax t →
      (encodeTerm t).length ≤ (5 + max varMax litMax) * astSize t := by
  intro t hb
  induction t with
  | var i =>
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil,
      encodeNat_length]
    simp only [BoundedTerm] at hb
    have hle : varMax ≤ max varMax litMax := Nat.le_max_left _ _
    omega
  | lit n =>
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil,
      encodeNat_length]
    simp only [BoundedTerm] at hb
    have hle : litMax ≤ max varMax litMax := Nat.le_max_right _ _
    omega
  | nil =>
    simp only [encodeTerm, astSize, List.length_cons, List.length_nil]
    omega
  | lam b ih =>
    have h1 := ih hb
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | add a b iha ihb =>
    have h1 := iha hb.1
    have h2 := ihb hb.2
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | sub a b iha ihb =>
    have h1 := iha hb.1
    have h2 := ihb hb.2
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | cons h tl ihh ihtl =>
    have h1 := ihh hb.1
    have h2 := ihtl hb.2
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | app f a ihf iha =>
    have h1 := ihf hb.1
    have h2 := iha hb.2
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | ifz c brt bre ihc iht ihe =>
    have h1 := ihc hb.1
    have h2 := iht hb.2.1
    have h3 := ihe hb.2.2
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | matchList xs nc cc ihx ihn ihc =>
    have h1 := ihx hb.1
    have h2 := ihn hb.2.1
    have h3 := ihc hb.2.2
    simp only [encodeTerm, astSize, List.length_append, List.length_cons, List.length_nil]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

theorem anti_cheat_budget_bound (varMax litMax K : Nat) :
    (∀ t : STerm, BoundedTerm varMax litMax t → astSize t ≤ K →
      t ∈ allBoundedTerms varMax litMax K ∧
      (encodeTerm t).length ≤ (5 + max varMax litMax) * K) ∧
    (∀ H : List STerm, H.Nodup →
      (∀ t ∈ H, BoundedTerm varMax litMax t ∧ astSize t ≤ K) →
      H.length ≤ (allBoundedTerms varMax litMax K).length) ∧
    (∀ t1 t2 : STerm, encodeTerm t1 = encodeTerm t2 → t1 = t2) := by
  refine ⟨?_, ?_, fun _ _ h => encodeTerm_injective h⟩
  · intro t hb hK
    refine ⟨mem_allBoundedTerms hb hK, ?_⟩
    exact Nat.le_trans (encodeTerm_length_bound varMax litMax hb)
      (Nat.mul_le_mul_left _ hK)
  · intro H hnd hH
    exact nodup_length_le_of_subset hnd (fun t ht =>
      mem_allBoundedTerms (hH t ht).1 (hH t ht).2)

end SupGen.ObsPrune
