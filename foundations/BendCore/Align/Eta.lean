import BendCore.Proof.Typing
import BendCore.Proof.SubjectReduction

open Quan Term

-- Step 3.1: Sound η-Conversion & η-Expansion for BendCore.
-- Closes the semantic gap between bend2 (which converts functions up to η)
-- and bendtt.lean (which previously required fragile η-long expansion in safe.ts).

namespace Align.Eta

-- Standard η-expansion of a function term at quantity q: `λq x => (f q x)`.
def etaExpand (q : Quan) (f : Term) : Term :=
  Lam q (App q (Term.ren Nat.succ f) (Var 0))

-- Parallel reduction extended with live-preserving η-contraction.
-- Requiring `q.live = p.live` ensures `Lam Q2 → Lam Q1` commutes cleanly with η.
inductive ParEta (bk : Book) : Term → Term → Prop
  | par   : Par bk a b → ParEta bk a b
  | eta   : q.live = p.live → ParEta bk f f' →
            ParEta bk (Lam q (App p (Term.ren Nat.succ f) (Var 0))) f'
  | ann   : ParEta bk x x' → ParEta bk T T' → ParEta bk (Ann x T) (Ann x' T')
  | lett  : ParEta bk v v' → ParEta bk f f' → ParEta bk (Let q v f) (Let q v' f')
  | typ   : ParEta bk q q' → ParEta bk (Typ q) (Typ q')
  | min   : ParEta bk a a' → ParEta bk b b' → ParEta bk (Min a b) (Min a' b')
  | all   : ParEta bk A A' → ParEta bk B B' → ParEta bk (All q A B) (All q A' B')
  | lam   : ParEta bk f f' → (p = q ∨ p = q.lin) → ParEta bk (Lam q f) (Lam p f')
  | app   : ParEta bk f f' → ParEta bk x x' → ParEta bk (App q f x) (App q f' x')
  | sig   : ParEta bk A A' → ParEta bk B B' → ParEta bk (Sig q A B) (Sig q A' B')
  | tup   : ParEta bk a a' → ParEta bk b b' → ParEta bk (Tup q a b) (Tup q a' b')
  | prj   : ParEta bk h h' → ParEta bk (Prj h) (Prj h')
  | mat   : ParEta bk h h' → ParEta bk m m' → ParEta bk (Mat k h m) (Mat k h' m')
  | eql   : ParEta bk a a' → ParEta bk b b' → ParEta bk T T' →
            ParEta bk (Eql a b T) (Eql a' b' T')
  | rwt   : ParEta bk e e' → ParEta bk P P' → ParEta bk f f' →
            ParEta bk (Rwt e P f) (Rwt e' P' f')

inductive ParsEta (bk : Book) : Term → Term → Prop
  | refl : ParsEta bk t t
  | step : ParEta bk t u → ParsEta bk u v → ParsEta bk t v

-- Equivalence closure of ParEta (bidirectional βδη conversion).
inductive ConvEta (bk : Book) : Term → Term → Prop
  | step  : ParEta bk a b → ConvEta bk a b
  | refl  : ConvEta bk a a
  | symm  : ConvEta bk a b → ConvEta bk b a
  | trans : ConvEta bk a b → ConvEta bk b c → ConvEta bk a c

theorem parEta_refl : ParEta bk t t := .par par_refl

theorem pars_to_parsEta (h : Pars bk a b) : ParsEta bk a b := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.par s) ih

theorem parsEta_trans (h1 : ParsEta bk a b) (h2 : ParsEta bk b c) : ParsEta bk a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem parsEta_to_convEta (h : ParsEta bk a b) : ConvEta bk a b := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .trans (.step s) ih

theorem conv_to_convEta (h : Conv bk a b) : ConvEta bk a b :=
  let ⟨_, h1, h2⟩ := h
  .trans (parsEta_to_convEta (pars_to_parsEta h1)) (.symm (parsEta_to_convEta (pars_to_parsEta h2)))

-- Lifting `ConvEta` through constructors.
theorem convEta_map (F : Term → Term) (hF : ∀ {a b}, ParEta bk a b → ParEta bk (F a) (F b))
    (h : ConvEta bk a b) : ConvEta bk (F a) (F b) := by
  induction h with
  | step s => exact .step (hF s)
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem convEta_bin (F : Term → Term → Term)
    (hF : ∀ {a a' b b'}, ParEta bk a a' → ParEta bk b b' → ParEta bk (F a b) (F a' b'))
    (h1 : ConvEta bk a a') (h2 : ConvEta bk b b') : ConvEta bk (F a b) (F a' b') :=
  .trans (convEta_map (F · b) (hF · parEta_refl) h1) (convEta_map (F a' ·) (hF parEta_refl ·) h2)

theorem convEta_tri (F : Term → Term → Term → Term)
    (hF : ∀ {a a' b b' c c'}, ParEta bk a a' → ParEta bk b b' → ParEta bk c c' →
      ParEta bk (F a b c) (F a' b' c'))
    (h1 : ConvEta bk a a') (h2 : ConvEta bk b b') (h3 : ConvEta bk c c') :
    ConvEta bk (F a b c) (F a' b' c') :=
  .trans (convEta_map (F · b c) (hF · parEta_refl parEta_refl) h1)
    (.trans (convEta_map (F a' · c) (hF parEta_refl · parEta_refl) h2)
      (convEta_map (F a' b' ·) (hF parEta_refl parEta_refl ·) h3))

-- ============================================================================
-- Theorem 1: Typing & Operational Soundness of η-Expansion
-- ============================================================================

-- Weakening `Typed` by one binder (via `typed_sub` on `Var ∘ Nat.succ`).
theorem typed_weaken {bk : Book} {Γ : List Term} {t T X : Term}
    (h : Typed bk Γ t T) : Typed bk (X :: Γ) (Term.ren Nat.succ t) (Term.ren Nat.succ T) := by
  rw [ren_as_sub t, ren_as_sub T]
  refine typed_sub h fun i A hA => ?_
  show Typed bk (X :: Γ) (Var (i + 1)) (sub (Var ∘ Nat.succ) (ren (· + (i + 1)) A))
  rw [sub_ren]
  have hcomp : (Var ∘ Nat.succ) ∘ (· + (i + 1)) = Var ∘ (· + (i + 1 + 1)) :=
    funext fun x => congrArg Var (by dsimp; omega)
  rw [hcomp, ← ren_as_sub]
  exact Typed.var (bk := bk) (Γ := X :: Γ) (i := i + 1) hA

-- η-expansion preserves typing at `All q A B`!
theorem typed_eta_expand {bk : Book} {Γ : List Term} {q : Quan} {f A B : Term}
    (hf : Typed bk Γ f (All q A B)) (hq : q = Q2 → Typed bk Γ A T2) :
    Typed bk Γ (etaExpand q f) (All q A B) := by
  refine Typed.lam rfl hq ?_
  have hw : Typed bk (A :: Γ) (Term.ren Nat.succ f) (All q (Term.ren Nat.succ A) (Term.ren (Ren.up Nat.succ) B)) :=
    typed_weaken hf
  have hv : Typed bk (A :: Γ) (Var 0) (Term.ren Nat.succ A) := by
    simpa [Nat.add_comm] using Typed.var (bk := bk) (Γ := A :: Γ) (i := 0) (A := A) rfl
  have happ := Typed.app hw hv
  have hinst : Term.inst (Term.ren (Ren.up Nat.succ) B) (Var 0) = B := by
    rw [Term.inst, sub_ren]
    have hcomp : Subst.one (Var 0) ∘ Ren.up Nat.succ = Var := by
      funext i; cases i <;> rfl
    rw [hcomp, sub_var]
  exact hinst ▸ happ

-- Operational faithfulness: applying an η-expanded closed function steps directly to `App q f v`.
theorem eval_eta_app {bk : Book} {q : Quan} {f v : Term}
    (hf : Closed f) (hv : q.live = true → Value bk v) (hd : q = Q2 → Data v) :
    Eval bk (App q (etaExpand q f) v) (App q f v) := by
  have heq : Term.inst (App q (Term.ren Nat.succ f) (Var 0)) v = App q f v := by
    simp only [Term.inst, Term.sub, Subst.one, closed_ren hf]
    rw [hf (Subst.one v)]
  exact heq ▸ Eval.beta rfl hv hd

-- Affinity preservation: η-expanding a live function preserves exact binder usage (1 live use for q=1, 0 for q=0).
theorem uses_etaExpand_body (f : Term) (q : Quan) :
    Quan.allows q (Term.uses (App q (Term.ren Nat.succ f) (Var 0)) 0) = true := by
  have h0 : ∀ (t : Term) (r : Ren) (i : Nat), (∀ v, i ≠ r v) → Term.uses (Term.ren r t) i = 0 := by
    intro t; induction t <;> intro r i h <;> simp_all [Term.ren, Term.uses] <;>
      apply_assumption <;> rintro (_ | _) <;> simp [Ren.up, h]
  have hf0 : Term.uses (Term.ren Nat.succ f) 0 = 0 := h0 f Nat.succ 0 (fun _ => by omega)
  cases q <;> simp [Term.uses, Quan.live, Quan.allows, hf0]

-- ============================================================================
-- Theorem 2: ParEta Preserves Type Formers (Zero Risk to Type/Data/Empty Disjointness!)
-- ============================================================================

-- Every non-Lam former (Typ, All, Sig, Enu, Eql, Lab, Rfl, Tup, Prj, Mat) is preserved by ParEta.
theorem parEta_former {bk : Book} (h : ParEta bk a b) (ha : a.former ≠ 0)
    (hnl : ∀ q f, a ≠ Lam q f) : b.former = a.former := by
  induction h with
  | par s => exact pars_former (.step s .refl) ha
  | eta => exact absurd rfl (hnl _ _)
  | lam => exact absurd rfl (hnl _ _)
  | ann | lett | app | rwt => simp [Term.former] at ha
  | typ | min | all | sig | eql | tup | prj | mat => rfl

-- ============================================================================
-- Theorem 3: Executable η-Aware Conversion (`Term.convEta`) & Soundness!
-- ============================================================================

def asLam : Term → Option (Quan × Term)
  | Lam q f => some (q, f)
  | _       => none

theorem asLam_eq_some {t : Term} {q : Quan} {f : Term} :
    asLam t = some (q, f) ↔ t = Lam q f := by
  cases t <;> simp [asLam]

def Term.convEta (ck : Book) (cl : Bool) : Nat → Term → Term → Bool × Nat
  | 0, _, _ => (false, 0)
  | n + 1, a, b =>
    if a = b then
      (true, n)
    else
      let (a, m) := Term.wnf ck cl n a []
      let (b, m) := Term.wnf ck cl (min m n) b []
      match asLam a, asLam b with
      | some (q, f), some (p, g) =>
        if q.lin = p.lin then Term.convEta ck false (min m n) f g else (false, m)
      | some (q, f), none =>
        Term.convEta ck false (min m n) f (App q (Term.ren Nat.succ b) (Var 0))
      | none, some (q, g) =>
        Term.convEta ck false (min m n) (App q (Term.ren Nat.succ a) (Var 0)) g
      | none, none =>
        match Term.parts a b with
        | some ps =>
          let go := fun (r : Bool × Nat) (p : Term × Term) =>
            if r.1 then Term.convEta ck (cl && !Term.binds a) (min r.2 n) p.1 p.2 else r
          ps.foldl go (true, min m n)
        | none => (false, m)

theorem parts_convEta {bk : Book} (h : Term.parts a b = some ps)
    (H : ∀ p ∈ ps, ConvEta bk p.1 p.2) : ConvEta bk a b := by
  have L {q f g} (hc : ConvEta bk f g) : ConvEta bk (Lam q f) (Lam q.lin g) :=
    .trans (.step (.par (.lam par_refl (.inr rfl)))) (convEta_map (Lam q.lin) (ParEta.lam · (.inl rfl)) hc)
  unfold Term.parts at h
  split at h <;> (try split at h) <;> cases h <;> subst_vars <;> simp at H
  · exact convEta_bin (All _) (fun h1 h2 => ParEta.all h1 h2) H.1 H.2
  · exact .trans (L H) (.symm (‹Quan.lin _ = _› ▸ L .refl))
  · exact convEta_bin (App _) (fun h1 h2 => ParEta.app h1 h2) H.1 H.2
  · exact convEta_bin (Sig _) (fun h1 h2 => ParEta.sig h1 h2) H.1 H.2
  · exact convEta_bin (Tup _) (fun h1 h2 => ParEta.tup h1 h2) H.1 H.2
  · exact convEta_map Prj (fun h1 => ParEta.prj h1) H
  · exact convEta_map Typ (fun h1 => ParEta.typ h1) H
  · exact convEta_bin Min (fun h1 h2 => ParEta.min h1 h2) H.1 H.2
  · exact convEta_bin (Mat _) (fun h1 h2 => ParEta.mat h1 h2) H.1 H.2
  · exact convEta_tri Eql (fun h1 h2 h3 => ParEta.eql h1 h2 h3) H.1 H.2.1 H.2.2
  · exact convEta_tri Rwt (fun h1 h2 h3 => ParEta.rwt h1 h2 h3) H.1 H.2.1 H.2.2
  · exact .refl

theorem convEta_sound {ck bk : Book} (hb : Sees ck bk) :
    (Term.convEta ck cl n a b).1 = true → ConvEta bk a b := by
  induction n using Nat.strongRecOn generalizing a b cl; rename_i n ih
  unfold Term.convEta; split; nofun; split
  · intro _; subst_vars; exact .refl
  split; rename_i a' m1 ha'
  split; rename_i b' m2 hb'
  have hwa : ConvEta bk a a' := parsEta_to_convEta (pars_to_parsEta (wnf_nil hb ha'))
  have hwb : ConvEta bk b b' := parsEta_to_convEta (pars_to_parsEta (wnf_nil hb hb'))
  intro h
  refine .trans hwa (.trans ?_ (.symm hwb))
  cases hla : asLam a' with
  | some p1 =>
    obtain ⟨q, f⟩ := p1
    have ea : a' = Lam q f := asLam_eq_some.1 hla
    cases hlb : asLam b' with
    | some p2 =>
      obtain ⟨p, g⟩ := p2
      have eb : b' = Lam p g := asLam_eq_some.1 hlb
      simp only [hla, hlb] at h; split at h
      · rename_i hlin
        have hc : ConvEta bk f g := ih _ (by omega) h
        have L {r x y} (hc : ConvEta bk x y) : ConvEta bk (Lam r x) (Lam r.lin y) :=
          .trans (.step (.par (.lam par_refl (.inr rfl)))) (convEta_map (Lam r.lin) (ParEta.lam · (.inl rfl)) hc)
        rw [ea, eb]
        exact .trans (L hc) (.symm (hlin ▸ L .refl))
      · cases h
    | none =>
      simp only [hla, hlb] at h
      have hc : ConvEta bk f (App q (Term.ren Nat.succ b') (Var 0)) := ih _ (by omega) h
      have hlam : ConvEta bk (Lam q f) (Lam q (App q (Term.ren Nat.succ b') (Var 0))) :=
        convEta_map (Lam q) (ParEta.lam · (.inl rfl)) hc
      rw [ea]
      exact .trans hlam (.step (.eta rfl parEta_refl))
  | none =>
    cases hlb : asLam b' with
    | some p2 =>
      obtain ⟨q, g⟩ := p2
      have eb : b' = Lam q g := asLam_eq_some.1 hlb
      simp only [hla, hlb] at h
      have hc : ConvEta bk (App q (Term.ren Nat.succ a') (Var 0)) g := ih _ (by omega) h
      have hlam : ConvEta bk (Lam q (App q (Term.ren Nat.succ a') (Var 0))) (Lam q g) :=
        convEta_map (Lam q) (ParEta.lam · (.inl rfl)) hc
      rw [eb]
      exact .trans (.symm (.step (.eta rfl parEta_refl))) hlam
    | none =>
      simp only [hla, hlb] at h
      split at h
      · rename_i ps hps
        have ⟨_, hf⟩ := fold_true (g := fun m x y => Term.convEta ck _ (min m _) x y) h
        exact parts_convEta hps fun p hp => let ⟨_, hpm⟩ := hf p hp; ih _ (by omega) hpm
      · cases h

end Align.Eta
