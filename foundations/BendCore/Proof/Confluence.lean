import BendCore.Spec
import BendCore.Autosubst

open Quan Term

-- Confluence
-- ----------

-- the complete development: every redex of t, at once
open Classical in
noncomputable def Term.dev (bk : Book) : Term → Term
  | Ref k =>
    match Book.get bk k with
    | some d => if Closed d.v then d.v else Ref k
    | none   => Ref k
  | Ann x _ => dev bk x
  | Let _ v f => inst (dev bk f) (dev bk v)
  | All q A B => All q (dev bk A) (dev bk B)
  | Lam q f => Lam q.lin (dev bk f)
  | App _ (Lam _ f) x => inst (dev bk f) (dev bk x)
  | App q (Prj h) (Tup r a b) =>
    App q (App (Quan.fld r q) (dev bk h) (dev bk a)) (dev bk b)
  | App q (Mat k h m) (Lab j) =>
    if j = k then dev bk h else App q (dev bk m) (Lab j)
  | App q f x => App q (dev bk f) (dev bk x)
  | Sig q A B => Sig q (dev bk A) (dev bk B)
  | Tup q a b => Tup q (dev bk a) (dev bk b)
  | Prj h => Prj (dev bk h)
  | Mat k h m => Mat k (dev bk h) (dev bk m)
  | Eql a b T => Eql (dev bk a) (dev bk b) (dev bk T)
  | Typ q => Typ (dev bk q)
  | Min a b => qmin (dev bk a) (dev bk b)
  | Rwt Rfl _ f => dev bk f
  | Rwt e P f => Rwt (dev bk e) (dev bk P) (dev bk f)
  | t => t

theorem par_refl {t : Term} : Par bk t t := by
  induction t <;> constructor <;> first | assumption | exact .inl rfl

theorem pars_trans : Pars bk a b → Pars bk b c → Pars bk a c
  | .refl, g => g
  | .step s h, g => .step s (pars_trans h g)

-- Pars is a congruence where Par is one
theorem pars_map (C : Term → Term) (hC : ∀ {a b}, Par bk a b → Par bk (C a) (C b)) :
    Pars bk a b → Pars bk (C a) (C b)
  | .refl => .refl
  | .step s h => .step (hC s) (pars_map C hC h)

theorem pars2 (C : Term → Term → Term)
    (hC : ∀ {a a' b b'}, Par bk a a' → Par bk b b' → Par bk (C a b) (C a' b')) :
    Pars bk a a' → Pars bk b b' → Pars bk (C a b) (C a' b') := fun ha hb =>
  pars_trans (pars_map (C · b) (hC · par_refl) ha) (pars_map (C a') (hC par_refl) hb)

theorem pars3 (C : Term → Term → Term → Term)
    (hC : ∀ {a a' b b' c c'}, Par bk a a' → Par bk b b' → Par bk c c' → Par bk (C a b c) (C a' b' c')) :
    Pars bk a a' → Pars bk b b' → Pars bk c c' → Pars bk (C a b c) (C a' b' c') := fun ha hb hc =>
  pars_trans (pars2 (C · · c) (hC · · par_refl) ha hb) (pars_map (C a' b') (hC par_refl par_refl) hc)

theorem ren_inst : ren r (inst f v) =
    inst (ren (Ren.up r) f) (ren r v) := by
  simp [ren_as_sub, inst_sub, ← up_sub_ren, up_var]

-- qmin forces .Q2 and .Q0 on either side; else it is the meet itself
theorem qmin_eq : qmin (Lab "Q2") x = x ∧ qmin x (Lab "Q2") = x ∧
    qmin (Lab "Q0") x = Lab "Q0" ∧ qmin x (Lab "Q0") = Lab "Q0" := by
  and_intros <;> unfold qmin <;> split <;> simp_all


theorem qmin_view (a b : Term) : qmin a b = Min a b ∨ (a = Lab "Q2" ∧ qmin a b = b) ∨
    (b = Lab "Q2" ∧ qmin a b = a) ∨ ((a = Lab "Q0" ∨ b = Lab "Q0") ∧ qmin a b = Lab "Q0") ∨
    (a = Lab "Q1" ∧ b = Lab "Q1" ∧ qmin a b = Lab "Q1") := by
  unfold qmin; split <;> simp_all

-- a map that keeps labels and meets keeps a forced meet
theorem qmin_map (f : Term → Term) (hl : ∀ k, f (Lab k) = Lab k) :
    qmin a b = Min a b ∨ f (qmin a b) = qmin (f a) (f b) := by
  rcases qmin_view a b with e | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl | rfl, e⟩ | ⟨rfl, rfl, e⟩ <;> simp [e, hl, qmin_eq]

theorem par_ren : Par bk t u → Par bk (ren r t) (ren r u) := by
  intro h; induction h generalizing r <;> simp [ren, ren_inst]
  case delta hk hc => rw [ren_as_sub, hc]; exact .delta hk hc
  case meet => rcases qmin_map (ren r) (fun _ => rfl) with e | e <;> rw [e] <;> constructor <;> apply_assumption
  all_goals first | apply Par.split | apply Par.miss | constructor
  all_goals first | assumption | apply_assumption

theorem par_sub : Par bk t u → (∀ i, Par bk (σ i) (τ i)) →
    Par bk (sub σ t) (sub τ u) := by
  have U {σ τ} (h : ∀ i, Par bk (σ i) (τ i)) : ∀ i, Par bk (Subst.up σ i) (Subst.up τ i)
    | 0 => .var | _ + 1 => par_ren (h _)
  intro h hs; induction h generalizing σ τ <;> simp [sub, inst_sub]
  case delta hk hc => rw [hc]; exact .delta hk hc
  case meet => rcases qmin_map (sub τ) (fun _ => rfl) with e | e <;> rw [e] <;> constructor <;> apply_assumption <;> exact hs
  all_goals first | exact hs _ | apply Par.split | apply Par.miss | constructor
  all_goals first | assumption | (apply_assumption; (repeat apply U); exact hs)

theorem par_inst (hf : Par bk f f') (hv : Par bk v v') :
    Par bk (inst f v) (inst f' v') :=
  par_sub hf fun | 0 => hv | _ + 1 => .var

theorem qmin_par (ha : Par bk a A) (hb : Par bk b B) : Par bk (qmin a b) (qmin A B) := by
  have L {k c} (h : Par bk (Lab k) c) : c = Lab k := by cases h; rfl
  rcases qmin_view a b with e | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl | rfl, e⟩ | ⟨rfl, rfl, e⟩ <;> rw [e]
  · exact .meet ha hb
  all_goals (try cases L ha) <;> (try cases L hb) <;> (try simp only [qmin_eq]) <;> first
    | assumption | exact .lab | exact e ▸ .lab

-- Takahashi: dev t is a Par reduct of every Par reduct of t
theorem triangle (h : Par bk t u) : Par bk u (dev bk t) := by
  induction h
  case ref => (conv => arg 3; whnf); split <;> (try split) <;> constructor <;> assumption
  case delta hk hc => (conv => arg 3; whnf); simp [hk, hc, par_refl]
  case app h1 h2 ih1 ih2 =>
    cases h1 <;> try exact .app ih1 ih2
    case lam => cases ih1; exact .beta ‹_› ih2
    all_goals cases h2 <;> try exact .app ih1 ih2
    all_goals cases ih1
    · cases ih2; exact .split ‹_› ‹_› ‹_›
    · show Par _ _ (ite ..); split; subst_vars; exact .hit ‹_›; exact .miss ‹_› ‹_›
  case rwt h1 _ _ _ _ ih => cases h1 <;> first | exact .rwt ‹_› ‹_› ‹_› | exact .cast ih
  case hit => show Par _ _ (ite ..); simpa
  case miss hne _ ih => show Par _ _ (ite ..); simp only [hne]; exact .app ih .lab
  all_goals first | assumption | (first | constructor | apply par_inst | apply qmin_par) <;>
    first | assumption | (constructor <;> assumption) | (rcases ‹_ ∨ _› with rfl | rfl <;> simp)

-- the strip lemma, from the triangle
theorem strip (h : Par bk a b) : Pars bk a c → ∃ d, Pars bk b d ∧ Par bk c d
  | .refl => ⟨_, .refl, h⟩
  | .step s p => (strip (triangle s) p).imp fun _ h' => ⟨.step (triangle h) h'.1, h'.2⟩

theorem confluent : Claim.confluent := by
  intro bk a b c p q; induction p generalizing c with
  | refl => exact ⟨c, q, .refl⟩
  | step s _ ih => have ⟨_, h1, h2⟩ := strip s q; exact (ih _ h1).imp fun _ h => ⟨h.1, .step h2 h.2⟩

theorem conv_trans : Conv bk a b → Conv bk b c → Conv bk a c := fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ =>
  have ⟨_, h5, h6⟩ := confluent _ _ _ _ h2 h3
  ⟨_, pars_trans h1 h5, pars_trans h4 h6⟩

theorem conv_sub : Conv bk a b → Conv bk (sub σ a) (sub σ b) := fun ⟨_, h1, h2⟩ =>
  ⟨_, pars_map _ (par_sub · fun _ => par_refl) h1, pars_map _ (par_sub · fun _ => par_refl) h2⟩

-- the former of a type or value; 0 for a redex, variable or call
def Term.former : Term → Nat
  | Typ _     => 1
  | All _ _ _ => 2
  | Sig _ _ _ => 3
  | Enu _     => 4
  | Eql _ _ _ => 5
  | Lam _ _   => 6
  | Prj _     => 7
  | Mat _ _ _ => 8
  | Efq       => 9
  | Tup _ _ _ => 10
  | Lab _     => 11
  | Rfl       => 12
  | _         => 0

theorem pars_former : Pars bk a b → former a ≠ 0 → former b = former a := by
  intro h n; induction h with
  | refl => rfl
  | step s _ ih => cases s <;> first | exact ih n | nomatch n rfl

-- a former only reduces to itself
theorem conv_former : Conv bk a b → former a ≠ 0 → former b ≠ 0 →
    former a = former b := fun ⟨_, h1, h2⟩ n1 n2 =>
  (pars_former h1 n1).symm.trans (pars_former h2 n2)

-- the parts of convertible All or Σ convert
theorem conv_bin (hC : C = All ∨ C = Sig) : Conv bk (C p A B) (C q A' B') →
    p = q ∧ Conv bk A A' ∧ Conv bk B B' := fun ⟨c, h1, h2⟩ => by
  have I {t u p A B} (h : Pars bk t u) : t = C p A B →
      ∃ A' B', u = C p A' B' ∧ Pars bk A A' ∧ Pars bk B B' := by
    induction h generalizing A B with
    | refl => exact (⟨_, _, ·, .refl, .refl⟩)
    | step s _ ih =>
      rintro rfl; rcases hC with rfl | rfl <;> cases s <;>
        have ⟨_, _, e, h3, h4⟩ := ih rfl <;> exact ⟨_, _, e, .step ‹_› h3, .step ‹_› h4⟩
  obtain ⟨_, _, rfl, h3, h4⟩ := I h1 rfl
  have ⟨_, _, e2, h5, h6⟩ := I h2 rfl
  rcases hC with rfl | rfl <;> cases e2 <;> exact ⟨rfl, ⟨_, h3, h5⟩, ⟨_, h4, h6⟩⟩

theorem pars_fix (p : Pars bk t u) (h : ∀ v, Par bk t v → v = t := by intro _ s; cases s; rfl) :
    u = t := by
  induction p with
  | refl => rfl
  | step s _ ih => cases h _ s; exact ih h

theorem enu_inj : Conv bk (Enu ks) (Enu js) → ks = js := fun ⟨_, h1, h2⟩ => by
  cases pars_fix h1; cases pars_fix h2; rfl

theorem csym : Conv bk a b → Conv bk b a
  | ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩

theorem crefl : Conv bk a a := ⟨_, .refl, .refl⟩

theorem fits_sub (h : Fits bk A B) : Fits bk (sub σ A) (sub σ B) := by
  induction h generalizing σ
  case typ s => exact .typ fun τ => by simpa only [sub_sub] using s _
  all_goals solve_by_elim [Fits.conv, Fits.enu, Fits.all, Fits.trans, conv_sub]


-- Closed terms, uses
-- ------------------

theorem closed_ren (h : Closed t) : ren r t = t := by
  rw [ren_as_sub]; exact h _

theorem closed_iff : Closed t ↔ ren Nat.succ t = t :=
  ⟨closed_ren, ren_closed⟩

-- splits a closed term into its closed parts
macro "cl" t:term : tactic => `(tactic| simpa [closed_iff, ren] using $t)

-- Par keeps the terms that a renaming fixes, so Pars keeps Closed
theorem par_fix (h : Par bk t u) : ren r t = t → ren r u = u := by
  induction h generalizing r <;> simp_all [ren, ren_inst, closed_ren]
  case meet => intros; rcases qmin_map (ren r) (fun _ => rfl) with e | e <;> rw [e] <;> simp_all [ren]

theorem pars_closed (p : Pars bk t u) (c : Closed t) : Closed u := by
  induction p with | refl => exact c | step s _ ih => exact ih (ren_closed (par_fix s (closed_ren c)))
