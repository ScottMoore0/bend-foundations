import BendCore.Proof.Typing

open Quan Term

-- Subject reduction
-- -----------------

theorem pconv (h : Par bk a b) : Conv bk a b := ⟨b, .step h .refl, .refl⟩

-- what the syntax-directed rule of t says about t's type U
def Gen (bk : Book) (Γ : List Term) : Term → Term → Prop
  | Lam q f, U => ∃ p A B, U = All p A B ∧ p.live = q.live ∧
    (q = Q2 → Typed bk Γ A T2) ∧ Typed bk (A :: Γ) f B
  | App q f x, U => ∃ A B, U = inst B x ∧ Typed bk Γ f (All q A B) ∧ Typed bk Γ x A
  | Tup q a b, U => ∃ A B, U = Sig q A B ∧ Typed bk Γ a A ∧ Typed bk Γ b (inst B a)
  | Prj h, U => ∃ q r A B P, U = All q (Sig r A B) P ∧ q.live ∧
    Typed bk Γ h (All (Quan.fld r q) A (All q B (sub (Subst.tup r) P)))
  | Mat k h m, U => ∃ q ks P, U = All q (Enu ks) P ∧ q.live ∧
    Typed bk Γ h (inst P (Lab k)) ∧ Typed bk Γ m (All q (Enu (ks.erase k)) P)
  | Efq, U => ∃ q P, U = All q (Enu []) P ∧ q.live
  | Lab k, U => ∃ ks, U = Enu ks ∧ k ∈ ks
  | Rfl, U => ∃ a b T, U = Eql a b T ∧ Conv bk a b
  | Sig q A B, U => ∃ g, U = Typ g ∧ Typed bk Γ A (kindof q U) ∧
    Typed bk (A :: Γ) B (Typ (ren Nat.succ g))
  | Typ _, U | All .., U => U = T1
  | _, _ => True

-- the former of a value's type
def Term.tform : Term → Nat
  | Typ _ | All .. | Sig .. | Enu _ | Eql .. => 1
  | Tup .. => 3
  | Lab _ => 4
  | Rfl => 5
  | _ => 2

theorem gen (h : Typed bk Γ t T) :
    ∃ U, Gen bk Γ t U ∧ Fits bk U T ∧ (t.former ≠ 0 → U.former = t.tform) := by
  induction h
  all_goals first
    | refine ⟨_, ?_, .conv crefl, by simp [former, tform]⟩; simp only [Gen]
      repeat' first | assumption | refine ⟨_, ?_⟩ | constructor
      done
    | rename_i ih; exact ih.imp fun _ ⟨g, f, e⟩ => ⟨g, .trans f ‹_›, e⟩

theorem ctx_par (h : Typed bk (A :: Γ) t T) (p : Par bk A A') : Typed bk (A' :: Γ) t T := by
  refine sub_var t ▸ sub_var T ▸ typed_sub h fun i B e => ?_
  rw [sub_var]; cases i; cases e; exact .conv (.var rfl) (.conv (csym (pconv (par_ren p)))); exact .var e

theorem pars_eql : Pars bk s c → s = Eql a b T →
    ∃ x y z, c = Eql x y z ∧ Pars bk a x ∧ Pars bk b y := by
  intro h; induction h generalizing a b T with
  | refl => exact (⟨_, _, _, ·, .refl, .refl⟩)
  | step p _ ih =>
    rintro rfl; cases p; have ⟨_, _, _, e, h1, h2⟩ := ih rfl; exact ⟨_, _, _, e, .step ‹_› h1, .step ‹_› h2⟩

-- a {==} at an equation has convertible sides
theorem rfl_conv (h : Typed bk Γ Rfl (Eql a b A)) : Conv bk a b := by
  obtain ⟨_, ⟨_, _, _, rfl, hab⟩, f, -⟩ := gen h
  have ⟨_, h1, h2⟩ := fits_conv f crefl (by simp [former])
  obtain ⟨_, _, _, rfl, h3, h4⟩ := pars_eql h1 rfl
  obtain ⟨_, _, _, ⟨⟩, h5, h6⟩ := pars_eql h2 rfl
  exact conv_trans (csym ⟨_, h3, h5⟩) (conv_trans hab ⟨_, h4, h6⟩)

theorem lab_in (h : Typed bk Γ (Lab j) (Enu ks)) : j ∈ ks := by
  obtain ⟨_, ⟨js, rfl, hj⟩, hU, _⟩ := gen h
  have ⟨_, c, a⟩ := (fits_at hU).1 _ crefl nofun
  cases a <;> cases enu_inj c; exact hj; rename_i s; exact s hj

theorem split_inst : inst (sub (Subst.up (Subst.one a)) (sub (Subst.tup r) P)) b =
    inst P (Tup r a b) := by
  simp only [inst, sub_sub]; congr 1; funext i; cases i; exact congrArg (Tup r · b) ((sub_ren _).trans (sub_var a)); rfl

-- induction on Typed, inverting the redex by gen
theorem sr : Claim.sr := by
  intro bk Γ t u T wt h hp
  induction h generalizing u
  case conv _ hf ih => exact .conv (ih _ hp) hf
  all_goals cases hp
  case ref.delta e _ hc e' => cases e.symm.trans e'; exact hc _ ▸ typed_sub (wt _ _ e).2.1 nofun
  case ann.ann ihT ihx _ _ px pT => exact .conv (.ann (ihT _ pT) (.conv (ihx _ px) (.conv (pconv pT)))) (.conv (csym (pconv pT)))
  case rwt.rwt hF _ ihe ihP ihf _ _ _ pe pP pf =>
    exact .rwt (ihe _ pe) (ihP _ pP) (.trans (.conv (csym (pconv (par_inst (par_inst pP (par_ren pe)) par_refl)))) hF)
      (.conv (ihf _ pf) (.conv (pconv (par_inst (par_inst pP .rfl) par_refl))))
  case rwt.cast ihf he hF _ pf =>
    have ⟨_, h1, h2⟩ := rfl_conv he
    exact .conv (ihf _ pf)
      (.trans (.conv ⟨_, pars_map _ (par_inst par_refl) h1, pars_map _ (par_inst par_refl) h2⟩) hF)
  case min.meet iha ihb _ _ pa pb =>
    have ha := iha _ pa; have hb := ihb _ pb
    rcases qmin_view _ _ with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> first
      | exact .min ha hb | assumption | exact .lab (by decide)
  -- a λ+ stepped to a λ keeps its liveness and needs no Data
  case lam.lam q _ _ _ _ _ hl hq _ _ ihf _ _ e pf =>
    cases q <;> rcases e with rfl | rfl <;> exact .lam hl (by first | exact hq | nofun) (ihf _ pf)
  case app.app ihf ihx _ _ pf px => exact .conv (.app (ihf _ pf) (ihx _ px)) (.conv (csym (pconv (par_inst par_refl px))))
  case app.beta ihx _ _ _ _ pf _ ihf px =>
    obtain ⟨_, ⟨_, _, _, rfl, _, _, hb⟩, hF, _⟩ := gen (ihf _ (.lam pf (.inl rfl)))
    have ⟨_, hA, hB⟩ := fits_all hF
    exact .conv (typed_inst hb (.conv (ihx _ px) hA)) (.trans (fits_sub hB) (.conv (csym (pconv (par_inst par_refl px)))))
  case app.split ph pa pb _ ihf _ ihx =>
    obtain ⟨_, ⟨_, _, _, _, _, rfl, _, hh⟩, hU, _⟩ := gen (ihf _ (.prj ph))
    obtain ⟨rfl, hS, hP⟩ := fits_all hU
    obtain ⟨_, ⟨_, _, rfl, ha, hb⟩, hT, _⟩ := gen (ihx _ (.tup pa pb))
    obtain ⟨rfl, hA, hB⟩ := conv_bin (.inr rfl) (fits_conv (.trans hT hS) crefl (by simp [former]))
    exact .conv (split_inst ▸ Typed.app (Typed.app hh (.conv ha (.conv hA))) (.conv hb (.conv (conv_sub hB))) :)
      (.trans (fits_sub hP) (.conv (csym (pconv (par_inst par_refl (.tup pa pb))))))
  case app.hit ihf _ _ ph =>
    obtain ⟨_, ⟨_, _, _, rfl, _, hh, _⟩, hU, _⟩ := gen (ihf _ (.mat ph par_refl))
    exact .conv hh (fits_sub (fits_all hU).2.2)
  case app.miss hjk pm _ ihf hx _ =>
    obtain ⟨_, ⟨_, ks, _, rfl, _, _, hm⟩, hU, _⟩ := gen (ihf _ (.mat par_refl pm))
    obtain ⟨rfl, hE, hP⟩ := fits_all hU
    exact .conv (.app hm (.lab ((List.mem_erase_of_ne hjk).2 (lab_in (.conv hx hE))))) (fits_sub hP)
  all_goals first | (apply_assumption <;> first | assumption | exact par_inst ‹_› ‹_›) | constructor <;> first
    | assumption | (apply_assumption <;> first | assumption | exact par_inst ‹_› ‹_›)
    | exact ctx_par (by apply_assumption <;> assumption) ‹_›
    | exact .conv (by solve_by_elim) (.conv (by first | exact pconv ‹_› | exact pconv (par_inst par_refl ‹_›)))
    | solve_by_elim

theorem pars_sr : Book.WellTyped bk → Typed bk Γ t T → Pars bk t u → Typed bk Γ u T := by
  intro wt h p; induction p with | refl => exact h | step s _ ih => exact ih (sr _ _ _ _ _ wt h s)

-- a walk that needs more arguments reduces the spine to a λ or a λ-match
theorem walk_pars' (w : Walk bk t e xs o) : ∃ v,
    Pars bk (spine (sub (Env.sub e) t) xs) v ∧ (o = some v ∨ o = none ∧ takes v) := by
  induction w
  case app ih => exact ih
  case need t _ h => exact ⟨_, .refl, .inr ⟨rfl, by cases t <;> simp_all [takes, sub, spine]⟩⟩
  case done => exact ⟨_, .refl, .inl rfl⟩
  all_goals rename_i ih; have ⟨v, p, h⟩ := ih; refine ⟨v, .step ?_ p, h⟩; try rw [env_inst]
  all_goals refine par_spine (a := App ..) ?_; first | apply Par.beta | apply Par.split | apply Par.hit | apply Par.miss
  all_goals first | assumption | exact par_refl

theorem eval_pars : Book.Closed bk → Eval bk t u → Pars bk t u := by
  intro hc h; induction h
  case call e _ w =>
    obtain ⟨_, p, h | ⟨h, _⟩⟩ := walk_pars' w <;> cases h
    rw [env_nil] at p; exact .step (par_spine (.delta e (hc _ _ e))) p
  all_goals first
    | (first | apply pars2 _ .app | apply pars2 _ .tup | apply pars2 _ .lett | apply pars2 _ .min | apply pars3 _ .rwt) <;>
      first | assumption | exact .refl
    | refine .step ?_ .refl; first | apply Par.split | apply Par.miss | constructor
  all_goals first | assumption | exact par_refl
