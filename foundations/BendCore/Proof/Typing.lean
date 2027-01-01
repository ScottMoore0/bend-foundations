import BendCore.Proof.Confluence

open Quan Term

-- Evaluator
-- ---------

theorem par_spine : Par bk a b → Par bk (spine a xs) (spine b xs) :=
  match xs with
  | [] => id
  | _ :: _ => fun h => (par_spine (.app h par_refl) :)

theorem env_nil : sub (Env.sub []) t = t := sub_var t

theorem env_inst : sub (Env.sub (x :: e)) f =
    inst (sub (Subst.up (Env.sub e)) f) x := by
  simp only [inst, sub_sub]; congr 1; funext i
  cases i; rfl; simp [Subst.up, sub_ren]; exact (sub_var _).symm

-- the checker's book ck holds bk's defs, up to their opaque flags, and
-- their bodies are closed
def Sees (ck : Book) (bk : Book) : Prop :=
  ∀ k d, Book.get ck k = some d → ∃ o, Book.get bk k = some { d with o } ∧ Closed d.v

-- one strong induction on fuel for wnf, run, fire and val
theorem wnf_pars (hb : Sees ck bk) :
    Pars bk (spine t xs) (wnf ck cl n t xs).1 ∧
    (∀ {e u}, (run ck cl n t e xs).1 = some u → Pars bk (spine (sub (Env.sub e) t) xs) u) ∧
    (∀ {e u e' ys k}, fire ck cl n t e xs = (some (u, e', ys), k) →
      Pars bk (spine (sub (Env.sub e) t) xs) (spine (sub (Env.sub e') u) ys)) ∧
    ∀ {q v k}, val ck cl n q t = (v, k) → Pars bk t v := by
  induction n using Nat.strongRecOn generalizing t xs
  rename_i n ih
  have S {a b c xs} (p : Pars bk a b) (s : Par bk b c) :=
    pars_map (spine · xs) par_spine (pars_trans p (.step s .refl))
  have W {m a t xs} (p : Pars bk a (spine t xs)) (h : m < n := by omega) := pars_trans p (ih _ h).1
  have V {m x v k} (ex : wnf ck cl m x [] = (v, k)) (h : m < n := by omega) :=
    ex ▸ (ih _ h (t := x) (xs := [])).1
  have L {m q x v k} (ex : val ck cl m q x = (v, k)) (h : m < n := by omega) := (ih _ h (xs := [])).2.2.2 ex
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold wnf; split <;> (try split) <;> (try split) <;> try exact .refl
    · exact W (S .refl (.unann par_refl))
    · exact W (S (pars2 (Let _) .lett (L ‹_›) .refl) (.unlet par_refl par_refl))
    · exact W .refl
    · exact W (S (pars3 Rwt .rwt (V ‹_›) .refl .refl) (.cast par_refl))
    · exact S (pars3 Rwt .rwt (V ‹_›) .refl .refl) par_refl
    · exact S (pars2 Min .min (V ‹_›) (V ‹_›)) (.meet par_refl par_refl)
    · rename_i hd _ _ _ hr; have ⟨_, hd, hc⟩ := hb _ _ hd
      have := (ih _ (Nat.lt_add_one _)).2.1 (by rw [hr]); rw [env_nil] at this
      exact W (.step (par_spine (.delta hd hc)) this)
    · rename_i hf; exact W (by simpa [env_nil] using (ih _ (Nat.lt_add_one _)).2.2.1 hf)
  · unfold run at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try cases h) <;> try exact .refl
    refine pars_trans ((ih _ ?_).2.2.1 ‹_›) ((ih _ ?_).2.1 h) <;> omega
  · unfold fire at h
    split at h <;> (try split at h) <;> (try split at h) <;> cases h
    · exact .refl
    · rw [env_inst]; exact S (pars2 (App _) .app .refl (L ‹_›)) (.beta par_refl par_refl)
    all_goals refine S (pars2 (App _) .app .refl (V ‹_›)) ?_
    · exact .split par_refl par_refl par_refl
    · cases beq_iff_eq.1 ‹_›; exact .hit par_refl
    · exact .miss (by simp_all) par_refl
  · unfold val at h; split at h; split at h
    · split at h; split at h; cases h; exact pars_trans (V ‹_›) (pars2 (Tup _) .tup (L ‹_›) (L ‹_›))
    · exact V h
    · cases h; exact .refl

-- conv's fold: a true result passed every pair
theorem fold_true {g : Nat → Term → Term → Bool × Nat} : ∀ {s},
    (List.foldl (fun (r : Bool × Nat) (p : Term × Term) => if r.1 then g r.2 p.1 p.2 else r) s ps).1 = true →
    s.1 = true ∧ ∀ p ∈ ps, ∃ m, (g m p.1 p.2).1 = true := by
  induction ps <;> intro s h; exact ⟨h, nofun⟩
  rename_i ih; have ⟨h1, h2⟩ := ih h; simp only at h1; split at h1 <;> simp_all; exact ⟨_, h1⟩

-- heads whose parts convert convert
theorem parts_conv (h : parts a b = some ps) (H : ∀ p ∈ ps, Conv bk p.1 p.2) :
    Conv bk a b := by
  -- a λ+ steps to a λ, so λs of one lin convert when their bodies do
  have L {q f c} (h : Pars bk f c) : Pars bk (Lam q f) (Lam q.lin c) :=
    .step (.lam par_refl (.inr rfl)) (pars_map _ (.lam · (.inl rfl)) h)
  unfold parts at h
  split at h <;> (try split at h) <;> cases h <;> subst_vars <;> simp at H
  all_goals first
    | exact crefl
    | (obtain ⟨_, h1, h2⟩ := H; exact ⟨_, L h1, ‹Quan.lin _ = _› ▸ L h2⟩)
    | (obtain ⟨_, h1, h2⟩ := H; refine ⟨_, pars_map _ ?_ h1, pars_map _ ?_ h2⟩)
    | (obtain ⟨⟨_, h1, h2⟩, _, h3, h4⟩ := H; refine ⟨_, pars2 _ ?_ h1 h3, pars2 _ ?_ h2 h4⟩)
    | (obtain ⟨⟨_, h1, h2⟩, ⟨_, h3, h4⟩, _, h5, h6⟩ := H
       refine ⟨_, pars3 _ ?_ h1 h3 h5, pars3 _ ?_ h2 h4 h6⟩)
  all_goals intros; constructor <;> assumption

-- two kinds convert where their quantities do
theorem conv_typ : Conv bk (Typ a) (Typ b) ↔ Conv bk a b := by
  have P {t c a} (h : Pars bk t c) : t = Typ a → ∃ a', c = Typ a' ∧ Pars bk a a' := by
    induction h generalizing a with
    | refl => exact (⟨_, ·, .refl⟩)
    | step s _ ih => rintro rfl; cases s; have ⟨_, e, h⟩ := ih rfl; exact ⟨_, e, .step ‹_› h⟩
  refine ⟨fun ⟨_, h1, h2⟩ => ?_, fun h => parts_conv rfl (by simpa)⟩
  obtain ⟨_, rfl, p1⟩ := P h1 rfl; obtain ⟨_, ⟨⟩, p2⟩ := P h2 rfl; exact ⟨_, p1, p2⟩

theorem wnf_nil (hb : Sees ck bk) (e : wnf ck cl n t [] = (u, k)) : Pars bk t u :=
  (e ▸ (wnf_pars (t := t) (xs := []) hb).1 :)

theorem conv_sound (hb : Sees ck bk) : (Term.conv ck cl n a b).1 = true → Conv bk a b := by
  induction n using Nat.strongRecOn generalizing a b cl; rename_i n ih
  unfold Term.conv; split; nofun; split
  · intro _; subst_vars; exact crefl
  split; split; split
  · intro h; rename_i hps
    have ⟨_, hf⟩ := fold_true (g := fun m x y => Term.conv ck _ (min m _) x y) h
    have ⟨c, h1, h2⟩ := parts_conv hps fun p m => have ⟨_, hp⟩ := hf p m; ih _ (by omega) hp
    exact ⟨c, pars_trans (wnf_nil hb ‹_›) h1, pars_trans (wnf_nil hb ‹_›) h2⟩
  · nofun

theorem conv_lab : Conv bk t (Lab k) → Pars bk t (Lab k) := fun ⟨_, h1, h2⟩ => pars_fix h2 ▸ h1

theorem lab_inj (h : Conv bk (Lab j) (Lab k)) : k = j := Lab.inj (pars_fix (conv_lab h))

-- Y fits X part by part: kinds, enums and ∀s by their parts, else equal
inductive Fits.at (bk : Book) : Term → Term → Prop
  | refl : Fits.at bk X X
  | typ  : (∀ σ, Conv bk (Term.sub σ h) (Lab "Q2") → Conv bk (Term.sub σ g) (Lab "Q2")) →
           Fits.at bk (Typ g) (Typ h)
  | enu  : ks ⊆ js → Fits.at bk (Enu ks) (Enu js)
  | all  : Fits bk C A → Fits bk B D → Fits.at bk (All q A B) (All q C D)

theorem at_former (a : Fits.at bk X Y) : X.former = Y.former := by cases a <;> rfl

theorem at_trans (h1 : Fits.at bk X Y) (h2 : Fits.at bk Y Z) : Fits.at bk X Z := by
  cases h1 <;> cases h2 <;> first | assumption | constructor <;> solve_by_elim [Fits.trans, List.Subset.trans]

-- what U fits T says at a former: where T converts to X, U converts to a
-- Y that fits X part by part; where U converts to X, T to a Y X fits
theorem fits_at (h : Fits bk U T) :
    (∀ X, Conv bk T X → X.former ≠ 0 → ∃ Y, Conv bk U Y ∧ Fits.at bk Y X) ∧
    (∀ X, Conv bk U X → X.former ≠ 0 → ∃ Y, Conv bk T Y ∧ Fits.at bk X Y) := by
  induction h <;> refine ⟨fun X c n => ?_, fun X c n => ?_⟩
  case conv.refine_1 h => exact ⟨X, conv_trans h c, .refl⟩
  case conv.refine_2 h => exact ⟨X, conv_trans (csym h) c, .refl⟩
  case trans.refine_1 ih1 ih2 =>
    have ⟨Y, c, a⟩ := ih2.1 X c n; have ⟨Z, c, a'⟩ := ih1.1 Y c (at_former a ▸ n); exact ⟨Z, c, at_trans a' a⟩
  case trans.refine_2 ih1 ih2 =>
    have ⟨Y, c, a⟩ := ih1.2 X c n; have ⟨Z, c, a'⟩ := ih2.2 Y c (at_former a ▸ n); exact ⟨Z, c, at_trans a a'⟩
  all_goals have e := conv_former c (by simp [former]) n; cases X <;> simp [former] at e
  case typ.refine_1.Typ s _ | typ.refine_2.Typ s _ =>
    have e := conv_typ.1 c; refine ⟨_, crefl, .typ fun σ p => ?_⟩
    first | exact s σ (conv_trans (conv_sub e) p) | exact conv_trans (conv_sub (csym e)) (s σ p)
  case enu.refine_1.Enu | enu.refine_2.Enu => cases enu_inj c; exact ⟨_, crefl, .enu ‹_›⟩
  case all.refine_1.All | all.refine_2.All =>
    obtain ⟨rfl, h1, h2⟩ := conv_bin (.inl rfl) c; refine ⟨_, crefl, .all ?_ ?_⟩ <;>
      first | exact .trans (.conv (csym ‹_›)) ‹_› | exact .trans ‹_› (.conv ‹_›)

theorem fits_all (h : Fits bk (All p A B) (All q C D)) : p = q ∧ Fits bk C A ∧ Fits bk B D := by
  have ⟨_, c, a⟩ := (fits_at h).1 _ crefl nofun
  cases a <;> obtain ⟨rfl, hA, hB⟩ := conv_bin (.inl rfl) c <;> refine ⟨rfl, .trans ?_ (.conv (csym hA)), .trans (.conv hB) ?_⟩ <;>
    first | assumption | exact .conv crefl

-- a fit at a former other than a kind, a ∀ or an enum converts
theorem fits_conv (h : Fits bk U T) (c : Conv bk T X) (n : X.former ∉ [0, 1, 2, 4]) : Conv bk U X := by
  have ⟨_, c', a⟩ := (fits_at h).1 X c (by simp_all)
  cases a <;> simp_all [former]

-- a meet is .Q2 exactly where both sides are
theorem min2 : Conv bk (Min a b) (Lab "Q2") ↔ Conv bk a (Lab "Q2") ∧ Conv bk b (Lab "Q2") := by
  have P {t c} (h : Pars bk t c) : ∀ {a b}, t = Min a b → c = Lab "Q2" →
      Pars bk a (Lab "Q2") ∧ Pars bk b (Lab "Q2") := by
    induction h with
    | refl => rintro _ _ rfl ⟨⟩
    | step s hp ih =>
      rintro _ _ rfl rfl; cases s <;> try (rename_i a' b' _ _; rcases qmin_view a' b' with
        e | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl | rfl, e⟩ | ⟨rfl, rfl, e⟩ <;> rw [e] at hp ih)
      all_goals first
        | exact ⟨.step ‹_› (ih rfl rfl).1, .step ‹_› (ih rfl rfl).2⟩ | exact ⟨.step ‹_› .refl, .step ‹_› hp⟩
        | exact ⟨.step ‹_› hp, .step ‹_› .refl⟩ | exact absurd (lab_inj ⟨_, hp, .refl⟩) (by decide)
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => ⟨_, pars_trans (pars2 Min .min (conv_lab ha) (conv_lab hb))
    (.step (.meet .lab .lab) .refl), .refl⟩⟩
  have ⟨h1, h2⟩ := P (conv_lab h) rfl rfl; exact ⟨⟨_, h1, .refl⟩, ⟨_, h2, .refl⟩⟩

-- the checker's quantity order: g is .Q2 wherever h is
theorem qge_sound (hb : Sees ck bk) : (qge ck cl n g h).1 = true →
    ∀ σ, Conv bk (sub σ h) (Lab "Q2") → Conv bk (sub σ g) (Lab "Q2") := by
  induction n using Nat.strongRecOn generalizing g h; rename_i n ih
  unfold qge; split; nofun; rename_i n
  split; rename_i eg; split; rename_i eh
  have E {m x X k σ} (e : wnf ck cl m x [] = (X, k)) := conv_sub (σ := σ) ⟨_, wnf_nil hb e, .refl⟩
  split <;> intro hq σ p <;> replace p := conv_trans (csym (E eh)) p <;> refine conv_trans (E eg) ?_ <;>
    (try dsimp only at hq) <;> split at hq
  · refine min2.2 ⟨ih _ ?_ ‹_› σ p, ih _ ?_ hq σ p⟩ <;> omega
  · simp_all
  · refine ih _ ?_ ‹_› σ (min2.1 p).1; omega
  · refine ih _ ?_ hq σ (min2.1 p).2; omega
  · rename_i e; simp only [Bool.or_eq_true, beq_iff_eq] at e
    rcases e with ((rfl | rfl) | rfl) <;> first | exact crefl | exact absurd (lab_inj p) (by decide)
  · exact conv_trans (conv_sub (conv_sound hb hq)) p

theorem fits_sound (hb : Sees ck bk) (h : (fits ck cl n U T).1 = true) : Fits bk U T := by
  induction n using Nat.strongRecOn generalizing cl U T; rename_i n ih
  unfold fits at h; split at h; simp at h; rename_i n
  split at h
  · subst T; exact .conv crefl
  split at h; split at h
  refine .trans (.conv ⟨_, wnf_nil hb ‹_›, .refl⟩) (.trans ?_ (.conv ⟨_, .refl, wnf_nil hb ‹_›⟩))
  split at h
  · exact .typ (qge_sound hb h)
  · exact .enu fun _ m => by simpa using List.all_eq_true.1 h _ m
  · dsimp only at h; split at h
    · rename_i e; cases beq_iff_eq.1 e; split at h; refine .all (ih _ ?_ ‹_›) (ih _ ?_ h) <;> omega; simp_all
    · simp at h
  · exact .conv (conv_sound hb h)

theorem sees_nil : Sees Book.nil bk := fun _ _ h => by simp [Book.nil, Book.get, Book.of, Book.table] at h

-- a rigid pass and a full pass are each sound
theorem rigid_sound {P : Prop} {f : Book → Bool → Nat → Term → Term → Bool × Nat}
    (s : ∀ {ck}, Sees ck bk → (f ck cl n a b).1 = true → P) (hb : Sees ck bk)
    (h : (Term.rigid f ck cl n a b).1 = true) : P := by
  simp only [Term.rigid] at h; split at h; exact s sees_nil ‹_›; exact s hb h

-- a substitution from Γ into Δ that keeps types
def SubstOk (bk : Book) (Δ : List Term) (σ : Subst) (Γ : List Term) : Prop :=
  ∀ i A, Γ[i]? = some A →
    Typed bk Δ (σ i) (sub σ (ren (· + (i + 1)) A))

-- the Prj motive commutes with a lifted substitution
theorem tup_sub : sub (Subst.up (Subst.up σ)) (sub (Subst.tup r) P) =
    sub (Subst.tup r) (sub (Subst.up σ) P) := by
  simp only [sub_sub]; congr 1; funext i; cases i; rfl
  show ren _ (ren _ _) = sub _ (ren _ _); rw [ren_ren, sub_ren, ren_as_sub]; rfl

theorem kindof_sub : sub σ (kindof q K) = kindof q (sub σ K) := by
  cases q <;> rfl

-- one induction for renamings and substitutions: K types σ's
-- variables and lifts under a binder
theorem typed_gen (K : List Term → Subst → List Term → Prop)
    (hv : ∀ {Δ σ Γ}, K Δ σ Γ → SubstOk bk Δ σ Γ)
    (hu : ∀ {Δ σ Γ} A, K Δ σ Γ → K (sub σ A :: Δ) (Subst.up σ) (A :: Γ))
    (h : Typed bk Γ t T) : K Δ σ Γ → Typed bk Δ (sub σ t) (sub σ T) := by
  induction h generalizing Δ σ <;> intro k <;> (try simp only [sub, inst_sub, tup_sub, kindof_sub] at *)
  case var h => exact hv k _ _ h
  case rwt h _ ih1 ih2 ih3 =>
    exact .rwt (ih1 k) (by simpa only [sub, Subst.up, sub_succ] using ih2 (hu _ (hu _ k)))
      (by simpa only [inst_sub, sub_succ] using fits_sub h) (ih3 k)
  all_goals (try rw [sub_sub]) <;> constructor <;> (try rw [← sub_succ]) <;> solve_by_elim [conv_sub, fits_sub]

-- SubstOk lifts under a binder: typing survives renaming each variable
-- to one of its type, so σ's types weaken
theorem substok_up (k : SubstOk bk Δ σ Γ) :
    SubstOk bk (sub σ A :: Δ) (Subst.up σ) (A :: Γ) := by
  have W {Γ t T X} (h : Typed bk Γ t T) : Typed bk (X :: Γ) (ren Nat.succ t) (ren Nat.succ T) := by
    simp only [ren_as_sub]
    refine typed_gen (fun Δ σ Γ => ∀ i A, Γ[i]? = some A → ∃ j B, σ i = Var j ∧ Δ[j]? = some B ∧
      ren (· + (j + 1)) B = sub σ (ren (· + (i + 1)) A)) ?_ ?_ h ?_
    · exact fun k i A hA => have ⟨_, _, e, hB, e'⟩ := k i A hA; e ▸ e' ▸ .var hB
    · intro _ _ _ _ k i B hB; cases i
      · cases hB; exact ⟨0, _, rfl, rfl, sub_succ.symm⟩
      · have ⟨j, B', e, hB', e'⟩ := k _ B hB
        refine ⟨j + 1, B', by simp [Subst.up, e, ren], hB', ?_⟩
        have := congrArg (ren Nat.succ) e'; simp only [ren_ren, ← sub_succ] at this ⊢; exact this
    · exact fun i B hB => ⟨i + 1, B, rfl, hB, by rw [← ren_as_sub, ren_ren]; rfl⟩
  intro i B hB; rw [sub_ren]; cases i
  · cases hB; exact ren_sub _ ▸ Typed.var rfl
  · exact (sub_ren _ ▸ ren_sub _ ▸ W (k _ B hB) :)

theorem typed_sub : Typed bk Γ t T → SubstOk bk Δ σ Γ →
    Typed bk Δ (sub σ t) (sub σ T) :=
  typed_gen (SubstOk bk) id fun _ => substok_up

theorem typed_inst : Typed bk (A :: Γ) f B → Typed bk Γ v A →
    Typed bk Γ (inst f v) (inst B v) := fun h hv => typed_sub h fun i A' hA => by
  rw [sub_ren]; cases i; (cases hA; exact (sub_var A).symm ▸ hv); exact ren_as_sub _ ▸ Typed.var hA
