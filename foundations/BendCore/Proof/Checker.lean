import BendCore.Proof.Typing

open Quan Term

-- Checker
-- -------

section

-- a checker judgment, read through Ctx.drop
def Chk (bk : Book) (c : Ctx) (t T : Term) : Prop :=
  Typed bk (Ctx.decl c) (sub (Ctx.drop c) t) (sub (Ctx.drop c) T)

-- the checker's monad, read as facts (local simp lemmas)
theorem ok_bind {x : Res α} {f : α → Res β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem ok_map {x : Res α} : (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

theorem ok_pure : (pure a : Res α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem ok_unit {P : Unit → Prop} : (∃ x, P x) ↔ P () := by grind

theorem ok_need : Res.need b e = .ok a ↔ b = true := by
  cases b <;> simp [Res.need] <;> rfl

theorem ok_fail : Ctx.fail c x o = .ok a ↔ False := ⟨nofun, nofun⟩

theorem ok_cneed : Ctx.need c r x o = .ok a ↔ r.1 = true := by
  rcases r with ⟨_ | _, _ | _⟩ <;> simp [Ctx.need, ok_fail] <;> rfl

theorem ok_if [Decidable p] {x y : Res Unit} :
    (if p then x >>= (fun _ => y) else y) = .ok () ↔ (p → x = .ok ()) ∧ y = .ok () := by
  by_cases p <;> simp [*, ok_bind, ok_unit]

attribute [local simp] ok_bind ok_map ok_pure ok_unit ok_need ok_cneed ok_fail ok_if

theorem fit_sound (hb : Sees ck bk) (h : Ctx.fit ck c U T = .ok a) :
    Fits bk (sub (Ctx.drop c) U) (sub (Ctx.drop c) T) :=
  (zeta_drop ▸ zeta_drop ▸ fits_sub (σ := Ctx.drop c) (rigid_sound fits_sound hb (ok_cneed.1 h)) :)

-- a checker type converts with its Ctx.wnf
theorem wnf_conv (hcl : Sees ck bk) (e : Ctx.wnf ck c T = W) : Conv bk (sub (Ctx.drop c) T) (sub (Ctx.drop c) W) :=
  e ▸ zeta_drop ▸ conv_sub ⟨_, (wnf_pars (xs := []) hcl).1, .refl⟩

-- each checker rule lands on its Typed rule, through Ctx.drop
theorem chk (hcl : Sees ck bk) (n : Nat) : ∀ c t T, SubstOk bk (Ctx.decl c) (Ctx.drop c) (c.map (·.1)) →
    (infer ck n c t = .ok T → Chk bk c t T) ∧
    (check ck n c t T = .ok () → Chk bk c t T) := by
  induction n with
  | zero => intros; constructor <;> nofun
  | succ n ih =>
  intro c t T hc
  have I t T := (ih c t T hc).1
  have C t T := (ih c t T hc).2
  have B {A t T} := (ih ((A, none) :: c) t T (substok_up hc)).2
  have A {t T} (h : (infer ck n c t >>= (Ctx.fit ck c · T)) = .ok ()) :=
    have ⟨_, h1, h⟩ := ok_bind.1 h
    Typed.conv (I _ _ h1) (fit_sound hcl h)
  unfold Chk at *
  refine ⟨fun h => ?_, fun h => ?_⟩
  · revert T; cases t <;> simp only [infer] <;> (try split) <;> simp
    · rename_i e; exact hc _ _ (by simp [e])
    · rename_i e; have ⟨_, e, _⟩ := hcl _ _ e; exact (Typed.ref e :)
    · exact fun h1 h2 => .ann (C _ _ h1) (C _ _ h2)
    · exact fun h1 => .typ (C _ _ h1)
    · exact fun h1 h2 => .min (C _ _ h1) (C _ _ h2)
    · exact fun h1 h2 => .all (by simpa only [kindof_sub, sub] using C _ _ h1) (B h2)
    · intro _ F h1 h; split at h <;> simp at h; rename_i e; obtain ⟨rfl, h2, rfl⟩ := h
      rw [inst_sub]
      refine .conv (.app (.conv (I _ _ h1) (.conv (wnf_conv hcl e))) (C _ _ h2))
        (.conv ⟨_, .refl, .step (par_inst par_refl ?_) .refl⟩)
      unfold arg; split; exact .unann par_refl; exact par_refl
    · exact .enu
    · rintro _ h1 h2 h3 rfl; exact .eql (C _ _ h1) (C _ _ h2) (C _ _ h3)
  · cases t <;> (try simp [check] at h) <;> repeat' (split at h <;> try simp at h)
    all_goals try first | exact A h | exact A (ok_bind.2 h)
    all_goals try refine .conv ?_ (.conv (csym (wnf_conv hcl ‹Ctx.wnf ck c T = _›)))
    all_goals try refine .conv ?_ (.all (.conv (wnf_conv hcl (by first | assumption | rfl))) (.conv crefl))
    · obtain ⟨V, h1, h3, h2⟩ := h
      have h1 := Typed.conv (I _ _ h1) (.conv (wnf_conv hcl rfl))
      have := (ih _ _ _ fun i A e => by rw [sub_ren]; cases i; (cases e; exact h1); exact (sub_ren _ ▸ hc _ _ e :)).2 h2
      rw [Ctx.drop, sub_ren, ← sub_sub] at this
      exact .lett h1 (fun e => C _ _ (h3 e)) (inst_sub ▸ this)
    · exact .lam h.1 (fun e => C _ _ (h.2.1 e)) (B h.2.2)
    · cases ‹Term› <;> simp only [check] at h <;> (try split at h) <;> try exact A h
      rename_i i _; obtain ⟨A, h1, h2⟩ := ok_bind.1 h
      rw [← pick_inst (T := T) (i := i), inst_sub]; exact .app (C _ _ h2) (I _ _ h1)
    · exact .sig (by simpa only [kindof_sub, sub] using C _ _ h.1)
        (by simpa only [sub_succ, Ctx.decl, Ctx.drop, sub] using B h.2)
    · obtain ⟨rfl, h1, h2⟩ := h; exact .tup (C _ _ h1) (inst_sub ▸ C _ _ h2)
    · exact .prj h.1 (by simpa only [sub, tup_sub] using C _ _ h.2)
    · exact .lab h
    · exact .mat h.1 h.2.1 (inst_sub ▸ C _ _ h.2.2.1 :) (C _ _ h.2.2.2)
    · exact .efq h
    · exact .rfl (conv_sub (rigid_sound conv_sound hcl h))
    · obtain ⟨E, h1, h⟩ := h; split at h <;> simp at h; rename_i e
      refine .rwt (.conv (I _ _ h1) (.conv (wnf_conv hcl e))) ?_ ?_ ?_
      · simpa only [Ctx.decl, Ctx.drop, sub, Subst.up, sub_succ] using
          (ih ((_, none) :: (_, none) :: c) _ _ (substok_up (substok_up hc))).2 h.1
      · simpa only [inst_sub, sub_succ] using fit_sound hcl h.2.1
      · simpa only [inst_sub, sub] using C _ _ h.2.2


theorem check_from_ok : ∀ ds i, Book.check_from bk tb i ds = .ok () →
    ∀ d ∈ ds, ∃ i, Def.check bk tb i d = .ok ()
  | [], _, _, _, h => nomatch h
  | d :: ds, i, h, e, he => by
    cases h2 : Def.check bk tb i d <;> simp_all [Book.check_from, Except.mapError]
    exact he.elim (· ▸ ⟨i, h2⟩) (check_from_ok ds _ h e)

theorem book_check : Claim.sound := by
  intro bk h
  have K ck t T (s : Sees ck bk) := (chk s FUEL [] t T nofun).2
  simp only [Chk, Ctx.decl, Ctx.drop, sub_var] at K
  -- a def checks against bk, or bk with no opaque flag
  have get k d (e : Book.get bk k = some d) : Closed d.v ∧ ∃ i, Book.index bk k = some i ∧
      (Book.Closed bk → Typed bk [] d.T T1 ∧ Typed bk [] d.v d.T) ∧ tree ⟨bk, i, [], [], []⟩ [] d.v = true := by
    rw [get_find] at e
    obtain ⟨i, h⟩ := check_from_ok _ 0 h d (List.mem_of_find?_eq_some e)
    obtain rfl : d.k = k := by simpa using List.find?_some e
    simp [Def.check] at h
    refine ⟨ren_closed h.2.2.2.1, i, h.1, fun hcl => ⟨K _ _ _ ?_ h.2.1, K _ _ _ ?_ h.2.2.1⟩, h.2.2.2.2⟩ <;> intro k d e <;>
      split at e <;> (try (simp [get_find, Book.of, List.find?_map, Function.comp_def] at e; obtain ⟨d, e, rfl⟩ := e; rw [← get_find] at e)) <;>
      exact ⟨d.o, e, hcl k d e⟩
  have hcl : Book.Closed bk := fun k d e => (get k d e).1
  refine ⟨fun k d e => ?_, hcl, fun k i d ei e => ?_⟩ <;> obtain ⟨c, j, ej, w, t⟩ := get k d e
  · exact (w hcl).imp_right (⟨·, c⟩)
  · cases ei.symm.trans ej; exact t

theorem check_fromWith_ok {treeCheck : Book → Nat → Term → Bool} :
    ∀ ds i, Book.check_fromWith treeCheck bk tb i ds = .ok () →
    ∀ d ∈ ds, ∃ i, Def.checkWith treeCheck bk tb i d = .ok ()
  | [], _, _, _, h => nomatch h
  | d :: ds, i, h, e, he => by
    cases h2 : Def.checkWith treeCheck bk tb i d <;> simp_all [Book.check_fromWith, Except.mapError]
    exact he.elim (· ▸ ⟨i, h2⟩) (check_fromWith_ok ds _ h e)

-- Generic soundness for `Book.checkWith`: any custom termination policy inherits
-- WellTyped + Book.Closed + its own `treeCheck` invariant without re-proving the checker.
theorem book_checkWith_sound (treeCheck : Book → Nat → Term → Bool) (bk : Book)
    (h : Book.checkWith treeCheck bk = .ok ()) :
    Book.WellTyped bk ∧ Book.Closed bk ∧
    (∀ k i d, Book.index bk k = some i → Book.get bk k = some d → treeCheck bk i d.v = true) := by
  have K ck t T (s : Sees ck bk) := (chk s FUEL [] t T nofun).2
  simp only [Chk, Ctx.decl, Ctx.drop, sub_var] at K
  have get k d (e : Book.get bk k = some d) : Closed d.v ∧ ∃ i, Book.index bk k = some i ∧
      (Book.Closed bk → Typed bk [] d.T T1 ∧ Typed bk [] d.v d.T) ∧ treeCheck bk i d.v = true := by
    rw [get_find] at e
    obtain ⟨i, h⟩ := check_fromWith_ok _ 0 h d (List.mem_of_find?_eq_some e)
    obtain rfl : d.k = k := by simpa using List.find?_some e
    simp [Def.checkWith] at h
    refine ⟨ren_closed h.2.2.2.1, i, h.1, fun hcl => ⟨K _ _ _ ?_ h.2.1, K _ _ _ ?_ h.2.2.1⟩, h.2.2.2.2⟩ <;> intro k d e <;>
      split at e <;> (try (simp [get_find, Book.of, List.find?_map, Function.comp_def] at e; obtain ⟨d, e, rfl⟩ := e; rw [← get_find] at e)) <;>
      exact ⟨d.o, e, hcl k d e⟩
  have hcl : Book.Closed bk := fun k d e => (get k d e).1
  refine ⟨fun k d e => ?_, hcl, fun k i d ei e => ?_⟩ <;> obtain ⟨c, j, ej, w, t⟩ := get k d e
  · exact (w hcl).imp_right (⟨·, c⟩)
  · cases ei.symm.trans ej; exact t
end
