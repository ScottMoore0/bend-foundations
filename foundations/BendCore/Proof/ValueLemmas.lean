import BendCore.Proof.SubjectReduction

open Quan Term

theorem spine_append : spine t (xs ++ ys) = spine (spine t xs) ys := by
  induction xs generalizing t <;> first | rfl | apply_assumption

theorem spine_snoc : spine t (xs ++ [(q, x)]) = App q (spine t xs) x := spine_append

theorem spine_ft : (spine (Ref k) xs).former = 0 ∧ (spine (Ref k) xs).tform = 2 := by
  rcases xs.eq_nil_or_concat with rfl | ⟨_, ⟨_, _⟩, rfl⟩ <;> simp [spine_snoc, former, tform, spine]

theorem spine_head (e : t = spine (Ref k) xs) : unspine t [] = (Ref k, xs) := by
  rw [e, unspine_spine]; rfl

theorem values_snoc : Values bk (xs ++ [(q, x)]) ↔ Values bk xs ∧ (q.live → Value bk x) := by
  induction xs with
  | nil => exact ⟨fun | .cons h .nil => ⟨.nil, h⟩, fun ⟨_, h⟩ => .cons h .nil⟩
  | cons _ _ ih => exact ⟨fun | .cons h hs => (ih.1 hs).imp_left (.cons h),
      fun ⟨.cons h hs, hx⟩ => .cons h (ih.2 ⟨hs, hx⟩)⟩

-- a walk that needs more arguments needed them before the last one
theorem walk_init (w : Walk bk t e zs o) : zs = xs ++ [p] → o = none → Walk bk t e xs none := by
  induction w generalizing xs <;> intro h n
  case app hn _ ih => exact .app hn (ih (congrArg _ h) n)
  case need => cases xs <;> cases h
  case done => cases n
  all_goals
    cases xs; exact .need rfl
    cases h; constructor <;> first | assumption | (apply_assumption <;> first | rfl | exact n)

-- a value that is no former is a call
theorem value_inv (v : Value bk t) (e : t.former = 0) : ∃ k d xs, t = spine (Ref k) xs ∧
    Book.get bk k = some d ∧ Values bk xs ∧ Walk bk d.v [] xs none := by
  cases v <;> first | exact ⟨_, _, _, rfl, ‹_›, ‹_›, ‹_›⟩ | nomatch e

theorem value_app (v : Value bk (App q f x)) : Value bk f ∧ (q.live → Value bk x) := by
  have ⟨k, d, xs, e, hk, vs, w⟩ := value_inv v rfl
  rcases xs.eq_nil_or_concat with rfl | ⟨ys, ⟨q', x'⟩, rfl⟩; cases e
  simp only [List.concat_eq_append, spine_snoc] at e vs w; cases e
  exact (values_snoc.1 vs).imp_left (.call hk · (walk_init w rfl rfl))

theorem value_tup (v : Value bk (Tup q a b)) : (q.live → Value bk a) ∧ Value bk b := by
  generalize e : Tup q a b = t at v
  cases v <;> first
    | (cases e <;> exact ⟨‹_›, ‹_›⟩)
    | exact nomatch (congrArg former e).trans spine_ft.1

-- a walk that leaves the tree never needs more arguments
theorem walk_sn (w : Walk bk t e xs o) (w' : Walk bk t e xs none) : o = none := by
  induction w <;> cases w' <;> (try cases ‹Term›) <;> simp_all [node, takes]

theorem eval_value : Eval bk t u → Value bk t → False := by
  intro h v; induction h
  case call hk _ w =>
    have ⟨_, _, _, e, hk', _, w'⟩ := value_inv v spine_ft.1
    cases (spine_head e).symm.trans (spine_head rfl); cases hk.symm.trans hk'; exact nomatch walk_sn w w'
  all_goals first
    | have ⟨_, _, _, e, _⟩ := value_inv v rfl; simpa [unspine] using spine_head e
    | apply ‹_ → False›; first
      | exact (value_app v).1 | exact (value_app v).2 ‹_› | exact (value_tup v).1 ‹_› | exact (value_tup v).2
