import BendCore.Proof.SubjectReduction
import BendCore.Proof.ValueLemmas

open Quan Term

theorem conv_typed (wt : Book.WellTyped bk) (h : Typed bk Γ T K) :
    Conv bk X T → X.former ≠ 0 → ∃ Y, Typed bk Γ Y K ∧ Conv bk X Y ∧ Y.former = X.former
  | ⟨C, h1, h2⟩, n => ⟨C, pars_sr wt h h2, ⟨C, h1, .refl⟩, pars_former h1 n⟩

-- a closed value's type fits its former's
theorem value_fits (wt : Book.WellTyped bk) (v : Value bk t) (h : Typed bk [] t T) :
    ∃ U, Fits bk U T ∧ U.former = t.tform := by
  cases v
  case call _ _ _ hk _ w =>
    obtain ⟨v, p, h | ⟨-, tk⟩⟩ := walk_pars' w; cases h
    have ⟨U, _, f, e⟩ := gen (pars_sr wt h (.step (par_spine (.delta hk (wt _ _ hk).2.2)) (env_nil ▸ p)))
    refine ⟨U, f, .trans ?_ spine_ft.2.symm⟩
    cases v <;> simp [takes] at tk <;> exact e nofun
  all_goals have ⟨U, _, f, e⟩ := gen h; exact ⟨U, f, e nofun⟩

-- a closed value has its type's former
theorem value_form (wt : Book.WellTyped bk) (v : Value bk t) (h : Typed bk [] t T)
    (n : T.former ≠ 0) : t.tform = T.former := by
  have ⟨_, f, e⟩ := value_fits wt v h; have ⟨_, c, a⟩ := (fits_at f).1 _ crefl n
  rw [← e, ← at_former a]; exact conv_former c (e ▸ by cases t <;> nofun) (at_former a ▸ n)

theorem canon_enu (wt : Book.WellTyped bk) (v : Value bk t) (h : Typed bk [] t (Enu ks)) :
    ∃ k, k ∈ ks ∧ t = Lab k := by
  have := value_form wt v h nofun
  cases v <;> simp [tform, former, ↓spine_ft] at this ⊢; exact lab_in h

-- a closed value at an equation is {==}, and the equation's sides convert
theorem canon_eql (wt : Book.WellTyped bk) (v : Value bk t) (h : Typed bk [] t (Eql a b A)) :
    t = Rfl ∧ Conv bk a b := by
  have hf := value_form wt v h nofun
  cases v <;> simp [tform, former, ↓spine_ft] at hf ⊢; exact rfl_conv h

-- what fits Data is Data (the kind case at σ = Var)
theorem fits2 (f : Fits bk U T2) : Conv bk U T2 := by
  have ⟨_, c, a⟩ := (fits_at f).1 _ crefl nofun
  cases a; exact c
  rename_i s; exact conv_trans c (conv_typ.2 (by simpa only [sub_var] using s Var crefl))

theorem inst_succ : inst (Typ (ren Nat.succ g)) v = Typ g := congrArg Typ ((sub_ren g).trans (sub_var g))

-- no λ, call or type has a type of kind *2
theorem canon_data : Book.WellTyped bk → Value bk t → Typed bk [] t T →
    Typed bk [] T T2 → Data t := by
  intro wt v h hT
  have ⟨U, f, e⟩ := value_fits wt v h
  -- a type of kind *2 is no kind and no ∀
  have N (e : U.former = 1 ∨ U.former = 2) : False := by
    have ⟨X, c, a⟩ := (fits_at f).2 U crefl (by omega)
    have ⟨Y, hY, _, eY⟩ := conv_typed wt hT (csym c) (by rw [← at_former a]; omega)
    have ⟨_, g, f', _⟩ := gen hY
    rw [at_former a, ← eY] at e
    cases Y <;> simp [former] at e <;> cases g <;>
      exact absurd (lab_inj (conv_typ.1 (fits2 f'))) (by decide)
  cases v
  case tup _ _ _ ha hb =>
    obtain ⟨_, ⟨A, B, rfl, h1, h2⟩, f', _⟩ := gen h
    have ⟨_, c, a⟩ := (fits_at f').2 _ crefl nofun
    cases a
    have ⟨Y, hY, c, eY⟩ := conv_typed wt hT (csym c) nofun
    cases Y <;> cases eY
    obtain ⟨rfl, hA, hB⟩ := conv_bin (.inr rfl) c
    obtain ⟨_, ⟨_, rfl, hA', hB'⟩, f'', _⟩ := gen hY
    have cK := fits2 f''
    exact .tup (fun l => canon_data wt (ha l) (.conv h1 (.conv hA)) (.conv hA' (.conv (by
        cases ‹Quan› <;> first | exact cK | exact crefl | nomatch l))))
      (canon_data wt hb (.conv h2 (.conv (conv_sub hB)))
        (.conv (inst_succ ▸ typed_inst hB' (.conv h1 (.conv hA)) :) (.conv cK)))
  all_goals first | constructor | exact (N (by simp [e, tform, ↓spine_ft])).elim

theorem spine_arg (h : Typed bk [] (spine (App q f x) xs) T) :
    ∃ A B, Typed bk [] f (All q A B) ∧ Typed bk [] x A := by
  induction xs generalizing q f x T
  rotate_left; rename_i ih; have ⟨_, _, h, _⟩ := ih h
  all_goals have ⟨_, ⟨A, B, _, h⟩, _⟩ := gen h; exact ⟨A, B, h⟩

theorem no_var (h : Typed bk Γ t A) : Γ = [] → t = Var w → False := by
  induction h <;> rintro rfl ⟨⟩ <;> simp_all


-- what a closed typed λ or λ-match needs of its argument x at q
def Fire (q : Quan) (x : Term) : Term → Prop
  | Lam p _   => p.live = q.live ∧ (p = Q2 → Data x)
  | Prj _     => q.live ∧ ∃ r a b, x = Tup r a b
  | Mat _ _ _ => q.live ∧ ∃ j, x = Lab j
  | Efq       => False
  | _         => True

theorem fire_ok (wt : Book.WellTyped bk) (hf : Typed bk [] f (All q A B)) (hx : Typed bk [] x A)
    (vx : q.live = true → Value bk x) : Fire q x f := by
  have ⟨_, g, F, _⟩ := gen hf
  cases f <;> simp only [Fire, Gen] at g ⊢ <;> (repeat obtain ⟨_, g⟩ : ∃ _, _ := g) <;> obtain ⟨rfl, g⟩ := g <;>
    obtain ⟨rfl, hA, -⟩ := fits_all F <;> replace hx := hx.conv hA
  case Lam => exact ⟨g.1.symm, fun e => canon_data wt (vx (by subst e; exact g.1)) hx (g.2.1 e)⟩
  case Prj =>
    have v := vx g.1; have := value_form wt v hx nofun
    cases v <;> simp_all [tform, former, ↓spine_ft]
  case Mat => exact ⟨g.1, (canon_enu wt (vx g.1) hx).imp fun _ => And.right⟩
  case Efq => exact (canon_enu wt (vx g) hx).elim nofun

theorem arg_fire (wt : Book.WellTyped bk) (h : Typed bk [] (spine t ((q, x) :: xs)) T)
    (vx : q.live = true → Value bk x) : Fire q x t :=
  let ⟨_, _, hf, hx⟩ := spine_arg h; fire_ok wt hf hx vx

-- an env entry is a value, unused, or a variable
def EnvOk (bk : Book) (e : List Term) (t : Term) : Prop :=
  ∀ i, Value bk (Env.sub e i) ∨ uses t i = 0 ∨ ∃ w, Env.sub e i = Var w

theorem walk_go (wt : Book.WellTyped bk) (t : Term) : ∀ e xs {T g ps}, tree g ps t = true →
    EnvOk bk e t → Values bk xs → Typed bk [] (spine (sub (Env.sub e) t) xs) T →
    ∃ o, Walk bk t e xs o := by
  have S := fun {t u T} => sr bk [] t u T wt
  have M {e s t} (hu : EnvOk bk e t) (le : ∀ i, uses s i ≤ uses t i := by simp [uses]) : EnvOk bk e s :=
    fun i => (hu i).imp_right (Or.imp_left fun h => by have := le i; omega)
  induction t <;> intro e xs T g ps ht hu vs hty
  case App q f y ihf ihy =>
    cases y
    case Var v =>
      cases hn : takes (unspine f []).1; exact ⟨_, .done hn⟩
      simp only [tree, node, hn] at ht
      refine (ihf _ _ ht (M hu) (.cons (fun l => ?_) vs) hty).imp fun _ => .app hn
      rcases hu v with h | h | ⟨_, h⟩; exact h; simp [uses, l] at h
      have ⟨_, _, _, hx⟩ := spine_arg hty; exact (no_var hx rfl h).elim
    all_goals exact ⟨_, .done rfl⟩
  all_goals first | exact ⟨_, .done rfl⟩ | (cases vs; exact ⟨_, .need rfl⟩)
  case Lam.cons p f ih x xs q vx vs =>
    have ⟨pl, dx⟩ : Fire q x (Lam p _) := arg_fire wt hty vx
    simp only [tree, Bool.and_eq_true] at ht
    refine (ih (x :: e) xs ht.2 (fun | 0 => ?_ | i + 1 => hu i) vs
      (env_inst ▸ S hty (par_spine (a := App ..) (.beta par_refl par_refl)))).imp
      fun _ => .lam pl dx
    cases p <;> first | exact .inl (vx (pl ▸ rfl)) | exact .inr (.inl (beq_iff_eq.1 ht.1))
  case Prj.cons h ih x xs q vx vs =>
    obtain ⟨l, r, _, _, rfl⟩ : Fire q x (Prj _) := arg_fire wt hty vx
    have ⟨va, vb⟩ := value_tup (vx l)
    exact (ih _ _ ht hu
      (.cons (fun l' => va (by cases r <;> trivial)) (.cons (fun _ => vb) vs))
      (S hty (par_spine (a := App ..) (.split par_refl par_refl par_refl)))).imp fun _ => .prj l
  case Mat.cons k h m ihh ihm x xs q vx vs =>
    obtain ⟨l, j, rfl⟩ : Fire q x (Mat _ _ _) := arg_fire wt hty vx
    simp only [tree, Bool.and_eq_true] at ht
    by_cases ej : j = k; subst ej
    exact (ihh _ _ ht.1 (M hu) vs (S hty (par_spine (a := App ..) (.hit par_refl)))).imp fun _ => .hit l
    exact (ihm _ _ ht.2 (M hu)
      (.cons (fun _ => .lab) vs) (S hty (par_spine (a := App ..) (.miss ej par_refl)))).imp fun _ => .miss l ej
  case Efq.cons => exact (arg_fire (t := Efq) wt hty ‹_›).elim

theorem call_ok (wt : Book.WellTyped bk) (lv : Book.Live bk) (hk : Book.get bk k = some d)
    (vs : Values bk xs) (h : Typed bk [] (spine (Ref k) xs) T) :
    Value bk (spine (Ref k) xs) ∨ ∃ u, Eval bk (spine (Ref k) xs) u := by
  have ⟨i, hi⟩ := index_of_get hk
  obtain ⟨_ | _, w⟩ := walk_go wt _ _ _ (lv.2 k i d hi hk) (fun i => .inr (.inr ⟨i, rfl⟩)) vs
    (by rw [env_nil]; exact sr _ _ _ _ _ wt h (par_spine (.delta hk (wt _ _ hk).2.2)))
  exact .inl (.call hk vs w); exact .inr ⟨_, .call hk vs w⟩

theorem live_or (ih : Value bk x ∨ ∃ u, Eval bk x u) :
    (Quan.live q = true → Value bk x) ∨ ∃ u, Quan.live q = true ∧ Eval bk x u := by grind

theorem progress : Claim.progress := by
  intro bk t T wt lv h
  generalize eΓ : ([] : List Term) = Γ at h
  induction h <;> subst eΓ
  case ref hk => exact call_ok (xs := []) wt lv hk .nil (.ref (σ := Var) hk)
  case ann => exact .inr ⟨_, .ann⟩
  case lett hv hq _ ihv _ _ =>
    exact .inr <| (live_or (ihv rfl)).elim
      (fun v => ⟨_, .unlet v fun e => canon_data wt (v (e ▸ rfl)) hv (hq e)⟩) fun ⟨_, l, s⟩ => ⟨_, .lett l s⟩
  case app hf hx ihf ihx =>
    refine (ihf rfl).elim (fun vf => ?_) fun ⟨_, s⟩ => .inr ⟨_, .app_f s⟩
    refine (live_or (ihx rfl)).elim (fun vx => ?_) fun ⟨_, l, s⟩ => .inr ⟨_, .app_x vf l s⟩
    have F := fire_ok wt hf hx vx
    have C := value_form wt vf hf nofun
    cases vf
    case lam => exact .inr ⟨_, .beta F.1 vx F.2⟩
    case prj => obtain ⟨l, _, _, _, rfl⟩ := F; exact .inr ⟨_, .split l (vx l)⟩
    case mat k _ _ => obtain ⟨l, j, rfl⟩ := F; exact .inr (if e : j = k then e ▸ ⟨_, .hit l⟩ else ⟨_, .miss l e⟩)
    case call hk vs _ =>
      exact spine_snoc ▸ call_ok wt lv hk (values_snoc.2 ⟨vs, vx⟩) (spine_snoc ▸ Typed.app hf hx)
    all_goals simp [tform, former, Fire] at C F
  case tup _ _ iha ihb =>
    exact (live_or (iha rfl)).elim (fun va => (ihb rfl).imp (.tup va) fun ⟨_, s⟩ => ⟨_, .tup_b va s⟩)
      fun ⟨_, l, s⟩ => .inr ⟨_, .tup_a l s⟩
  case rwt _ he _ _ ihe _ _ =>
    exact .inr <| (ihe rfl).elim (fun ve => (canon_eql wt ve he).1 ▸ ⟨_, .cast⟩) fun ⟨_, s⟩ => ⟨_, .rwt s⟩
  case min ha hb iha ihb =>
    refine .inr <| (iha rfl).elim (fun va => (ihb rfl).elim (fun vb => ?_) fun ⟨_, s⟩ => ⟨_, .min_b va s⟩)
      fun ⟨_, s⟩ => ⟨_, .min_a s⟩
    obtain ⟨_, mi, rfl⟩ := canon_enu wt va ha
    obtain ⟨_, mj, rfl⟩ := canon_enu wt vb hb
    exact ⟨_, .meet mi mj⟩
  all_goals first | exact .inl (by constructor) | simp_all

theorem empty : Claim.empty := fun _ _ wt v h =>
  (canon_enu wt v h).elim nofun
