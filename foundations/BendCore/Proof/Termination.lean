import BendCore.Proof.SubjectReduction
import BendCore.Proof.ValueLemmas

open Quan Term

-- Termination
-- -----------

theorem bool_imp : (!a || b) = true ↔ (a = true → b = true) := by cases a <;> simp

-- unfolds the live check into props
macro "lv" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Live, Term.live, Bool.and_eq_true, bool_imp] $[$l]?)

-- the size of a term's live part
def Term.size : Term → Nat
  | Ann x _ => size x + 1
  | Let q v f => (if q.live then size v else 0) + size f + 1
  | Lam _ f => size f + 1
  | App q f x => size f + (if q.live then size x else 0) + 1
  | Tup q a b => (if q.live then size a else 0) + size b + 1
  | Prj h => size h + 1
  | Mat _ h m => size h + size m + 1
  | Rwt e _ f => size e + size f + 1
  | _ => 1

-- a column's size: a closed value's live size, 0 when dead, none (ω)
-- when not yet a closed value
open Classical in
noncomputable def Arg.size (bk : Book) : Arg → Option Nat
  | (q, x) =>
    if q.live then
      if Value bk x ∧ Term.Closed x then some (Term.size x) else none
    else
      some 0

-- a call's label: its def's index + 1, and the sizes of its first n
-- arguments, where n bounds the columns of the def's tree; a redex
-- node's label is (0, []), below every call's
abbrev Label := Nat × List (Option Nat)

-- the first n entries of l, padded with none
def Pad : Nat → List (Option Nat) → List (Option Nat)
  | 0, _ => []
  | n + 1, l => l.headD none :: Pad n l.tail

noncomputable def Term.label (bk : Book) (k : String) (xs : List Arg) : Label :=
  let i := (Book.index bk k).getD 0 + 1
  let n := ((Book.get bk k).map (fun d => size d.v)).getD 0
  (i, Pad n (xs.map (Arg.size bk)))

-- the label of a spine's head
noncomputable def Term.hd (bk : Book) : Term × List Arg → List Label
  | (Ref k, xs) => [label bk k xs]
  | _ => []

-- the labels of the live calls and redex nodes of a term; top is false
-- on an App head
noncomputable def Term.labels (bk : Book) : Bool → Term → List Label
  | top, App q f x =>
    let s := if top then Term.hd bk (unspine (App q f x) []) else []
    let f := labels bk false f
    let x := if q.live then labels bk true x else []
    s ++ f ++ x
  | top, Ref k => if top then [label bk k []] else []
  | _, Ann x _ => (0, []) :: labels bk true x
  | _, Let q v f =>
    let v := if q.live then labels bk true v else []
    (0, []) :: v ++ labels bk true f
  | _, Lam _ f => (0, []) :: labels bk true f
  | _, Tup q a b =>
    let a := if q.live then labels bk true a else []
    a ++ labels bk true b
  | _, Prj h => (0, []) :: labels bk true h
  | _, Mat _ h m => (0, []) :: labels bk true h ++ labels bk true m
  | _, Rwt e _ f => (0, []) :: labels bk true e ++ labels bk true f
  | _, Min a b => (0, []) :: labels bk true a ++ labels bk true b
  | _, _ => []

def Size.lt : Option Nat → Option Nat → Prop
  | some a, some b => a < b
  | some _, none   => True
  | none,   _      => False

-- lexicographic order on lists of one length
inductive Lex (r : α → α → Prop) : List α → List α → Prop
  | head : r a b → as.length = bs.length → Lex r (a :: as) (b :: bs)
  | tail : Lex r as bs → Lex r (a :: as) (a :: bs)

def Label.lt (l m : Label) : Prop :=
  l.1 < m.1 ∨ (l.1 = m.1 ∧ Lex Size.lt l.2 m.2)

-- Dershowitz–Manna: replace one element by any number of smaller ones
def DM1 (r : α → α → Prop) (M N : List α) : Prop :=
  ∃ X x ys, List.Perm N (x :: X) ∧ List.Perm M (ys ++ X) ∧ ∀ y ∈ ys, r y x

def DM (r : α → α → Prop) : List α → List α → Prop :=
  Relation.TransGen (DM1 r)

def DMle (r : α → α → Prop) (M N : List α) : Prop :=
  List.Perm M N ∨ DM r M N

theorem dm1_perm (h : DM1 r M N) (hm : List.Perm M M') (hn : List.Perm N N') : DM1 r M' N' :=
  let ⟨_, _, _, h1, h2, h3⟩ := h; ⟨_, _, _, hn.symm.trans h1, hm.symm.trans h2, h3⟩

theorem acc_perm (h : Acc (DM1 r) M) (hp : List.Perm M M') : Acc (DM1 r) M' :=
  ⟨_, fun _ d => h.inv (dm1_perm d (.refl _) hp.symm)⟩

-- the classic proof: accessibility of each element lifts to
-- accessibility of the lists built from it (Nipkow's formulation)
theorem dm_wf : WellFounded r → WellFounded (DM r) := by
  intro hr; classical
  refine WellFounded.transGen ⟨fun M => ?_⟩
  induction M with
  | nil => exact ⟨_, fun _ ⟨_, _, _, h, _⟩ => nomatch h.length_eq⟩
  | cons a M ih =>
    revert M
    induction a using hr.induction with
    | _ a iha =>
    have hZ (Z : List _) : (∀ z ∈ Z, r z a) → ∀ N, Acc (DM1 r) N → Acc (DM1 r) (Z ++ N) :=
      Z.rec (fun _ _ => id) fun z _ ih hz N h => iha z (hz z (.head _)) _ (ih (fun y hy => hz y (.tail _ hy)) N h)
    intro M hM
    induction hM with
    | intro M hM ihM =>
    refine ⟨_, fun M' ⟨X, x, ys, h1, h2, h3⟩ => ?_⟩
    by_cases e : a = x
    · subst e; exact acc_perm (hZ ys h3 _ ⟨_, hM⟩) ((h1.cons_inv.append_left ys).trans h2.symm)
    · have hX := List.perm_cons_erase ((List.mem_cons.1 (h1.subset (.head _))).resolve_left e)
      exact acc_perm (ihM _ ⟨_, x, ys, (h1.trans ((hX.cons x).trans (.swap _ _ _))).cons_inv, .refl _, h3⟩)
        ((List.perm_middle.symm.trans (hX.append_left ys).symm).trans h2.symm)

theorem lex_len : Lex r a b → a.length = b.length := by
  intro h; induction h <;> simp_all

-- Nat.lt, then Lex over Size.lt on lists of one length, by
-- induction on the length
theorem label_wf : WellFounded Label.lt := by
  have hn : ∀ n, Acc Size.lt (some n) := fun n => Nat.strongRecOn n fun n ih => ⟨_, fun | some b, hb => ih b hb⟩
  have hs : WellFounded Size.lt := ⟨fun _ => ⟨_, fun | some b, _ => hn b⟩⟩
  have hl : ∀ n (l : List (Option Nat)), l.length = n → Acc (Lex Size.lt) l := by
    intro n; induction n with
    | zero => rintro (_ | _) ⟨⟩; exact ⟨_, nofun⟩
    | succ n ih =>
      rintro (_ | ⟨b, l⟩) hl <;> simp at hl
      induction b using hs.induction generalizing l with | _ b ihb =>
      induction ih l hl with | intro l _ ihl =>
      exact ⟨_, fun | _, .head h e' => ihb _ h _ (e'.trans hl) | _, .tail h => ihl _ h ((lex_len h).trans hl)⟩
  exact Subrelation.wf (Prod.lex_def.2 ·) (Prod.lex Nat.lt_wfRel ⟨_, ⟨fun l => hl _ l rfl⟩⟩).wf

theorem dm_app (h : DM r M N) : DM r (M ++ P) (N ++ P) := by
  have : ∀ {M N}, DM1 r M N → DM1 r (M ++ P) (N ++ P) := fun ⟨X, x, ys, h1, h2, h3⟩ =>
    ⟨X ++ P, x, ys, h1.append_right P, by simpa using h2.append_right P, h3⟩
  induction h; exact .single (this ‹_›); exact .tail ‹_› (this ‹_›)

theorem dm_perm (h : DM r M N) (hm : List.Perm M M') (hn : List.Perm N N') : DM r M' N' := by
  induction h generalizing N' with
  | single h => exact .single (dm1_perm h hm hn)
  | tail _ h ih => exact .tail (ih (.refl _)) (dm1_perm h (.refl _) hn)

theorem le_dm (h1 : DMle r M N) (h2 : DM r N P) : DM r M P :=
  h1.elim (dm_perm h2 ·.symm (.refl _)) (·.trans h2)

theorem le_le (h1 : DMle r M N) (h2 : DMle r N P) : DMle r M P :=
  h2.elim (fun p => h1.elim (.inl <| ·.trans p) (.inr <| dm_perm · (.refl _) p)) (.inr <| le_dm h1 ·)

theorem dm_left (h : DM r N N') : DM r (P ++ N) (P ++ N') :=
  dm_perm (dm_app h) List.perm_append_comm List.perm_append_comm

-- DM is monotone: DMle on a part, DM on another, gives DM on the sum
theorem dm_mono : DMle r M M' → DM r N N' → DM r (M ++ N) (M' ++ N') :=
  fun h1 h2 => h1.elim (dm_perm (dm_left h2) (.refl _) <| ·.append_right _) ((dm_left h2).trans <| dm_app ·)

theorem le_app (h1 : DMle r M M') (h2 : DMle r N N') : DMle r (M ++ N) (M' ++ N') :=
  h2.elim (fun p => le_le (h1.elim (.inl <| ·.append_right _) (.inr <| dm_app ·)) (.inl (p.append_left _)))
    (.inr <| dm_mono h1 ·)

theorem le_rfl : DMle r M M := .inl (.refl _)

theorem dm_repl (h : DMle r M N) (ho : ∀ y ∈ O, r y x) : DM r (O ++ M) (x :: N) :=
  le_dm (le_app le_rfl h) (.single ⟨N, x, O, .refl _, .refl _, ho⟩)

theorem dm_cons (h : DMle r M N) : DM r M (x :: N) := dm_repl (O := []) h nofun

theorem le_nil : DMle r [] N := by
  induction N; exact le_rfl; exact .inr (dm_cons ‹_›)

-- Labels
-- ------

def Size.le (a b : Option Nat) : Prop := a = b ∨ Size.lt a b

-- pointwise ≤ on size lists; the right one may be shorter (ω after it)
inductive SL : List (Option Nat) → List (Option Nat) → Prop
  | nil : SL l []
  | cons : Size.le a b → SL l m → SL (a :: l) (b :: m)

abbrev ArgsLe (bk : Book) (xs ys : List Arg) : Prop :=
  SL (xs.map (Arg.size bk)) (ys.map (Arg.size bk))

noncomputable def Args.labels (bk : Book) : List Arg → List Label
  | [] => []
  | (q, x) :: xs => (if q.live then Term.labels bk true x else []) ++ Args.labels bk xs

theorem size_le_none : Size.le a none := by
  cases a <;> simp [Size.le, Size.lt]

theorem sl_app : SL (l ++ m) l := by
  induction l; exact .nil; exact .cons (.inl rfl) ‹_›

theorem sl_refl : SL l l := by simpa using sl_app (l := l) (m := [])

theorem pad_len : (Pad n l).length = n := by
  induction n generalizing l <;> simp_all [Pad]

theorem label_le (h : ArgsLe bk xs ys) : DMle Label.lt [label bk k xs] [label bk k ys] := by
  have P {n A B} (h : SL A B) : Pad n A = Pad n B ∨ Lex Size.lt (Pad n A) (Pad n B) := by
    induction n generalizing A B with | zero => exact .inl rfl | succ n ih => ?_
    obtain ⟨e | e, h⟩ : Size.le (A.headD none) (B.headD none) ∧ SL A.tail B.tail := by
      cases h <;> simp [size_le_none, SL.nil, *]
    · rcases ih h with e' | e' <;> simp only [Pad, e, e', true_or]; exact .inr (.tail e')
    · exact .inr (.head e (by simp [pad_len]))
  simp only [label]; exact (P h).elim (fun e => .inl (by rw [e]))
    fun e => .inr (dm_repl (O := [_]) le_nil (List.forall_mem_singleton.2 (.inr ⟨rfl, e⟩)))

theorem hd_le (h : ArgsLe bk xs ys) : DMle Label.lt (Term.hd bk (t, xs)) (Term.hd bk (t, ys)) := by
  cases t <;> first | exact le_rfl | exact label_le h

theorem unspine_app : unspine t xs = ((unspine t []).1, (unspine t []).2 ++ xs) := by
  induction t generalizing xs with
  | App q f x ihf _ => simp only [unspine]; rw [ihf, ihf (xs := [(q, x)])]; simp
  | _ => rfl

theorem labels_top (t : Term) :
    labels bk true t = Term.hd bk (unspine t []) ++ labels bk false t := by
  cases t <;> try rfl
  simp [labels]

theorem labels_spine (t : Term) (es : List Arg) : labels bk true (spine t es) =
    Term.hd bk (unspine t es) ++ labels bk false t ++ Args.labels bk es := by
  induction es generalizing t <;> simp [spine, Args.labels, labels_top, unspine, labels, *]

theorem args_append : Args.labels bk (xs ++ ys) = Args.labels bk xs ++ Args.labels bk ys := by
  induction xs <;> simp [Args.labels, *]

theorem hd_ext : DMle Label.lt (Term.hd bk (unspine u es)) (Term.hd bk (unspine u [])) := by
  rw [unspine_app (xs := es)]; exact hd_le (by simpa [ArgsLe] using sl_app)

-- extra arguments only lower the head's label
theorem labels_ext (u : Term) (es : List Arg) : DMle Label.lt (labels bk true (spine u es))
    (labels bk true u ++ Args.labels bk es) := by
  rw [labels_spine, labels_top]; exact le_app (le_app hd_ext le_rfl) le_rfl

theorem size_sub : Size.le (Arg.size bk (q, sub σ y)) (Arg.size bk (q, y)) := by
  by_cases h : Value bk y ∧ Closed y
  · rw [h.2 σ]; exact .inl rfl
  · simp only [Arg.size, h]; split <;> first | exact size_le_none | exact .inl rfl


theorem closed_spine : Closed (spine t as) ↔ Closed t ∧ ∀ a ∈ as, Closed a.2 := by
  induction as generalizing t <;> simp_all [spine, closed_iff, ren, and_assoc]

theorem closed_uses (h : Closed y) : uses y i = 0 := by
  have (t : Term) : ∀ {r i}, (∀ v, i ≠ r v) → uses (ren r t) i = 0 := by
    induction t <;> intro r i h <;> simp_all [ren, uses] <;> apply_assumption <;> rintro (_ | _) <;> simp [Ren.up, h]
  exact closed_ren (r := (· + i + 1)) h ▸ this y fun v => by omega

-- τ keeps each variable below n, and sends the others to closed terms
-- or to variables from n on
def UH (τ : Subst) (n : Nat) : Prop :=
  ∀ v, (v < n → τ v = Var v) ∧ (n ≤ v → (∃ w, n ≤ w ∧ τ v = Var w) ∨ Closed (τ v))

theorem uh_up (h : UH τ n) : UH (Subst.up τ) (n + 1) := by
  rintro (_ | v)
  · exact ⟨fun _ => rfl, by omega⟩
  have ⟨h1, h2⟩ := h v
  refine ⟨fun e => by simp [Subst.up, h1 (by omega), ren], fun e => ?_⟩
  rcases h2 (by omega) with ⟨w, hw, e'⟩ | hc <;> simp [Subst.up, ren, closed_ren, *]

theorem uses_sub (t : Term) : UH τ n → i < n → uses (sub τ t) i = uses t i := by
  induction t generalizing τ n i <;> intro h hi
  case Var v =>
    by_cases e : v < n; simp [sub, (h v).1 e]
    rcases (h v).2 (by omega) with ⟨w, hw, e'⟩ | hc <;> simp [sub, uses, closed_uses, *, show i ≠ v by omega] <;> omega
  all_goals simp only [sub, uses] <;> (try split) <;> (try refine congr (congrArg HAdd.hAdd ?_) ?_) <;>
    first | rfl | apply_assumption <;> first | exact h | exact uh_up h | omega

-- Live terms
-- ----------

def RefOK (bk : Book) (u : Term) : Prop :=
  ∀ k, (unspine u []).1 = Ref k → (Book.index bk k).isSome

theorem called_ok : called g u = true → RefOK g.book u := by
  intro h k e; unfold called at h; split at h <;> (try split at h) <;> simp_all
  rename_i H; exact (H _ _ (Prod.ext e rfl)).elim

theorem ok_called (h : RefOK bk u) : called ⟨bk, bk.length, cs, ts, hs⟩ u = true := by
  simp only [called]; split
  next k _ e => obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (h k (by rw [e])); simp [hj, index_lt hj]
  next => rfl

theorem live_call (h : Term.live g true t = true) (e : unspine t [] = (Ref k, ys)) :
    ∃ j, Book.index g.book k = some j ∧ (j < g.self ∨ (j = g.self ∧ Arg.descend g 0 ys = .lt)) := by
  have c : called g t = true := by cases t <;> simp_all [Term.live, unspine]
  simp only [called, e] at c; split at c <;> simp_all

theorem live_ok : Term.live g true u = true → RefOK g.book u :=
  fun h _ e => let ⟨_, hj, _⟩ := live_call h (Prod.ext e rfl); by simp [hj]

theorem live_mono : Term.live g true u = true → Term.live g false u = true := by
  cases u <;> simp_all [Term.live]

-- σ's used values are closed and live at any outer guard
def LiveV (bk : Book) (σ : Subst) (t : Term) : Prop :=
  ∀ v, (∃ w, σ v = Var w) ∨ (Closed (σ v) ∧ (uses t v ≠ 0 →
    ∀ ts, Term.live ⟨bk, bk.length, [], ts, []⟩ true (σ v) = true))

theorem livev_mono (h : LiveV bk σ t)
    (hu : ∀ v, uses t' v ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses]) :
    LiveV bk σ t' :=
  fun v => (h v).imp_right fun ⟨c, u⟩ => ⟨c, fun n => u (hu v n)⟩

theorem livev_up (h : LiveV bk σ t)
    (hu : ∀ v, uses f (v + 1) ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses]) :
    LiveV bk (Subst.up σ) f := by
  rintro (_ | v)
  · exact .inl ⟨0, rfl⟩
  rcases h v with ⟨w, e⟩ | ⟨c, u⟩ <;> simp [Subst.up, ren, closed_ren, *]
  exact .inr fun n => u (hu v n)

theorem uh_live (h : LiveV bk σ t) : UH (Subst.up σ) 1 :=
  uh_up fun v => ⟨by omega, fun _ => (h v).imp (fun ⟨w, e⟩ => ⟨w, by omega, e⟩) And.left⟩

theorem ok_app : RefOK bk (App q t x) ↔ RefOK bk t := by
  simp only [RefOK, unspine]; rw [unspine_app]

theorem ref_sub (h : RefOK bk t) (hv : LiveV bk σ t) : RefOK bk (sub σ t) := by
  induction t with
  | App q f x ih _ => exact ok_app.2 (ih (ok_app.1 h) (livev_mono hv))
  | Var v =>
    rcases hv v with ⟨w, e⟩ | ⟨_, u⟩
    · intro k hk; simp [sub, e, unspine] at hk
    · exact live_ok (u (by simp [uses]) [])
  | _ => first | exact h | intro k hk; cases hk

theorem live_sub (t : Term) : ∀ {g : Guard} {ts σ top}, LiveV g.book σ t → Term.live g top t = true →
    Term.live ⟨g.book, g.book.length, [], ts, []⟩ top (sub σ t) = true := by
  induction t <;> intro g ts σ top hv h <;> simp only [sub] <;> lv at h ⊢
  case Var v =>
    rcases hv v with ⟨w, e⟩ | ⟨_, h⟩
    · simp [e, Term.live]
    · exact top.rec live_mono id (h (by simp [uses]) ts)
  case Ref => exact fun t => ok_called (ref_sub (called_ok (h t)) hv)
  case App q f x ihf ihx =>
    exact ⟨⟨fun t => ok_called (ref_sub (called_ok (h.1.1 t)) hv),
      ihf (livev_mono hv) h.1.2⟩, fun hq => ihx (livev_mono hv) (h.2 hq)⟩
  case Lam f ih =>
    exact ⟨uses_sub f (uh_live hv) Nat.one_pos ▸ h.1,
      ih (g := g.bind none) (livev_up hv) h.2⟩
  case Let f ihv ihf =>
    exact ⟨⟨uses_sub f (uh_live hv) Nat.one_pos ▸ h.1.1,
      fun hq => ihv (livev_mono hv) (h.1.2 hq)⟩,
      ihf (g := g.bind none) (livev_up hv) h.2⟩
  case Tup iha ihb =>
    exact ⟨fun hq => iha (livev_mono hv) (h.1 hq), ihb (livev_mono hv) h.2⟩
  case Mat iha ihb | Rwt iha _ ihb | Min iha ihb =>
    exact ⟨iha (livev_mono hv) h.1, ihb (livev_mono hv) h.2⟩
  case Prj ih | Ann ih _ => exact ih (livev_mono hv) h

theorem live_up (h : Live bk u) : Term.live ⟨bk, bk.length, [], ts, []⟩ true u = true :=
  sub_var u ▸ live_sub (g := ⟨bk, _, [], [], []⟩) u (fun v => .inl ⟨v, rfl⟩) h

theorem live_top : Term.live ⟨bk, bk.length, [], [], []⟩ true u = true ↔
    RefOK bk u ∧ Term.live ⟨bk, bk.length, [], [], []⟩ false u = true := by
  refine ⟨fun h => ⟨live_ok h, live_mono h⟩, fun ⟨h1, h2⟩ => ?_⟩
  cases u <;> simp_all [Term.live, ok_called h1]

theorem live_app : Live bk (App q f x) ↔ Live bk f ∧ (q.live = true → Live bk x) := by
  rw [Live, live_top]; cases hq : q.live <;> simp [Live, live_top, Term.live, ok_app, and_assoc, hq]

theorem live_spine : Live bk (spine t as) ↔
    Live bk t ∧ ∀ a ∈ as, a.1.live = true → Live bk a.2 := by
  induction as generalizing t <;> simp [spine, live_app, and_assoc, *]

theorem uses_unspine (m : a ∈ (unspine t []).2) (hq : a.1.live = true) : uses a.2 v ≤ uses t v := by
  induction t with
  | App q f x ih =>
    rw [unspine, unspine_app] at m; simp at m
    rcases m with m | rfl <;> simp [uses, hq]; have := ih m; omega
  | _ => simp [unspine] at m

-- Budgets
-- -------

-- a binder's view of ls: its own variable has no labels
def Bud.up (ls : Nat → List Label) : Nat → List Label
  | 0 => []
  | v + 1 => ls v

-- the labels that t's live variables get from ls, once per live use
def Term.bud (ls : Nat → List Label) : Term → List Label
  | Var i => ls i
  | Ann x _ => bud ls x
  | Let q v f => (if q.live then bud ls v else []) ++ bud (Bud.up ls) f
  | Lam _ f => bud (Bud.up ls) f
  | App q f x => bud ls f ++ (if q.live then bud ls x else [])
  | Tup q a b => (if q.live then bud ls a else []) ++ bud ls b
  | Prj h => bud ls h
  | Mat _ h m => bud ls h ++ bud ls m
  | Rwt e _ f => bud ls e ++ bud ls f
  | Min a b => bud ls a ++ bud ls b
  | _ => []

-- no labels in, none out
theorem bud_nil (t : Term) : ∀ {ls : Nat → List Label}, (∀ v, ls v = []) → bud ls t = [] := by
  induction t <;> intro ls h <;> simp_all [bud] <;> apply_assumption <;> rintro (_ | _) <;> simp [Bud.up, h]

theorem le_sub' : DMle r N (M ++ N) := le_app le_nil le_rfl

theorem le_sub : DMle r M (M ++ N) := le_le le_sub' (.inl List.perm_append_comm)

-- two parts, each below its rest and a leftover: the rests, then the
-- leftovers
theorem once2 (h1 : DMle r A (A' ++ X)) (h2 : DMle r B (B' ++ Y)) (h3 : DMle r (X ++ Y) Z) :
    DMle r (A ++ B) (A' ++ B' ++ Z) :=
  le_le (le_app h1 h2)
    (le_le (.inl (by simp [List.perm_append_left_iff, List.perm_append_comm_assoc])) (le_app le_rfl h3))

-- the leftovers of two parts' a and b uses fit in one: a variable used
-- twice has no labels
theorem once_add (h : 2 ≤ a + b → l = []) :
    DMle r ((if a = 0 then [] else l) ++ (if b = 0 then [] else l)) (if a + b = 0 then [] else l) := by
  by_cases hu : 2 ≤ a + b; simpa [h hu] using le_rfl
  exact .inl (.of_eq (by split <;> split <;> simp_all <;> omega))

-- a variable used once, or of no labels, gives its labels once
theorem bud_once (t : Term) : ∀ {ls : Nat → List Label} {i}, (2 ≤ uses t i → ls i = []) →
    DMle Label.lt (bud ls t)
      (bud (fun v => if v = i then [] else ls v) t ++ (if uses t i = 0 then [] else ls i)) := by
  have up : ∀ {ls : Nat → List Label} {i}, Bud.up (fun v => if v = i then [] else ls v) =
      fun v => if v = i + 1 then [] else Bud.up ls v := funext fun v => by cases v <;> simp [Bud.up]
  induction t <;> intro ls i h <;> simp only [bud, uses, up] at h ⊢
  case Var j => by_cases e : j = i <;> simp [e, Ne.symm] <;> exact le_rfl
  all_goals first | exact le_nil | (try refine once2 ?_ ?_ (once_add h)) <;> (try split <;> simp_all only [↓reduceIte, List.nil_append, le_nil]) <;>
    apply_assumption <;> exact fun e => h (by first | omega | simp [*]; omega)

-- the image of a substitution under the labels, and its used budget
def Good (L : Label) (P : Prop) (A B C : List Label) : Prop :=
  ∃ O, DMle Label.lt A (O ++ B) ∧ DMle Label.lt O C ∧ (P → ∀ l ∈ O, Label.lt l L)

theorem good_nil : Good L P [] B [] := ⟨[], le_nil, le_rfl, by simp⟩

theorem good_app (h1 : Good L P A1 B1 C1) (h2 : Good L P A2 B2 C2) :
    Good L P (A1 ++ A2) (B1 ++ B2) (C1 ++ C2) :=
  let ⟨O1, a1, b1, c1⟩ := h1; let ⟨O2, a2, b2, c2⟩ := h2
  ⟨O1 ++ O2, once2 a1 a2 le_rfl, le_app b1 b2,
    fun p l hl => (List.mem_append.1 hl).elim (c1 p l) (c2 p l)⟩

theorem good_cons (hL : 0 < L.1) (h : Good L P A B C) : Good L P ((0, []) :: A) B ((0, []) :: C) :=
  good_app (B1 := []) ⟨[(0, [])], by simpa using le_rfl, le_rfl, fun _ => List.forall_mem_singleton.2 (.inl hL)⟩ h

theorem good_mono (h : Good L P A B C) (hp : P' → P) : Good L P' A B C :=
  let ⟨O, a, b, c⟩ := h; ⟨O, a, b, fun p => c (hp p)⟩

-- Frames
-- ------

-- a call of def k (index i, body d) on xs, inside a spine that adds zs;
-- cs are the columns its walk made so far
structure Frame where
  bk : Book
  k : String
  i : Nat
  d : Def
  xs : List Arg
  zs : List Arg
  cs : List Bool
  hs : List ((Nat × List Bool) × String)

noncomputable def Frame.L (F : Frame) : Label := Term.label F.bk F.k (F.xs ++ F.zs)

abbrev Frame.g (F : Frame) (ts : List Tag) : Guard := ⟨F.bk, F.i, F.cs, ts, F.hs⟩

-- the args are closed, and live ones are live values
def AOK (bk : Book) (as : List Arg) : Prop :=
  ∀ a ∈ as, Closed a.2 ∧ (a.1.live = true → Value bk a.2 ∧ Live bk a.2)

-- the columns are the liveness of the first args
def CS (xs : List Arg) (cs : List Bool) : Prop :=
  cs = (xs.map (·.1.live)).take cs.length

-- the piece at path π of t: each step, innermost first, takes a pair's
-- live first field (false) or its second (true)
def Term.get : List Bool → Term → Option Term
  | [], t => some t
  | b :: π, t =>
    match Term.get π t with
    | some (Tup r x y) => if b then some y else if r.live then some x else none
    | _ => none

-- the piece at path π of column c
def Arg.at (xs : List Arg) (c : Nat) (π : List Bool) : Option Term :=
  xs[c]?.bind fun a => Term.get π a.2

-- the labels hs recorded are the labels at their paths
def Hits (xs : List Arg) (hs : List ((Nat × List Bool) × String)) : Prop :=
  ∀ c π k, ((c, π), k) ∈ hs → Arg.at xs c π = some (Lab k)

def Frame.ok (F : Frame) : Prop :=
  Book.index F.bk F.k = some F.i ∧ Book.get F.bk F.k = some F.d ∧ AOK F.bk F.xs ∧
  F.cs.length ≤ size F.d.v ∧ CS F.xs F.cs ∧ Hits F.xs F.hs

-- a tagged variable is closed, and a live use of it holds the piece its
-- tag names
def Frame.tags (F : Frame) (ts : List Tag) (σ : Subst) (t : Term) : Prop :=
  ∀ v c π, ts[v]? = some (some (c, π)) → Closed (σ v) ∧
    (uses t v ≠ 0 → Arg.at F.xs c π = some (σ v))

theorem tags_mono {F : Frame} (h : F.tags ts σ t)
    (hu : ∀ v, uses t' v ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses]) :
    F.tags ts σ t' := fun v c o e => (h v c o e).imp_right (· ∘ hu v)

theorem get_val (h : Term.get π X = some Y) (v : Value bk X) : Value bk Y := by
  induction π generalizing Y with
  | nil => cases h; exact v
  | cons b π ih =>
    simp only [Term.get] at h; split at h <;> try cases h
    have := value_tup (ih ‹_›); split at h <;> (try split at h) <;> simp_all

theorem at_cons (h : Arg.at xs c π = some (Tup r x y)) :
    Arg.at xs c (true :: π) = some y ∧ (r.live = true → Arg.at xs c (false :: π) = some x) := by
  cases e : xs[c]? <;> simp_all [Arg.at, Term.get]

-- t's head call, under σ and on es, is below the frame's call
def Frame.hc (F : Frame) (σ : Subst) (t : Term) (es : List Arg) : Prop :=
  ∀ k ys, Term.unspine t [] = (Ref k, ys) →
    Label.lt (Term.label F.bk k (ys.map (fun a => (a.1, sub σ a.2)) ++ es)) F.L

theorem values_mem (h : Values bk xs) (m : a ∈ xs) (hl : a.1.live = true) : Value bk a.2 := by
  induction xs <;> cases h <;> grind

-- under σ, x is a closed value k or more smaller than the piece at π of X
def Below (bk : Book) (σ : Subst) (X : Term) (π : List Bool) (x : Term) (k : Nat) : Prop :=
  ∃ y, Term.get π X = some y ∧ Value bk (sub σ x) ∧ Closed (sub σ x) ∧
    size (sub σ x) + k ≤ size y

-- a piece's parent is bigger by one
theorem below_up (h : Below bk σ X (b :: π) x k) : Below bk σ X π x (k + 1) := by
  obtain ⟨_, g, v, c, s⟩ := h; simp only [Term.get] at g; split at g <;> try cases g
  refine ⟨_, ‹_›, v, c, ?_⟩
  split at g <;> (try split at g) <;> cases g <;> simp only [size] <;> split <;> omega

theorem below_le (h : Below bk σ X π x k) (e : k' ≤ k) : Below bk σ X π x k' :=
  let ⟨y, g, v, c, s⟩ := h; ⟨y, g, v, c, by omega⟩

-- a pair's first part is below its piece, or dead and closed under σ
theorem below_tup (h0 : Below bk σ X (false :: π) x k0 ∨ q.live = false ∧ Closed (sub σ x) ∧ k0 = 0)
    (h1 : Below bk σ X (true :: π) y k1) : Below bk σ X π (Tup q x y) (k0 + k1) := by
  obtain ⟨yb, gb, vb, cb, sb⟩ := h1
  simp only [Term.get] at gb; split at gb <;> simp at gb
  rename_i r u w e; subst gb
  rcases h0 with ⟨ya, ga, va, ca, sa⟩ | ⟨l, ca, rfl⟩ <;>
    refine ⟨_, e, .tup (fun _ => ?_) vb, by simp only [sub]; cl And.intro ca cb, ?_⟩ <;>
    simp_all [Term.get, sub, size] <;> split <;> omega

-- what each step of the comparison shows, under σ, of x against the
-- piece of column c of value X it is compared to: a result other than gt
-- makes x a closed value no bigger than that piece, and lt makes it smaller
theorem pat_below {F : Frame} (ho : F.ok) (ha : F.xs[c]? = some (qa, X)) (hv : Value F.bk X) (p : Pat) :
    (∀ π x, F.tags ts σ x → Pat.cmp (F.g ts) c p π x ≠ .gt →
      Below F.bk σ X π x (if Pat.cmp (F.g ts) c p π x = .lt then 1 else 0)) ∧
    (∀ π x o, F.tags ts σ x →
      Pat.fields (F.g ts) c p π x = .ok o → Below F.bk σ X π x (if o = .lt then 1 else 0)) ∧
    (∀ bad ρ x, F.tags ts σ x →
      Pat.visit (F.g ts) c bad p ρ x = true → Below F.bk σ X ρ x 0) := by
  have A : ∀ {π}, Arg.at F.xs c π = Term.get π X := by simp [Arg.at, ha]
  -- x is what the case tree saw at π
  have E {π x} (ht : F.tags ts σ x) (hx : (F.g ts).at c π x = true) : Below F.bk σ X π x 0 := by
    unfold Guard.at at hx; split at hx
    · rename_i v; have ⟨hc, h⟩ := ht v c π (by simpa using hx)
      have h := A ▸ h (by simp [uses])
      exact ⟨_, h, get_val h hv, hc, by simp [sub]⟩
    · rename_i k; exact ⟨_, A ▸ ho.2.2.2.2.2 c π k (by simpa using hx), .lab, fun _ => rfl, by simp [sub]⟩
    · cases hx
  induction p with
  | hole =>
    refine ⟨fun π x ht hg => ?_, fun π x o ht h => ?_, fun _ _ _ _ h => by simp [Pat.visit] at h⟩ <;>
      simp only [Pat.cmp, Pat.fields] at * <;> by_cases (F.g ts).at c π x <;> simp_all [E ht, @eq_comm Ordering]
  | pair a b iha ihb =>
    refine (fun h => ⟨fun π x ht hg => ?_, h⟩) ⟨fun π x o ht h => ?_, fun bad ρ x ht h => ?_⟩
    · revert hg; unfold Pat.cmp; split
      · exact fun _ => h.1 _ _ _ ht ‹_›
      · simp only; split; exact fun _ => below_up (ihb.2.2 _ _ _ ht ‹_›); simp
    · unfold Pat.fields at h
      split at h
      · cases h; exact E ht ‹_›
      split at h
      · rename_i q x0 x1 e _; cases e
        generalize eo : (if q.live then _ else _) = o0 at h
        simp only at h; split at h
        · cases h
        rename_i g
        simp only [Except.map] at h; split at h <;> cases h
        rename_i hf
        refine below_le (below_tup (k0 := if o0 = .lt then 1 else 0) ?_ (ihb.2.1 _ _ _ (tags_mono ht) hf)) ?_
        · split at eo
          · subst eo; exact .inl (iha.1 _ _ (tags_mono ht) g)
          rename_i hl; split at eo <;> subst eo
          · rename_i hx; refine .inr ⟨by simpa using hl, ?_, rfl⟩
            unfold Guard.at at hx; split at hx
            · simpa [sub] using (ht _ _ _ (by simpa using hx)).1
            · exact fun _ => rfl
            · cases hx
          · exact absurd rfl g
        revert g; cases o0 <;> rename_i o2 <;> cases o2 <;> simp [Ordering.then]
      · cases h
    · simp only [Pat.visit, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
      rcases h with ⟨-, h⟩ | h
      · exact below_le (below_up (iha.1 _ _ ht h)) (by omega)
      · exact below_le (below_up (ihb.2.2 _ _ _ ht h)) (by omega)

-- a descent from column j on: column by column, the call's sizes are
-- no bigger than B's until one is smaller
theorem desc_lex {F : Frame} (ho : F.ok) (ys : List Arg) :
    ∀ j n, (∀ a ∈ ys, a.1.live = true → F.tags ts σ a.2) →
    Arg.descend (F.g ts) j ys = .lt → F.cs.length ≤ j + n →
    Lex Size.lt (Pad n ((ys.map (fun a => (a.1, sub σ a.2)) ++ es).map (Arg.size F.bk)))
      (Pad n ((F.xs.drop j ++ F.zs).map (Arg.size F.bk))) := by
  induction ys with
  | nil => simp [Arg.descend]
  | cons y ys ih =>
    obtain ⟨q, y⟩ := y
    intro j n hu d hn
    simp only [Arg.descend] at d
    have e : F.cs[j]? = some q.live := Classical.byContradiction fun e => by simp [Arg.cmp, e] at d
    obtain ⟨⟨qa, xa⟩, ha, hl⟩ : ∃ a : Arg, F.xs[j]? = some a ∧ a.1.live = q.live := by
      rw [ho.2.2.2.2.1] at e; simp [List.getElem?_take] at e; simpa using e.2
    -- the arg is smaller than column j's, or as big and the rest descends
    have C : Size.lt (Arg.size F.bk (q, sub σ y)) (Arg.size F.bk (qa, xa)) ∨
        Arg.descend (F.g ts) (j + 1) ys = .lt ∧ Arg.size F.bk (q, sub σ y) = Arg.size F.bk (qa, xa) := by
      cases hq : q.live <;> simp [Arg.cmp, e, hq] at d
      · simp_all [Arg.size]
      have ⟨c2, v2⟩ := ho.2.2.1 _ (List.mem_of_getElem? ha)
      have B := (pat_below ho ha (v2 (hl.trans hq)).1 ((F.g ts).pat j)).1 [] _ (hu _ (.head _) hq)
      split at d <;> simp_all [Below, Term.get, Arg.size, Size.lt] <;> omega
    cases n; have := (List.getElem?_eq_some_iff.1 e).1; omega
    have ⟨hj, e'⟩ := List.getElem?_eq_some_iff.1 ha
    rw [List.drop_eq_getElem_cons hj, e']
    rcases C with s | ⟨d, s⟩
    · exact .head s (by simp [pad_len])
    · simp only [Pad, List.map_cons, List.cons_append, s]
      exact .tail (ih (j + 1) _ (hu · <| .tail _ ·) d (by omega))

-- the live check at the def's guard puts a live call below the frame's
theorem hcl {F : Frame} (ho : F.ok) (h : Term.live (F.g ts) true t = true) (ht : F.tags ts σ t) :
    F.hc σ t es := by
  intro k ys e
  obtain ⟨j, hj, hlt | ⟨rfl, hdesc⟩⟩ := live_call h e
  · left; simpa [Frame.L, label, hj, ho.1]
  obtain rfl : k = F.k := by
    have := ho.1; simp only [index_find, List.findIdx?_eq_some_iff_getElem] at hj this; grind
  refine .inr ⟨rfl, ?_⟩
  simp only [Frame.L, label, ho.2.1, Option.map_some, Option.getD_some]
  refine desc_lex ho ys 0 _ (fun a m hq => tags_mono ht fun v n => ?_) hdesc (by simpa using ho.2.2.2.1)
  have := uses_unspine (v := v) (by rw [e]; exact m) hq; omega

-- The substitution lemma
-- ----------------------

-- the labels of t under σ, on extra args es, but the top-level App's
noncomputable def Lhs (bk : Book) (σ : Subst) (t : Term) (es : List Arg) : List Label :=
  Term.hd bk (unspine (sub σ t) es) ++ labels bk false (sub σ t)

theorem lhs_nil : labels bk true (sub σ t) = Lhs bk σ t [] := labels_top _

-- σ is a variable, or a closed term
def VM (σ : Subst) : Prop := ∀ v, (∃ w, σ v = Var w) ∨ Closed (σ v)

theorem tags_up {F : Frame} (h : F.tags ts σ t)
    (hu : ∀ v, uses f (v + 1) ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses]) :
    F.tags (none :: ts) (Subst.up σ) f := by
  rintro (_ | v) c π e; cases e
  have ⟨hc, r⟩ := h v c π e
  rw [Subst.up, closed_ren hc]; exact ⟨hc, r ∘ hu v⟩

theorem good_if {q : Quan} (h : q.live = true → Good L P A B C) :
    Good L P (if q.live then A else []) (if q.live then B else []) (if q.live then C else []) := by
  cases hq : q.live <;> simp [good_nil, h, hq]

-- a child at a top position: its tags come from the parent's
theorem good_ch {F : Frame} (ih : Good F.L (F.ok ∧ Term.live (F.g ts) false c = true ∧
      F.tags ts σ c ∧ F.hc σ c []) A B C)
    (hu : ∀ v, uses c v ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses])
    (hl : Term.live (F.g ts) false t = true → Term.live (F.g ts) true c = true :=
      by intro l; simp_all [Term.live]) :
    Good F.L (F.ok ∧ Term.live (F.g ts) false t = true ∧ F.tags ts σ t ∧ F.hc σ t es) A B C :=
  good_mono ih fun ⟨o, l, tg, _⟩ => have l := hl l; have tg := tags_mono tg hu; ⟨o, live_mono l, tg, hcl o l tg⟩

theorem gsl (F : Frame) (t : Term) : ∀ {ts : List Tag} {σ : Subst} {es es₀ : List Arg},
    VM σ → ArgsLe F.bk es es₀ →
    Good F.L (F.ok ∧ Term.live (F.g ts) false t = true ∧ F.tags ts σ t ∧ F.hc σ t es)
      (Lhs F.bk σ t es) (bud (fun v => labels F.bk true (σ v)) t) (Lhs F.bk Var t es₀) := by
  have hL : 0 < F.L.1 := Nat.succ_pos _
  induction t <;> intro ts σ es es₀ hv hE
  case Var => exact ⟨[], le_le (le_app hd_ext le_rfl) (.inl (by simp [sub, bud, labels_top])), le_nil, by simp⟩
  case App q f x ihf ihx =>
    have e (σ es) : Lhs F.bk σ (App q f x) es =
        Lhs F.bk σ f ((q, sub σ x) :: es) ++ (if q.live then Lhs F.bk σ x [] else []) := by
      simp [Lhs, sub, unspine, labels, labels_top]
    rw [e, e, sub_var]
    refine good_app (good_mono (ihf (ts := ts) hv (.cons size_sub hE)) ?_)
      (good_if fun hq => good_ch (ihx hv .nil))
    rintro ⟨o, l, tg, hc⟩
    lv at l
    refine ⟨o, l.1.2, tags_mono tg, fun k ys e' => ?_⟩
    simpa using hc k (ys ++ [(q, x)]) (by show unspine f [(q, x)] = _; rw [unspine_app, e'])
  all_goals try simp only [Lhs, sub, unspine, Term.hd, labels, List.nil_append] <;> simp only [lhs_nil]
  case Ref k =>
    exact ⟨_, le_sub, label_le hE, fun ⟨_, _, _, h⟩ => List.forall_mem_singleton.2 (by simpa using h k [] rfl)⟩
  case Lam ih | Let ihv ih =>
    rw [up_var]
    have ⟨V, E⟩ : VM (Subst.up σ) ∧
        (fun v => labels F.bk true (Subst.up σ v)) = Bud.up (fun v => labels F.bk true (σ v)) := by
      refine ⟨?_, funext ?_⟩ <;> rintro (_ | v) <;> first | exact .inl ⟨0, rfl⟩ | rfl |
        rcases hv v with ⟨w, e⟩ | hc <;> simp [Subst.up, ren, labels, Bud.up, closed_ren, *]
    have := E ▸ ih (ts := none :: ts) (es := []) (es₀ := []) V .nil
    first
      | refine good_cons hL (good_mono this ?_)
      | refine good_cons hL (good_app (good_if fun hq => good_ch (ihv hv .nil)) (good_mono this ?_))
    exact fun ⟨o, l, tg, _⟩ => by lv at l; exact ⟨o, live_mono l.2, tags_up tg, hcl o l.2 (tags_up tg)⟩
  case Tup iha ihb => exact good_app (good_if fun hq => good_ch (iha hv .nil)) (good_ch (ihb hv .nil))
  case Mat iha ihb | Rwt iha _ ihb | Min iha ihb =>
    exact good_cons hL (good_app (good_ch (iha hv .nil)) (good_ch (ihb hv .nil)))
  case Prj ih | Ann ih _ => exact good_cons hL (good_ch (ih hv .nil))
  all_goals exact good_nil

theorem data_labels (h : Data v) : labels bk true v = [] := by
  induction h <;> simp_all [labels]

-- The tree walk
-- -------------

def Ren.lift : Nat → Ren
  | 0 => Nat.succ
  | n + 1 => Ren.up (Ren.lift n)

theorem lift_fix : Ren.lift n v = v → v < n := by
  induction n generalizing v <;> cases v <;> simp_all [Ren.lift, Ren.up]

theorem env_var (h : e.length ≤ v) : Env.sub e v = Var (v - e.length) := by
  induction e generalizing v <;> cases v <;> simp_all [Env.sub]

theorem tree_leaf (h : node t = false) : tree g ps t = Term.live g true t := by
  cases t <;> simp_all [node, takes, tree]; cases ‹Term› <;> simp_all [tree, takes, node]

theorem fld_live {q : Quan} (h : q.live = true) : (Quan.fld r q).live = r.live := by
  cases r <;> cases q <;> simp_all [Quan.fld, Quan.live]

theorem allows_live {q : Quan} (h : Quan.allows q n = true) (hn : n ≠ 0) : q.live = true := by
  cases q <;> simp_all [Quan.allows, Quan.live]

theorem allows_two {q : Quan} (h : Quan.allows q n = true) (hn : 2 ≤ n) : q = Q2 := by
  cases q <;> simp_all [Quan.allows] <;> omega

-- the pending args carry their tags' relation
inductive PR (xs : List Arg) : List Tag → List Arg → Prop
  | nil : PR xs [] []
  | cons : (∀ c π, p = some (c, π) → a.1.live = true → Arg.at xs c π = some a.2) → PR xs ps as →
      PR xs (p :: ps) (a :: as)

-- the next argument of the walk: a pending one, or a new column
theorem next_ok (hq : q.live = l) (hpe : (q, x) :: as' = pend ++ xs.drop cs.length)
    (hp : PR xs ps pend) (hcs : CS xs cs) :
    ∃ pt cs' ps' pend', Guard.next ⟨bk, i, cs, ts, hs⟩ ps l = (pt, ⟨bk, i, cs', ts, hs⟩, ps') ∧
      as' = pend' ++ xs.drop cs'.length ∧ PR xs ps' pend' ∧
      (∀ c π, pt = some (c, π) → q.live = true → Arg.at xs c π = some x) ∧ CS xs cs' ∧
      cs'.length ≤ cs.length + 1 := by
  cases hp
  case cons h hp => cases hpe; exact ⟨_, cs, _, _, rfl, rfl, hp, h, hcs, by omega⟩
  have h1 := congrArg (·[0]?) hpe; have h2 := congrArg List.tail hpe; simp at h1 h2
  refine ⟨_, cs ++ [l], [], [], rfl, by simp [h2], .nil, fun _ _ e _ => ?_, ?_, by simp⟩
  · cases e; simp [Arg.at, ← h1, Term.get]
  rw [CS] at *; simp [List.take_add_one, ← hcs, ← h1, hq]

-- the walk's invariant at tree node t with env e and args as
-- the env's entries are closed, and used ones are live values
def EOK (bk : Book) (e : List Term) (t : Term) : Prop :=
  ∀ v, v < e.length → Closed (Env.sub e v) ∧
    (uses t v ≠ 0 → Value bk (Env.sub e v) ∧ Live bk (Env.sub e v))

theorem eok_mono (h : EOK bk e t) (hu : ∀ v, uses t' v ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses]) :
    EOK bk e t' :=
  fun v l => (h v l).imp_right (· ∘ hu v)

def WInv (bk : Book) (k : String) (i : Nat) (d : Def) (xs : List Arg) (t : Term) (e : List Term)
    (as : List Arg) (ts : List Tag) (cs : List Bool) (hs : List ((Nat × List Bool) × String))
    (ps : List Tag) : Prop :=
  tree ⟨bk, i, cs, ts, hs⟩ ps t = true ∧ ren (Ren.lift e.length) t = t ∧ EOK bk e t ∧
  Frame.tags ⟨bk, k, i, d, xs, [], cs, hs⟩ ts (Env.sub e) t ∧
  (∃ pend, as = pend ++ xs.drop cs.length ∧ PR xs ps pend) ∧
  cs.length + size t ≤ size d.v ∧ CS xs cs ∧ AOK bk as ∧
  DMle Label.lt (bud (fun v => labels bk true (Env.sub e v)) t ++ Args.labels bk as)
    (Args.labels bk xs) ∧ Hits xs hs

-- a call's walk: the reached leaf, under the env, is live, and its
-- labels are below the call's
theorem tp (hk : Book.index bk k = some i) (hd : Book.get bk k = some d) (hx : AOK bk xs)
    (w : Walk bk t e as o) : ∀ {ts cs ls ps r}, o = some r → WInv bk k i d xs t e as ts cs ls ps →
    Live bk r ∧ ∀ zs, DM Label.lt (labels bk true (spine r zs))
      (label bk k (xs ++ zs) :: (Args.labels bk xs ++ Args.labels bk zs)) := by
  induction w <;> rintro ts cs ls ps r0 ⟨⟩ ⟨ht, hr, hE, htg, ⟨pend, hpe, hp⟩, hsz, hcs, ha, hbud, hh⟩
  all_goals (try simp [size, ren] at hsz hr); try
    obtain ⟨pt, cs', ps', pend', hn, hpe', hp', hx', hcs', hlen⟩ :=
      next_ok (by first | assumption | exact .symm (by assumption)) hpe hp hcs
    simp only [tree] at ht; rw [hn] at ht; try simp only [Bool.and_eq_true] at ht
  case lam f e xs' q pl dx w ih =>
    have lq : uses f 0 ≠ 0 → q.live = true := (pl ▸ allows_live ht.1 ·)
    refine ih (cs := cs') rfl ⟨ht.2, hr,
      fun | 0, _ => (ha _ (.head _)).imp_right (· ∘ lq) | v + 1, hv => hE v (by simpa using hv),
      fun | 0 => fun c o e' => ⟨(ha _ (.head _)).1, hx' c o (Option.some.inj e') ∘ lq⟩ | v + 1 => htg v,
      ⟨pend', hpe', hp'⟩, by omega, hcs', (ha · <| .tail _ ·),
      le_le (le_app (le_le (bud_once (i := 0) f fun h => data_labels (dx (allows_two ht.1 h)))
        (le_app (.inl (.of_eq (congrArg (bud · f) (funext fun v => by cases v <;> rfl))))
          (by split; exact le_nil; simp [lq ‹_›]; exact le_rfl))) le_rfl)
        (List.append_assoc .. ▸ hbud), hh⟩
  case prj r q a b xs' hq w ih =>
    obtain ⟨ct, ⟨va, vb⟩, lt⟩ := (ha _ (.head _)).imp_right fun h => (h hq).imp_left value_tup
    have ⟨ca, cb⟩ : Closed a ∧ Closed b := by cl ct
    have fl := fld_live (r := r) hq
    lv at lt
    refine ih rfl ⟨ht, hr, hE, htg,
      ⟨(Quan.fld r q, a) :: (q, b) :: pend', by simp [hpe'], .cons (fun c o e l => ?_) (.cons (fun c o e _ => ?_) hp')⟩,
      by omega, hcs', fun
        | _, .head _ => ⟨ca, fun l => ⟨va (fl ▸ l), lt.1 (fl ▸ l)⟩⟩
        | _, .tail _ (.head _) => ⟨cb, fun _ => ⟨vb, lt.2⟩⟩
        | _, .tail _ (.tail _ hy) => ha _ (.tail _ hy),
      by simpa [Args.labels, fl, hq, labels, List.append_assoc, bud] using hbud, hh⟩
    all_goals
      simp at e; obtain ⟨_, _, rfl, rfl, rfl⟩ := e; have := at_cons (hx' _ _ rfl hq)
      first | exact this.1 | exact this.2 (fl ▸ l)
  case hit hq w ih =>
    refine ih rfl ⟨ht.1, hr.1, eok_mono hE, tags_mono htg,
      ⟨pend', hpe', hp'⟩, by omega, hcs', (ha · <| .tail _ ·), le_le (le_app le_sub le_rfl)
      (by simpa [Args.labels, labels, bud] using hbud), fun c π k hm => by
        simp at hm; rcases hm with ⟨_, _, e, ⟨rfl, rfl⟩, rfl⟩ | hm <;> solve_by_elim⟩
  case miss q xs' h hq hj w ih =>
    refine ih rfl ⟨ht.2, hr.2, eok_mono hE, tags_mono htg,
      ⟨(q, _) :: pend', by simp [hpe'], .cons (fun c o e _ => hx' c o e hq) hp'⟩,
      by omega, hcs', ha, le_le (le_app le_sub' le_rfl) hbud, hh⟩
  case app q f v e xs' hn w ih =>
    simp only [tree, hn] at ht
    have huv : q.live = true → uses (App q f (Var v)) v ≠ 0 := by simp +contextual [uses]
    exact ih rfl ⟨ht, hr.1, eok_mono hE, tags_mono htg,
      ⟨(q, _) :: pend, by simp [hpe], .cons (fun c o e l => (htg v c o (Option.join_eq_some_iff.1 e)).2 (huv l)) hp⟩,
      by omega, hcs, fun | _, .head _ => (hE v (lift_fix hr.2)).imp_right (· ∘ huv) | _, .tail _ hy => ha _ hy,
      List.append_assoc .. ▸ hbud, hh⟩
  case done t e xs' hn =>
    rw [tree_leaf hn] at ht
    have hV : LiveV bk (Env.sub e) t := fun v => if hv : v < e.length then
      .inr ((hE v hv).imp_right fun h n _ => live_up (h n).2)
      else .inl ⟨_, env_var (by omega)⟩
    refine ⟨live_spine.2 ⟨live_sub t hV ht, fun a h l => ((ha a h).2 l).2⟩, fun zs => ?_⟩
    let F : Frame := ⟨bk, k, i, d, xs, zs, cs, ls⟩
    have hF : F.ok := ⟨hk, hd, hx, Nat.le_of_add_right_le hsz, hcs, hh⟩
    obtain ⟨O, h1, _, h3⟩ := gsl F t (es := xs' ++ zs) (fun v => (hV v).imp_right And.left) sl_refl
    rw [← spine_append, labels_spine, args_append]
    exact le_dm (le_le (le_app h1 le_rfl) (by simp only [List.append_assoc]; exact le_rfl))
      (dm_repl (le_app hbud le_rfl) (h3 ⟨hF, live_mono ht, htg, hcl hF ht htg⟩))

-- Evaluation
-- ----------

theorem sl_mid (h : Size.le a b) : SL (l ++ a :: r) (l ++ b :: r) := by
  induction l; exact .cons h sl_refl; exact .cons (.inl rfl) ‹_›

-- β and let: the body stays live, and x lands in at most one live
-- place, or has no labels
theorem inst_ok {p q : Quan} (ha : Quan.allows p (uses f 0) = true) (pq : p.live = q.live)
    (hf : Term.live ⟨bk, bk.length, [], [none], []⟩ true f = true) (hx : Closed x)
    (hl : q.live = true → Live bk x) (hd : p = Q2 → Data x) :
    Live bk (inst f x) ∧ DMle Label.lt (labels bk true (inst f x))
      (labels bk true f ++ (if q.live then labels bk true x else [])) := by
  refine ⟨live_sub f (fun
    | 0 => .inr ⟨hx, fun n _ => live_up (hl (pq ▸ allows_live ha n))⟩
    | v + 1 => .inl ⟨v, rfl⟩) hf, ?_⟩
  obtain ⟨_, h1, h2, _⟩ := gsl ⟨bk, "", 0, default, [], [], [], []⟩ f (ts := []) (es₀ := [])
    (σ := Subst.one x) (fun | 0 => .inr hx | v + 1 => .inl ⟨v, rfl⟩) .nil
  rw [← lhs_nil] at h1 h2; rw [sub_var] at h2
  refine le_le h1 (le_app h2 (le_le (bud_once (i := 0) f fun h => data_labels (hd (allows_two ha h))) ?_))
  rw [bud_nil f fun v => by cases v <;> rfl, List.nil_append]
  split; exact le_nil; simp [← pq, allows_live ha ‹_›]; exact le_rfl

-- a step at a head that is no call lifts to any spine
theorem dm_spine (h : DM Label.lt (labels bk true u) (labels bk true t))
    (ht : ∀ zs, Term.hd bk (unspine t zs) = [] := by exact fun _ => rfl) (zs : List Arg) :
    DM Label.lt (labels bk true (spine u zs)) (labels bk true (spine t zs)) := by
  rw [labels_top t, ht] at h
  exact le_dm (labels_ext u zs) (by rw [labels_spine, ht]; exact dm_app h)

-- each step keeps Live, and lowers the labels in any spine
theorem ev (hb : Book.Live bk) (h : Eval bk t u) : ren Nat.succ t = t → Live bk t → Live bk u ∧
    ∀ zs, DM Label.lt (labels bk true (spine u zs)) (labels bk true (spine t zs)) := by
  induction h <;> intro hc hl <;> (try exact ⟨hl, dm_spine (dm_cons le_rfl)⟩) <;>
    (try obtain ⟨lf, lx⟩ := live_app.1 hl) <;> (try lv at hl) <;> (try lv at lf) <;> try simp [ren] at hc
  case app_f ih =>
    have ⟨l, dd⟩ := ih hc.1 lf
    exact ⟨live_app.2 ⟨l, lx⟩, fun zs => dd ((_, _) :: zs)⟩
  case app_x f x x' q vf hq hx ih =>
    have ⟨l, dd⟩ := ih hc.2 (lx hq)
    refine ⟨live_app.2 ⟨lf, fun _ => l⟩, fun zs => ?_⟩
    erw [labels_spine f ((q, x') :: zs), labels_spine f ((q, x) :: zs)]
    simp only [unspine_app (xs := _ :: zs), Args.labels, hq]
    exact dm_mono (le_app (hd_le (by
      simp only [ArgsLe, List.map_append, List.map_cons, Arg.size, hq,
        show ¬(Value bk x ∧ Closed x) from fun h => eval_value hx h.1]
      exact sl_mid size_le_none)) le_rfl) (dm_app (dd []))
  case beta =>
    have ⟨li, di⟩ := inst_ok lf.1 ‹_› lf.2 (ren_closed hc.2) lx ‹_›
    exact ⟨li, dm_spine (dm_cons di)⟩
  case split r a b q h hq vt =>
    have lt := lx hq; have fl := fld_live (r := r) hq; lv at lt
    exact ⟨live_app.2 ⟨live_app.2 ⟨lf, fun l => lt.1 (fl ▸ l)⟩,
      fun _ => lt.2⟩, dm_spine (dm_cons (le_le (labels_ext _ [(_, _), (_, _)])
        (.inl (.of_eq (by simp [Args.labels, fl, hq, labels])))))⟩
  case hit => exact ⟨lf.1, dm_spine (dm_cons (le_le le_sub le_sub))⟩
  case miss =>
    exact ⟨live_app.2 ⟨lf.2, fun _ => rfl⟩, dm_spine (dm_cons (le_le (labels_ext _ [(_, _)])
      (le_app le_sub' (.inl (.of_eq (List.append_nil _))))))⟩
  case call k d xs t hd hv w =>
    obtain ⟨i, hk⟩ := index_of_get hd
    have hx : AOK bk xs := fun a h =>
      ⟨(closed_spine.1 (ren_closed hc)).2 a h, fun l => ⟨values_mem hv h l, (live_spine.1 hl).2 a h l⟩⟩
    have ⟨l, dd⟩ := tp hk hd hx w rfl ⟨hb.2 k i d hk hd, closed_ren (hb.1 k d hd),
      nofun, nofun, ⟨[], rfl, .nil⟩, by simp,
      rfl, hx, by rw [bud_nil]; exact le_rfl; exact fun _ => rfl, nofun⟩
    refine ⟨l, fun zs => ?_⟩
    rw [← spine_append, labels_spine (Ref k), args_append]
    simpa [unspine, Term.hd, labels] using dd zs
  case lett hq _ ih | tup_a hq _ ih | tup_b ih | min_b ih | rwt ih | min_a ih =>
    have ⟨l, dd⟩ := ih (by simp_all) (by simp_all [Live])
    refine ⟨by lv; simp_all [Live], dm_spine ?_⟩
    (try simp only [labels, hq]); first | exact dm_app (dd []) | exact dm_left (dd []) |
      exact dm_left (P := [(0, [])]) (dm_app (dd [])) | exact dm_app (dm_left (P := [(0, [])]) (dd []))
  case unlet =>
    have ⟨li, di⟩ := inst_ok hl.1.1 rfl hl.2 (ren_closed hc.1) hl.1.2 ‹_›
    exact ⟨li, dm_spine (dm_cons (le_le di (.inl List.perm_append_comm)))⟩
  case meet i j hi hj =>
    simp [QS] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      exact ⟨rfl, dm_spine (dm_cons (.inl (.of_eq rfl)))⟩

-- DM Label.lt on labels is well founded (dm_wf, label_wf); a step keeps Closed
-- (pars_closed) and Live, and lowers the labels (ev)
theorem halts : Claim.halts := by
  intro bk t hb hc hl
  induction (InvImage.wf (labels bk true) (dm_wf label_wf)).apply t; rename_i ih
  exact ⟨_, fun u h => let ⟨l, d⟩ := ev hb h (closed_ren hc) hl; ih u (d []) (pars_closed (eval_pars hb.1 h) hc) l⟩
