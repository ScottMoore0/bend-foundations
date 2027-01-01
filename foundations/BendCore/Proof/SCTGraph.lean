import BendCore.Termination.SCT
import BendCore.Proof.Ramsey

namespace SCT

-- Runtime call node: (def index, list of evaluated argument sizes; none = not yet a value).
abbrev CallNode := Nat × List (Option Nat)

-- SctLabel: `none` is the least label (redex nodes), `some c` is a live call node.
abbrev SctLabel := Option CallNode

def Arc.holds (a : Arc) (xs ys : List (Option Nat)) : Prop :=
  ∃ sa sb, xs[a.src]? = some (some sa) ∧ ys[a.dst]? = some (some sb) ∧
    (a.rel = .lt → sb < sa) ∧ (a.rel = .eq → sb ≤ sa)

def Edge.holds (e : Edge) (xs ys : List (Option Nat)) : Prop :=
  ∀ a ∈ e.arcs, Arc.holds a xs ys

-- One step of argument evaluation: turns at least one `none` into `some s`,
-- leaving all already-evaluated `some s` entries untouched.
def ArgRefines (ys xs : List (Option Nat)) : Prop :=
  ys.length = xs.length ∧
  (∀ (i : Nat) (s : Nat), xs[i]? = some (some s) → ys[i]? = some (some s)) ∧
  (∃ (i : Nat) (s : Nat), xs[i]? = some none ∧ ys[i]? = some (some s))

-- Reflexive-transitive closure of ArgRefines (monotonicity of evaluated arguments).
def ArgRefinesEq (ys xs : List (Option Nat)) : Prop :=
  ys.length = xs.length ∧
  (∀ (i : Nat) (s : Nat), xs[i]? = some (some s) → ys[i]? = some (some s))

-- Strict SCT order on call nodes relative to a set of base edges.
def SctLt (base : List Edge) (c1 c2 : CallNode) : Prop :=
  (c1.1 = c2.1 ∧ ArgRefines c1.2 c2.2) ∨
  (∃ e ∈ base, e.src = c2.1 ∧ e.dst = c1.1 ∧ Edge.holds e c2.2 c1.2)

-- Strict SCT order on SctLabel: `none` (redex node) < `some c` (call node).
def SctLabel.lt (base : List Edge) : SctLabel → SctLabel → Prop
  | none,    some _  => True
  | some c1, some c2 => SctLt base c1 c2
  | _,       none    => False

-- ============================================================================
-- Canonical arc-list invariants (for Edge.comp associativity & Edge.holds)
-- ============================================================================

def Arc.keyLt (a b : Arc) : Prop :=
  a.src < b.src ∨ (a.src = b.src ∧ a.dst < b.dst)

theorem ltKey_iff {a b : Arc} : a.ltKey b = true ↔ a.keyLt b := by
  simp [Arc.ltKey, Arc.keyLt]

theorem keyLt_trans {a b c : Arc} (h1 : a.keyLt b) (h2 : b.keyLt c) : a.keyLt c := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
    first | exact .inl (by omega) | exact .inr ⟨by omega, by omega⟩

theorem keyLt_irrefl {a : Arc} : ¬ a.keyLt a := by
  rintro (h | ⟨_, h⟩) <;> omega

theorem keyLt_total (a b : Arc) :
    a.keyLt b ∨ (a.src = b.src ∧ a.dst = b.dst) ∨ b.keyLt a := by
  by_cases h1 : a.src < b.src; exact .inl (.inl h1)
  by_cases h2 : b.src < a.src; exact .inr (.inr (.inl h2))
  have hs : a.src = b.src := by omega
  by_cases h3 : a.dst < b.dst; exact .inl (.inr ⟨hs, h3⟩)
  by_cases h4 : b.dst < a.dst; exact .inr (.inr (.inr ⟨hs.symm, h4⟩))
  exact .inr (.inl ⟨hs, by omega⟩)

-- Sorted strictly by `(src, dst)` key (so at most one arc per `(src, dst)` pair).
inductive Sorted : List Arc → Prop
  | nil  : Sorted []
  | cons {a : Arc} {bs : List Arc} : (∀ b ∈ bs, a.keyLt b) → Sorted bs → Sorted (a :: bs)

theorem insertArc_sorted (a : Arc) {bs : List Arc} (hs : Sorted bs) : Sorted (insertArc a bs) := by
  induction hs with
  | nil => exact .cons nofun .nil
  | @cons b bs hlt _ ih =>
    unfold insertArc
    split
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      refine .cons (fun c hc => ?_) ‹Sorted bs›
      have := hlt c hc
      rcases this with h | ⟨h1, h2⟩
      · exact .inl (by simpa [heq.1] using h)
      · exact .inr ⟨by simp [heq.1, h1], by simpa [heq.2] using h2⟩
    · split
      · rename_i hlt_ab
        have hab := ltKey_iff.1 hlt_ab
        refine .cons (fun c hc => ?_) (.cons hlt ‹Sorted bs›)
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hab
        · exact keyLt_trans hab (hlt c hc)
      · rename_i hne hnlt
        have hba : b.keyLt a := by
          rcases keyLt_total a b with h | ⟨h1, h2⟩ | h
          · exact absurd (ltKey_iff.2 h) hnlt
          · exact absurd (by simp [h1, h2]) hne
          · exact h
        refine .cons (fun c hc => ?_) ih
        -- Every element of `insertArc a bs` has key either `a`'s or some `d ∈ bs`'s.
        have mem_key : ∀ {x : Arc} {l : List Arc}, c ∈ insertArc x l →
            (c.src = x.src ∧ c.dst = x.dst) ∨ ∃ d ∈ l, c.src = d.src ∧ c.dst = d.dst := by
          intro x l
          induction l with
          | nil => intro hm; simp [insertArc] at hm; exact .inl ⟨by simp [hm], by simp [hm]⟩
          | cons d ds ihd =>
            intro hm; unfold insertArc at hm
            split at hm
            · simp only [Bool.and_eq_true, beq_iff_eq] at *
              rcases List.mem_cons.1 hm with rfl | hm
              · exact .inl ⟨rfl, rfl⟩
              · exact .inr ⟨c, .tail _ hm, rfl, rfl⟩
            · split at hm
              · rcases List.mem_cons.1 hm with rfl | hm
                · exact .inl ⟨rfl, rfl⟩
                · exact .inr ⟨c, hm, rfl, rfl⟩
              · rcases List.mem_cons.1 hm with rfl | hm
                · exact .inr ⟨c, .head _, rfl, rfl⟩
                · exact (ihd hm).imp_right fun ⟨e, he, h1, h2⟩ => ⟨e, .tail _ he, h1, h2⟩
        rcases mem_key hc with ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
        · rcases hba with h | ⟨ha, hb⟩
          · exact .inl (h1 ▸ h)
          · exact .inr ⟨h1 ▸ ha, h2 ▸ hb⟩
        · rcases hlt d hd with h | ⟨ha, hb⟩
          · exact .inl (h1 ▸ h)
          · exact .inr ⟨h1 ▸ ha, h2 ▸ hb⟩

theorem normArcs_sorted (as : List Arc) : Sorted (normArcs as) := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact insertArc_sorted a ih

-- Semantic relation between `(u, v)` represented by an arc list: `some .lt` if any `.lt` arc
-- exists, else `some .eq` if any `.eq` arc exists, else `none`.
def arcRel (as : List Arc) (u v : Nat) : Option Rel :=
  if as.any (fun a => a.src == u && a.dst == v && a.rel == .lt) then some .lt
  else if as.any (fun a => a.src == u && a.dst == v) then some .eq
  else none

theorem arcRel_eq_some_lt {as : List Arc} {u v : Nat} :
    arcRel as u v = some .lt ↔ ⟨u, .lt, v⟩ ∈ as := by
  unfold arcRel
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨s, r, d⟩, hm, ⟨rfl, rfl⟩, rfl⟩ := h
    simp [hm]
  · split
    · rename_i h _
      simp only [Option.some.injEq, reduceCtorEq, false_iff]
      intro hm; apply h
      exact List.any_eq_true.2 ⟨⟨u, .lt, v⟩, hm, by simp⟩
    · rename_i h1 h2
      simp only [reduceCtorEq, false_iff]
      intro hm; apply h1
      exact List.any_eq_true.2 ⟨⟨u, .lt, v⟩, hm, by simp⟩

theorem arcRel_isSome {as : List Arc} {u v : Nat} :
    (arcRel as u v).isSome = true ↔ ∃ r, ⟨u, r, v⟩ ∈ as := by
  unfold arcRel
  split
  · rename_i h
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨s, r, d⟩, hm, ⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨fun _ => ⟨.lt, hm⟩, fun _ => rfl⟩
  · split
    · rename_i _ h
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨s, r, d⟩, hm, rfl, rfl⟩ := h
      exact ⟨fun _ => ⟨r, hm⟩, fun _ => rfl⟩
    · rename_i _ h2
      constructor
      · intro h; simp at h
      · rintro ⟨r, hm⟩
        exact absurd (List.any_eq_true.2 ⟨⟨u, r, v⟩, hm, by simp⟩) h2

private theorem ite4 (a b c d : Bool) :
    (if (a || c) = true then some Rel.lt else if (b || d) = true then some Rel.eq else none) =
    (if a = true then some Rel.lt else match (if c = true then some Rel.lt else if d = true then some Rel.eq else none) with
      | some .lt => some .lt
      | some .eq => some .eq
      | none => if b = true then some .eq else none) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem arcRel_cons_eq (x : Arc) {l1 l2 : List Arc} {u v : Nat}
    (h : arcRel l1 u v = arcRel l2 u v) : arcRel (x :: l1) u v = arcRel (x :: l2) u v := by
  have helper (l : List Arc) :
      arcRel (x :: l) u v =
      (if (x.src == u && x.dst == v && x.rel == .lt) = true then some Rel.lt else match arcRel l u v with
        | some .lt => some .lt
        | some .eq => some .eq
        | none => if (x.src == u && x.dst == v) = true then some .eq else none) := by
    unfold arcRel; exact ite4 _ _ _ _
  rw [helper l1, helper l2, h]

theorem arcRel_insert (a : Arc) (bs : List Arc) (u v : Nat) :
    arcRel (insertArc a bs) u v = arcRel (a :: bs) u v := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold insertArc
    split
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      cases a; cases b; simp only at heq; obtain ⟨rfl, rfl⟩ := heq
      rename_i s1 r1 d1 r2
      by_cases huv : s1 = u ∧ d1 = v
      · obtain ⟨rfl, rfl⟩ := huv
        cases r1 <;> cases r2 <;> simp [arcRel, Rel.join]
      · simp only [arcRel, List.any_cons]
        have hf : (s1 == u && d1 == v) = false := by
          cases h : (s1 == u && d1 == v); rfl
          simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h huv
        simp [hf]
    · split
      · rfl
      · have eq_swap : ∀ (x y : Arc) (l : List Arc), arcRel (x :: y :: l) u v = arcRel (y :: x :: l) u v := by
          intro x y l; unfold arcRel
          have h1 : (x :: y :: l).any (fun c => c.src == u && c.dst == v && c.rel == .lt) =
                    (y :: x :: l).any (fun c => c.src == u && c.dst == v && c.rel == .lt) := by
            simp only [List.any_cons]; cases (x.src == u && x.dst == v && x.rel == .lt) <;>
              cases (y.src == u && y.dst == v && y.rel == .lt) <;> rfl
          have h2 : (x :: y :: l).any (fun c => c.src == u && c.dst == v) =
                    (y :: x :: l).any (fun c => c.src == u && c.dst == v) := by
            simp only [List.any_cons]; cases (x.src == u && x.dst == v) <;>
              cases (y.src == u && y.dst == v) <;> rfl
          rw [h1, h2]
        rw [eq_swap a b bs]
        exact arcRel_cons_eq b ih

theorem arcRel_norm (as : List Arc) (u v : Nat) :
    arcRel (normArcs as) u v = arcRel as u v := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [normArcs, arcRel_insert]
    exact arcRel_cons_eq a ih

-- Sorted arc lists with identical `arcRel` everywhere are structurally equal!
theorem sorted_ext {l1 l2 : List Arc} (s1 : Sorted l1) (s2 : Sorted l2)
    (heq : ∀ u v, arcRel l1 u v = arcRel l2 u v) : l1 = l2 := by
  induction s1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have h := heq b.src b.dst
      have hb : (arcRel (b :: bs) b.src b.dst).isSome = true :=
        arcRel_isSome.2 ⟨b.rel, .head _⟩
      rw [← h] at hb; simp [arcRel] at hb
  | @cons a as hlt1 _ ih =>
    cases s2 with
    | nil =>
      have h := heq a.src a.dst
      have ha : (arcRel (a :: as) a.src a.dst).isSome = true :=
        arcRel_isSome.2 ⟨a.rel, .head _⟩
      rw [h] at ha; simp [arcRel] at ha
    | @cons b bs hlt2 s2' =>
      have hkey : a.src = b.src ∧ a.dst = b.dst := by
        rcases keyLt_total a b with hab | hk | hba
        · have ha : (arcRel (a :: as) a.src a.dst).isSome = true := arcRel_isSome.2 ⟨a.rel, .head _⟩
          rw [heq] at ha; obtain ⟨r, hm⟩ := arcRel_isSome.1 ha
          rcases List.mem_cons.1 hm with h' | h'
          · exact absurd (h' ▸ hab) keyLt_irrefl
          · exact absurd (keyLt_trans hab (hlt2 _ h')) keyLt_irrefl
        · exact hk
        · have hb : (arcRel (b :: bs) b.src b.dst).isSome = true := arcRel_isSome.2 ⟨b.rel, .head _⟩
          rw [← heq] at hb; obtain ⟨r, hm⟩ := arcRel_isSome.1 hb
          rcases List.mem_cons.1 hm with h' | h'
          · exact absurd (h' ▸ hba) keyLt_irrefl
          · exact absurd (keyLt_trans hba (hlt1 _ h')) keyLt_irrefl
      have hnot_as : ∀ r, ⟨a.src, r, a.dst⟩ ∉ as := fun r hm =>
        keyLt_irrefl (hlt1 ⟨a.src, r, a.dst⟩ hm)
      have hnot_bs : ∀ r, ⟨b.src, r, b.dst⟩ ∉ bs := fun r hm =>
        keyLt_irrefl (hlt2 ⟨b.src, r, b.dst⟩ hm)
      have hrel : a.rel = b.rel := by
        have h := heq a.src a.dst
        have ha_rel : arcRel (a :: as) a.src a.dst = some a.rel := by
          cases hr : a.rel
          · unfold arcRel
            have h1 : (a :: as).any (fun c => c.src == a.src && c.dst == a.dst && c.rel == .lt) = false := by
              rw [Bool.eq_false_iff]; intro hm
              have ⟨c, hc, hrest⟩ := List.any_eq_true.1 hm
              simp only [Bool.and_eq_true, beq_iff_eq] at hrest
              obtain ⟨⟨h1, h2⟩, h3⟩ := hrest
              rcases List.mem_cons.1 hc with rfl | h'
              · exact absurd (hr.symm.trans h3) (by decide)
              · exact hnot_as .lt (by cases c; simp only at h1 h2 h3; subst h1 h2 h3; exact h')
            have h2 : (a :: as).any (fun c => c.src == a.src && c.dst == a.dst) = true :=
              List.any_eq_true.2 ⟨a, .head _, by simp⟩
            simp [h1, h2]
          · exact arcRel_eq_some_lt.2 (by rw [← hr]; exact .head _)
        have hb_rel : arcRel (b :: bs) a.src a.dst = some b.rel := by
          rw [hkey.1, hkey.2]
          cases hr : b.rel
          · unfold arcRel
            have h1 : (b :: bs).any (fun c => c.src == b.src && c.dst == b.dst && c.rel == .lt) = false := by
              rw [Bool.eq_false_iff]; intro hm
              have ⟨c, hc, hrest⟩ := List.any_eq_true.1 hm
              simp only [Bool.and_eq_true, beq_iff_eq] at hrest
              obtain ⟨⟨h1, h2⟩, h3⟩ := hrest
              rcases List.mem_cons.1 hc with rfl | h'
              · exact absurd (hr.symm.trans h3) (by decide)
              · exact hnot_bs .lt (by cases c; simp only at h1 h2 h3; subst h1 h2 h3; exact h')
            have h2 : (b :: bs).any (fun c => c.src == b.src && c.dst == b.dst) = true :=
              List.any_eq_true.2 ⟨b, .head _, by simp⟩
            simp [h1, h2]
          · exact arcRel_eq_some_lt.2 (by rw [← hr]; exact .head _)
        rw [ha_rel, hb_rel] at h; exact Option.some.inj h
      have hab : a = b := by cases a; cases b; simp_all
      subst hab
      congr 1
      apply ih s2'
      intro u v
      by_cases huv : a.src = u ∧ a.dst = v
      · obtain ⟨rfl, rfl⟩ := huv
        have h1 : arcRel as a.src a.dst = none := by
          cases h : arcRel as a.src a.dst; rfl
          obtain ⟨r, hm⟩ := arcRel_isSome.1 (by rw [h]; rfl)
          exact absurd hm (hnot_as r)
        have h2 : arcRel bs a.src a.dst = none := by
          cases h : arcRel bs a.src a.dst; rfl
          obtain ⟨r, hm⟩ := arcRel_isSome.1 (by rw [h]; rfl)
          exact absurd hm (hnot_bs r)
        rw [h1, h2]
      · have h := heq u v
        have hf : (a.src == u && a.dst == v) = false := by
          cases h' : (a.src == u && a.dst == v); rfl
          simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact absurd h' huv
        have hf2 : (a.src == u && a.dst == v && a.rel == .lt) = false := by simp [hf]
        simpa [arcRel, hf, hf2] using h

-- Characterize `arcRel` of `Edge.comp`.
theorem arcRel_comp {e1 e2 e3 : Edge} (hc : Edge.comp e1 e2 = some e3) (u w : Nat) :
    (arcRel e3.arcs u w = some .lt ↔
      ∃ v r1 r2, ⟨u, r1, v⟩ ∈ e1.arcs ∧ ⟨v, r2, w⟩ ∈ e2.arcs ∧ r1.comp r2 = .lt) ∧
    ((arcRel e3.arcs u w).isSome = true ↔
      ∃ v r1 r2, ⟨u, r1, v⟩ ∈ e1.arcs ∧ ⟨v, r2, w⟩ ∈ e2.arcs) := by
  unfold Edge.comp at hc
  split at hc
  · cases hc
    simp only [Edge.norm, arcRel_norm, arcRel_eq_some_lt, arcRel_isSome,
      List.mem_flatMap, List.mem_filterMap]
    constructor
    · constructor
      · rintro ⟨a, ha, b, hb, h⟩
        split at h
        · injection h with h; rename_i hd
          have h1 := congrArg Arc.src h; have h2 := congrArg Arc.rel h; have h3 := congrArg Arc.dst h
          simp only at h1 h2 h3
          exact ⟨b.src, a.rel, b.rel, by cases a; simp_all, by cases b; simp_all, h2⟩
        · cases h
      · rintro ⟨v, r1, r2, ha, hb, hr⟩
        exact ⟨⟨u, r1, v⟩, ha, ⟨v, r2, w⟩, hb, by simp [hr]⟩
    · constructor
      · rintro ⟨r, a, ha, b, hb, h⟩
        split at h
        · cases h; rename_i hd
          exact ⟨b.src, a.rel, b.rel, by cases a; simp_all, by cases b; simp_all⟩
        · cases h
      · rintro ⟨v, r1, r2, ha, hb⟩
        exact ⟨r1.comp r2, ⟨u, r1, v⟩, ha, ⟨v, r2, w⟩, hb, by simp⟩
  · cases hc

-- Associativity of `Edge.comp`!
theorem edge_comp_assoc {e1 e2 e3 e12 e23 : Edge}
    (h12 : Edge.comp e1 e2 = some e12) (h23 : Edge.comp e2 e3 = some e23) :
    Edge.comp e12 e3 = Edge.comp e1 e23 := by
  have hd12 : e1.dst = e2.src ∧ e12.src = e1.src ∧ e12.dst = e2.dst := by
    unfold Edge.comp at h12; split at h12
    · cases h12; rename_i heq; exact ⟨beq_iff_eq.1 heq, rfl, rfl⟩
    · cases h12
  have hd23 : e2.dst = e3.src ∧ e23.src = e2.src ∧ e23.dst = e3.dst := by
    unfold Edge.comp at h23; split at h23
    · cases h23; rename_i heq; exact ⟨beq_iff_eq.1 heq, rfl, rfl⟩
    · cases h23
  obtain ⟨eL, hL⟩ : ∃ eL, Edge.comp e12 e3 = some eL := by
    unfold Edge.comp; simp [hd12.2.2, hd23.1]
  obtain ⟨eR, hR⟩ : ∃ eR, Edge.comp e1 e23 = some eR := by
    unfold Edge.comp; simp [hd12.1, hd23.2.1]
  rw [hL, hR]; congr 1
  have hsL : eL.src = e1.src ∧ eL.dst = e3.dst ∧ Sorted eL.arcs := by
    unfold Edge.comp at hL; split at hL; cases hL; exact ⟨hd12.2.1, rfl, normArcs_sorted _⟩; cases hL
  have hsR : eR.src = e1.src ∧ eR.dst = e3.dst ∧ Sorted eR.arcs := by
    unfold Edge.comp at hR; split at hR; cases hR; exact ⟨rfl, hd23.2.2, normArcs_sorted _⟩; cases hR
  cases eL with | mk _ _ aL =>
  cases eR with | mk _ _ aR =>
  simp only at hsL hsR
  obtain ⟨rfl, rfl, sL⟩ := hsL; obtain ⟨rfl, rfl, sR⟩ := hsR
  congr 1
  apply sorted_ext sL sR
  intro u z
  have hlt : arcRel aL u z = some .lt ↔ arcRel aR u z = some .lt := by
    rw [(arcRel_comp hL u z).1, (arcRel_comp hR u z).1]
    constructor
    · rintro ⟨w, r12, r3, hm12, hm3, hrc⟩
      have h12' := arcRel_comp h12 u w
      cases hr12 : r12
      · obtain ⟨v, r1, r2, hm1, hm2⟩ := h12'.2.1 (arcRel_isSome.2 ⟨r12, hm12⟩)
        subst hr12; cases r3; simp [Rel.comp] at hrc
        have hlt23 : ⟨v, .lt, z⟩ ∈ e23.arcs :=
          arcRel_eq_some_lt.1 ((arcRel_comp h23 v z).1.2 ⟨w, r2, .lt, hm2, hm3, by cases r2 <;> rfl⟩)
        exact ⟨v, r1, .lt, hm1, hlt23, by cases r1 <;> rfl⟩
      · subst hr12
        obtain ⟨v, r1, r2, hm1, hm2, h12lt⟩ := h12'.1.1 (arcRel_eq_some_lt.2 hm12)
        cases r1 <;> cases r2
        · simp [Rel.comp] at h12lt
        · have hlt23 : ⟨v, .lt, z⟩ ∈ e23.arcs :=
            arcRel_eq_some_lt.1 ((arcRel_comp h23 v z).1.2 ⟨w, .lt, r3, hm2, hm3, by cases r3 <;> rfl⟩)
          exact ⟨v, .eq, .lt, hm1, hlt23, rfl⟩
        · obtain ⟨r23, hm23⟩ := arcRel_isSome.1 ((arcRel_comp h23 v z).2.2 ⟨w, .eq, r3, hm2, hm3⟩)
          exact ⟨v, .lt, r23, hm1, hm23, by cases r23 <;> rfl⟩
        · obtain ⟨r23, hm23⟩ := arcRel_isSome.1 ((arcRel_comp h23 v z).2.2 ⟨w, .lt, r3, hm2, hm3⟩)
          exact ⟨v, .lt, r23, hm1, hm23, by cases r23 <;> rfl⟩
    · rintro ⟨v, r1, r23, hm1, hm23, hrc⟩
      have h23' := arcRel_comp h23 v z
      cases hr23 : r23
      · obtain ⟨w, r2, r3, hm2, hm3⟩ := h23'.2.1 (arcRel_isSome.2 ⟨r23, hm23⟩)
        subst hr23; cases r1; simp [Rel.comp] at hrc
        have hlt12 : ⟨u, .lt, w⟩ ∈ e12.arcs :=
          arcRel_eq_some_lt.1 ((arcRel_comp h12 u w).1.2 ⟨v, .lt, r2, hm1, hm2, by cases r2 <;> rfl⟩)
        exact ⟨w, .lt, r3, hlt12, hm3, by cases r3 <;> rfl⟩
      · subst hr23
        obtain ⟨w, r2, r3, hm2, hm3, h23lt⟩ := h23'.1.1 (arcRel_eq_some_lt.2 hm23)
        cases r2 <;> cases r3
        · simp [Rel.comp] at h23lt
        · obtain ⟨r12, hm12⟩ := arcRel_isSome.1 ((arcRel_comp h12 u w).2.2 ⟨v, r1, .eq, hm1, hm2⟩)
          exact ⟨w, r12, .lt, hm12, hm3, by cases r12 <;> rfl⟩
        · have hlt12 : ⟨u, .lt, w⟩ ∈ e12.arcs :=
            arcRel_eq_some_lt.1 ((arcRel_comp h12 u w).1.2 ⟨v, r1, .lt, hm1, hm2, by cases r1 <;> rfl⟩)
          exact ⟨w, .lt, .eq, hlt12, hm3, rfl⟩
        · obtain ⟨r12, hm12⟩ := arcRel_isSome.1 ((arcRel_comp h12 u w).2.2 ⟨v, r1, .lt, hm1, hm2⟩)
          exact ⟨w, r12, .lt, hm12, hm3, by cases r12 <;> rfl⟩
  have hsome : (arcRel aL u z).isSome = true ↔ (arcRel aR u z).isSome = true := by
    rw [(arcRel_comp hL u z).2, (arcRel_comp hR u z).2]
    constructor
    · rintro ⟨w, r12, r3, hm12, hm3⟩
      obtain ⟨v, r1, r2, hm1, hm2⟩ := (arcRel_comp h12 u w).2.1 (arcRel_isSome.2 ⟨r12, hm12⟩)
      obtain ⟨r23, hm23⟩ := arcRel_isSome.1 ((arcRel_comp h23 v z).2.2 ⟨w, r2, r3, hm2, hm3⟩)
      exact ⟨v, r1, r23, hm1, hm23⟩
    · rintro ⟨v, r1, r23, hm1, hm23⟩
      obtain ⟨w, r2, r3, hm2, hm3⟩ := (arcRel_comp h23 v z).2.1 (arcRel_isSome.2 ⟨r23, hm23⟩)
      obtain ⟨r12, hm12⟩ := arcRel_isSome.1 ((arcRel_comp h12 u w).2.2 ⟨v, r1, r2, hm1, hm2⟩)
      exact ⟨w, r12, r3, hm12, hm3⟩
  cases h1 : arcRel aL u z <;> cases h2 : arcRel aR u z
  · rfl
  · rename_i r; have := hsome.2 (by simp [h2]); simp [h1] at this
  · rename_i r; have := hsome.1 (by simp [h1]); simp [h2] at this
  · rename_i r1 r2
    cases r1 <;> cases r2
    · rfl
    · have := hlt.2 h2; rw [h1] at this; cases this
    · have := hlt.1 h1; rw [h2] at this; cases this
    · rfl

-- ============================================================================
-- Edge.holds preservation under norm, composition, and ArgRefinesEq
-- ============================================================================

theorem insertArc_holds {a : Arc} {bs : List Arc} {xs ys : List (Option Nat)}
    (ha : Arc.holds a xs ys) (hbs : ∀ b ∈ bs, Arc.holds b xs ys) :
    ∀ c ∈ insertArc a bs, Arc.holds c xs ys := by
  induction bs with
  | nil => intro c hc; simp [insertArc] at hc; exact hc ▸ ha
  | cons b bs ih =>
    intro c hc; unfold insertArc at hc
    split at hc
    · rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨sa, sb, hxa, hya, hlta, heqa⟩ := ha
        obtain ⟨sa', sb', hxb, hyb, hltb, heqb⟩ := hbs b (.head _)
        rw [← heq.1] at hxb; rw [← heq.2] at hyb
        have hsa : sa' = sa := Option.some.inj (Option.some.inj (hxb.symm.trans hxa))
        have hsb : sb' = sb := Option.some.inj (Option.some.inj (hyb.symm.trans hya))
        rw [hsa, hsb] at hltb heqb
        refine ⟨sa, sb, hxa, hya, ?_, ?_⟩
        · intro h; cases ra : a.rel <;> cases rb : b.rel <;> simp_all [Rel.join]
        · intro h; cases ra : a.rel <;> cases rb : b.rel <;> simp_all [Rel.join]
      · exact hbs c (.tail _ hc)
    · split at hc
      · rcases List.mem_cons.1 hc with rfl | hc; exact ha; exact hbs c hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact hbs c (.head _)
        · exact ih (fun d hd => hbs d (.tail _ hd)) c hc

theorem normArcs_holds {as : List Arc} {xs ys : List (Option Nat)}
    (h : ∀ a ∈ as, Arc.holds a xs ys) : ∀ a ∈ normArcs as, Arc.holds a xs ys := by
  induction as with
  | nil => exact fun _ hc => nomatch hc
  | cons a as ih => exact insertArc_holds (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem edge_holds_norm {e : Edge} {xs ys : List (Option Nat)} (h : Edge.holds e xs ys) :
    Edge.holds e.norm xs ys :=
  normArcs_holds h

theorem edge_holds_comp {e1 e2 e3 : Edge} {xs ys zs : List (Option Nat)}
    (h1 : Edge.holds e1 xs ys) (h2 : Edge.holds e2 ys zs) (hc : Edge.comp e1 e2 = some e3) :
    Edge.holds e3 xs zs := by
  unfold Edge.comp at hc; split at hc
  · cases hc; apply normArcs_holds
    intro c hm
    simp only [List.mem_flatMap, List.mem_filterMap] at hm
    obtain ⟨a, ha, b, hb, h⟩ := hm
    split at h
    · cases h; rename_i hd
      obtain ⟨sa, sb, hxa, hya, hlta, heqa⟩ := h1 a ha
      obtain ⟨sb', sc, hyb, hzc, hltb, heqb⟩ := h2 b hb
      rw [← beq_iff_eq.1 hd] at hyb
      have : sb' = sb := Option.some.inj (Option.some.inj (hyb.symm.trans hya))
      subst this
      refine ⟨sa, sc, hxa, hzc, ?_, ?_⟩
      · intro hr; cases ra : a.rel <;> cases rb : b.rel <;> simp_all [Rel.comp] <;> omega
      · intro hr; cases ra : a.rel <;> cases rb : b.rel <;> simp_all [Rel.comp] <;> omega
    · cases h
  · cases hc

theorem edge_holds_refines {e : Edge} {xs ys ys' : List (Option Nat)}
    (h : Edge.holds e xs ys) (hr : ArgRefinesEq ys' ys) : Edge.holds e xs ys' := fun a ha =>
  let ⟨sa, sb, hxa, hya, hlt, heq⟩ := h a ha
  ⟨sa, sb, hxa, hr.2 a.dst sb hya, hlt, heq⟩

-- ============================================================================
-- Well-foundedness of ArgRefines and SctLt (via Infinite Ramsey!)
-- ============================================================================

def countNone : List (Option Nat) → Nat
  | [] => 0
  | none :: xs => 1 + countNone xs
  | some _ :: xs => countNone xs

theorem countNone_lt_of_refines {ys xs : List (Option Nat)} (h : ArgRefines ys xs) :
    countNone ys < countNone xs := by
  obtain ⟨hlen, hkeep, ⟨i, s, hxn, hys⟩⟩ := h
  suffices ∀ (xs ys : List (Option Nat)), ys.length = xs.length →
      (∀ i s, xs[i]? = some (some s) → ys[i]? = some (some s)) →
      countNone ys ≤ countNone xs ∧
      ((∃ i s, xs[i]? = some none ∧ ys[i]? = some (some s)) → countNone ys < countNone xs) by
    exact (this xs ys hlen hkeep).2 ⟨i, s, hxn, hys⟩
  intro xs; induction xs with
  | nil =>
    intro ys hlen _
    cases ys; exact ⟨Nat.le_refl _, fun ⟨_, _, h, _⟩ => nomatch h⟩; simp at hlen
  | cons x xs ih =>
    intro ys hlen hkeep
    cases ys; simp at hlen
    rename_i y ys
    have htl := ih ys (by simpa using hlen) (fun j s hj => by simpa using hkeep (j + 1) s (by simpa using hj))
    cases x with
    | none =>
      cases y with
      | none =>
        refine ⟨by simp [countNone]; omega, fun ⟨k, s, h1, h2⟩ => ?_⟩
        cases k; simp at h2
        simp only [countNone]; have := htl.2 ⟨_, s, by simpa using h1, by simpa using h2⟩; omega
      | some v =>
        refine ⟨by simp [countNone]; omega, fun _ => by simp [countNone]; omega⟩
    | some u =>
      have hy : y = some u := Option.some.inj (hkeep 0 u rfl)
      subst hy
      refine ⟨by simp [countNone]; omega, fun ⟨k, s, h1, h2⟩ => ?_⟩
      cases k; simp at h1
      simp only [countNone]; have := htl.2 ⟨_, s, by simpa using h1, by simpa using h2⟩; omega

theorem argRefines_wf : WellFounded ArgRefines :=
  Subrelation.wf (fun h => countNone_lt_of_refines h) (InvImage.wf countNone Nat.lt_wfRel.wf)

-- Classical helper: non-well-founded relation yields an infinite descending sequence.
private theorem wf_of_no_inf_chain {α : Type} {r : α → α → Prop}
    (h : ¬ ∃ seq : Nat → α, ∀ n, r (seq (n + 1)) (seq n)) : WellFounded r := by
  refine ⟨fun x => Classical.byContradiction fun hna => h ?_⟩
  have step : ∀ y, ¬ Acc r y → ∃ z, r z y ∧ ¬ Acc r z := fun y hny =>
    Classical.byContradiction fun hno => hny ⟨y, fun z hzy =>
      Classical.byContradiction fun hnz => hno ⟨z, hzy, hnz⟩⟩
  let next : { y : α // ¬ Acc r y } → { y : α // ¬ Acc r y } := fun ⟨y, hy⟩ =>
    ⟨Classical.choose (step y hy), (Classical.choose_spec (step y hy)).2⟩
  let seq : Nat → { y : α // ¬ Acc r y } := Nat.rec ⟨x, hna⟩ (fun _ cur => next cur)
  exact ⟨fun n => (seq n).1, fun n => (Classical.choose_spec (step (seq n).1 (seq n).2)).1⟩

-- Extract infinitely many SctStep transitions from an infinite SctLt descending chain.
private theorem extract_sct_steps {base : List Edge} {seq : Nat → CallNode}
    (hseq : ∀ n, SctLt base (seq (n + 1)) (seq n)) :
    ∀ n, ∃ m, n ≤ m ∧ (seq m).1 = (seq n).1 ∧ ArgRefinesEq (seq m).2 (seq n).2 ∧
      ∃ e ∈ base, e.src = (seq m).1 ∧ e.dst = (seq (m + 1)).1 ∧ Edge.holds e (seq m).2 (seq (m + 1)).2 := by
  intro n
  have aux : ∀ k m, countNone (seq m).2 = k → (seq m).1 = (seq n).1 → ArgRefinesEq (seq m).2 (seq n).2 →
      n ≤ m → ∃ p, n ≤ p ∧ (seq p).1 = (seq n).1 ∧ ArgRefinesEq (seq p).2 (seq n).2 ∧
        ∃ e ∈ base, e.src = (seq p).1 ∧ e.dst = (seq (p + 1)).1 ∧ Edge.holds e (seq p).2 (seq (p + 1)).2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m hk hid href hnm
      rcases hseq m with ⟨h1, hr⟩ | ⟨e, he, hs, hd, hh⟩
      · have hlt : countNone (seq (m + 1)).2 < k := hk ▸ countNone_lt_of_refines hr
        refine ih _ hlt (m + 1) rfl (h1.trans hid) ?_ (by omega)
        exact ⟨hr.1.trans href.1, fun i s hi => hr.2.1 i s (href.2 i s hi)⟩
      · exact ⟨m, hnm, hid, href, e, he, hs, hd, hh⟩
  exact aux (countNone (seq n).2) n rfl rfl ⟨rfl, fun _ _ h => h⟩ (Nat.le_refl _)

-- Main Ramsey theorem for Size-Change Termination:
-- If `cl` is closed under `Edge.comp`, contains `base`, and every idempotent in `cl` has a strict self-loop,
-- then `SctLt base` is well-founded!
theorem sctLt_wf {base cl : List Edge}
    (hcl : isClosed base cl = true) (hsafe : allIdemSafe cl = true) :
    WellFounded (SctLt base) := by
  simp only [isClosed, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcl
  obtain ⟨hbase_sub, hcomp_closed⟩ := hcl
  simp only [allIdemSafe, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsafe
  apply wf_of_no_inf_chain
  rintro ⟨seq, hseq⟩
  -- Build an infinite chain of actual Edge transitions (skipping ArgRefines steps).
  have hstep := extract_sct_steps hseq
  let jump : Nat → Nat := fun n => Classical.choose (hstep n)
  let idx : Nat → Nat := Nat.rec 0 (fun _ cur => jump cur + 1)
  have hjump_spec (n : Nat) :
      n ≤ jump n ∧ (seq (jump n)).1 = (seq n).1 ∧ ArgRefinesEq (seq (jump n)).2 (seq n).2 ∧
      ∃ e ∈ base, e.src = (seq (jump n)).1 ∧ e.dst = (seq (jump n + 1)).1 ∧
        Edge.holds e (seq (jump n)).2 (seq (jump n + 1)).2 :=
    Classical.choose_spec (hstep n)
  -- Define the node sequence `V k := seq (jump (idx k))` and connecting edges `E k ∈ cl` from `V k` to `V (k+1)`.
  let V : Nat → CallNode := fun k => seq (jump (idx k))
  have hE : ∀ k, ∃ e ∈ cl, e.src = (V k).1 ∧ e.dst = (V (k + 1)).1 ∧ Edge.holds e (V k).2 (V (k + 1)).2 := by
    intro k
    obtain ⟨_, _, _, e, he, hs, hd, hh⟩ := hjump_spec (idx k)
    obtain ⟨_, hid2, href2, _⟩ := hjump_spec (idx (k + 1))
    have hidx : idx (k + 1) = jump (idx k) + 1 := rfl
    refine ⟨e, hbase_sub e he, hs, ?_, ?_⟩
    · exact hd.trans (hidx ▸ hid2.symm)
    · exact edge_holds_refines hh (by simpa [V, hidx] using href2)
  let E : Nat → Edge := fun k => Classical.choose (hE k)
  have hE_spec (k : Nat) : E k ∈ cl ∧ (E k).src = (V k).1 ∧ (E k).dst = (V (k + 1)).1 ∧
      Edge.holds (E k) (V k).2 (V (k + 1)).2 :=
    Classical.choose_spec (hE k)
  -- Compose edges along any interval [i, j) for i < j:
  -- `compSeg i d` composes `E i ; E (i+1) ; ... ; E (i+d)`.
  let compSeg : Nat → Nat → Edge := fun i d =>
    Nat.rec (E i) (fun k acc => (Edge.comp acc (E (i + k + 1))).getD acc) d
  have hcompSeg : ∀ i d,
      compSeg i d ∈ cl ∧ (compSeg i d).src = (V i).1 ∧ (compSeg i d).dst = (V (i + d + 1)).1 ∧
      Edge.holds (compSeg i d) (V i).2 (V (i + d + 1)).2 := by
    intro i d
    induction d with
    | zero => exact hE_spec i
    | succ d ih =>
      obtain ⟨hcl_ih, hsrc_ih, hdst_ih, hhold_ih⟩ := ih
      obtain ⟨hcl_next, hsrc_next, hdst_next, hhold_next⟩ := hE_spec (i + d + 1)
      have hmatch : (compSeg i d).dst = (E (i + d + 1)).src := hdst_ih.trans hsrc_next.symm
      obtain ⟨e3, he3⟩ : ∃ e3, Edge.comp (compSeg i d) (E (i + d + 1)) = some e3 := by
        unfold Edge.comp; simp [hmatch]
      have hstep_eq : compSeg i (d + 1) = e3 := by
        show (Edge.comp (compSeg i d) (E (i + d + 1))).getD _ = e3
        rw [he3]; rfl
      rw [hstep_eq]
      have hmem3 : e3 ∈ cl := by
        have := hcomp_closed (compSeg i d) hcl_ih (E (i + d + 1)) hcl_next
        rw [he3] at this; exact List.contains_iff_mem.1 this
      have hsd3 : e3.src = (compSeg i d).src ∧ e3.dst = (E (i + d + 1)).dst := by
        unfold Edge.comp at he3; split at he3; cases he3; exact ⟨rfl, rfl⟩; cases he3
      refine ⟨hmem3, hsd3.1.trans hsrc_ih, ?_, ?_⟩
      · simpa [Nat.add_assoc] using hsd3.2.trans hdst_next
      · simpa [Nat.add_assoc] using edge_holds_comp hhold_ih hhold_next he3
  -- Composition splits cleanly across any midpoint: `compSeg i (d1 + 1 + d2) = compSeg i d1 ; compSeg (i + d1 + 1) d2`.
  have hcompSeg_split : ∀ i d1 d2,
      Edge.comp (compSeg i d1) (compSeg (i + d1 + 1) d2) = some (compSeg i (d1 + 1 + d2)) := by
    intro i d1 d2
    induction d2 with
    | zero =>
      have hmatch : (compSeg i d1).dst = (E (i + d1 + 1)).src :=
        (hcompSeg i d1).2.2.1.trans (hE_spec (i + d1 + 1)).2.1.symm
      obtain ⟨e3, he3⟩ : ∃ e3, Edge.comp (compSeg i d1) (E (i + d1 + 1)) = some e3 := by
        unfold Edge.comp; simp [hmatch]
      have hstep : compSeg i (d1 + 1) = e3 := by
        show (Edge.comp (compSeg i d1) (E (i + d1 + 1))).getD _ = e3
        rw [he3]; rfl
      rw [hstep]; exact he3
    | succ d2 ih =>
      -- e1 = compSeg i d1, e2 = compSeg (i + d1 + 1) d2, e3 = E (i + d1 + 1 + d2 + 1)
      have hmatch23 : (compSeg (i + d1 + 1) d2).dst = (E (i + d1 + 1 + d2 + 1)).src :=
        (hcompSeg (i + d1 + 1) d2).2.2.1.trans (hE_spec (i + d1 + 1 + d2 + 1)).2.1.symm
      obtain ⟨e23, he23⟩ : ∃ e23, Edge.comp (compSeg (i + d1 + 1) d2) (E (i + d1 + 1 + d2 + 1)) = some e23 := by
        unfold Edge.comp; simp [hmatch23]
      have h23_eq : compSeg (i + d1 + 1) (d2 + 1) = e23 := by
        show (Edge.comp (compSeg (i + d1 + 1) d2) (E (i + d1 + 1 + d2 + 1))).getD _ = e23
        rw [he23]; rfl
      have hmatchL : (compSeg i (d1 + 1 + d2)).dst = (E (i + (d1 + 1 + d2) + 1)).src :=
        (hcompSeg i (d1 + 1 + d2)).2.2.1.trans (hE_spec (i + (d1 + 1 + d2) + 1)).2.1.symm
      obtain ⟨eL, heL⟩ : ∃ eL, Edge.comp (compSeg i (d1 + 1 + d2)) (E (i + (d1 + 1 + d2) + 1)) = some eL := by
        unfold Edge.comp; simp [hmatchL]
      have hL_eq : compSeg i (d1 + 1 + (d2 + 1)) = eL := by
        show (Edge.comp (compSeg i (d1 + 1 + d2)) (E (i + (d1 + 1 + d2) + 1))).getD _ = eL
        rw [heL]; rfl
      have hidx_eq : i + d1 + 1 + d2 + 1 = i + (d1 + 1 + d2) + 1 := by omega
      have he23' : Edge.comp (compSeg (i + d1 + 1) d2) (E (i + (d1 + 1 + d2) + 1)) = some e23 :=
        hidx_eq ▸ he23
      rw [h23_eq, hL_eq, ← edge_comp_assoc ih he23']
      exact heL
  -- Color pairs (i < j) by `compSeg i (j - i - 1) ∈ cl` and apply Infinite Ramsey!
  let color : Nat → Nat → Edge := fun i j => compSeg i (j - i - 1)
  have hcolor : ∀ i j, i < j → color i j ∈ cl := fun i j _ => (hcompSeg i (j - i - 1)).1
  obtain ⟨G, f, hG_cl, hf_inc, hf_mono⟩ := Ramsey.infinite_ramsey cl color hcolor
  have hf_lt : ∀ {a b}, a < b → f a < f b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : a = b
      · exact h ▸ hf_inc b
      · exact Nat.lt_trans (ih (by omega)) (hf_inc b)
  -- Show G is idempotent: G ; G = color (f 0) (f 1) ; color (f 1) (f 2) = color (f 0) (f 2) = G!
  have h01 : f 0 < f 1 := hf_lt (by omega)
  have h12 : f 1 < f 2 := hf_lt (by omega)
  have h02 : f 0 < f 2 := hf_lt (by omega)
  have hG01 : compSeg (f 0) (f 1 - f 0 - 1) = G := hf_mono 0 1 (by omega)
  have hG12 : compSeg (f 1) (f 2 - f 1 - 1) = G := hf_mono 1 2 (by omega)
  have hG02 : compSeg (f 0) (f 2 - f 0 - 1) = G := hf_mono 0 2 (by omega)
  have hsplit := hcompSeg_split (f 0) (f 1 - f 0 - 1) (f 2 - f 1 - 1)
  have h1 : f 0 + (f 1 - f 0 - 1) + 1 = f 1 := by omega
  have h2 : (f 1 - f 0 - 1) + 1 + (f 2 - f 1 - 1) = f 2 - f 0 - 1 := by omega
  rw [h1, h2, hG01, hG12, hG02] at hsplit
  have hG_src_dst : G.src = G.dst := by
    have hs := (hcompSeg (f 0) (f 1 - f 0 - 1)).2.2.1
    have ht := (hcompSeg (f 1) (f 2 - f 1 - 1)).2.1
    rw [hG01, h1] at hs; rw [hG12] at ht; exact ht.trans hs.symm
  have hG_idem : G.isIdem = true := by
    simp [Edge.isIdem, hG_src_dst, hsplit]
  -- By `allIdemSafe`, G has a strict self-loop `(c, .lt, c) ∈ G.arcs`!
  have hG_loop : G.hasStrictLoop = true := by
    rcases hsafe G hG_cl with h | h
    · exact absurd hG_idem (by simp [h])
    · exact h
  simp only [Edge.hasStrictLoop, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hG_loop
  obtain ⟨⟨c, r, d⟩, hmem_arc, hcd, hr⟩ := hG_loop
  simp only at hcd hr; subst hcd hr
  -- Every step `k -> k+1` gives a strictly smaller `Nat` at column `c`!
  have hdec : ∀ k, ∃ s1 s2, (V (f k)).2[c]? = some (some s1) ∧
      (V (f (k + 1))).2[c]? = some (some s2) ∧ s2 < s1 := by
    intro k
    have hk_lt : f k < f (k + 1) := hf_inc k
    have hGk : compSeg (f k) (f (k + 1) - f k - 1) = G := hf_mono k (k + 1) (Nat.lt_succ_self k)
    have hhold := (hcompSeg (f k) (f (k + 1) - f k - 1)).2.2.2
    have hfk : f k + (f (k + 1) - f k - 1) + 1 = f (k + 1) := by omega
    rw [hGk, hfk] at hhold
    obtain ⟨s1, s2, hs1, hs2, hlt, _⟩ := hhold ⟨c, .lt, c⟩ hmem_arc
    exact ⟨s1, s2, hs1, hs2, hlt rfl⟩
  let s : Nat → Nat := fun k => Classical.choose (hdec k)
  have hs_val (k : Nat) : (V (f k)).2[c]? = some (some (s k)) :=
    (Classical.choose_spec (hdec k)).choose_spec.1
  have hs_lt (k : Nat) : s (k + 1) < s k := by
    obtain ⟨s2, _, hs2, hlt⟩ := Classical.choose_spec (hdec k)
    have heq : s2 = s (k + 1) := Option.some.inj (Option.some.inj (hs2.symm.trans (hs_val (k + 1))))
    exact heq ▸ hlt
  -- Contradiction with well-foundedness of `Nat`!
  have hno : ∀ n k, s k ≠ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih => intro k hk; exact ih (s (k + 1)) (hk ▸ hs_lt k) (k + 1) rfl
  exact hno (s 0) 0 rfl

theorem sctLabel_wf {base cl : List Edge}
    (hcl : isClosed base cl = true) (hsafe : allIdemSafe cl = true) :
    WellFounded (SctLabel.lt base) := by
  have hw := sctLt_wf hcl hsafe
  refine ⟨fun x => ?_⟩
  cases x with
  | none => exact ⟨none, fun y hy => by cases y <;> cases hy⟩
  | some c =>
    induction hw.apply c with
    | intro c _ ih =>
      refine ⟨some c, fun y hy => ?_⟩
      cases y with
      | none => exact ⟨none, fun z hz => by cases z <;> cases hz⟩
      | some c' => exact ih c' hy

end SCT
