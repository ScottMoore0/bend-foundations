-- Infinite Ramsey's Theorem for pairs with finitely many colors (zero Mathlib).
-- Used to prove well-foundedness of Size-Change Termination call graphs.

namespace Ramsey

-- Infinite pigeonhole principle over a finite list of colors.
theorem inf_pigeonhole {α : Type} :
    ∀ (L : List α) (g : Nat → α), (∀ n, g n ∈ L) →
    ∃ a ∈ L, ∀ N, ∃ n, N ≤ n ∧ g n = a
  | [], g, hg => nomatch hg 0
  | a :: L, g, hg => by
    by_cases h : ∀ N, ∃ n, N ≤ n ∧ g n = a
    · exact ⟨a, .head _, h⟩
    · simp only [Classical.not_forall, not_exists, not_and] at h
      obtain ⟨N0, hN0⟩ := h
      have hg' : ∀ k, g (N0 + k) ∈ L := fun k =>
        (List.mem_cons.1 (hg (N0 + k))).resolve_left (hN0 (N0 + k) (Nat.le_add_right N0 k))
      obtain ⟨b, hb, hinf⟩ := inf_pigeonhole L (fun k => g (N0 + k)) hg'
      exact ⟨b, .tail _ hb, fun N => let ⟨k, hk, heq⟩ := hinf N; ⟨N0 + k, by omega, heq⟩⟩

-- An infinite set of natural numbers is represented by a strictly increasing enumeration
-- or equivalently an unbounded predicate `∀ N, ∃ n, N ≤ n ∧ S n`.
private def InfSet := { S : Nat → Prop // ∀ N, ∃ n, N ≤ n ∧ S n }

private noncomputable def InfSet.pick (S : InfSet) (N : Nat) : Nat :=
  Classical.choose (S.2 N)

private theorem InfSet.pick_ge (S : InfSet) (N : Nat) : N ≤ S.pick N :=
  (Classical.choose_spec (S.2 N)).1

private theorem InfSet.pick_mem (S : InfSet) (N : Nat) : S.1 (S.pick N) :=
  (Classical.choose_spec (S.2 N)).2

-- One Ramsey refinement step: pick x ∈ S with x ≥ bound, get color `col` and infinite S' ⊆ S
-- of elements strictly larger than x all colored `col` with x.
private noncomputable def step {α : Type} (colors : List α)
    (c : Nat → Nat → α) (hc : ∀ i j, i < j → c i j ∈ colors)
    (S : InfSet) : Nat × α × InfSet :=
  let x := S.pick 0
  have hmem : ∀ k, c x (S.pick (x + 1 + k)) ∈ colors := fun k =>
    hc x (S.pick (x + 1 + k)) (by have := S.pick_ge (x + 1 + k); omega)
  let h := inf_pigeonhole colors (fun k => c x (S.pick (x + 1 + k))) hmem
  let col := Classical.choose h
  have hspec := Classical.choose_spec h
  let S' : InfSet := ⟨fun y => S.1 y ∧ x < y ∧ c x y = col, fun N => by
    obtain ⟨k, hk, heq⟩ := hspec.2 N
    refine ⟨S.pick (x + 1 + k), ?_, S.pick_mem _, ?_, heq⟩ <;> (have := S.pick_ge (x + 1 + k); omega)⟩
  (x, col, S')

private theorem step_S_prop {α : Type} {colors : List α} {c : Nat → Nat → α}
    {hc : ∀ i j, i < j → c i j ∈ colors} {S : InfSet} {y : Nat}
    (hy : (step colors c hc S).2.2.1 y) :
    S.1 y ∧ (step colors c hc S).1 < y ∧ c (step colors c hc S).1 y = (step colors c hc S).2.1 :=
  hy

-- Iterate the Ramsey refinement step to obtain a monochromatic-from-left chain.
private noncomputable def chain {α : Type} (colors : List α)
    (c : Nat → Nat → α) (hc : ∀ i j, i < j → c i j ∈ colors) : Nat → Nat × α × InfSet
  | 0     => step colors c hc ⟨fun _ => True, fun N => ⟨N, Nat.le_refl _, trivial⟩⟩
  | n + 1 => step colors c hc (chain colors c hc n).2.2

private theorem chain_S_mono {α : Type} {colors : List α} {c : Nat → Nat → α}
    {hc : ∀ i j, i < j → c i j ∈ colors} :
    ∀ {i j y}, i < j → (chain colors c hc j).2.2.1 y →
      (chain colors c hc i).2.2.1 y := by
  intro i j y hij hy
  induction j with
  | zero => omega
  | succ j ih =>
    have hy1 : (chain colors c hc j).2.2.1 y := (step_S_prop hy).1
    by_cases h : i = j
    · exact h ▸ hy1
    · exact ih (by omega) hy1

private theorem chain_x_mem {α : Type} {colors : List α} {c : Nat → Nat → α}
    {hc : ∀ i j, i < j → c i j ∈ colors} (n : Nat) :
    (chain colors c hc n).2.2.1 (chain colors c hc (n + 1)).1 :=
  (chain colors c hc n).2.2.pick_mem 0

private theorem chain_prop {α : Type} {colors : List α} {c : Nat → Nat → α}
    {hc : ∀ i j, i < j → c i j ∈ colors} {i j : Nat} (hij : i < j) :
    (chain colors c hc i).1 < (chain colors c hc j).1 ∧
    c (chain colors c hc i).1 (chain colors c hc j).1 = (chain colors c hc i).2.1 := by
  have hmem : (chain colors c hc i).2.2.1 (chain colors c hc j).1 := by
    cases j with
    | zero => omega
    | succ j =>
      by_cases h : i = j
      · exact h ▸ chain_x_mem i
      · exact chain_S_mono (by omega) (chain_x_mem j)
  cases i with
  | zero => exact (step_S_prop hmem).2
  | succ i => exact (step_S_prop hmem).2

private theorem chain_col_mem {α : Type} {colors : List α} {c : Nat → Nat → α}
    {hc : ∀ i j, i < j → c i j ∈ colors} (i : Nat) :
    (chain colors c hc i).2.1 ∈ colors := by
  have h := chain_prop (hc := hc) (Nat.lt_succ_self i)
  exact h.2 ▸ hc _ _ h.1

-- Extract a strictly increasing sequence from an unbounded predicate.
private noncomputable def incSeq (P : Nat → Prop) (hP : ∀ N, ∃ n, N ≤ n ∧ P n) : Nat → Nat
  | 0     => Classical.choose (hP 0)
  | n + 1 => Classical.choose (hP (incSeq P hP n + 1))

private theorem incSeq_lt (P : Nat → Prop) (hP : ∀ N, ∃ n, N ≤ n ∧ P n) (n : Nat) :
    incSeq P hP n < incSeq P hP (n + 1) := by
  show incSeq P hP n < Classical.choose (hP (incSeq P hP n + 1))
  have := (Classical.choose_spec (hP (incSeq P hP n + 1))).1
  omega

private theorem incSeq_mono (P : Nat → Prop) (hP : ∀ N, ∃ n, N ≤ n ∧ P n)
    {i j : Nat} (hij : i < j) : incSeq P hP i < incSeq P hP j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := incSeq_lt P hP j
    by_cases h : i = j
    · exact h ▸ hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

private theorem incSeq_mem (P : Nat → Prop) (hP : ∀ N, ∃ n, N ≤ n ∧ P n) (n : Nat) :
    P (incSeq P hP n) := by
  cases n
  · exact (Classical.choose_spec (hP 0)).2
  · exact (Classical.choose_spec (hP (incSeq P hP _ + 1))).2

/-- Infinite Ramsey's Theorem for pairs with finitely many colors. -/
theorem infinite_ramsey {α : Type} (colors : List α)
    (c : Nat → Nat → α) (hc : ∀ i j, i < j → c i j ∈ colors) :
    ∃ (col : α) (f : Nat → Nat), col ∈ colors ∧
      (∀ n, f n < f (n + 1)) ∧ (∀ i j, i < j → c (f i) (f j) = col) := by
  obtain ⟨col, hcol, hinf⟩ := inf_pigeonhole colors
    (fun i => (chain colors c hc i).2.1) (chain_col_mem (hc := hc))
  let k := incSeq (fun i => (chain colors c hc i).2.1 = col) hinf
  refine ⟨col, fun n => (chain colors c hc (k n)).1, hcol, ?_, ?_⟩
  · intro n
    exact (chain_prop (hc := hc) (incSeq_lt _ hinf n)).1
  · intro i j hij
    have hk := incSeq_mono _ hinf hij
    have hcp := chain_prop (hc := hc) hk
    exact hcp.2.trans (incSeq_mem _ hinf i)

end Ramsey
