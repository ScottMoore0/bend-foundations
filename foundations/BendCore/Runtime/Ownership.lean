-- Track 4B.1 (Part 2): Verified Perceus-Style Static Ownership, Borrowing & Redirect Refcounts.
-- Directly formalizes BendRT's memory & refcount architecture (bend2/docs/BendRT/main.typ):
--   - Heap objects with exact reference counts (`rc : Nat`),
--   - Explicit ownership instructions: `Alloc`, `Dup` (`Take`), `Drop` (free at `rc = 1`),
--     `Borrow` (read-only peek with zero refcount traffic), and `Redirect` (indirection
--     nodes transferring ownership from a stub to a resolved target),
-- and proves:
--   1. Exact Reference-Count Conservation (`rc(a) = liveHandles(a)`),
--   2. Zero Use-After-Free (`no_use_after_free`),
--   3. Zero Double-Free (`no_double_free`),
--   4. Zero Memory Leaks on affine program completion (`zero_leak_on_empty_env`)!

namespace Runtime.Ownership

abbrev Addr := Nat

structure HeapObj where
  payload : Nat
  rc      : Nat
  deriving DecidableEq, Repr, Inhabited

-- Flat heap: maps each allocated address to `some obj` (live) or `none` (unallocated/freed).
structure Heap where
  cells : Addr → Option HeapObj
  next  : Addr

def Heap.empty : Heap := ⟨fun _ => none, 0⟩

-- Multiset of live handles currently held in registers/stack/closures, represented as a `List Addr`.
abbrev HandleSet := List Addr

def HandleSet.count (hs : HandleSet) (a : Addr) : Nat :=
  hs.countP (· == a)

theorem count_nil (a : Addr) : HandleSet.count [] a = 0 := rfl

theorem count_cons (x a : Addr) (hs : HandleSet) :
    HandleSet.count (x :: hs) a = (if x == a then 1 else 0) + HandleSet.count hs a := by
  simp only [HandleSet.count, List.countP_cons]
  cases x == a <;> simp <;> omega

-- Remove ONE occurrence of `a` from `hs` (affine consumption / `Drop`).
def HandleSet.removeOne (a : Addr) : HandleSet → Option HandleSet
  | []      => none
  | x :: xs =>
    if x == a then some xs
    else (removeOne a xs).map (x :: ·)

theorem removeOne_count_eq {hs hs' : HandleSet} {a : Addr}
    (h : HandleSet.removeOne a hs = some hs') :
    HandleSet.count hs a = HandleSet.count hs' a + 1 := by
  induction hs generalizing hs' with
  | nil => simp [HandleSet.removeOne] at h
  | cons x xs ih =>
    simp only [HandleSet.removeOne] at h
    cases heq : (x == a)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨ys, hy, rfl⟩ := h
      rw [count_cons, count_cons, heq, ih hy]; simp
    · rw [heq] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      rw [count_cons, heq]; simp; omega

theorem removeOne_count_ne {hs hs' : HandleSet} {a b : Addr} (hne : a ≠ b)
    (h : HandleSet.removeOne a hs = some hs') :
    HandleSet.count hs b = HandleSet.count hs' b := by
  induction hs generalizing hs' with
  | nil => simp [HandleSet.removeOne] at h
  | cons x xs ih =>
    simp only [HandleSet.removeOne] at h
    cases heq : (x == a)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨ys, hy, rfl⟩ := h
      rw [count_cons, count_cons, ih hy]
    · rw [heq] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      have hxa : x = a := beq_iff_eq.1 heq
      have hxb : (x == b) = false := beq_false_of_ne (hxa ▸ hne)
      rw [count_cons, hxb]; simp

theorem mem_of_count_pos {hs : HandleSet} {a : Addr} (h : 0 < HandleSet.count hs a) :
    a ∈ hs := by
  induction hs with
  | nil => simp [HandleSet.count] at h
  | cons x xs ih =>
    rw [count_cons] at h
    cases heq : (x == a)
    · rw [heq] at h; simp at h; exact .tail _ (ih h)
    · have hxa : x = a := beq_iff_eq.1 heq; subst hxa; exact .head _

theorem count_pos_of_mem {hs : HandleSet} {a : Addr} (h : a ∈ hs) :
    0 < HandleSet.count hs a := by
  induction h with
  | head _ => rw [count_cons, beq_self_eq_true]; simp; omega
  | tail _ _ ih => rw [count_cons]; omega

-- ============================================================================
-- 1. Core Ownership Invariant: Exact Refcount Conservation & Fresh Allocator
-- ============================================================================

-- `HeapInv heap hs`:
--   1. Every address `a ≥ heap.next` is unallocated (`none`) and has 0 handles.
--   2. Every address `a`:
--      - if `heap.cells a = some obj`, then `obj.rc > 0` AND `obj.rc = hs.count a`;
--      - if `heap.cells a = none`, then `hs.count a = 0`.
structure HeapInv (heap : Heap) (hs : HandleSet) : Prop where
  fresh : ∀ a, heap.next ≤ a → heap.cells a = none
  exact : ∀ a, match heap.cells a with
    | some obj => obj.rc > 0 ∧ obj.rc = HandleSet.count hs a
    | none     => HandleSet.count hs a = 0

theorem heapInv_empty : HeapInv Heap.empty [] :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

-- ============================================================================
-- 2. Ownership Operations (Alloc, Dup/Take, Borrow, Drop, Redirect)
-- ============================================================================

def Heap.set (h : Heap) (a : Addr) (v : Option HeapObj) : Heap :=
  ⟨fun b => if b == a then v else h.cells b, h.next⟩

-- 1. ALLOC: allocate fresh node at `h.next` with `rc = 1`, adding `h.next` to `hs`.
def opAlloc (payload : Nat) (h : Heap) (hs : HandleSet) : Addr × Heap × HandleSet :=
  let a := h.next
  let h' : Heap := ⟨fun b => if b == a then some ⟨payload, 1⟩ else h.cells b, a + 1⟩
  (a, h', a :: hs)

-- 2. DUP (`Take`): duplicate an existing live handle `a` (increments `rc` by 1).
def opDup (a : Addr) (h : Heap) (hs : HandleSet) : Option (Heap × HandleSet) :=
  match h.cells a with
  | some obj => some (h.set a (some ⟨obj.payload, obj.rc + 1⟩), a :: hs)
  | none     => none

-- 3. BORROW: read payload of live handle `a` with ZERO refcount mutation!
def opBorrow (a : Addr) (h : Heap) : Option Nat :=
  (h.cells a).map (·.payload)

-- 4. DROP: consume one handle to `a`; decrement `rc`, freeing node iff `rc = 1`.
def opDrop (a : Addr) (h : Heap) (hs : HandleSet) : Option (Heap × HandleSet) := do
  let hs' ← HandleSet.removeOne a hs
  match h.cells a with
  | some obj =>
    if obj.rc ≤ 1 then
      some (h.set a none, hs')
    else
      some (h.set a (some ⟨obj.payload, obj.rc - 1⟩), hs')
  | none => none

-- 5. REDIRECT: transfer one handle from indirection stub `src` to resolved target `dst`
--    (`Dup dst` followed by `Drop src`, preserving exact refcount conservation!).
def opRedirect (src dst : Addr) (h : Heap) (hs : HandleSet) : Option (Heap × HandleSet) := do
  let (h1, hs1) ← opDup dst h hs
  opDrop src h1 hs1

-- ============================================================================
-- 3. Verified Memory Safety Theorems (Zero UAF, Zero Double-Free, Zero Leaks!)
-- ============================================================================

-- Theorem 1 (No Use-After-Free on Borrow / Read):
-- Any handle `a ∈ hs` under `HeapInv` is GUARANTEED live (`rc > 0`), so `opBorrow` ALWAYS succeeds!
theorem no_use_after_free {h : Heap} {hs : HandleSet} (inv : HeapInv h hs)
    {a : Addr} (hmem : a ∈ hs) :
    ∃ obj, h.cells a = some obj ∧ obj.rc > 0 ∧ opBorrow a h = some obj.payload := by
  have hpos := count_pos_of_mem hmem
  have hex := inv.exact a
  cases hc : h.cells a with
  | none => rw [hc] at hex; omega
  | some obj =>
    rw [hc] at hex
    exact ⟨obj, rfl, hex.1, by simp [opBorrow, hc]⟩

-- Theorem 2 (No Double-Free):
-- Any already-freed cell (`h.cells a = none`) has ZERO handles in `hs`, so `a ∉ hs` and `removeOne` rejects it!
theorem no_double_free {h : Heap} {hs : HandleSet} (inv : HeapInv h hs)
    {a : Addr} (hfreed : h.cells a = none) :
    a ∉ hs ∧ opDrop a h hs = none := by
  have hzero : HandleSet.count hs a = 0 := by
    have hex := inv.exact a; rw [hfreed] at hex; exact hex
  refine ⟨fun hmem => by have := count_pos_of_mem hmem; omega, ?_⟩
  simp only [opDrop, bind, Option.bind]
  cases hr : HandleSet.removeOne a hs with
  | none => rfl
  | some hs' => rw [hfreed]

-- Theorem 3 (Zero Memory Leaks):
-- When all handles in `hs` have been consumed (`hs = []`), EVERY heap cell is cleanly freed!
theorem zero_leak_on_empty_env {h : Heap} (inv : HeapInv h []) :
    ∀ a : Addr, h.cells a = none := by
  intro a
  have hex := inv.exact a
  cases hc : h.cells a with
  | none => rfl
  | some obj =>
    rw [hc, count_nil] at hex
    omega

-- Theorem 4 (Alloc Preserves Exact Refcount Conservation):
theorem alloc_preserves_inv {h : Heap} {hs : HandleSet} (inv : HeapInv h hs) (payload : Nat) :
    let (_, h', hs') := opAlloc payload h hs
    HeapInv h' hs' := by
  unfold opAlloc
  refine ⟨?_, ?_⟩
  · intro a ha
    have ha' : h.next + 1 ≤ a := ha
    have hne : (a == h.next) = false := beq_false_of_ne (Nat.ne_of_gt ha')
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact inv.fresh a (Nat.le_of_succ_le ha')
  · intro a
    by_cases heq : a = h.next
    · subst heq
      have hnone := inv.fresh h.next (Nat.le_refl _)
      have hzero : HandleSet.count hs h.next = 0 := by
        have := inv.exact h.next; rw [hnone] at this; exact this
      simp only [beq_self_eq_true, ↓reduceIte, count_cons, hzero]
      exact ⟨Nat.zero_lt_one, trivial⟩
    · have hne1 : (a == h.next) = false := beq_false_of_ne heq
      have hne2 : (h.next == a) = false := beq_false_of_ne (Ne.symm heq)
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, count_cons, hne2]
      simpa using inv.exact a

-- Theorem 5 (Dup / Take Preserves Exact Refcount Conservation):
theorem dup_preserves_inv {h h' : Heap} {hs hs' : HandleSet} (inv : HeapInv h hs)
    {a : Addr} (hmem : a ∈ hs) (hstep : opDup a h hs = some (h', hs')) :
    HeapInv h' hs' := by
  obtain ⟨obj, hc, hpos, _⟩ := no_use_after_free inv hmem
  simp only [opDup, hc, Option.some.injEq, Prod.mk.injEq] at hstep
  obtain ⟨rfl, rfl⟩ := hstep
  refine ⟨?_, ?_⟩
  · intro b hb
    have hne : b ≠ a := by
      intro heq; subst heq
      have := inv.fresh b hb; rw [hc] at this; cases this
    simp only [Heap.set, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact inv.fresh b hb
  · intro b
    by_cases heq : b = a
    · subst heq
      have hex := inv.exact b; rw [hc] at hex
      simp only [Heap.set, beq_self_eq_true, ↓reduceIte, count_cons]
      exact ⟨by omega, by omega⟩
    · have hne1 : (b == a) = false := beq_false_of_ne heq
      have hne2 : (a == b) = false := beq_false_of_ne (Ne.symm heq)
      simp only [Heap.set, hne1, Bool.false_eq_true, ↓reduceIte, count_cons, hne2]
      simpa using inv.exact b

-- Theorem 6 (Drop Preserves Exact Refcount Conservation — including Freeing at `rc = 1`!):
theorem drop_preserves_inv {h h' : Heap} {hs hs' : HandleSet} (inv : HeapInv h hs)
    {a : Addr} (hstep : opDrop a h hs = some (h', hs')) :
    HeapInv h' hs' := by
  simp only [opDrop, bind, Option.bind] at hstep
  cases hrem : HandleSet.removeOne a hs with
  | none => rw [hrem] at hstep; cases hstep
  | some rem =>
    rw [hrem] at hstep
    cases hc : h.cells a with
    | none => rw [hc] at hstep; cases hstep
    | some obj =>
      rw [hc] at hstep
      have hcnt_a := removeOne_count_eq hrem
      have hex_a := inv.exact a; rw [hc] at hex_a
      by_cases hrc : obj.rc ≤ 1
      · simp only [hrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨?_, ?_⟩
        · intro b hb
          by_cases hba : b = a
          · subst hba; simp [Heap.set]
          · simp only [Heap.set, beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte]
            exact inv.fresh b hb
        · intro b
          by_cases hba : b = a
          · subst hba; simp only [Heap.set, beq_self_eq_true, ↓reduceIte]; omega
          · simp only [Heap.set, beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte]
            have hcnt_b := removeOne_count_ne (Ne.symm hba) hrem
            rw [← hcnt_b]; exact inv.exact b
      · simp only [hrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨?_, ?_⟩
        · intro b hb
          have hne : b ≠ a := by
            intro heq; subst heq
            have := inv.fresh b hb; rw [hc] at this; cases this
          simp only [Heap.set, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact inv.fresh b hb
        · intro b
          by_cases hba : b = a
          · subst hba; simp only [Heap.set, beq_self_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega⟩
          · simp only [Heap.set, beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte]
            have hcnt_b := removeOne_count_ne (Ne.symm hba) hrem
            rw [← hcnt_b]; exact inv.exact b

-- Theorem 7 (Redirect Refcount Safety):
-- Redirecting from stub `src` to target `dst` preserves exact refcount conservation!
theorem redirect_preserves_inv {h h' : Heap} {hs hs' : HandleSet} (inv : HeapInv h hs)
    {src dst : Addr} (hdst : dst ∈ hs) (hstep : opRedirect src dst h hs = some (h', hs')) :
    HeapInv h' hs' := by
  simp only [opRedirect, bind, Option.bind] at hstep
  cases h1 : opDup dst h hs with
  | none => rw [h1] at hstep; cases hstep
  | some p =>
    obtain ⟨h1', hs1⟩ := p
    rw [h1] at hstep
    have inv1 := dup_preserves_inv inv hdst h1
    exact drop_preserves_inv inv1 hstep

end Runtime.Ownership
