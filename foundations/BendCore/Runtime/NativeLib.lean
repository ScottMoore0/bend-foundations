import BendCore.Runtime.Ownership

-- Track 3: Lean 4 Formalization of Native C Library Export ABI (#813)
-- Formalizes the C library host-boundary state machine (`bend_lib_init`, exported pure
-- scalar calls `bend_<def>` for `U32`/`F32`/`Nat`/`Bool`, active borrowed handles, and
-- `bend_lib_free` teardown) directly on top of `Runtime.Ownership.HeapInv`, proving:
--   1. Pure-call heap-balance preservation (`native_export_balanced`): zero leaks, zero UAF,
--      zero double-free across the C FFI boundary under the header ownership contract.
--   2. Re-entrant / repeated-call isolation (`native_export_idempotent_state`): repeated
--      calls after `bend_lib_init` leave runtime state valid and independent across calls
--      until teardown.

namespace Runtime.NativeLib

open Runtime.Ownership

-- C ABI scalar values exported by `#813` (`LIB_TY` in `native-lib-813/bend2/main.ts`).
inductive CVal where
  | u32     (v : Nat)
  | f32Bits (b : Nat)
  | natVal  (n : Nat)
  | boolVal (b : Bool)
  deriving DecidableEq, Repr, Inhabited

inductive LibPhase where
  | uninit
  | ready
  | tornDown
  deriving DecidableEq, Repr, Inhabited

structure LibState where
  phase    : LibPhase
  heap     : Heap
  handles  : HandleSet
  borrowed : List Addr

def LibState.initial : LibState :=
  ⟨.uninit, Heap.empty, [], []⟩

-- Host-boundary safety invariant:
--   1. Exact BendRT refcount conservation (`Ownership.HeapInv`).
--   2. Every active borrowed handle exposed to C is backed by a live owned handle (`rc > 0`).
--   3. Before init or after teardown, zero live handles and zero active borrows remain.
structure LibInv (st : LibState) : Prop where
  heapInv   : HeapInv st.heap st.handles
  borrowsOk : ∀ a ∈ st.borrowed, a ∈ st.handles
  inactive  : (st.phase = .uninit ∨ st.phase = .tornDown) → st.handles = [] ∧ st.borrowed = []

theorem libInv_initial : LibInv LibState.initial :=
  ⟨heapInv_empty, (fun _ hm => by cases hm), (fun _ => ⟨rfl, rfl⟩)⟩

-- ============================================================================
-- 1. Host-Boundary Lifecycle & Ownership Transitions
-- ============================================================================

def bendInit (st : LibState) : Option LibState :=
  match st.phase with
  | .uninit => some ⟨.ready, Heap.empty, [], []⟩
  | _       => none

-- Header ownership contract: teardown requires all caller-owned & borrowed handles released.
def bendFree (st : LibState) : Option LibState :=
  match st.phase, st.handles, st.borrowed with
  | .ready, [], [] => some ⟨.tornDown, st.heap, [], []⟩
  | _, _, _        => none

-- Host-boundary read-only borrow of a live handle (zero refcount mutation).
def ffiBorrow (a : Addr) (st : LibState) : Option (Nat × LibState) :=
  match st.phase with
  | .ready =>
    if a ∈ st.handles then
      (opBorrow a st.heap).map fun payload => (payload, { st with borrowed := a :: st.borrowed })
    else
      none
  | _ => none

-- Release a host-boundary borrow token without mutating the underlying refcount.
def ffiEndBorrow (a : Addr) (st : LibState) : Option LibState :=
  match st.phase with
  | .ready =>
    (HandleSet.removeOne a st.borrowed).map fun br' => { st with borrowed := br' }
  | _ => none

theorem bendInit_preserves_inv {st st' : LibState} (h : bendInit st = some st') :
    LibInv st' ∧ st'.phase = .ready ∧ st'.handles = [] ∧ st'.borrowed = [] := by
  cases hp : st.phase with
  | uninit =>
    simp only [bendInit, hp, Option.some.injEq] at h; subst h
    exact ⟨⟨heapInv_empty, (fun _ hm => by cases hm), (fun h => by cases h with | inl h => cases h | inr h => cases h)⟩,
      rfl, rfl, rfl⟩
  | ready | tornDown => simp [bendInit, hp] at h

theorem bendFree_preserves_inv {st st' : LibState} (inv : LibInv st)
    (h : bendFree st = some st') :
    LibInv st' ∧ st'.phase = .tornDown ∧ (∀ a : Addr, st'.heap.cells a = none) := by
  cases hp : st.phase with
  | uninit | tornDown => simp [bendFree, hp] at h
  | ready =>
    cases hh : st.handles with
    | cons _ _ => simp [bendFree, hp, hh] at h
    | nil =>
      cases hb : st.borrowed with
      | cons _ _ => simp [bendFree, hp, hh, hb] at h
      | nil =>
        simp only [bendFree, hp, hh, hb, Option.some.injEq] at h; subst h
        have hinv0 : HeapInv st.heap [] := hh ▸ inv.heapInv
        refine ⟨⟨hinv0, (fun _ hm => by cases hm), (fun _ => ⟨rfl, rfl⟩)⟩, rfl,
          zero_leak_on_empty_env hinv0⟩

theorem bendFree_no_double_teardown {st : LibState} (h : st.phase = .tornDown) :
    bendFree st = none := by
  simp [bendFree, h]

theorem ffiBorrow_safe {st st' : LibState} {a : Addr} {payload : Nat}
    (inv : LibInv st) (h : ffiBorrow a st = some (payload, st')) :
    LibInv st' ∧ (∃ obj, st.heap.cells a = some obj ∧ obj.rc > 0 ∧ obj.payload = payload) := by
  cases hp : st.phase with
  | uninit | tornDown => simp [ffiBorrow, hp] at h
  | ready =>
    simp only [ffiBorrow, hp] at h
    split at h
    · rename_i hmem
      obtain ⟨obj, hc, hpos, hbor⟩ := no_use_after_free inv.heapInv hmem
      simp only [hbor, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨inv.heapInv, (fun b hb => by
        cases hb with
        | head _ => exact hmem
        | tail _ hm => exact inv.borrowsOk b hm),
        (fun h => by cases h with | inl h => cases h | inr h => cases h)⟩,
        ⟨obj, hc, hpos, rfl⟩⟩
    · cases h

-- ============================================================================
-- 2. Balanced Pure-Call Heap Traces (Models `corpus_eval` / `spin_<def>`)
-- ============================================================================

-- Structured heap-balanced pure execution trace:
--   - `noop`: pure scalar arithmetic (zero heap traffic)
--   - `seq t1 t2`: sequential composition of balanced sub-computations
--   - `scopedAlloc payload body`: allocates a fresh temporary node (`rc = 1`), runs `body`
--     which may borrow/dup/drop internally while keeping the node balanced, then drops it!
--   - `withDup a body`: duplicates a live handle `a` (`rc + 1`), runs `body`, then drops the copy!
--   - `withBorrow a`: read-only borrow of a live handle `a` (zero refcount traffic)
inductive PureTrace where
  | noop
  | seq         (t1 t2 : PureTrace)
  | scopedAlloc (payload : Nat) (inner : PureTrace)
  | withDup     (a : Addr) (inner : PureTrace)
  | withBorrow  (a : Addr)
  deriving Repr

-- Execute a balanced `PureTrace` on `(Heap, HandleSet)` using `Runtime.Ownership` primitives.
def runTrace : PureTrace → Heap → HandleSet → Option (Heap × HandleSet)
  | .noop, h, hs => some (h, hs)
  | .seq t1 t2, h, hs => do
    let (h1, hs1) ← runTrace t1 h hs
    runTrace t2 h1 hs1
  | .scopedAlloc payload inner, h, hs => do
    let (a, h1, hs1) := opAlloc payload h hs
    let (h2, hs2) ← runTrace inner h1 hs1
    opDrop a h2 hs2
  | .withDup a inner, h, hs => do
    let (h1, hs1) ← opDup a h hs
    let (h2, hs2) ← runTrace inner h1 hs1
    opDrop a h2 hs2
  | .withBorrow a, h, hs => do
    let _ ← opBorrow a h
    some (h, hs)

theorem removeOne_cons_self (a : Addr) (hs : HandleSet) :
    HandleSet.removeOne a (a :: hs) = some hs := by
  simp [HandleSet.removeOne]

-- Key lemma: every `PureTrace` preserves `HeapInv` AND restores the exact `HandleSet`!
theorem runTrace_balanced (tr : PureTrace) :
    ∀ {h h' : Heap} {hs hs' : HandleSet},
      HeapInv h hs →
      runTrace tr h hs = some (h', hs') →
      HeapInv h' hs' ∧ hs' = hs := by
  induction tr with
  | noop =>
    intro h h' hs hs' inv heq
    simp only [runTrace, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨inv, rfl⟩
  | seq t1 t2 ih1 ih2 =>
    intro h h' hs hs' inv heq
    simp only [runTrace, bind, Option.bind] at heq
    cases h1 : runTrace t1 h hs with
    | none => rw [h1] at heq; cases heq
    | some p1 =>
      obtain ⟨h1', hs1⟩ := p1
      rw [h1] at heq
      obtain ⟨inv1, rfl⟩ := ih1 inv h1
      exact ih2 inv1 heq
  | scopedAlloc payload inner ih =>
    intro h h' hs hs' inv heq
    simp only [runTrace, bind, Option.bind] at heq
    have inv1 := alloc_preserves_inv inv payload
    dsimp only [opAlloc] at inv1 heq
    cases h2 : runTrace inner
        ⟨fun b => if b == h.next then some ⟨payload, 1⟩ else h.cells b, h.next + 1⟩
        (h.next :: hs) with
    | none => rw [h2] at heq; cases heq
    | some p2 =>
      obtain ⟨h2', hs2⟩ := p2
      rw [h2] at heq; dsimp only at heq
      obtain ⟨inv2, rfl⟩ := ih inv1 h2
      have inv3 := drop_preserves_inv inv2 heq
      simp only [opDrop, removeOne_cons_self, bind, Option.bind] at heq
      cases hc : h2'.cells h.next with
      | none => rw [hc] at heq; cases heq
      | some obj =>
        rw [hc] at heq
        by_cases hrc : obj.rc ≤ 1
        · simp only [hrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨_, rfl⟩ := heq; exact ⟨inv3, rfl⟩
        · simp only [hrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨_, rfl⟩ := heq; exact ⟨inv3, rfl⟩
  | withDup a inner ih =>
    intro h h' hs hs' inv heq
    simp only [runTrace, bind, Option.bind] at heq
    cases h1 : opDup a h hs with
    | none => rw [h1] at heq; cases heq
    | some p1 =>
      obtain ⟨h1', hs1⟩ := p1
      rw [h1] at heq; dsimp only at heq
      have hmem : a ∈ hs := by
        cases hc : h.cells a with
        | none => simp [opDup, hc] at h1
        | some obj =>
          have hex := inv.exact a; rw [hc] at hex
          exact mem_of_count_pos (by omega)
      have inv1 := dup_preserves_inv inv hmem h1
      have hs1_eq : hs1 = a :: hs := by
        cases hc : h.cells a with
        | none => simp [opDup, hc] at h1
        | some obj =>
          simp only [opDup, hc, Option.some.injEq, Prod.mk.injEq] at h1
          exact h1.2.symm
      subst hs1_eq
      cases h2 : runTrace inner h1' (a :: hs) with
      | none => rw [h2] at heq; cases heq
      | some p2 =>
        obtain ⟨h2', hs2⟩ := p2
        rw [h2] at heq; dsimp only at heq
        obtain ⟨inv2, rfl⟩ := ih inv1 h2
        have inv3 := drop_preserves_inv inv2 heq
        simp only [opDrop, removeOne_cons_self, bind, Option.bind] at heq
        cases hc : h2'.cells a with
        | none => rw [hc] at heq; cases heq
        | some obj =>
          rw [hc] at heq
          by_cases hrc : obj.rc ≤ 1
          · simp only [hrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
            obtain ⟨_, rfl⟩ := heq; exact ⟨inv3, rfl⟩
          · simp only [hrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
            obtain ⟨_, rfl⟩ := heq; exact ⟨inv3, rfl⟩
  | withBorrow a =>
    intro h h' hs hs' inv heq
    simp only [runTrace, bind, Option.bind] at heq
    cases hb : opBorrow a h with
    | none => rw [hb] at heq; cases heq
    | some _ =>
      rw [hb] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨inv, rfl⟩

-- ============================================================================
-- 3. Exported Pure Def ABI (`ExportedDef`, `execPureCall`)
-- ============================================================================

-- An exported pure scalar def `bend_<def>(BendCtx* ctx, arg)` consists of its pure
-- mathematical semantics `fn : CVal → CVal` and its balanced runtime heap trace `trace`.
structure ExportedDef where
  fn    : CVal → CVal
  trace : CVal → PureTrace

def execPureCall (exp : ExportedDef) (arg : CVal) (st : LibState) : Option (CVal × LibState) :=
  match st.phase with
  | .ready =>
    (runTrace (exp.trace arg) st.heap st.handles).map fun (h', hs') =>
      (exp.fn arg, { st with heap := h', handles := hs' })
  | _ => none

-- Pure calls are rejected before `bend_lib_init` or after `bend_lib_free`!
theorem execPureCall_requires_ready (exp : ExportedDef) (arg : CVal) (st : LibState)
    (h : st.phase ≠ .ready) : execPureCall exp arg st = none := by
  cases hp : st.phase <;> simp_all [execPureCall]

-- Main Theorem 1: Pure-Call Heap-Balance Preservation (`native_export_balanced`)!
-- Every exported pure def call across the C FFI boundary:
--   1. Preserves `LibInv` (exact BendRT refcount conservation + borrow validity),
--   2. Preserves the exact live-handle multiset (`st'.handles = st.handles`, `st'.borrowed = st.borrowed`),
--   3. Guarantees zero UAF for all live/borrowed handles and zero double-free on freed cells,
--   4. Leaves ZERO leaked heap cells (`∀ a, st'.heap.cells a = none`) when called with empty handles!
theorem native_export_balanced (exp : ExportedDef) (arg : CVal) {st st' : LibState} {ret : CVal}
    (inv : LibInv st) (hcall : execPureCall exp arg st = some (ret, st')) :
    LibInv st' ∧
    st'.phase = .ready ∧
    st'.handles = st.handles ∧
    st'.borrowed = st.borrowed ∧
    ret = exp.fn arg ∧
    (∀ a ∈ st'.borrowed, ∃ obj, st'.heap.cells a = some obj ∧ obj.rc > 0) ∧
    (∀ a, st'.heap.cells a = none → a ∉ st'.handles ∧ opDrop a st'.heap st'.handles = none) ∧
    (st.handles = [] → ∀ a : Addr, st'.heap.cells a = none) := by
  rcases st with ⟨ph, h0, hs0, br0⟩
  cases ph with
  | uninit | tornDown => simp [execPureCall] at hcall
  | ready =>
    simp only [execPureCall, Option.map_eq_some_iff] at hcall
    obtain ⟨⟨h', hs'⟩, htr, hmk⟩ := hcall
    cases hmk
    obtain ⟨hinv', hhs⟩ := runTrace_balanced (exp.trace arg) inv.heapInv htr
    subst hhs
    have inv' : LibInv ⟨.ready, h', hs', br0⟩ :=
      ⟨hinv', inv.borrowsOk, (fun h => by cases h with | inl h => cases h | inr h => cases h)⟩
    refine ⟨inv', rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨obj, hc, hpos, _⟩ := no_use_after_free hinv' (inv.borrowsOk a ha)
      exact ⟨obj, hc, hpos⟩
    · intro a hfreed
      exact no_double_free hinv' hfreed
    · intro hempty
      dsimp only at hempty
      rw [hempty] at hinv'
      exact zero_leak_on_empty_env hinv'

-- ============================================================================
-- 4. Re-Entrant / Repeated-Call Isolation (`native_export_idempotent_state`)
-- ============================================================================

-- Execute a sequence of exported pure calls `(exp_i, arg_i)` on a single `BendCtx*` session.
def execPureBatch : List (ExportedDef × CVal) → LibState → Option (List CVal × LibState)
  | [], st => some ([], st)
  | (exp, arg) :: rest, st => do
    let (r, st1) ← execPureCall exp arg st
    let (rs, st2) ← execPureBatch rest st1
    some (r :: rs, st2)

-- A pure trace that only uses `noop`, `seq`, and `scopedAlloc` (pure scalar call with no
-- external handles) is guaranteed to succeed from ANY `HeapInv`-valid heap regardless of `next`!
def SelfContained : PureTrace → Prop
  | .noop               => True
  | .seq t1 t2          => SelfContained t1 ∧ SelfContained t2
  | .scopedAlloc _ body => SelfContained body
  | .withDup _ _        => False
  | .withBorrow _       => False

theorem runTrace_selfContained {tr : PureTrace} (hsc : SelfContained tr) :
    ∀ {h : Heap} {hs : HandleSet}, HeapInv h hs →
      ∃ h', runTrace tr h hs = some (h', hs) ∧ HeapInv h' hs := by
  induction tr with
  | noop => intro h hs inv; exact ⟨h, rfl, inv⟩
  | seq t1 t2 ih1 ih2 =>
    intro h hs inv
    obtain ⟨h1, hr1, inv1⟩ := ih1 hsc.1 inv
    obtain ⟨h2, hr2, inv2⟩ := ih2 hsc.2 inv1
    exact ⟨h2, by simp [runTrace, hr1, hr2], inv2⟩
  | scopedAlloc payload inner ih =>
    intro h hs inv
    have inv1 := alloc_preserves_inv inv payload
    dsimp only [opAlloc] at inv1
    obtain ⟨h2, hr2, inv2⟩ := ih hsc inv1
    have hmem : h.next ∈ (h.next :: hs) := .head _
    obtain ⟨obj, hc, _, _⟩ := no_use_after_free inv2 hmem
    have hdrop : ∃ h3, opDrop h.next h2 (h.next :: hs) = some (h3, hs) := by
      simp only [opDrop, removeOne_cons_self, bind, Option.bind, hc]
      split
      · exact ⟨h2.set h.next none, rfl⟩
      · exact ⟨h2.set h.next (some ⟨obj.payload, obj.rc - 1⟩), rfl⟩
    obtain ⟨h3, hd⟩ := hdrop
    have inv3 := drop_preserves_inv inv2 hd
    refine ⟨h3, ?_, inv3⟩
    simp only [runTrace, opAlloc, bind, Option.bind]
    rw [hr2]
    exact hd
  | withDup _ _ => exact False.elim hsc
  | withBorrow _ => exact False.elim hsc

-- Main Theorem 2: Re-Entrant / Repeated-Call Isolation (`native_export_idempotent_state`)!
-- After `bend_lib_init`, invoking ANY finite sequence of self-contained exported pure defs
-- (e.g. 10,000 calls in a C loop):
--   1. Always succeeds without heap exhaustion or state corruption,
--   2. Preserves `LibInv` with `st'.phase = .ready`, `st'.handles = []`, `st'.borrowed = []`,
--      and `∀ a, st'.heap.cells a = none` (zero residual live blocks),
--   3. Returns the EXACT same pure outputs as calling each def in isolation (`calls.map (fun (e, a) => e.fn a)`),
--   4. Allows clean `bend_lib_free` teardown at the end leaving zero leaks and rejecting subsequent calls!
theorem native_export_idempotent_state
    (calls : List (ExportedDef × CVal))
    (hsc : ∀ c ∈ calls, SelfContained (c.1.trace c.2)) :
    ∀ {st0 : LibState}, bendInit LibState.initial = some st0 →
      ∃ stEnd stFreed,
        execPureBatch calls st0 = some (calls.map (fun c => c.1.fn c.2), stEnd) ∧
        LibInv stEnd ∧
        stEnd.phase = .ready ∧
        stEnd.handles = [] ∧
        stEnd.borrowed = [] ∧
        (∀ a : Addr, stEnd.heap.cells a = none) ∧
        bendFree stEnd = some stFreed ∧
        LibInv stFreed ∧
        stFreed.phase = .tornDown ∧
        (∀ a : Addr, stFreed.heap.cells a = none) ∧
        (∀ exp arg, execPureCall exp arg stFreed = none) := by
  have hbatch : ∀ (cs : List (ExportedDef × CVal)),
      (∀ c ∈ cs, SelfContained (c.1.trace c.2)) →
      ∀ (st : LibState), LibInv st → st.phase = .ready → st.handles = [] → st.borrowed = [] →
        ∃ stEnd,
          execPureBatch cs st = some (cs.map (fun c => c.1.fn c.2), stEnd) ∧
          LibInv stEnd ∧ stEnd.phase = .ready ∧ stEnd.handles = [] ∧ stEnd.borrowed = [] ∧
          (∀ a : Addr, stEnd.heap.cells a = none) := by
    intro cs
    induction cs with
    | nil =>
      intro _ st inv hp hh hb
      have h0 : HeapInv st.heap [] := hh ▸ inv.heapInv
      exact ⟨st, rfl, inv, hp, hh, hb, zero_leak_on_empty_env h0⟩
    | cons c rest ih =>
      intro hcs st inv hp hh hb
      obtain ⟨exp, arg⟩ := c
      obtain ⟨h1, htr1, inv1⟩ := runTrace_selfContained (hcs (exp, arg) (.head _)) inv.heapInv
      have hcall1 : execPureCall exp arg st = some (exp.fn arg, { st with heap := h1, handles := st.handles }) := by
        simp [execPureCall, hp, htr1]
      have inv_st1 : LibInv { st with heap := h1, handles := st.handles } :=
        ⟨inv1, inv.borrowsOk, (fun h => by rw [hp] at h; cases h with | inl h => cases h | inr h => cases h)⟩
      obtain ⟨stEnd, hrest, invEnd, hpEnd, hhEnd, hbEnd, hcleanEnd⟩ :=
        ih (fun x hx => hcs x (.tail _ hx)) { st with heap := h1, handles := st.handles }
          inv_st1 hp hh hb
      exact ⟨stEnd, by simp [execPureBatch, hcall1, hrest], invEnd, hpEnd, hhEnd, hbEnd, hcleanEnd⟩
  intro st0 hinit
  obtain ⟨inv0, hp0, hh0, hb0⟩ := bendInit_preserves_inv hinit
  obtain ⟨stEnd, hres, invEnd, hpEnd, hhEnd, hbEnd, hcleanEnd⟩ :=
    hbatch calls hsc st0 inv0 hp0 hh0 hb0
  have hfree : bendFree stEnd = some ⟨.tornDown, stEnd.heap, [], []⟩ := by
    simp [bendFree, hpEnd, hhEnd, hbEnd]
  obtain ⟨invFreed, hpFreed, hcleanFreed⟩ := bendFree_preserves_inv invEnd hfree
  exact ⟨stEnd, ⟨.tornDown, stEnd.heap, [], []⟩, hres, invEnd, hpEnd, hhEnd, hbEnd, hcleanEnd,
    hfree, invFreed, hpFreed, hcleanFreed,
    fun exp arg => execPureCall_requires_ready exp arg _ (by rw [hpFreed]; intro h; cases h)⟩

end Runtime.NativeLib
