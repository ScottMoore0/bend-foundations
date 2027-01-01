import BendCore.Runtime.Machine

open Runtime.Machine

-- Track 4B.2: Verified Blelloch Work-Span Cost Semantics & Balanced-Fork Speedup.
-- Formalizes BendRT's equal-parts fork parallelism contract (bend2/docs/BendRT/main.typ §Limitations):
--   1. Exact `(work, span)` instrumentation on `RTExpr` (Cut = sequential, Fork = parallel),
--   2. Fundamental bound `span ≤ work` (`span_le_work`),
--   3. Brent's Parallel Scheduling Bound (`p * T_p ≤ W + p * S`) in pure `Nat` arithmetic,
--   4. Balanced Binary Fork Tree Theorem: depth `d` has exponential `2^d` work but strictly
--      linear `O(d)` span -> exponential parallel speedup!
--   5. Imbalanced Fork Penalty Theorem: a `1 : (n - 1)` skewed fork tree degrades span to `Ω(n)`
--      (formally proving why BendRT's current equal-parts contract struggles on irregular trees!).

namespace Runtime.Cost

-- ============================================================================
-- 1. Work-Span Cost Algebra (Blelloch DAG Model)
-- ============================================================================

structure Cost where
  work : Nat
  span : Nat
  deriving DecidableEq, Repr, Inhabited

-- Sequential composition (`Cut`): both work and span add!
def Cost.seq (c1 c2 : Cost) : Cost :=
  ⟨c1.work + c2.work, c1.span + c2.span⟩

-- Parallel composition (`Fork` with dispatch/join overhead `ov`):
-- works add (+ overhead), while spans take `max` (+ overhead)!
def Cost.par (ov : Nat) (c1 c2 : Cost) : Cost :=
  ⟨c1.work + c2.work + ov, max c1.span c2.span + ov⟩

def Cost.unit : Cost := ⟨1, 1⟩

theorem cost_seq_assoc (a b c : Cost) :
    Cost.seq (Cost.seq a b) c = Cost.seq a (Cost.seq b c) := by
  simp only [Cost.seq, Nat.add_assoc]

theorem cost_par_comm (ov : Nat) (a b : Cost) :
    Cost.par ov a b = Cost.par ov b a := by
  simp only [Cost.par, Nat.add_comm a.work b.work, Nat.max_comm]

theorem cost_seq_span_le_work {a b : Cost} (ha : a.span ≤ a.work) (hb : b.span ≤ b.work) :
    (Cost.seq a b).span ≤ (Cost.seq a b).work := by
  simp only [Cost.seq]; omega

theorem cost_par_span_le_work (ov : Nat) {a b : Cost}
    (ha : a.span ≤ a.work) (hb : b.span ≤ b.work) :
    (Cost.par ov a b).span ≤ (Cost.par ov a b).work := by
  simp only [Cost.par]; omega

-- ============================================================================
-- 2. Work-Span Instrumentation on BendRT `RTExpr`
-- ============================================================================

-- Exact `(work, span)` cost of executing an `RTExpr` with fork/join overhead `ov`:
--   - `pair` (sequential Cut) composes via `Cost.seq`,
--   - `fork` (parallel Fork) composes via `Cost.par ov`,
--   - `tagIf` costs scrutinee sequentially followed by the taken branch (exact dynamic cost!).
def exprCost (ov : Nat) : RTExpr → Option Cost
  | .val _ => some Cost.unit
  | .pair a b => do
    let ca ← exprCost ov a
    let cb ← exprCost ov b
    some (Cost.seq (Cost.seq ca cb) Cost.unit)
  | .fork a b => do
    let ca ← exprCost ov a
    let cb ← exprCost ov b
    some (Cost.par ov ca cb)
  | .fst e => do
    let ce ← exprCost ov e
    some (Cost.seq ce Cost.unit)
  | .snd e => do
    let ce ← exprCost ov e
    some (Cost.seq ce Cost.unit)
  | .tagIf s k h m => do
    let cs ← exprCost ov s
    match evalExpr s with
    | some (.lab j) =>
      let cb ← if j == k then exprCost ov h else exprCost ov m
      some (Cost.seq cs (Cost.seq Cost.unit cb))
    | _ => none

-- Theorem 1 (Span Never Exceeds Work):
-- For EVERY BendRT expression, `span ≤ work`!
theorem exprCost_span_le_work (ov : Nat) (e : RTExpr) :
    ∀ c, exprCost ov e = some c → c.span ≤ c.work := by
  induction e with
  | val _ =>
    intro c h; simp only [exprCost, Option.some.injEq] at h; subst h; exact Nat.le_refl 1
  | pair a b iha ihb =>
    intro c h
    simp only [exprCost, bind, Option.bind] at h
    cases ha : exprCost ov a with
    | none => rw [ha] at h; cases h
    | some ca =>
      rw [ha] at h
      cases hb : exprCost ov b with
      | none => rw [hb] at h; cases h
      | some cb =>
        rw [hb] at h; cases h
        exact cost_seq_span_le_work (cost_seq_span_le_work (iha ca ha) (ihb cb hb)) (Nat.le_refl 1)
  | fork a b iha ihb =>
    intro c h
    simp only [exprCost, bind, Option.bind] at h
    cases ha : exprCost ov a with
    | none => rw [ha] at h; cases h
    | some ca =>
      rw [ha] at h
      cases hb : exprCost ov b with
      | none => rw [hb] at h; cases h
      | some cb =>
        rw [hb] at h; cases h
        exact cost_par_span_le_work ov (iha ca ha) (ihb cb hb)
  | fst e ihe | snd e ihe =>
    intro c h
    simp only [exprCost, bind, Option.bind] at h
    cases he : exprCost ov e with
    | none => rw [he] at h; cases h
    | some ce =>
      rw [he] at h; cases h
      exact cost_seq_span_le_work (ihe ce he) (Nat.le_refl 1)
  | tagIf s k h m ihs ihh ihm =>
    intro c hev
    simp only [exprCost, bind, Option.bind] at hev
    cases hs : exprCost ov s with
    | none => rw [hs] at hev; cases hev
    | some cs =>
      rw [hs] at hev
      cases hval : evalExpr s with
      | none => rw [hval] at hev; cases hev
      | some vs =>
        rw [hval] at hev; simp only at hev
        cases vs with
        | lab j =>
          simp only at hev
          cases hjk : (j == k)
          · rw [hjk] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev
            cases hm : exprCost ov m with
            | none => rw [hm] at hev; cases hev
            | some cm =>
              rw [hm] at hev; cases hev
              exact cost_seq_span_le_work (ihs cs hs) (cost_seq_span_le_work (Nat.le_refl 1) (ihm cm hm))
          · rw [hjk] at hev; simp only [↓reduceIte] at hev
            cases hh : exprCost ov h with
            | none => rw [hh] at hev; cases hev
            | some ch =>
              rw [hh] at hev; cases hev
              exact cost_seq_span_le_work (ihs cs hs) (cost_seq_span_le_work (Nat.le_refl 1) (ihh ch hh))
        | _ => cases hev

-- ============================================================================
-- 3. Brent's Parallel Scheduling Theorem (Pure Nat Exact Inequality!)
-- ============================================================================

-- On `p > 0` processors, a greedy schedule executing `w_i ≥ 1` work at each of `S` critical-path
-- levels takes `⌈w_i / p⌉ = (w_i + p - 1) / p` parallel steps at level `i`.
-- Summing over all `S` levels gives the exact Brent bound: `p * T_p ≤ W + (p - 1) * S ≤ W + p * S`!
def levelSteps (p w : Nat) : Nat := (w + p - 1) / p

def greedyTime (p : Nat) : List Nat → Nat
  | []      => 0
  | w :: ws => levelSteps p w + greedyTime p ws

def totalWork : List Nat → Nat
  | []      => 0
  | w :: ws => w + totalWork ws

-- Theorem 2 (Brent's Theorem):
-- For any `p > 0` processors and any DAG decomposed into `ws.length` span levels:
--   `p * greedyTime p ws ≤ totalWork ws + (p - 1) * ws.length`
-- (hence `greedyTime p ws ≤ totalWork ws / p + ws.length`)!
theorem brent_scheduling_bound (p : Nat) (hp : 0 < p) (ws : List Nat) :
    p * greedyTime p ws ≤ totalWork ws + (p - 1) * ws.length := by
  induction ws with
  | nil => simp [greedyTime, totalWork]
  | cons w ws ih =>
    simp only [greedyTime, totalWork, List.length_cons, Nat.mul_add]
    have hdiv : p * levelSteps p w ≤ w + (p - 1) := by
      unfold levelSteps
      have hmul := Nat.mul_div_le (w + p - 1) p
      omega
    omega

-- ============================================================================
-- 4. Balanced Binary Fork Tree Theorem (BendRT's Equal-Parts Contract!)
-- ============================================================================

-- Construct a perfectly balanced binary `fork` tree of depth `d` with unit leaves:
def balancedForkTree : Nat → RTExpr
  | 0     => .val .unitRfl
  | d + 1 => .fork (balancedForkTree d) (balancedForkTree d)

-- Theorem 3 (Exponential Speedup on Balanced Forks):
-- A balanced binary fork tree of depth `d` (with fork overhead `ov`) has:
--   - Exact Work: `W = 2^d + (2^d - 1) * ov`  (exponential in `d`!)
--   - Exact Span: `S = 1 + d * ov`             (strictly LINEAR in `d`!)
theorem balancedForkTree_cost (ov d : Nat) :
    exprCost ov (balancedForkTree d) = some ⟨2 ^ d + (2 ^ d - 1) * ov, 1 + d * ov⟩ := by
  induction d with
  | zero =>
    simp [balancedForkTree, exprCost, Cost.unit]
  | succ d ih =>
    simp only [balancedForkTree, exprCost, bind, Option.bind, ih, Cost.par, Option.some.injEq]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    congr 1
    · simp only [Nat.pow_succ]
      have h1 : 2 ^ d * 2 - 1 = (2 ^ d - 1) + (2 ^ d - 1) + 1 := by omega
      rw [h1]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [Nat.max_self, Nat.add_mul, Nat.one_mul]
      omega

-- ============================================================================
-- 5. Imbalanced Fork Penalty Theorem (Formalizing `BendRT/main.typ` §Limitations!)
-- ============================================================================

-- Construct a maximally imbalanced (right-skewed `1 : (n - 1)`) fork chain of depth `n`:
def skewedForkTree : Nat → RTExpr
  | 0     => .val .unitRfl
  | n + 1 => .fork (.val .unitRfl) (skewedForkTree n)

-- Theorem 4 (Skewed Fork Degeneration):
-- A skewed `1 : (n - 1)` fork tree of size `n` has:
--   - Exact Work: `W = n + 1 + n * ov`
--   - Exact Span: `S = 1 + n * ov`  (NO asymptotic span reduction — linear `Ω(n)` span!)
theorem skewedForkTree_cost (ov n : Nat) :
    exprCost ov (skewedForkTree n) = some ⟨n + 1 + n * ov, 1 + n * ov⟩ := by
  induction n with
  | zero =>
    simp [skewedForkTree, exprCost, Cost.unit]
  | succ n ih =>
    simp only [skewedForkTree, exprCost, bind, Option.bind, ih, Cost.par, Cost.unit, Option.some.injEq]
    congr 1
    · simp only [Nat.add_mul, Nat.one_mul]; omega
    · have hmax : max 1 (1 + n * ov) = 1 + n * ov := Nat.max_eq_right (by omega)
      rw [hmax]
      simp only [Nat.add_mul, Nat.one_mul]; omega

-- Direct Parallelism Ratio Comparison at `ov = 1`:
-- Balanced tree of depth `d` has work `2^(d+1) - 1` vs span `d + 1` (parallelism `(2^(d+1) - 1) / (d + 1)`),
-- whereas a skewed tree of the same depth `d` has work `2d + 1` vs span `d + 1` (parallelism `< 2`!).
theorem skewed_parallelism_lt_two (d : Nat) :
    let c := Cost.mk (d + 1 + d * 1) (1 + d * 1)
    c.work < 2 * c.span := by
  dsimp only
  omega

end Runtime.Cost
