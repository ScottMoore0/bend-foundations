import BendCore

-- Executable & kernel regression tests for Step 4 (Track 4A & Track 4B).
namespace Step4.Tests

-- 1. Track 4A.2 (NbE): Fast conversion on βη-equivalent terms + #993 exponential blowup eliminated!
--    `letChain 30` would expand to > 2^30 = 1,073,741,824 AST nodes syntactically,
--    yet NbE evaluates it in ONLY 123 environment steps with 33 fuel!
open Semantic.NbE in
#guard evalSteps [] (letChain 30) == 123

open Semantic.NbE in
#guard (eval 33 [] (letChain 30)).isSome

open Semantic.NbE in
#guard nbeConv 32 (.app (.lam (.fst (.pair (.var 0) (.lab "B")))) (.lab "A")) (.lab "A") == true

open Semantic.NbE in
#guard nbeConv 32 (.lam (.app (.lam (.var 0)) (.var 0))) (.lam (.var 0)) == true

-- 2. Track 4B.1 (BendRT Machine): Fork/Join produces identical result in both orders.
open Runtime.Machine in
private def sampleFork : RTExpr :=
  .fork (.fst (.pair (.val (.lab "L")) (.val (.lab "X"))))
        (.tagIf (.val (.lab "K")) "K" (.val (.lab "R")) (.val (.lab "Err")))

open Runtime.Machine in
example : evalExpr sampleFork = some (.pair (.lab "L") (.lab "R")) := by decide

open Runtime.Machine in
example : evalForkRightFirst
    (.fst (.pair (.val (.lab "L")) (.val (.lab "X"))))
    (.tagIf (.val (.lab "K")) "K" (.val (.lab "R")) (.val (.lab "Err")))
    = evalExpr sampleFork := by decide

-- 3. Track 4B.1 (Ownership): Alloc -> Dup -> Redirect -> Drop -> Drop cleanly empties heap!
open Runtime.Ownership in
#guard (
  let (a, h1, hs1) := opAlloc 42 Heap.empty []
  let (b, h2, hs2) := opAlloc 99 h1 hs1
  match opDup a h2 hs2 with
  | none => false
  | some (h3, hs3) =>
    match opRedirect a b h3 hs3 with
    | none => false
    | some (h4, hs4) =>
      match opDrop a h4 hs4 with
      | none => false
      | some (h5, hs5) =>
        match opDrop b h5 hs5 with
        | none => false
        | some (h6, hs6) =>
          match opDrop b h6 hs6 with
          | none => false
          | some (h7, hs7) =>
            hs7.isEmpty && (h7.cells a).isNone && (h7.cells b).isNone
)

-- 4. Track 4B.1 (TaskCube): 2-way Join node fires ONLY on the 2nd arrival; 16,384 lanes exact.
open Runtime.TaskCube in
example : CUBE_LANES = 16384 := rfl

open Runtime.TaskCube in
#guard (
  let j0 := JoinNode.init 2
  let p1 := j0.arrive 0 (by decide) (by decide)
  let p2 := p1.1.arrive 1 (by simp [p1, j0, JoinNode.init, JoinNode.arrive])
                          (by simp [p1, j0, JoinNode.init, JoinNode.arrive])
  (!p1.2) && p2.2 && (p2.1.rem == 0) && (p2.1.firedBy == some 1)
)

-- 5. Track 4B.2 (Work-Span Cost): Balanced depth-10 fork tree has Work = 2047, Span = 11 (186x parallelism!),
--    whereas skewed depth-10 fork tree has Work = 21, Span = 11 (< 2x parallelism!).
open Runtime.Cost in
example : exprCost 1 (balancedForkTree 4) = some ⟨31, 5⟩ := by decide

open Runtime.Cost in
#guard exprCost 1 (balancedForkTree 10) == some ⟨2047, 11⟩

open Runtime.Cost in
example : exprCost 1 (skewedForkTree 10) = some ⟨21, 11⟩ := by decide

end Step4.Tests
