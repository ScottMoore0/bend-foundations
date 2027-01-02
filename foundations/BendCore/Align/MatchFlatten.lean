import BendCore.Resource

open Quan

namespace Align.MatchFlatten

local macro "VarId" : term => `(Nat)
abbrev CtorTag := String

def quantJoin : Quan → Quan → Quan
  | .Q2, _   => .Q2
  | _,   .Q2 => .Q2
  | .Q0, b   => b
  | a,   _   => a

structure PVar where
  id : VarId
  q  : Quan
  deriving DecidableEq, Repr, Inhabited

inductive Patt where
  | pvar (id : VarId) (q : Quan)
  | pctr (tag : CtorTag) (args : List Patt)

inductive CVal where
  | ctr (tag : CtorTag) (fields : List CVal)

inductive BExpr where
  | var (id : VarId)
  | ctr (tag : CtorTag) (args : List BExpr)

structure Row where
  patts : List Patt
  rhs   : BExpr

inductive FlatTree where
  | ret (body : BExpr)
  | lam (id : VarId) (q : Quan) (body : FlatTree)
  | mat (tag : CtorTag) (arity : Nat) (hit : FlatTree) (miss : FlatTree)
  | efq

abbrev Env := VarId → Option CVal

def envSet (env : Env) (id : VarId) (v : CVal) : Env :=
  fun x => if x == id then some v else env x

def envSetList (env : Env) : List (VarId × CVal) → Env
  | []            => env
  | (id, v) :: bs => envSetList (envSet env id v) bs

-- ============================================================================
-- 1. Pattern & Body Operations (Mirroring bend2/bend.ts lines 2714-2885)
-- ============================================================================

def pattToExpr : Patt → BExpr
  | .pvar id _      => .var id
  | .pctr tag args  => .ctr tag (pattToExprList args)
where
  pattToExprList : List Patt → List BExpr
    | []      => []
    | p :: ps => pattToExpr p :: pattToExprList ps

def bexprSub (id : VarId) (rep : BExpr) : BExpr → BExpr
  | .var x        => if x == id then rep else .var x
  | .ctr tag args => .ctr tag (bexprSubList id rep args)
where
  bexprSubList (id : VarId) (rep : BExpr) : List BExpr → List BExpr
    | []      => []
    | e :: es => bexprSub id rep e :: bexprSubList id rep es

def bexprUses (id : VarId) : BExpr → Nat
  | .var x       => if x == id then 1 else 0
  | .ctr _ args  => bexprUsesList id args
where
  bexprUsesList (id : VarId) : List BExpr → Nat
    | []      => 0
    | e :: es => bexprUses id e + bexprUsesList id es

def evalBExpr (env : Env) : BExpr → Option CVal
  | .var x        => env x
  | .ctr tag args => (evalBExprList env args).map (.ctr tag)
where
  evalBExprList (env : Env) : List BExpr → Option (List CVal)
    | []      => some []
    | e :: es => do
      let v ← evalBExpr env e
      let vs ← evalBExprList env es
      some (v :: vs)

def pattMatches : Patt → CVal → Option (List (VarId × CVal))
  | .pvar id _, v => some [(id, v)]
  | .pctr k ps, .ctr k' vs =>
    if k == k' then pattMatchesList ps vs else none
where
  pattMatchesList : List Patt → List CVal → Option (List (VarId × CVal))
    | [], [] => some []
    | p :: ps, v :: vs => do
      let b1 ← pattMatches p v
      let b2 ← pattMatchesList ps vs
      some (b1 ++ b2)
    | _, _ => none

def evalMatrix (env : Env) : List Row → List CVal → Option CVal
  | [], _ => none
  | r :: rs, vs =>
    match pattMatches.pattMatchesList r.patts vs with
    | some bs => evalBExpr (envSetList env bs) r.rhs
    | none    => evalMatrix env rs vs

def evalTree (env : Env) : FlatTree → List CVal → Option CVal
  | .ret body, [] => evalBExpr env body
  | .lam id _ body, v :: vs => evalTree (envSet env id v) body vs
  | .mat k arity hit miss, .ctr k' fields :: vs =>
    if k' == k && fields.length == arity then
      evalTree env hit (fields ++ vs)
    else
      evalTree env miss (.ctr k' fields :: vs)
  | _, _ => none

-- ============================================================================
-- 2. Measures, Constructor-Column Inspection & Quantity Join (`pattMark`)
-- ============================================================================

def pattCtrCount : Patt → Nat
  | .pvar _ _     => 0
  | .pctr _ args  => 1 + pattCtrCountList args
where
  pattCtrCountList : List Patt → Nat
    | []      => 0
    | p :: ps => pattCtrCount p + pattCtrCountList ps

def rowsCtrCount : List Row → Nat
  | []      => 0
  | r :: rs => pattCtrCount.pattCtrCountList r.patts + rowsCtrCount rs

def findFirstCtrCol0 : List Row → Option (CtorTag × List Patt)
  | []      => none
  | r :: rs =>
    match r.patts with
    | .pctr k args :: _ => some (k, args)
    | _                 => findFirstCtrCol0 rs

def pattMark (q0 : Quan) : List Row → Quan
  | []      => q0
  | r :: rs =>
    let q' := match r.patts with
      | .pvar _ pq :: _ => quantJoin q0 pq
      | _               => q0
    pattMark q' rs

def mkFreshVars (next : VarId) (xq : Quan) : List Patt → List PVar × VarId
  | []      => ([], next)
  | p :: ps =>
    let q := match p with
      | .pvar _ pq => quantJoin pq xq
      | .pctr _ _  => xq
    let (rest, next') := mkFreshVars (next + 1) xq ps
    (⟨next, q⟩ :: rest, next')

def freshPattList : List PVar → List Patt
  | []      => []
  | v :: vs => .pvar v.id v.q :: freshPattList vs

def allVarRows (target : VarId) : List Row → List Row
  | []      => []
  | r :: rs =>
    match r.patts with
    | .pvar pid _ :: prest =>
      ⟨prest, bexprSub pid (.var target) r.rhs⟩ :: allVarRows target rs
    | _ => allVarRows target rs

def hitRows (xid : VarId) (k : CtorTag) (xs : List PVar) : List Row → List Row
  | []      => []
  | r :: rs =>
    let kx := pattToExpr (.pctr k (freshPattList xs))
    match r.patts with
    | .pctr k' pargs :: prest =>
      if k' == k then
        ⟨pargs ++ prest, bexprSub xid kx r.rhs⟩ :: hitRows xid k xs rs
      else
        hitRows xid k xs rs
    | .pvar pid _ :: prest =>
      let g := bexprSub pid (.var xid) r.rhs
      ⟨freshPattList xs ++ prest, bexprSub xid kx g⟩ :: hitRows xid k xs rs
    | [] => hitRows xid k xs rs

def missRows (k : CtorTag) : List Row → List Row
  | []      => []
  | r :: rs =>
    match r.patts with
    | .pctr k' _ :: _ =>
      if k' == k then missRows k rs else r :: missRows k rs
    | _ => r :: missRows k rs

def wrapLams : List PVar → FlatTree → FlatTree
  | [],      t => t
  | v :: vs, t => .lam v.id v.q (wrapLams vs t)

def updateVarQ (id : VarId) (q : Quan) : List PVar → List PVar
  | []      => []
  | v :: vs => (if v.id == id then { v with q := q } else v) :: updateVarQ id q vs

def findVarIdx (id : VarId) : List PVar → Option (Nat × PVar)
  | []      => none
  | v :: vs =>
    if v.id == id then some (0, v)
    else (findVarIdx id vs).map fun (j, w) => (j + 1, w)

-- ============================================================================
-- 3. Termination Proofs for Lexicographic Measure (rowsCtrCount, scruts, vars)
-- ============================================================================

theorem pattCtrCountList_append (a b : List Patt) :
    pattCtrCount.pattCtrCountList (a ++ b) =
      pattCtrCount.pattCtrCountList a + pattCtrCount.pattCtrCountList b := by
  induction a with
  | nil => simp [pattCtrCount.pattCtrCountList]
  | cons p ps ih => simp [pattCtrCount.pattCtrCountList, ih]; omega

theorem pattCtrCountList_fresh (xs : List PVar) :
    pattCtrCount.pattCtrCountList (freshPattList xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [freshPattList, pattCtrCount.pattCtrCountList, pattCtrCount, ih]

theorem rowsCtrCount_allVar_le (target : VarId) (rs : List Row) :
    rowsCtrCount (allVarRows target rs) ≤ rowsCtrCount rs := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    cases hp : r.patts with
    | nil => simp [allVarRows, rowsCtrCount, hp]; omega
    | cons p prest =>
      cases p with
      | pvar pid pq =>
        simp [allVarRows, rowsCtrCount, hp, pattCtrCount.pattCtrCountList, pattCtrCount]
        exact ih
      | pctr k args =>
        simp [allVarRows, rowsCtrCount, hp]
        omega

theorem rowsCtrCount_hit_le (xid : VarId) (k : CtorTag) (xs : List PVar) (rs : List Row) :
    rowsCtrCount (hitRows xid k xs rs) ≤ rowsCtrCount rs := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    cases hp : r.patts with
    | nil => simp [hitRows, rowsCtrCount, hp, pattCtrCount.pattCtrCountList]; exact ih
    | cons p prest =>
      cases p with
      | pvar pid pq =>
        simp only [hitRows, hp, rowsCtrCount, pattCtrCount.pattCtrCountList, pattCtrCount,
          pattCtrCountList_append, pattCtrCountList_fresh]
        omega
      | pctr k' pargs =>
        by_cases hk : k' == k
        · simp only [hitRows, hp, hk, ↓reduceIte, rowsCtrCount, pattCtrCount.pattCtrCountList,
            pattCtrCount, pattCtrCountList_append]
          omega
        · simp only [hitRows, hp, hk, Bool.false_eq_true, ↓reduceIte, rowsCtrCount,
            pattCtrCount.pattCtrCountList]
          omega

theorem rowsCtrCount_hit_lt (xid : VarId) (k : CtorTag) (xs : List PVar) (rs : List Row)
    {cargs : List Patt} (hfind : findFirstCtrCol0 rs = some (k, cargs)) :
    rowsCtrCount (hitRows xid k xs rs) < rowsCtrCount rs := by
  induction rs with
  | nil => simp [findFirstCtrCol0] at hfind
  | cons r rs ih =>
    cases hp : r.patts with
    | nil =>
      simp only [findFirstCtrCol0, hp] at hfind
      simp only [hitRows, hp, rowsCtrCount, pattCtrCount.pattCtrCountList]
      have := ih hfind; omega
    | cons p prest =>
      cases p with
      | pvar pid pq =>
        simp only [findFirstCtrCol0, hp] at hfind
        simp only [hitRows, hp, rowsCtrCount, pattCtrCount.pattCtrCountList, pattCtrCount,
          pattCtrCountList_append, pattCtrCountList_fresh]
        have := ih hfind; omega
      | pctr k' pargs =>
        simp only [findFirstCtrCol0, hp, Option.some.injEq, Prod.mk.injEq] at hfind
        obtain ⟨rfl, rfl⟩ := hfind
        simp only [hitRows, hp, beq_self_eq_true, ↓reduceIte, rowsCtrCount,
          pattCtrCount.pattCtrCountList, pattCtrCount, pattCtrCountList_append]
        have := rowsCtrCount_hit_le xid k' xs rs
        omega

theorem rowsCtrCount_miss_le (k : CtorTag) (rs : List Row) :
    rowsCtrCount (missRows k rs) ≤ rowsCtrCount rs := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    cases hp : r.patts with
    | nil => simp [missRows, rowsCtrCount, hp]; exact ih
    | cons p prest =>
      cases p with
      | pvar _ _ => simp [missRows, rowsCtrCount, hp]; omega
      | pctr k' _ =>
        by_cases hk : k' == k
        · simp [missRows, hp, hk, rowsCtrCount]; omega
        · simp [missRows, hp, hk, rowsCtrCount]; omega

theorem rowsCtrCount_miss_lt (k : CtorTag) (rs : List Row)
    {cargs : List Patt} (hfind : findFirstCtrCol0 rs = some (k, cargs)) :
    rowsCtrCount (missRows k rs) < rowsCtrCount rs := by
  induction rs with
  | nil => simp [findFirstCtrCol0] at hfind
  | cons r rs ih =>
    cases hp : r.patts with
    | nil =>
      simp only [findFirstCtrCol0, hp] at hfind
      simp only [missRows, hp, rowsCtrCount, pattCtrCount.pattCtrCountList]
      have := ih hfind; omega
    | cons p prest =>
      cases p with
      | pvar _ _ =>
        simp only [findFirstCtrCol0, hp] at hfind
        simp only [missRows, hp, rowsCtrCount]
        have := ih hfind; omega
      | pctr k' pargs =>
        simp only [findFirstCtrCol0, hp, Option.some.injEq, Prod.mk.injEq] at hfind
        obtain ⟨rfl, rfl⟩ := hfind
        simp only [missRows, hp, beq_self_eq_true, ↓reduceIte, rowsCtrCount,
          pattCtrCount.pattCtrCountList, pattCtrCount]
        have := rowsCtrCount_miss_le k' rs
        omega

theorem findVarIdx_lt {id : VarId} {vars : List PVar} {j : Nat} {w : PVar}
    (h : findVarIdx id vars = some (j, w)) : j < vars.length := by
  induction vars generalizing j with
  | nil => simp [findVarIdx] at h
  | cons v vs ih =>
    simp only [findVarIdx] at h
    cases heq : (v.id == id)
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨⟨j', w'⟩, hj, hmk⟩ := h
      cases hmk
      have := ih hj; simp; omega
    · rw [heq] at h; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; simp

def LexMeasure (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨ (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

theorem match_flatten_terminates :
    (∀ (target : VarId) (rs : List Row) (s : VarId) (ss : List VarId) (vs : List PVar),
      rowsCtrCount (allVarRows target rs) = rowsCtrCount rs →
      LexMeasure (rowsCtrCount (allVarRows target rs), ss.length, (updateVarQ target (pattMark .Q0 rs) vs).length)
                 (rowsCtrCount rs, (s :: ss).length, vs.length)) ∧
    (∀ (xid : VarId) (k : CtorTag) (xs : List PVar) (rs : List Row) (cargs : List Patt) (ss : List VarId) (vs : List PVar),
      findFirstCtrCol0 rs = some (k, cargs) →
      LexMeasure (rowsCtrCount (hitRows xid k xs rs), (xs.map (·.id) ++ ss).length, (xs ++ vs).length)
                 (rowsCtrCount rs, (xid :: ss).length, (⟨xid, .Q1⟩ :: vs).length)) ∧
    (∀ (k : CtorTag) (rs : List Row) (cargs : List Patt) (scruts : List VarId) (vars : List PVar),
      findFirstCtrCol0 rs = some (k, cargs) →
      LexMeasure (rowsCtrCount (missRows k rs), scruts.length, vars.length)
                 (rowsCtrCount rs, scruts.length, vars.length)) ∧
    (∀ (rs : List Row) (scruts : List VarId) (vars : List PVar) (n : Nat),
      0 < n → n ≤ vars.length →
      LexMeasure (rowsCtrCount rs, scruts.length, (vars.drop n).length)
                 (rowsCtrCount rs, scruts.length, vars.length)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro target rs s ss vs heq; right; left; exact ⟨heq, by simp⟩
  · intro xid k xs rs cargs ss vs hfind; left; exact rowsCtrCount_hit_lt xid k xs rs hfind
  · intro k rs cargs scruts vars hfind; left; exact rowsCtrCount_miss_lt k rs hfind
  · intro rs scruts vars n hn hle; right; right; refine ⟨rfl, rfl, ?_⟩; simp; omega

-- ============================================================================
-- 4. Total Terminating `matchFlatten` (Zero Fuel!)
-- ============================================================================

def matchFlatten (scruts : List VarId) (rows : List Row) (vars : List PVar) (next : VarId) : FlatTree :=
  match scruts with
  | [] =>
    match rows with
    | r :: _ => wrapLams vars (.ret r.rhs)
    | []     => .efq
  | scu :: srest =>
    match vars with
    | [] => .efq
    | x :: vrest =>
      match hctr : findFirstCtrCol0 rows with
      | none =>
        let _ := hctr
        match rows with
        | [] => .efq
        | r0 :: rrest =>
          match findVarIdx scu (x :: vrest) with
          | some (_, v) =>
            let wq := pattMark v.q (r0 :: rrest)
            let rs := allVarRows v.id (r0 :: rrest)
            matchFlatten srest rs (updateVarQ v.id wq (x :: vrest)) next
          | none => .efq
      | some (k, cargs) =>
        match hidx : findVarIdx scu (x :: vrest) with
        | some (0, _) =>
          let xq := pattMark x.q rows
          let (xs, next') := mkFreshVars next xq cargs
          let ps := hitRows x.id k xs rows
          let pe := xs.map (·.id) ++ srest
          let pv := xs ++ vrest
          let pt := matchFlatten pe ps pv next'
          let ds := missRows k rows
          let dt := matchFlatten (scu :: srest) ds (x :: vrest) next'
          .mat k cargs.length pt dt
        | some (j + 1, _) =>
          have _ : j + 1 < (x :: vrest).length := findVarIdx_lt hidx
          let prefixVars := (x :: vrest).take (j + 1)
          let restVars   := (x :: vrest).drop (j + 1)
          wrapLams prefixVars (matchFlatten (scu :: srest) rows restVars next)
        | none => .efq
termination_by (rowsCtrCount rows, scruts.length, vars.length)
decreasing_by
  · have hle := rowsCtrCount_allVar_le v.id (r0 :: rrest)
    cases Nat.lt_or_eq_of_le hle with
    | inl hlt => exact Prod.Lex.left _ _ hlt
    | inr heq =>
      rw [heq]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))
  · exact Prod.Lex.left _ _ (rowsCtrCount_hit_lt x.id k xs rows hctr)
  · exact Prod.Lex.left _ _ (rowsCtrCount_miss_lt k rows hctr)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp only [List.length_drop, List.length_cons]; omega))


theorem matchFlatten_allVar (scu : VarId) (srest : List VarId) (r0 : Row) (rrest : List Row)
    (x : PVar) (vrest : List PVar) (next : VarId) {j : Nat} {v : PVar}
    (hctr : findFirstCtrCol0 (r0 :: rrest) = none)
    (hf : findVarIdx scu (x :: vrest) = some (j, v)) :
    matchFlatten (scu :: srest) (r0 :: rrest) (x :: vrest) next =
      matchFlatten srest (allVarRows v.id (r0 :: rrest))
        (updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest)) next := by
  conv => lhs; unfold matchFlatten
  dsimp only
  split
  · rw [hf]
  · rename_i k cargs hc; rw [hctr] at hc; cases hc

theorem matchFlatten_nil_rows (scu : VarId) (srest : List VarId) (x : PVar) (vrest : List PVar) (next : VarId) :
    matchFlatten (scu :: srest) [] (x :: vrest) next = .efq := by
  conv => lhs; unfold matchFlatten
  rfl

theorem matchFlatten_allVar_none (scu : VarId) (srest : List VarId) (r0 : Row) (rrest : List Row)
    (x : PVar) (vrest : List PVar) (next : VarId)
    (hctr : findFirstCtrCol0 (r0 :: rrest) = none)
    (hf : findVarIdx scu (x :: vrest) = none) :
    matchFlatten (scu :: srest) (r0 :: rrest) (x :: vrest) next = .efq := by
  conv => lhs; unfold matchFlatten
  dsimp only
  split
  · rw [hf]
  · rename_i k cargs hc; rw [hctr] at hc; cases hc

theorem matchFlatten_hit (scu : VarId) (srest : List VarId) (rows : List Row)
    (x : PVar) (vrest : List PVar) (next : VarId) {k : CtorTag} {cargs : List Patt} {w : PVar}
    (hctr : findFirstCtrCol0 rows = some (k, cargs))
    (hf : findVarIdx scu (x :: vrest) = some (0, w)) :
    matchFlatten (scu :: srest) rows (x :: vrest) next =
      let (xs, next') := mkFreshVars next (pattMark x.q rows) cargs
      .mat k cargs.length
        (matchFlatten (xs.map (·.id) ++ srest) (hitRows x.id k xs rows) (xs ++ vrest) next')
        (matchFlatten (scu :: srest) (missRows k rows) (x :: vrest) next') := by
  conv => lhs; unfold matchFlatten
  dsimp only
  split
  · rename_i hc; rw [hctr] at hc; cases hc
  · rename_i k' cargs' hc
    rw [hctr] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    split
    · rfl
    · rename_i _ _ hf'; rw [hf] at hf'; cases hf'
    · rename_i hf'; rw [hf] at hf'; cases hf'

theorem matchFlatten_skip (scu : VarId) (srest : List VarId) (rows : List Row)
    (x : PVar) (vrest : List PVar) (next : VarId) {k : CtorTag} {cargs : List Patt} {j : Nat} {w : PVar}
    (hctr : findFirstCtrCol0 rows = some (k, cargs))
    (hf : findVarIdx scu (x :: vrest) = some (j + 1, w)) :
    matchFlatten (scu :: srest) rows (x :: vrest) next =
      wrapLams ((x :: vrest).take (j + 1))
        (matchFlatten (scu :: srest) rows ((x :: vrest).drop (j + 1)) next) := by
  conv => lhs; unfold matchFlatten
  dsimp only
  split
  · rename_i hc; rw [hctr] at hc; cases hc
  · rename_i k' cargs' hc
    rw [hctr] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    split
    · rename_i hf'; rw [hf] at hf'; cases hf'
    · rename_i j' _ hf'
      rw [hf] at hf'; simp only [Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨hjeq, _⟩ := hf'; cases hjeq; rfl
    · rename_i hf'; rw [hf] at hf'; cases hf'

theorem matchFlatten_ctr_none (scu : VarId) (srest : List VarId) (rows : List Row)
    (x : PVar) (vrest : List PVar) (next : VarId) {k : CtorTag} {cargs : List Patt}
    (hctr : findFirstCtrCol0 rows = some (k, cargs))
    (hf : findVarIdx scu (x :: vrest) = none) :
    matchFlatten (scu :: srest) rows (x :: vrest) next = .efq := by
  conv => lhs; unfold matchFlatten
  dsimp only
  split
  · rename_i hc; rw [hctr] at hc; cases hc
  · rename_i k' cargs' hc
    rw [hctr] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    split
    · rename_i hf'; rw [hf] at hf'; cases hf'
    · rename_i _ _ hf'; rw [hf] at hf'; cases hf'
    · rfl


abbrev TriLex : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem triLex_wf : WellFounded TriLex :=
  (inferInstance : WellFoundedRelation (Nat × Nat × Nat)).wf

theorem match_wf_ind {P : List VarId → List Row → List PVar → Prop}
    (step : ∀ scruts rows vars,
      (∀ scruts' rows' vars',
        TriLex (rowsCtrCount rows', scruts'.length, vars'.length)
               (rowsCtrCount rows, scruts.length, vars.length) →
        P scruts' rows' vars') →
      P scruts rows vars) :
    ∀ scruts rows vars, P scruts rows vars := by
  intro scruts rows vars
  generalize hm : (rowsCtrCount rows, scruts.length, vars.length) = m
  induction m using triLex_wf.induction generalizing scruts rows vars with
  | h m ih =>
    subst hm
    exact step scruts rows vars (fun s' r' v' hlt => ih _ hlt s' r' v' rfl)

theorem triLex_allVar (target : VarId) (rs : List Row) (s : VarId) (ss : List VarId) (vs vs' : List PVar) :
    TriLex (rowsCtrCount (allVarRows target rs), ss.length, vs'.length)
           (rowsCtrCount rs, (s :: ss).length, vs.length) := by
  have hle := rowsCtrCount_allVar_le target rs
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt => exact Prod.Lex.left _ _ hlt
  | inr heq => rw [heq]; exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))

-- ============================================================================
-- 5. Well-Formedness & First-Row-Wins Semantic Soundness (`match_flatten_sound`)
-- ============================================================================

abbrev ArityMap := CtorTag → Nat

def wfVal (ar : ArityMap) : CVal → Prop
  | .ctr k fields => fields.length = ar k ∧ wfValList ar fields
where
  wfValList (ar : ArityMap) : List CVal → Prop
    | []      => True
    | v :: vs => wfVal ar v ∧ wfValList ar vs

def wfPatt (ar : ArityMap) : Patt → Prop
  | .pvar _ _     => True
  | .pctr k args  => args.length = ar k ∧ wfPattList ar args
where
  wfPattList (ar : ArityMap) : List Patt → Prop
    | []      => True
    | p :: ps => wfPatt ar p ∧ wfPattList ar ps

def pattIds : Patt → List VarId
  | .pvar id _    => [id]
  | .pctr _ args  => pattIdsList args
where
  pattIdsList : List Patt → List VarId
    | []      => []
    | p :: ps => pattIds p ++ pattIdsList ps

def bexprIds : BExpr → List VarId
  | .var id       => [id]
  | .ctr _ args   => bexprIdsList args
where
  bexprIdsList : List BExpr → List VarId
    | []      => []
    | e :: es => bexprIds e ++ bexprIdsList es

def rowDisj : List VarId → List Patt → List VarId → Prop
  | [], [], _ => True
  | s :: ss, .pvar id _ :: ps, vs => (id ∈ vs → id = s) ∧ rowDisj ss ps vs
  | _ :: ss, .pctr _ args :: ps, vs =>
    (∀ id ∈ pattIds.pattIdsList args, id ∉ vs) ∧ rowDisj ss ps vs
  | _, _, _ => False

def rowWf (ar : ArityMap) (scruts : List VarId) (vs : List VarId) (bound : VarId) (r : Row) : Prop :=
  r.patts.length = scruts.length ∧
  wfPatt.wfPattList ar r.patts ∧
  (∀ id ∈ pattIds.pattIdsList r.patts, id < bound) ∧
  (∀ id ∈ bexprIds r.rhs, id < bound) ∧
  (pattIds.pattIdsList r.patts).Nodup ∧
  rowDisj scruts r.patts vs

inductive SubScrut : List VarId → List PVar → Prop
  | nil (vars : List PVar) : SubScrut [] vars
  | keep {x : PVar} {ss : List VarId} {vs : List PVar} :
      SubScrut ss vs → SubScrut (x.id :: ss) (x :: vs)
  | skip {x : PVar} {ss : List VarId} {vs : List PVar} :
      SubScrut ss vs → SubScrut ss (x :: vs)

def pickScruts : List VarId → List PVar → List CVal → List CVal
  | [], _, _ => []
  | s :: ss, v :: vs, x :: xs =>
    if s == v.id then x :: pickScruts ss vs xs else pickScruts (s :: ss) vs xs
  | _, _, _ => []

def bindVars (env : Env) : List PVar → List CVal → Env
  | v :: vs, x :: xs => bindVars (envSet env v.id x) vs xs
  | _, _ => env

theorem envSet_ne (env : Env) {id x : VarId} (h : x ≠ id) (v : CVal) :
    envSet env id v x = env x := by
  simp [envSet, beq_false_of_ne h]

theorem envSet_comm (env : Env) {a b : VarId} (hne : a ≠ b) (va vb : CVal) :
    envSet (envSet env a va) b vb = envSet (envSet env b vb) a va := by
  funext x
  by_cases hxa : x = a
  · subst hxa; simp [envSet, beq_false_of_ne hne]
  · by_cases hxb : x = b
    · subst hxb; simp [envSet, beq_false_of_ne (Ne.symm hne)]
    · simp [envSet, beq_false_of_ne hxa, beq_false_of_ne hxb]

theorem envSetList_append (env : Env) (a b : List (VarId × CVal)) :
    envSetList env (a ++ b) = envSetList (envSetList env a) b := by
  induction a generalizing env with
  | nil => rfl
  | cons p ps ih => exact ih (envSet env p.1 p.2)

theorem envSetList_comm (env : Env) {id : VarId} {v : CVal} (bs : List (VarId × CVal))
    (hnot : ∀ p ∈ bs, p.1 ≠ id) :
    envSetList (envSet env id v) bs = envSet (envSetList env bs) id v := by
  induction bs generalizing env with
  | nil => rfl
  | cons p ps ih =>
    simp only [envSetList]
    have hne : id ≠ p.1 := Ne.symm (hnot p (.head _))
    rw [envSet_comm env hne, ih (envSet env p.1 p.2) (fun q hq => hnot q (.tail _ hq))]

theorem envSetList_not_mem (env : Env) (bs : List (VarId × CVal)) {id : VarId}
    (hnot : ∀ p ∈ bs, p.1 ≠ id) :
    envSetList env bs id = env id := by
  induction bs generalizing env with
  | nil => rfl
  | cons p ps ih =>
    simp only [envSetList]
    rw [ih (envSet env p.1 p.2) (fun q hq => hnot q (.tail _ hq))]
    exact envSet_ne env (Ne.symm (hnot p (.head _))) p.2

theorem envSetList_congr {e1 e2 : Env} (bs : List (VarId × CVal)) {id : VarId}
    (h : e1 id = e2 id) : envSetList e1 bs id = envSetList e2 bs id := by
  induction bs generalizing e1 e2 with
  | nil => exact h
  | cons p ps ih =>
    simp only [envSetList]
    apply ih
    by_cases heq : id = p.1
    · subst heq; simp [envSet]
    · simp [envSet, beq_false_of_ne heq, h]

theorem evalBExpr_agree {e1 e2 : Env} :
    ∀ e : BExpr, (∀ id ∈ bexprIds e, e1 id = e2 id) → evalBExpr e1 e = evalBExpr e2 e := by
  intro e h
  match e with
  | .var id => exact h id (.head _)
  | .ctr tag args => simp only [evalBExpr]; congr 1; exact evalBExprList_agree args h
where
  evalBExprList_agree {e1 e2 : Env} :
      ∀ es : List BExpr, (∀ id ∈ bexprIds.bexprIdsList es, e1 id = e2 id) →
        evalBExpr.evalBExprList e1 es = evalBExpr.evalBExprList e2 es
    | [], _ => rfl
    | e :: es, h => by
      simp only [evalBExpr.evalBExprList]
      rw [evalBExpr_agree e (fun id hid => h id (List.mem_append_left _ hid)),
          evalBExprList_agree es (fun id hid => h id (List.mem_append_right _ hid))]

theorem evalBExpr_sub {env : Env} {id : VarId} {rep : BExpr} {v : CVal}
    (hrep : evalBExpr env rep = some v) :
    ∀ e : BExpr, evalBExpr env (bexprSub id rep e) = evalBExpr (envSet env id v) e := by
  intro e
  match e with
  | .var x =>
    by_cases hx : x = id
    · subst hx; simp [bexprSub, evalBExpr, hrep, envSet]
    · simp [bexprSub, beq_false_of_ne hx, evalBExpr, envSet]
  | .ctr tag args => simp only [bexprSub, evalBExpr]; congr 1; exact evalBExprList_sub hrep args
where
  evalBExprList_sub {env : Env} {id : VarId} {rep : BExpr} {v : CVal}
      (hrep : evalBExpr env rep = some v) :
      ∀ es : List BExpr,
        evalBExpr.evalBExprList env (bexprSub.bexprSubList id rep es) =
          evalBExpr.evalBExprList (envSet env id v) es
    | [] => rfl
    | e :: es => by
      simp only [bexprSub.bexprSubList, evalBExpr.evalBExprList]
      rw [evalBExpr_sub hrep e, evalBExprList_sub hrep es]

theorem pattMatches_mem_ids :
    ∀ (p : Patt) {v : CVal} {bs : List (VarId × CVal)},
      pattMatches p v = some bs → ∀ pair ∈ bs, pair.1 ∈ pattIds p
  | .pvar id _, _, _, h, pair, hmem => by
    simp only [pattMatches, Option.some.injEq] at h; subst h
    simp only [List.mem_singleton] at hmem; subst hmem; exact .head _
  | .pctr k ps, .ctr k' vs, _, h, pair, hmem => by
    simp only [pattMatches] at h
    split at h
    · exact pattMatchesList_mem_ids ps h pair hmem
    · cases h
where
  pattMatchesList_mem_ids :
      ∀ (ps : List Patt) {vs : List CVal} {bs : List (VarId × CVal)},
        pattMatches.pattMatchesList ps vs = some bs →
        ∀ pair ∈ bs, pair.1 ∈ pattIds.pattIdsList ps
    | [], [], _, h, _, hmem => by
      simp only [pattMatches.pattMatchesList, Option.some.injEq] at h; subst h; cases hmem
    | p :: ps, v :: vs, _, h, pair, hmem => by
      simp only [pattMatches.pattMatchesList, bind, Option.bind] at h
      cases h1 : pattMatches p v with
      | none => rw [h1] at h; cases h
      | some b1 =>
        rw [h1] at h
        cases h2 : pattMatches.pattMatchesList ps vs with
        | none => rw [h2] at h; cases h
        | some b2 =>
          rw [h2] at h; simp only [Option.some.injEq] at h; subst h
          cases List.mem_append.1 hmem with
          | inl hm => exact List.mem_append_left _ (pattMatches_mem_ids p h1 pair hm)
          | inr hm => exact List.mem_append_right _ (pattMatchesList_mem_ids ps h2 pair hm)
    | [], _ :: _, _, h, _, _ => by cases h
    | _ :: _, [], _, h, _, _ => by cases h

theorem pattMatchesList_append {p1 p2 : List Patt} {v1 v2 : List CVal}
    (hlen : p1.length = v1.length) :
    pattMatches.pattMatchesList (p1 ++ p2) (v1 ++ v2) =
      (do let b1 ← pattMatches.pattMatchesList p1 v1
          let b2 ← pattMatches.pattMatchesList p2 v2
          some (b1 ++ b2)) := by
  induction p1 generalizing v1 with
  | nil =>
    cases v1 with
    | nil => simp [pattMatches.pattMatchesList]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases v1 with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.cons_append, pattMatches.pattMatchesList, bind, Option.bind]
      cases h1 : pattMatches p v with
      | none => rfl
      | some b1 =>
        rw [ih (Nat.succ.inj hlen)]
        cases h2 : pattMatches.pattMatchesList ps vs with
        | none => rfl
        | some b2 =>
          cases h3 : pattMatches.pattMatchesList p2 v2 with
          | none => rfl
          | some b3 => simp [List.append_assoc]

theorem evalTree_wrapLams (env : Env) (vs : List PVar) (t : FlatTree) (xs : List CVal)
    (hlen : vs.length ≤ xs.length) :
    evalTree env (wrapLams vs t) xs =
      evalTree (bindVars env vs (xs.take vs.length)) t (xs.drop vs.length) := by
  induction vs generalizing env xs with
  | nil => simp [wrapLams, bindVars]
  | cons v vs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [wrapLams, evalTree, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
        bindVars]
      exact ih (envSet env v.id x) xs (Nat.le_of_succ_le_succ hlen)

theorem bindVars_take_drop (env : Env) (vs : List PVar) (xs : List CVal) (n : Nat) :
    bindVars (bindVars env (vs.take n) (xs.take n)) (vs.drop n) (xs.drop n) =
      bindVars env vs xs := by
  induction n generalizing env vs xs with
  | zero => simp [bindVars]
  | succ n ih =>
    cases vs with
    | nil => simp [bindVars]
    | cons v vs =>
      cases xs with
      | nil => simp [bindVars]
      | cons x xs =>
        simp only [List.take_succ_cons, List.drop_succ_cons, bindVars]
        exact ih (envSet env v.id x) vs xs

theorem mkFreshVars_spec (next : VarId) (xq : Quan) (ps : List Patt) :
    let (xs, next') := mkFreshVars next xq ps
    xs.length = ps.length ∧
    next' = next + ps.length ∧
    (∀ v ∈ xs, next ≤ v.id ∧ v.id < next') ∧
    (xs.map (·.id)).Nodup := by
  induction ps generalizing next with
  | nil => simp [mkFreshVars]
  | cons p ps ih =>
    simp only [mkFreshVars]
    have h := ih (next + 1)
    rcases heq : mkFreshVars (next + 1) xq ps with ⟨rest, next'⟩
    rw [heq] at h; dsimp only at h
    obtain ⟨hlen, hnext, hrange, hnd⟩ := h
    refine ⟨by simp [hlen], by simp [List.length_cons]; omega, ?_, ?_⟩
    · intro v hv
      cases hv with
      | head _ => exact ⟨Nat.le_refl _, by dsimp only; omega⟩
      | tail _ hmem =>
        have ⟨h1, h2⟩ := hrange v hmem
        exact ⟨by omega, h2⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      obtain ⟨v, hv, hvid⟩ := List.mem_map.1 hmem
      have ⟨h1, _⟩ := hrange v hv
      omega

theorem bindVars_lookup_head (env : Env) (x : PVar) (vs : List PVar) (v : CVal) (vals : List CVal)
    (hnot : x.id ∉ vs.map (·.id)) :
    bindVars (envSet env x.id v) vs vals x.id = some v := by
  induction vs generalizing env vals with
  | nil => simp [bindVars, envSet]
  | cons w ws ih =>
    cases vals with
    | nil => simp [bindVars, envSet]
    | cons y ys =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [bindVars]
      rw [envSet_comm env hnot.1, ih (envSet env w.id y) ys hnot.2]

theorem bindVars_not_mem (env : Env) (vs : List PVar) (vals : List CVal) {id : VarId}
    (hnot : id ∉ vs.map (·.id)) :
    bindVars env vs vals id = env id := by
  induction vs generalizing env vals with
  | nil => rfl
  | cons v vs ih =>
    cases vals with
    | nil => rfl
    | cons x xs =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [bindVars]
      rw [ih (envSet env v.id x) xs hnot.2, envSet_ne env hnot.1]

theorem bindVars_append (env : Env) (a b : List PVar) (va vb : List CVal)
    (hlen : a.length = va.length) :
    bindVars env (a ++ b) (va ++ vb) = bindVars (bindVars env a va) b vb := by
  induction a generalizing env va with
  | nil =>
    cases va with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases va with
    | nil => simp at hlen
    | cons f fs =>
      simp only [List.cons_append, bindVars]
      exact ih (envSet env x.id f) fs (Nat.succ.inj hlen)

theorem bindVars_congr {e1 e2 : Env} (vs : List PVar) (vals : List CVal) {id : VarId}
    (h : e1 id = e2 id) : bindVars e1 vs vals id = bindVars e2 vs vals id := by
  induction vs generalizing e1 e2 vals with
  | nil => exact h
  | cons v vs ih =>
    cases vals with
    | nil => exact h
    | cons x xs =>
      simp only [bindVars]
      apply ih
      by_cases heq : id = v.id
      · subst heq; simp [envSet]
      · simp [envSet, beq_false_of_ne heq, h]

theorem bindVars_eval_fresh (env : Env) (xs : List PVar) (fields : List CVal)
    (hlen : xs.length = fields.length) (hnd : (xs.map (·.id)).Nodup) :
    evalBExpr.evalBExprList (bindVars env xs fields) (pattToExpr.pattToExprList (freshPattList xs)) =
      some fields := by
  induction xs generalizing env fields with
  | nil =>
    cases fields with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases fields with
    | nil => simp at hlen
    | cons f fs =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [freshPattList, pattToExpr.pattToExprList, pattToExpr, evalBExpr.evalBExprList,
        evalBExpr, bindVars, bind, Option.bind]
      rw [bindVars_lookup_head env x xs f fs hnd.1, ih (envSet env x.id f) fs (Nat.succ.inj hlen) hnd.2]

theorem evalBExprList_fresh_agree {e1 e2 : Env} (xs : List PVar)
    (h : ∀ v ∈ xs, e1 v.id = e2 v.id) :
    evalBExpr.evalBExprList e1 (pattToExpr.pattToExprList (freshPattList xs)) =
      evalBExpr.evalBExprList e2 (pattToExpr.pattToExprList (freshPattList xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [freshPattList, pattToExpr.pattToExprList, pattToExpr, evalBExpr.evalBExprList,
      evalBExpr]
    rw [h x (.head _), ih (fun v hv => h v (.tail _ hv))]

theorem pattMatchesList_fresh (xs : List PVar) (fields : List CVal)
    (hlen : xs.length = fields.length) :
    pattMatches.pattMatchesList (freshPattList xs) fields = some ((xs.map (·.id)).zip fields) := by
  induction xs generalizing fields with
  | nil =>
    cases fields with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases fields with
    | nil => simp at hlen
    | cons f fs =>
      simp only [freshPattList, pattMatches.pattMatchesList, pattMatches, bind, Option.bind]
      rw [ih fs (Nat.succ.inj hlen)]
      rfl

theorem envSetList_zip_eq_bindVars (env : Env) (xs : List PVar) (fields : List CVal) :
    envSetList env ((xs.map (·.id)).zip fields) = bindVars env xs fields := by
  induction xs generalizing env fields with
  | nil => simp [envSetList, bindVars]
  | cons x xs ih =>
    cases fields with
    | nil => simp [envSetList, bindVars]
    | cons f fs =>
      simp only [List.map_cons, List.zip_cons_cons, envSetList, bindVars]
      exact ih (envSet env x.id f) fs

theorem subScrut_mem {ss : List VarId} {vs : List PVar} (h : SubScrut ss vs) :
    ∀ s ∈ ss, s ∈ vs.map (·.id) := by
  induction h with
  | nil _ => intro s hs; cases hs
  | keep _ ih =>
    intro s hs
    cases hs with
    | head _ => exact .head _
    | tail _ hm => exact .tail _ (ih s hm)
  | skip _ ih => intro s hs; exact .tail _ (ih s hs)

theorem subScrut_nodup {ss : List VarId} {vs : List PVar} (h : SubScrut ss vs)
    (hnd : (vs.map (·.id)).Nodup) : ss.Nodup := by
  induction h with
  | nil _ => exact List.nodup_nil
  | keep h' ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact List.nodup_cons.2 ⟨fun hm => hnd.1 (subScrut_mem h' _ hm), ih hnd.2⟩
  | skip _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact ih hnd.2

theorem subScrut_updateVarQ {ss : List VarId} {vs : List PVar} (id : VarId) (q : Quan)
    (h : SubScrut ss vs) : SubScrut ss (updateVarQ id q vs) := by
  induction h with
  | nil _ => exact .nil _
  | @keep x ss vs _ ih =>
    simp only [updateVarQ]
    by_cases heq : x.id == id
    · simp only [heq, ↓reduceIte]
      exact @SubScrut.keep { x with q := q } ss (updateVarQ id q vs) ih
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact .keep ih
  | @skip x ss vs _ ih =>
    simp only [updateVarQ]
    exact .skip ih

theorem updateVarQ_map_id (id : VarId) (q : Quan) (vs : List PVar) :
    (updateVarQ id q vs).map (·.id) = vs.map (·.id) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [updateVarQ, List.map_cons]
    by_cases heq : v.id == id <;> simp [heq, ih]

theorem updateVarQ_length (id : VarId) (q : Quan) (vs : List PVar) :
    (updateVarQ id q vs).length = vs.length := by
  have := congrArg List.length (updateVarQ_map_id id q vs)
  simpa using this

theorem bindVars_updateVarQ (env : Env) (id : VarId) (q : Quan) (vs : List PVar) (vals : List CVal) :
    bindVars env (updateVarQ id q vs) vals = bindVars env vs vals := by
  induction vs generalizing env vals with
  | nil => rfl
  | cons v vs ih =>
    cases vals with
    | nil => simp [updateVarQ, bindVars]
    | cons x xs =>
      simp only [updateVarQ, bindVars]
      by_cases heq : v.id == id <;> simp [heq, ih]

theorem pickScruts_updateVarQ (ss : List VarId) (id : VarId) (q : Quan)
    (vs : List PVar) (vals : List CVal) :
    pickScruts ss (updateVarQ id q vs) vals = pickScruts ss vs vals := by
  induction vs generalizing ss vals with
  | nil => cases ss <;> rfl
  | cons v vs ih =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      cases vals with
      | nil => simp [updateVarQ, pickScruts]
      | cons x xs =>
        simp only [updateVarQ, pickScruts]
        by_cases heq : v.id == id <;> simp [heq, ih]

theorem findVarIdx_of_mem {id : VarId} {vs : List PVar} (hmem : id ∈ vs.map (·.id)) :
    ∃ j w, findVarIdx id vs = some (j, w) ∧ w.id = id := by
  induction vs with
  | nil => cases hmem
  | cons v vs ih =>
    by_cases heq : v.id = id
    · exact ⟨0, v, by simp [findVarIdx, heq], heq⟩
    · simp only [List.map_cons, List.mem_cons] at hmem
      cases hmem with
      | inl h => exact absurd h.symm heq
      | inr hm =>
        obtain ⟨j, w, hf, hid⟩ := ih hm
        exact ⟨j + 1, w, by simp [findVarIdx, beq_false_of_ne heq, hf], hid⟩

theorem findVarIdx_succ_spec {id : VarId} {x : PVar} {vs : List PVar} {j : Nat} {w : PVar}
    (h : findVarIdx id (x :: vs) = some (j + 1, w)) :
    x.id ≠ id ∧ findVarIdx id vs = some (j, w) := by
  simp only [findVarIdx] at h
  by_cases heq : x.id = id
  · simp [heq] at h
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨⟨j', w'⟩, hf, hmk⟩ := h
    cases hmk
    exact ⟨heq, hf⟩

theorem subScrut_drop_findVarIdx {s : VarId} {ss : List VarId} {vs : List PVar}
    {j : Nat} {w : PVar} (hsub : SubScrut (s :: ss) vs)
    (hnd : (vs.map (·.id)).Nodup) (hf : findVarIdx s vs = some (j, w)) :
    SubScrut (s :: ss) (vs.drop j) ∧
    (∀ vals, vs.length = vals.length →
      pickScruts (s :: ss) vs vals = pickScruts (s :: ss) (vs.drop j) (vals.drop j)) := by
  induction j generalizing vs with
  | zero => simp only [List.drop_zero]; exact ⟨hsub, fun _ _ => trivial⟩
  | succ j ih =>
    cases vs with
    | nil => simp [findVarIdx] at hf
    | cons x vs =>
      obtain ⟨hne, hf'⟩ := findVarIdx_succ_spec hf
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases hsub with
      | keep _ => exact absurd rfl hne
      | skip hsub' =>
        obtain ⟨h1, h2⟩ := ih hsub' hnd.2 hf'
        refine ⟨h1, ?_⟩
        intro vals hlen
        cases vals with
        | nil => simp at hlen
        | cons val vals =>
          simp only [pickScruts, beq_false_of_ne (Ne.symm hne), Bool.false_eq_true, ↓reduceIte,
            List.drop_succ_cons]
          exact h2 vals (Nat.succ.inj hlen)

theorem subScrut_tail {s : VarId} {ss : List VarId} {vs : List PVar}
    (h : SubScrut (s :: ss) vs) : SubScrut ss vs := by
  induction vs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | keep h' => exact .skip h'
    | skip h' => exact .skip (ih h')

theorem bindVars_lookup_of_mem {env : Env} {vs : List PVar} {vals : List CVal}
    {s : VarId} {ss : List VarId} (hsub : SubScrut (s :: ss) vs)
    (hnd : (vs.map (·.id)).Nodup) (hlen : vs.length = vals.length) :
    ∃ v rest, pickScruts (s :: ss) vs vals = v :: rest ∧
      bindVars env vs vals s = some v ∧
      pickScruts ss vs vals = rest := by
  induction vs generalizing env vals with
  | nil => cases hsub
  | cons x xs ih =>
    cases vals with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases hsub with
      | keep hsub' =>
        refine ⟨y, pickScruts ss xs ys, ?_, ?_, ?_⟩
        · simp [pickScruts]
        · exact bindVars_lookup_head env x xs y ys hnd.1
        · cases ss with
          | nil => simp [pickScruts]
          | cons s2 ss2 =>
            have hmem : s2 ∈ xs.map (·.id) := subScrut_mem hsub' s2 (.head _)
            have hne : s2 ≠ x.id := fun h => hnd.1 (h ▸ hmem)
            simp [pickScruts, beq_false_of_ne hne]
      | skip hsub' =>
        have hmem : s ∈ xs.map (·.id) := subScrut_mem hsub' s (.head _)
        have hne : s ≠ x.id := fun h => hnd.1 (h ▸ hmem)
        obtain ⟨v, rest, hp, hb, htail⟩ := ih hsub' hnd.2 (Nat.succ.inj hlen)
        refine ⟨v, rest, ?_, hb, ?_⟩
        · simp [pickScruts, beq_false_of_ne hne, hp]
        · cases ss with
          | nil => simp [pickScruts] at htail ⊢; exact htail
          | cons s2 ss2 =>
            have hmem2 : s2 ∈ xs.map (·.id) := subScrut_mem hsub' s2 (.tail _ (.head _))
            have hne2 : s2 ≠ x.id := fun h => hnd.1 (h ▸ hmem2)
            simp [pickScruts, beq_false_of_ne hne2, htail]

theorem pickScruts_append_fresh (xs : List PVar) (ss : List VarId) (vs : List PVar)
    (fields vals : List CVal) (hlen : xs.length = fields.length) :
    pickScruts (xs.map (·.id) ++ ss) (xs ++ vs) (fields ++ vals) =
      fields ++ pickScruts ss vs vals := by
  induction xs generalizing fields with
  | nil =>
    cases fields with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases fields with
    | nil => simp at hlen
    | cons f fs => simp [pickScruts, ih fs (Nat.succ.inj hlen)]

theorem subScrut_append_fresh (xs : List PVar) {ss : List VarId} {vs : List PVar}
    (hsub : SubScrut ss vs) : SubScrut (xs.map (·.id) ++ ss) (xs ++ vs) := by
  induction xs with
  | nil => exact hsub
  | cons x xs ih => exact .keep ih

theorem wfValList_append {ar : ArityMap} {a b : List CVal}
    (ha : wfVal.wfValList ar a) (hb : wfVal.wfValList ar b) :
    wfVal.wfValList ar (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons _ _ ih => exact ⟨ha.1, ih ha.2⟩

theorem wfPattList_append {ar : ArityMap} {a b : List Patt}
    (ha : wfPatt.wfPattList ar a) (hb : wfPatt.wfPattList ar b) :
    wfPatt.wfPattList ar (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons _ _ ih => exact ⟨ha.1, ih ha.2⟩

theorem wfPattList_fresh (ar : ArityMap) (xs : List PVar) :
    wfPatt.wfPattList ar (freshPattList xs) := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

theorem pattIdsList_append (a b : List Patt) :
    pattIds.pattIdsList (a ++ b) = pattIds.pattIdsList a ++ pattIds.pattIdsList b := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp [pattIds.pattIdsList, ih, List.append_assoc]

theorem pattIdsList_fresh (xs : List PVar) :
    pattIds.pattIdsList (freshPattList xs) = xs.map (·.id) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [freshPattList, pattIds.pattIdsList, pattIds, ih]

theorem freshPattList_length (xs : List PVar) : (freshPattList xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [freshPattList, ih]

theorem rowDisj_not_mem {ss : List VarId} {ps : List Patt} {vs : List VarId} {id : VarId}
    (hdisj : rowDisj ss ps vs) (hin : id ∈ vs) (hnot : id ∉ ss) :
    id ∉ pattIds.pattIdsList ps := by
  induction ss generalizing ps with
  | nil =>
    cases ps with
    | nil => simp [pattIds.pattIdsList]
    | cons _ _ => exact False.elim hdisj
  | cons s ss ih =>
    cases ps with
    | nil => exact False.elim hdisj
    | cons p ps =>
      simp only [List.mem_cons, not_or] at hnot
      cases p with
      | pvar pid _ =>
        simp only [rowDisj] at hdisj
        simp only [pattIds.pattIdsList, pattIds, List.singleton_append, List.mem_cons, not_or]
        exact ⟨fun heq => hnot.1 (heq.trans (hdisj.1 (heq ▸ hin))), ih hdisj.2 hnot.2⟩
      | pctr _ args =>
        simp only [rowDisj] at hdisj
        simp only [pattIds.pattIdsList, pattIds, List.mem_append, not_or]
        exact ⟨fun hm => hdisj.1 id hm hin, ih hdisj.2 hnot.2⟩

theorem rowDisj_mono {ss : List VarId} {ps : List Patt} {v1 v2 : List VarId}
    (h : rowDisj ss ps v1) (hsub : ∀ x ∈ v2, x ∈ v1) : rowDisj ss ps v2 := by
  induction ss generalizing ps with
  | nil => cases ps <;> exact h
  | cons s ss ih =>
    cases ps with
    | nil => exact h
    | cons p ps =>
      cases p with
      | pvar pid _ => exact ⟨fun hv => h.1 (hsub pid hv), ih h.2⟩
      | pctr _ args => exact ⟨fun id hid hv => h.1 id hid (hsub id hv), ih h.2⟩

theorem rowDisj_weaken_bound {ss : List VarId} {ps : List Patt} {v1 v2 : List VarId} {bound : VarId}
    (h : rowDisj ss ps v1)
    (hlt : ∀ id ∈ pattIds.pattIdsList ps, id < bound)
    (hsub : ∀ x ∈ v2, x < bound → x ∈ v1) : rowDisj ss ps v2 := by
  induction ss generalizing ps with
  | nil => cases ps <;> exact h
  | cons s ss ih =>
    cases ps with
    | nil => exact h
    | cons p ps =>
      cases p with
      | pvar pid _ =>
        refine ⟨fun hv => h.1 (hsub pid hv (hlt pid (by simp [pattIds.pattIdsList, pattIds]))),
          ih h.2 (fun id hid => hlt id (List.mem_append_right _ hid))⟩
      | pctr _ args =>
        refine ⟨fun id hid hv => h.1 id hid (hsub id hv (hlt id (List.mem_append_left _ hid))),
          ih h.2 (fun id hid => hlt id (List.mem_append_right _ hid))⟩

theorem rowDisj_fresh_aux (allVs : List VarId) :
    ∀ {xs : List PVar} {ss : List VarId} {ps : List Patt},
      rowDisj ss ps allVs →
      rowDisj (xs.map (·.id) ++ ss) (freshPattList xs ++ ps) allVs
  | [], _, _, h => h
  | _ :: _, _, _, h => ⟨fun _ => rfl, rowDisj_fresh_aux allVs h⟩

theorem rowDisj_ctr_aux (allVs : List VarId) :
    ∀ {xs : List PVar} {pargs : List Patt} {ss : List VarId} {ps : List Patt},
      xs.length = pargs.length →
      (∀ id ∈ pattIds.pattIdsList pargs, id ∉ allVs) →
      rowDisj ss ps allVs →
      rowDisj (xs.map (·.id) ++ ss) (pargs ++ ps) allVs
  | [], [], _, _, _, _, h => h
  | _ :: _, p :: pargs, _, _, hlen, hnot, h => by
    simp only [List.map_cons, List.cons_append]
    have hnot1 : ∀ id ∈ pattIds p, id ∉ allVs :=
      fun id hid => hnot id (List.mem_append_left _ hid)
    have hnot2 : ∀ id ∈ pattIds.pattIdsList pargs, id ∉ allVs :=
      fun id hid => hnot id (List.mem_append_right _ hid)
    cases p with
    | pvar pid _ =>
      exact ⟨fun hv => absurd hv (hnot1 pid (.head _)),
        rowDisj_ctr_aux allVs (Nat.succ.inj hlen) hnot2 h⟩
    | pctr _ args =>
      exact ⟨hnot1, rowDisj_ctr_aux allVs (Nat.succ.inj hlen) hnot2 h⟩

theorem bexprBoundLt_sub_aux {bound : VarId} {id : VarId} {rep : BExpr}
    (hrep : ∀ z ∈ bexprIds rep, z < bound) :
    ∀ (e : BExpr), (∀ z ∈ bexprIds e, z < bound) → ∀ z ∈ bexprIds (bexprSub id rep e), z < bound
  | .var x, he => by
    by_cases hx : x = id
    · subst hx; simp only [bexprSub, beq_self_eq_true, ↓reduceIte]; exact hrep
    · simp only [bexprSub, beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]; exact he
  | .ctr _ args, he => bexprBoundLt_subList hrep args he
where
  bexprBoundLt_subList {bound : VarId} {id : VarId} {rep : BExpr}
      (hrep : ∀ z ∈ bexprIds rep, z < bound) :
      ∀ (es : List BExpr), (∀ z ∈ bexprIds.bexprIdsList es, z < bound) →
        ∀ z ∈ bexprIds.bexprIdsList (bexprSub.bexprSubList id rep es), z < bound
    | [], _, _, hz => by cases hz
    | e :: es, hes, z, hz => by
      simp only [bexprSub.bexprSubList, bexprIds.bexprIdsList, List.mem_append] at hz
      cases hz with
      | inl hm => exact bexprBoundLt_sub_aux hrep e (fun u hu => hes u (List.mem_append_left _ hu)) z hm
      | inr hm => exact bexprBoundLt_subList hrep es (fun u hu => hes u (List.mem_append_right _ hu)) z hm

theorem bexprBoundLt_sub {bound : VarId} {id : VarId} {rep : BExpr}
    (hrep : ∀ z ∈ bexprIds rep, z < bound) {e : BExpr}
    (he : ∀ z ∈ bexprIds e, z < bound) : ∀ z ∈ bexprIds (bexprSub id rep e), z < bound :=
  bexprBoundLt_sub_aux hrep e he

theorem bexprBoundLt_freshCtr {bound : VarId} {k : CtorTag} {xs : List PVar}
    (hxs : ∀ v ∈ xs, v.id < bound) :
    ∀ id ∈ bexprIds (pattToExpr (.pctr k (freshPattList xs))), id < bound := by
  intro id hid
  simp only [pattToExpr, bexprIds] at hid
  induction xs with
  | nil => cases hid
  | cons x xs ih =>
    simp only [freshPattList, pattToExpr.pattToExprList, pattToExpr, bexprIds.bexprIdsList,
      bexprIds, List.mem_append, List.mem_singleton] at hid
    cases hid with
    | inl h => subst h; exact hxs x (.head _)
    | inr h => exact ih (fun v hv => hxs v (.tail _ hv)) h

theorem evalMatrix_allVar (env : Env) {target : VarId} {v0 : CVal} {vs : List CVal}
    (htarg : env target = some v0) (rows : List Row)
    (hnoctr : findFirstCtrCol0 rows = none)
    (hrows : ∀ r ∈ rows, r.patts.length ≥ 1 ∧ (pattIds.pattIdsList r.patts).Nodup ∧
      target ∉ pattIds.pattIdsList r.patts.tail) :
    evalMatrix env (allVarRows target rows) vs = evalMatrix env rows (v0 :: vs) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have ⟨hlen, hrnd, htnot⟩ := hrows r (.head _)
    cases hp : r.patts with
    | nil => simp [hp] at hlen
    | cons p prest =>
      cases p with
      | pctr _ _ => simp [findFirstCtrCol0, hp] at hnoctr
      | pvar pid pq =>
        simp only [findFirstCtrCol0, hp] at hnoctr
        simp only [hp, pattIds.pattIdsList, pattIds, List.singleton_append, List.nodup_cons] at hrnd
        simp only [hp, List.tail_cons] at htnot
        simp only [allVarRows, hp, evalMatrix, pattMatches.pattMatchesList, pattMatches,
          bind, Option.bind]
        cases hm : pattMatches.pattMatchesList prest vs with
        | none => exact ih hnoctr (fun r' hr' => hrows r' (.tail _ hr'))
        | some bs =>
          simp only [List.singleton_append, envSetList]
          have hnot_pid : ∀ pair ∈ bs, pair.1 ≠ pid := fun pair hpair heq =>
            hrnd.1 (heq ▸ pattMatches_mem_ids.pattMatchesList_mem_ids prest hm pair hpair)
          have hnot_targ : ∀ pair ∈ bs, pair.1 ≠ target := fun pair hpair heq =>
            htnot (heq ▸ pattMatches_mem_ids.pattMatchesList_mem_ids prest hm pair hpair)
          have hrep : evalBExpr (envSetList env bs) (.var target) = some v0 := by
            simp only [evalBExpr, envSetList_not_mem env bs hnot_targ, htarg]
          rw [evalBExpr_sub hrep r.rhs, envSetList_comm env bs hnot_pid]

theorem evalMatrix_miss (env : Env) {k k' : CtorTag} (hne : k' ≠ k)
    (fields rest : List CVal) (rows : List Row) :
    evalMatrix env (missRows k rows) (.ctr k' fields :: rest) =
      evalMatrix env rows (.ctr k' fields :: rest) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases hp : r.patts with
    | nil => simp [missRows, evalMatrix, hp, pattMatches.pattMatchesList, ih]
    | cons p prest =>
      cases p with
      | pvar pid pq =>
        simp only [missRows, hp, evalMatrix]
        cases pattMatches.pattMatchesList (.pvar pid pq :: prest) (.ctr k' fields :: rest) with
        | some bs => rfl
        | none => exact ih
      | pctr kj pargs =>
        by_cases hkj : kj == k
        · have hkj_eq : kj = k := beq_iff_eq.1 hkj
          subst hkj_eq
          have hne' : (kj == k') = false := beq_false_of_ne (Ne.symm hne)
          simp only [missRows, hp, beq_self_eq_true, ↓reduceIte, evalMatrix,
            pattMatches.pattMatchesList, pattMatches, hne', Bool.false_eq_true, bind, Option.bind]
          exact ih
        · simp only [missRows, hp, hkj, Bool.false_eq_true, ↓reduceIte, evalMatrix]
          cases pattMatches.pattMatchesList (.pctr kj pargs :: prest) (.ctr k' fields :: rest) with
          | some bs => rfl
          | none => exact ih

theorem evalMatrix_hit (ar : ArityMap) (envHit envPar : Env)
    (x : PVar) (k : CtorTag) (xs : List PVar) (fields rest : List CVal) (bound : VarId)
    (rows : List Row)
    (hlen : xs.length = fields.length)
    (har : fields.length = ar k)
    (hxs_range : ∀ v ∈ xs, bound ≤ v.id)
    (hxs_nd : (xs.map (·.id)).Nodup)
    (henvHit_xs : evalBExpr.evalBExprList envHit (pattToExpr.pattToExprList (freshPattList xs)) = some fields)
    (henvPar_x : envPar x.id = some (.ctr k fields))
    (henv_agree : ∀ id < bound, id ≠ x.id → envHit id = envPar id)
    (hrows : ∀ r ∈ rows, wfPatt.wfPattList ar r.patts ∧
      (∀ id ∈ pattIds.pattIdsList r.patts, id < bound) ∧
      (∀ id ∈ bexprIds r.rhs, id < bound) ∧
      (pattIds.pattIdsList r.patts).Nodup ∧
      (match r.patts with
       | .pvar _ _ :: prest => x.id ∉ pattIds.pattIdsList prest
       | .pctr _ args :: prest => x.id ∉ pattIds.pattIdsList args ∧ x.id ∉ pattIds.pattIdsList prest
       | [] => True)) :
    evalMatrix envHit (hitRows x.id k xs rows) (fields ++ rest) =
      evalMatrix envPar rows (.ctr k fields :: rest) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have ⟨hwfp, hpid_lt, hrhs_lt, hnd, hxnot⟩ := hrows r (.head _)
    have ihr := ih (fun r' hr' => hrows r' (.tail _ hr'))
    cases hp : r.patts with
    | nil =>
      simp only [hitRows, hp, evalMatrix, pattMatches.pattMatchesList]
      exact ihr
    | cons p prest =>
      simp only [hp] at hwfp hpid_lt hnd hxnot
      cases p with
      | pctr k' pargs =>
        by_cases hk : k' == k
        · have hk_eq : k' = k := beq_iff_eq.1 hk
          subst hk_eq
          have hpargs_len : pargs.length = fields.length := by rw [hwfp.1.1, har]
          simp only [hitRows, hp, beq_self_eq_true, ↓reduceIte, evalMatrix,
            pattMatchesList_append hpargs_len, pattMatches.pattMatchesList, pattMatches,
            bind, Option.bind]
          cases hm1 : pattMatches.pattMatchesList pargs fields with
          | none => exact ihr
          | some b1 =>
            cases hm2 : pattMatches.pattMatchesList prest rest with
            | none => exact ihr
            | some b2 =>
              simp only
              have hnot_xs : ∀ pair ∈ (b1 ++ b2), pair.1 ∉ xs.map (·.id) := by
                intro pair hpair hmem
                obtain ⟨v, hv, hvid⟩ := List.mem_map.1 hmem
                have hvge := hxs_range v hv
                have hlt : pair.1 < bound := by
                  cases List.mem_append.1 hpair with
                  | inl h1 => exact hpid_lt pair.1 (List.mem_append_left _ (pattMatches_mem_ids.pattMatchesList_mem_ids pargs hm1 pair h1))
                  | inr h2 => exact hpid_lt pair.1 (List.mem_append_right _ (pattMatches_mem_ids.pattMatchesList_mem_ids prest hm2 pair h2))
                rw [← hvid] at hlt; omega
              have hkx : evalBExpr (envSetList envHit (b1 ++ b2))
                  (pattToExpr (.pctr k' (freshPattList xs))) = some (.ctr k' fields) := by
                simp only [pattToExpr, evalBExpr]
                rw [evalBExprList_fresh_agree xs (fun v hv =>
                  envSetList_not_mem envHit (b1 ++ b2) (fun pair hp heq =>
                    hnot_xs pair hp (heq ▸ List.mem_map_of_mem hv))), henvHit_xs]
                rfl
              rw [evalBExpr_sub hkx r.rhs]
              apply evalBExpr_agree
              intro id hid
              have hid_lt := hrhs_lt id hid
              by_cases hix : id = x.id
              · subst hix
                have hnot_x : ∀ pair ∈ (b1 ++ b2), pair.1 ≠ x.id := by
                  intro pair hpair heq
                  cases List.mem_append.1 hpair with
                  | inl h1 => exact hxnot.1 (heq ▸ pattMatches_mem_ids.pattMatchesList_mem_ids pargs hm1 pair h1)
                  | inr h2 => exact hxnot.2 (heq ▸ pattMatches_mem_ids.pattMatchesList_mem_ids prest hm2 pair h2)
                simp only [envSet, beq_self_eq_true, ↓reduceIte]
                rw [envSetList_not_mem envPar (b1 ++ b2) hnot_x, henvPar_x]
              · simp only [envSet, beq_false_of_ne hix, Bool.false_eq_true, ↓reduceIte]
                exact envSetList_congr (b1 ++ b2) (henv_agree id hid_lt hix)
        · have hk_ne : (k' == k) = false := by cases h : (k' == k) <;> simp_all
          simp only [hitRows, hp, hk_ne, Bool.false_eq_true, ↓reduceIte, evalMatrix,
            pattMatches.pattMatchesList, pattMatches, bind, Option.bind]
          exact ihr
      | pvar pid pq =>
        simp only [pattIds.pattIdsList, pattIds, List.singleton_append, List.nodup_cons] at hnd
        simp only [hitRows, hp, evalMatrix,
          pattMatchesList_append (by rw [freshPattList_length, hlen]),
          pattMatchesList_fresh xs fields hlen, pattMatches.pattMatchesList, pattMatches,
          bind, Option.bind]
        cases hm2 : pattMatches.pattMatchesList prest rest with
        | none => exact ihr
        | some b2 =>
          simp only [List.singleton_append, envSetList]
          have hnot_xs : ∀ pair ∈ b2, pair.1 ∉ xs.map (·.id) := by
            intro pair hpair hmem
            obtain ⟨v, hv, hvid⟩ := List.mem_map.1 hmem
            have hvge := hxs_range v hv
            have hlt : pair.1 < bound :=
              hpid_lt pair.1 (List.mem_append_right _ (pattMatches_mem_ids.pattMatchesList_mem_ids prest hm2 pair hpair))
            rw [← hvid] at hlt; omega
          have hkx : evalBExpr (envSetList envHit ((xs.map (·.id)).zip fields ++ b2))
              (pattToExpr (.pctr k (freshPattList xs))) = some (.ctr k fields) := by
            simp only [pattToExpr, evalBExpr]
            rw [envSetList_append, envSetList_zip_eq_bindVars]
            rw [evalBExprList_fresh_agree xs (fun v hv =>
              envSetList_not_mem (bindVars envHit xs fields) b2 (fun pair hp heq =>
                hnot_xs pair hp (heq ▸ List.mem_map_of_mem hv)))]
            rw [bindVars_eval_fresh envHit xs fields hlen hxs_nd]
            rfl
          rw [evalBExpr_sub hkx]
          have hvarx : evalBExpr (envSet (envSetList envHit ((xs.map (·.id)).zip fields ++ b2)) x.id (.ctr k fields))
              (.var x.id) = some (.ctr k fields) := by
            simp [evalBExpr, envSet]
          rw [evalBExpr_sub hvarx r.rhs]
          apply evalBExpr_agree
          intro id hid
          have hid_lt := hrhs_lt id hid
          by_cases hip : id = pid
          · subst hip
            have hnot_pid : ∀ pair ∈ b2, pair.1 ≠ id := fun pair hp heq =>
              hnd.1 (heq ▸ pattMatches_mem_ids.pattMatchesList_mem_ids prest hm2 pair hp)
            simp only [envSet, beq_self_eq_true, ↓reduceIte]
            rw [envSetList_not_mem (envSet envPar id (.ctr k fields)) b2 hnot_pid]
            simp [envSet]
          · simp only [envSet, beq_false_of_ne hip, Bool.false_eq_true, ↓reduceIte]
            by_cases hix : id = x.id
            · subst hix
              have hnot_x : ∀ pair ∈ b2, pair.1 ≠ x.id := fun pair hp heq =>
                hxnot (heq ▸ pattMatches_mem_ids.pattMatchesList_mem_ids prest hm2 pair hp)
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [envSetList_not_mem (envSet envPar pid (.ctr k fields)) b2 hnot_x]
              simp [envSet, beq_false_of_ne hip, henvPar_x]
            · simp only [beq_false_of_ne hix, Bool.false_eq_true, ↓reduceIte]
              rw [envSetList_append, envSetList_zip_eq_bindVars]
              apply envSetList_congr b2
              have hnot_in_xs : id ∉ xs.map (·.id) := by
                intro hm
                obtain ⟨v, hv, hvid⟩ := List.mem_map.1 hm
                have := hxs_range v hv; rw [← hvid] at hid_lt; omega
              rw [bindVars_not_mem envHit xs fields hnot_in_xs, envSet_ne envPar hip,
                henv_agree id hid_lt hix]

theorem match_flatten_sound_aux (ar : ArityMap)
    (scruts : List VarId) (rows : List Row) (vars : List PVar) :
    ∀ (next : VarId) (env : Env) (vals : List CVal)
      (_hsub : SubScrut scruts vars)
      (_hnd : (vars.map (·.id)).Nodup)
      (_hvars_lt : ∀ v ∈ vars, v.id < next)
      (_hlen : vars.length = vals.length)
      (_hvals_wf : wfVal.wfValList ar vals)
      (_hrows : ∀ r ∈ rows, rowWf ar scruts (vars.map (·.id)) next r),
    evalTree env (matchFlatten scruts rows vars next) vals =
      evalMatrix (bindVars env vars vals) rows (pickScruts scruts vars vals) := by
  revert scruts rows vars
  apply match_wf_ind
  intro scruts rows vars ih_rec
  intro next env vals hsub hnd hvars_lt hlen hvals_wf hrows
  cases scruts with
  | nil =>
    unfold matchFlatten
    cases rows with
    | nil => rfl
    | cons r rs =>
      simp only [evalTree_wrapLams env vars (.ret r.rhs) vals (Nat.le_of_eq hlen),
        List.take_of_length_le (Nat.le_of_eq hlen.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen.symm),
        evalTree, pickScruts]
      have hr0 := (hrows r (.head _)).1
      cases hp : r.patts with
      | nil => simp [evalMatrix, hp, pattMatches.pattMatchesList, envSetList]
      | cons _ _ => simp [hp] at hr0
  | cons scu srest =>
    cases vars with
    | nil => cases hsub
    | cons x vrest =>
      have hscu_mem : scu ∈ (x :: vrest).map (·.id) := subScrut_mem hsub scu (.head _)
      cases hctr : findFirstCtrCol0 rows with
      | none =>
        have hnoctr := hctr
        cases rows with
        | nil => rw [matchFlatten_nil_rows]; rfl
        | cons r0 rrest =>
          obtain ⟨j, v, hf, hvid⟩ := findVarIdx_of_mem hscu_mem
          rw [matchFlatten_allVar scu srest r0 rrest x vrest next hctr hf]
          have hsub_nd := subScrut_nodup hsub hnd
          simp only [List.nodup_cons] at hsub_nd
          obtain ⟨v0, restVals, hpick, hbind, hpick_tail⟩ :=
            bindVars_lookup_of_mem (env := env) hsub hnd hlen
          have hrows_allvar : ∀ r ∈ allVarRows v.id (r0 :: rrest),
              rowWf ar srest ((updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest)).map (·.id)) next r := by
            intro r' hr'
            have hmem_fn : ∀ rs : List Row, (∀ r ∈ rs, rowWf ar (scu :: srest) ((x :: vrest).map (·.id)) next r) →
                ∀ r' ∈ allVarRows v.id rs, rowWf ar srest ((x :: vrest).map (·.id)) next r' := by
              intro rs hrs r' hr'
              induction rs with
              | nil => cases hr'
              | cons r rs ih =>
                have hr := hrs r (.head _)
                cases hp : r.patts with
                | nil =>
                  simp only [allVarRows, hp] at hr'
                  exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                | cons p prest =>
                  cases p with
                  | pctr _ _ =>
                    simp only [allVarRows, hp] at hr'
                    exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                  | pvar pid pq =>
                    simp only [allVarRows, hp, List.mem_cons] at hr'
                    cases hr' with
                    | inl heq =>
                      subst heq
                      obtain ⟨hrl, hwfp, hplt, hrlt, hrnd, hdisj⟩ := hr
                      simp only [hp, List.length_cons, wfPatt.wfPattList, pattIds.pattIdsList,
                        pattIds, List.singleton_append, List.nodup_cons, rowDisj] at hrl hwfp hplt hrnd hdisj
                      have hv_lt : v.id < next := by
                        have hvmem : v.id ∈ (x :: vrest).map (·.id) := hvid ▸ hscu_mem
                        obtain ⟨w, hw, hwid⟩ := List.mem_map.1 hvmem
                        exact hwid ▸ hvars_lt w hw
                      refine ⟨Nat.succ.inj hrl, hwfp.2,
                        fun id hid => hplt id (.tail _ hid),
                        bexprBoundLt_sub (fun z hz => by simp [bexprIds] at hz; subst hz; exact hv_lt) hrlt,
                        hrnd.2, hdisj.2⟩
                    | inr htail => exact ih (fun u hu => hrs u (.tail _ hu)) htail
            rw [updateVarQ_map_id]
            exact hmem_fn (r0 :: rrest) hrows r' hr'
          have hvars_lt' : ∀ w ∈ updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest), w.id < next := by
            intro w hw
            have : w.id ∈ (updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest)).map (·.id) :=
              List.mem_map_of_mem hw
            rw [updateVarQ_map_id] at this
            obtain ⟨u, hu, huid⟩ := List.mem_map.1 this
            exact huid ▸ hvars_lt u hu
          have ih := ih_rec srest (allVarRows v.id (r0 :: rrest))
            (updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest))
            (triLex_allVar v.id (r0 :: rrest) scu srest (x :: vrest) _) next env vals
            (subScrut_updateVarQ _ _ (subScrut_tail hsub))
            (by rw [updateVarQ_map_id]; exact hnd)
            hvars_lt'
            (by rw [updateVarQ_length]; exact hlen)
            hvals_wf hrows_allvar
          rw [ih, bindVars_updateVarQ, pickScruts_updateVarQ, hpick, hpick_tail]
          apply evalMatrix_allVar (bindVars env (x :: vrest) vals) (hvid ▸ hbind) (r0 :: rrest) hnoctr
          intro r hr
          obtain ⟨hrl, _, _, _, hrnd, hdisj⟩ := hrows r hr
          refine ⟨by simp [List.length_cons] at hrl; omega, hrnd, ?_⟩
          cases hp : r.patts with
          | nil => simp [hp] at hrl
          | cons p prest =>
            simp only [List.tail_cons]
            rw [hvid]
            have hdisj_tail : rowDisj srest prest ((x :: vrest).map (·.id)) := by
              cases p <;> simp only [hp, rowDisj] at hdisj <;> exact hdisj.2
            exact rowDisj_not_mem hdisj_tail hscu_mem hsub_nd.1
      | some kc =>
        obtain ⟨k, cargs⟩ := kc
        obtain ⟨j, w, hf, hwid⟩ := findVarIdx_of_mem hscu_mem
        cases j with
        | zero =>
          rw [matchFlatten_hit scu srest rows x vrest next hctr hf]
          have hxscu : x.id = scu := by
            simp only [findVarIdx] at hf
            split at hf
            · exact beq_iff_eq.1 ‹_›
            · simp only [Option.map_eq_some_iff] at hf
              obtain ⟨⟨_, _⟩, _, hmk⟩ := hf; cases hmk
          have hsub_tail : SubScrut srest vrest := by
            cases hsub with
            | keep hs => exact hs
            | skip hs =>
              simp only [List.map_cons, List.nodup_cons] at hnd
              exact absurd (hxscu ▸ subScrut_mem hs scu (.head _)) hnd.1
          cases vals with
          | nil => simp at hlen
          | cons val0 valsRest =>
            cases val0 with
            | ctr k' fields =>
              have hvals_wf_head := hvals_wf.1
              have hvals_wf_tail := hvals_wf.2
              have hck_len : cargs.length = ar k := by
                have hfind_wf : ∀ rs : List Row,
                    (∀ r ∈ rs, wfPatt.wfPattList ar r.patts) →
                    findFirstCtrCol0 rs = some (k, cargs) → cargs.length = ar k := by
                  intro rs hrs hff
                  induction rs with
                  | nil => simp [findFirstCtrCol0] at hff
                  | cons r rs ih =>
                    cases hp : r.patts with
                    | nil => simp [findFirstCtrCol0, hp] at hff; exact ih (fun u hu => hrs u (.tail _ hu)) hff
                    | cons p prest =>
                      cases p with
                      | pvar _ _ => simp [findFirstCtrCol0, hp] at hff; exact ih (fun u hu => hrs u (.tail _ hu)) hff
                      | pctr kj pargs =>
                        simp only [findFirstCtrCol0, hp, Option.some.injEq, Prod.mk.injEq] at hff
                        obtain ⟨rfl, rfl⟩ := hff
                        have hrw := hrs r (.head _); simp only [hp, wfPatt.wfPattList, wfPatt] at hrw
                        exact hrw.1.1
                exact hfind_wf rows (fun r hr => (hrows r hr).2.1) hctr
              rcases hmk : mkFreshVars next (pattMark x.q rows) cargs with ⟨xs, next'⟩
              have hmk_spec := mkFreshVars_spec next (pattMark x.q rows) cargs
              rw [hmk] at hmk_spec; dsimp only at hmk_spec
              obtain ⟨hxs_len, hnext', hxs_range, hxs_nd⟩ := hmk_spec
              dsimp only; simp only [evalTree]
              by_cases hk' : k' == k
              · have hk'_eq : k' = k := beq_iff_eq.1 hk'
                subst hk'_eq
                have hflen : fields.length = cargs.length := by rw [hvals_wf_head.1, hck_len]
                simp only [beq_self_eq_true, hflen, Bool.and_self, ↓reduceIte]
                simp only [List.map_cons, List.nodup_cons] at hnd
                have hnd_hit : ((xs ++ vrest).map (·.id)).Nodup := by
                  rw [List.map_append, List.nodup_append]
                  refine ⟨hxs_nd, hnd.2, ?_⟩
                  intro a ha b hb heq
                  obtain ⟨va, hva, rfl⟩ := List.mem_map.1 ha
                  obtain ⟨vb, hvb, rfl⟩ := List.mem_map.1 hb
                  have h1 := (hxs_range va hva).1
                  have h2 := hvars_lt vb (.tail _ hvb)
                  omega
                have hvars_lt_hit : ∀ v ∈ xs ++ vrest, v.id < next' := by
                  intro v hv
                  cases List.mem_append.1 hv with
                  | inl h1 => exact (hxs_range v h1).2
                  | inr h2 => have := hvars_lt v (.tail _ h2); omega
                have hrows_hit : ∀ r ∈ hitRows x.id k' xs rows,
                    rowWf ar (xs.map (·.id) ++ srest) ((xs ++ vrest).map (·.id)) next' r := by
                  intro r' hr'
                  have hfn : ∀ rs : List Row,
                      (∀ r ∈ rs, rowWf ar (scu :: srest) ((x :: vrest).map (·.id)) next r) →
                      ∀ r' ∈ hitRows x.id k' xs rs,
                        rowWf ar (xs.map (·.id) ++ srest) ((xs ++ vrest).map (·.id)) next' r' := by
                    intro rs hrs r' hr'
                    induction rs with
                    | nil => cases hr'
                    | cons r rs ih =>
                      have hr := hrs r (.head _)
                      obtain ⟨hrl, hwfp, hplt, hrlt, hrnd, hdisj⟩ := hr
                      cases hp : r.patts with
                      | nil => simp [hitRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                      | cons p prest =>
                        simp only [hp, List.length_cons, wfPatt.wfPattList, pattIds.pattIdsList] at hrl hwfp hplt hrnd hdisj
                        cases p with
                        | pctr kj pargs =>
                          by_cases hkj : kj == k'
                          · have hkj_eq : kj = k' := beq_iff_eq.1 hkj
                            subst hkj_eq
                            simp only [hitRows, hp, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hr'
                            cases hr' with
                            | inl heq =>
                              subst heq
                              have hpargs_len : pargs.length = xs.length := by rw [hwfp.1.1, ← hck_len, hxs_len]
                              refine ⟨by simp [hpargs_len, Nat.succ.inj hrl],
                                wfPattList_append hwfp.1.2 hwfp.2,
                                ?_, ?_, ?_, ?_⟩
                              · intro id hid
                                rw [pattIdsList_append] at hid
                                have hlt : id < next := hplt id hid
                                omega
                              · exact bexprBoundLt_sub (bexprBoundLt_freshCtr (fun v hv => (hxs_range v hv).2))
                                  (fun z hz => by have := hrlt z hz; omega)
                              · rw [pattIdsList_append]; exact hrnd
                              · rw [List.map_append]
                                apply rowDisj_ctr_aux (xs.map (·.id) ++ vrest.map (·.id)) hpargs_len.symm
                                · intro id hid hm
                                  cases List.mem_append.1 hm with
                                  | inl h1 =>
                                    obtain ⟨v, hv, hvid⟩ := List.mem_map.1 h1
                                    have := (hxs_range v hv).1
                                    have := hplt id (List.mem_append_left _ hid); omega
                                  | inr h2 => exact hdisj.1 id hid (.tail _ h2)
                                · exact rowDisj_weaken_bound hdisj.2
                                    (fun id hid => hplt id (List.mem_append_right _ hid))
                                    (fun z hz hlt => by
                                      cases List.mem_append.1 hz with
                                      | inl h1 =>
                                        obtain ⟨v, hv, hvid⟩ := List.mem_map.1 h1
                                        have := (hxs_range v hv).1; omega
                                      | inr h2 => exact .tail _ h2)
                            | inr htail => exact ih (fun u hu => hrs u (.tail _ hu)) htail
                          · simp only [hitRows, hp, hkj, Bool.false_eq_true, ↓reduceIte] at hr'
                            exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                        | pvar pid pq =>
                          simp only [hitRows, hp, List.mem_cons] at hr'
                          cases hr' with
                          | inl heq =>
                            subst heq
                            simp only [pattIds, List.singleton_append, List.nodup_cons] at hplt hrnd
                            refine ⟨by simp [freshPattList_length, Nat.succ.inj hrl],
                              wfPattList_append (wfPattList_fresh ar xs) hwfp.2,
                              ?_, ?_, ?_, ?_⟩
                            · intro id hid
                              rw [pattIdsList_append, pattIdsList_fresh, List.mem_append] at hid
                              cases hid with
                              | inl h1 =>
                                obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1; exact (hxs_range v hv).2
                              | inr h2 => have := hplt id (.tail _ h2); omega
                            · have hx_lt : x.id < next' := by have := hvars_lt x (.head _); omega
                              have hg_lt := bexprBoundLt_sub (bound := next') (id := pid) (rep := .var x.id)
                                (fun z hz => by simp [bexprIds] at hz; subst hz; exact hx_lt)
                                (fun z hz => by have := hrlt z hz; omega)
                              exact bexprBoundLt_sub (bexprBoundLt_freshCtr (fun v hv => (hxs_range v hv).2)) hg_lt
                            · rw [pattIdsList_append, pattIdsList_fresh, List.nodup_append]
                              refine ⟨hxs_nd, hrnd.2, ?_⟩
                              intro a ha b hb heq
                              obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
                              have := (hxs_range v hv).1
                              have := hplt b (.tail _ hb); omega
                            · rw [List.map_append]
                              apply rowDisj_fresh_aux
                              exact rowDisj_weaken_bound hdisj.2
                                (fun id hid => hplt id (.tail _ hid))
                                (fun z hz hlt => by
                                  cases List.mem_append.1 hz with
                                  | inl h1 =>
                                    obtain ⟨v, hv, hvid⟩ := List.mem_map.1 h1
                                    have := (hxs_range v hv).1; omega
                                  | inr h2 => exact .tail _ h2)
                          | inr htail => exact ih (fun u hu => hrs u (.tail _ hu)) htail
                  exact hfn rows hrows r' hr'
                have ih_hit := ih_rec (xs.map (·.id) ++ srest)
                  (hitRows x.id k' xs rows) (xs ++ vrest)
                  (Prod.Lex.left _ _ (rowsCtrCount_hit_lt x.id k' xs rows hctr)) next' env (fields ++ valsRest)
                  (subScrut_append_fresh xs hsub_tail) hnd_hit hvars_lt_hit
                  (by simp [hxs_len, ← hflen, Nat.succ.inj hlen])
                  (wfValList_append hvals_wf_head.2 hvals_wf_tail) hrows_hit
                rw [ih_hit, pickScruts_append_fresh xs srest vrest fields valsRest (by rw [hxs_len, hflen])]
                simp only [pickScruts, hxscu, beq_self_eq_true, ↓reduceIte]
                have henvHit_xs : evalBExpr.evalBExprList
                    (bindVars env (xs ++ vrest) (fields ++ valsRest))
                    (pattToExpr.pattToExprList (freshPattList xs)) = some fields := by
                  rw [bindVars_append env xs vrest fields valsRest (by rw [hxs_len, hflen])]
                  rw [evalBExprList_fresh_agree xs (fun v hv =>
                    bindVars_not_mem (bindVars env xs fields) vrest valsRest (fun hm => by
                      obtain ⟨u, hu, huid⟩ := List.mem_map.1 hm
                      have := (hxs_range v hv).1; have := hvars_lt u (.tail _ hu); omega))]
                  exact bindVars_eval_fresh env xs fields (by rw [hxs_len, hflen]) hxs_nd
                have henvPar_x : bindVars env (x :: vrest) (.ctr k' fields :: valsRest) x.id =
                    some (.ctr k' fields) :=
                  bindVars_lookup_head env x vrest (.ctr k' fields) valsRest hnd.1
                have henv_agree : ∀ id < next, id ≠ x.id →
                    bindVars env (xs ++ vrest) (fields ++ valsRest) id =
                    bindVars env (x :: vrest) (.ctr k' fields :: valsRest) id := by
                  intro id hid hne
                  rw [bindVars_append env xs vrest fields valsRest (by rw [hxs_len, hflen])]
                  simp only [bindVars]
                  apply bindVars_congr vrest valsRest
                  rw [bindVars_not_mem env xs fields (fun hm => by
                    obtain ⟨v, hv, hvid⟩ := List.mem_map.1 hm
                    have := (hxs_range v hv).1; omega), envSet_ne env hne]
                have hsub_nd := subScrut_nodup hsub (List.nodup_cons.2 hnd)
                simp only [List.nodup_cons] at hsub_nd
                rw [← hxscu]
                apply evalMatrix_hit ar _ _ x k' xs fields (pickScruts srest vrest valsRest) next rows
                  (by rw [hxs_len, hflen]) hvals_wf_head.1 (fun v hv => (hxs_range v hv).1)
                  hxs_nd henvHit_xs henvPar_x henv_agree
                intro r hr
                obtain ⟨_, hwfp, hplt, hrlt, hrnd, hdisj⟩ := hrows r hr
                refine ⟨hwfp, hplt, hrlt, hrnd, ?_⟩
                cases hp : r.patts with
                | nil => trivial
                | cons p prest =>
                  cases p with
                  | pvar _ _ =>
                    simp only [hp, rowDisj] at hdisj
                    exact rowDisj_not_mem hdisj.2 (.head _) (hxscu ▸ hsub_nd.1)
                  | pctr _ args =>
                    simp only [hp, rowDisj] at hdisj
                    exact ⟨fun hm => hdisj.1 x.id hm (.head _),
                      rowDisj_not_mem hdisj.2 (.head _) (hxscu ▸ hsub_nd.1)⟩
              · have hk'_ne : k' ≠ k := ne_of_beq_false (by cases h : (k' == k) <;> simp_all)
                have hk'_false : (k' == k) = false := beq_false_of_ne hk'_ne
                simp only [hk'_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                have hrows_miss : ∀ r ∈ missRows k rows,
                    rowWf ar (scu :: srest) ((x :: vrest).map (·.id)) next' r := by
                  intro r' hr'
                  have hsub_mem : ∀ rs : List Row, ∀ r' ∈ missRows k rs, r' ∈ rs := by
                    intro rs r' hr'
                    induction rs with
                    | nil => cases hr'
                    | cons r rs ih =>
                      cases hp : r.patts with
                      | nil => simp [missRows, hp] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
                      | cons p prest =>
                        cases p with
                        | pvar _ _ => simp [missRows, hp] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
                        | pctr kj _ =>
                          by_cases hkj : kj == k
                          · simp [missRows, hp, hkj] at hr'; exact .tail _ (ih hr')
                          · simp [missRows, hp, hkj] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
                  obtain ⟨hrl, hwfp, hplt, hrlt, hrnd, hdisj⟩ := hrows r' (hsub_mem rows r' hr')
                  exact ⟨hrl, hwfp, fun id hid => by have := hplt id hid; omega,
                    fun id hid => by have := hrlt id hid; omega, hrnd, hdisj⟩
                have ih_miss := ih_rec (scu :: srest) (missRows k rows)
                  (x :: vrest) (Prod.Lex.left _ _ (rowsCtrCount_miss_lt k rows hctr)) next' env (.ctr k' fields :: valsRest) hsub hnd
                  (fun v hv => by have := hvars_lt v hv; omega) hlen hvals_wf hrows_miss
                rw [ih_miss]
                simp only [pickScruts, hxscu, beq_self_eq_true, ↓reduceIte]
                exact evalMatrix_miss _ hk'_ne fields (pickScruts srest vrest valsRest) rows
        | succ j =>
          rw [matchFlatten_skip scu srest rows x vrest next hctr hf]
          have hjlt : j + 1 < (x :: vrest).length := findVarIdx_lt hf
          have htake_len : ((x :: vrest).take (j + 1)).length ≤ vals.length := by
            simp; omega
          rw [evalTree_wrapLams env ((x :: vrest).take (j + 1)) _ vals htake_len]
          simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hjlt)]
          obtain ⟨hsub_drop, hpick_drop⟩ := subScrut_drop_findVarIdx hsub hnd hf
          have hnd_drop : (((x :: vrest).drop (j + 1)).map (·.id)).Nodup := by
            rw [List.map_drop]; exact hnd.drop
          have hvars_lt_drop : ∀ v ∈ (x :: vrest).drop (j + 1), v.id < next :=
            fun v hv => hvars_lt v (List.mem_of_mem_drop hv)
          have hvals_wf_drop : wfVal.wfValList ar (vals.drop (j + 1)) := by
            have hfn : ∀ n (l : List CVal), wfVal.wfValList ar l → wfVal.wfValList ar (l.drop n) := by
              intro n; induction n with
              | zero => intro l hl; exact hl
              | succ n ih => intro l hl; cases l with | nil => trivial | cons _ t => exact ih t hl.2
            exact hfn (j + 1) vals hvals_wf
          have hrows_drop : ∀ r ∈ rows,
              rowWf ar (scu :: srest) (((x :: vrest).drop (j + 1)).map (·.id)) next r := by
            intro r hr
            obtain ⟨hrl, hwfp, hplt, hrlt, hrnd, hdisj⟩ := hrows r hr
            exact ⟨hrl, hwfp, hplt, hrlt, hrnd,
              rowDisj_mono hdisj (fun z hz => by
                obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
                exact List.mem_map_of_mem (List.mem_of_mem_drop hv))⟩
          have ih_skip := ih_rec (scu :: srest) rows
            ((x :: vrest).drop (j + 1))
            (Prod.Lex.right _ (Prod.Lex.right _ (by simp only [List.length_drop, List.length_cons]; omega))) next
            (bindVars env ((x :: vrest).take (j + 1)) (vals.take (j + 1)))
            (vals.drop (j + 1)) hsub_drop hnd_drop hvars_lt_drop (by simp only [List.length_drop, List.length_cons] at hlen ⊢; omega)
            hvals_wf_drop hrows_drop
          rw [ih_skip, bindVars_take_drop, ← hpick_drop vals hlen]

-- Main Theorem 1: First-row-wins semantic preservation (and `Efq`/failure iff no row matches)!
theorem match_flatten_sound (ar : ArityMap)
    (scruts : List VarId) (rows : List Row) (vars : List PVar) (next : VarId)
    (env : Env) (vals : List CVal)
    (hsub : SubScrut scruts vars)
    (hnd : (vars.map (·.id)).Nodup)
    (hvars_lt : ∀ v ∈ vars, v.id < next)
    (hlen : vars.length = vals.length)
    (hvals_wf : wfVal.wfValList ar vals)
    (hrows : ∀ r ∈ rows, rowWf ar scruts (vars.map (·.id)) next r) :
    evalTree env (matchFlatten scruts rows vars next) vals =
      evalMatrix (bindVars env vars vals) rows (pickScruts scruts vars vals) :=
  match_flatten_sound_aux ar scruts rows vars next env vals hsub hnd hvars_lt hlen hvals_wf hrows

-- ============================================================================
-- 6. Binder-Order, `patt_mark` & Linearity/Affinity Preservation (`match_flatten_affine`)
-- ============================================================================

def treeUses (id : VarId) : FlatTree → Nat
  | .ret e          => bexprUses id e
  | .lam v _ body   => if v == id then 0 else treeUses id body
  | .mat _ _ h m    => max (treeUses id h) (treeUses id m)
  | .efq            => 0

def treeAffine : FlatTree → Prop
  | .ret _          => True
  | .efq            => True
  | .mat _ _ h m    => treeAffine h ∧ treeAffine m
  | .lam id q body  =>
    q ≠ .Q2 ∧ (q = .Q0 → treeUses id body = 0) ∧ (q = .Q1 → treeUses id body ≤ 1) ∧ treeAffine body

def pattNonCopy : Patt → Prop
  | .pvar _ q    => q ≠ .Q2
  | .pctr _ args => pattNonCopyList args
where
  pattNonCopyList : List Patt → Prop
    | []      => True
    | p :: ps => pattNonCopy p ∧ pattNonCopyList ps

def pattQuans : Patt → List (VarId × Quan)
  | .pvar id q   => [(id, q)]
  | .pctr _ args => pattQuansList args
where
  pattQuansList : List Patt → List (VarId × Quan)
    | []      => []
    | p :: ps => pattQuans p ++ pattQuansList ps

def colNonAlias : List VarId → List Patt → BExpr → Prop
  | [], [], _ => True
  | s :: ss, p :: ps, rhs =>
    (∀ id ∈ pattIds p, id ≠ s → bexprUses s rhs + bexprUses id rhs ≤ 1) ∧
    colNonAlias ss ps rhs
  | _, _, _ => False

def rowAffine (scruts : List VarId) (vars : List PVar) (bound : VarId) (r : Row) : Prop :=
  r.patts.length = scruts.length ∧
  pattNonCopy.pattNonCopyList r.patts ∧
  (∀ id ∈ pattIds.pattIdsList r.patts, id < bound) ∧
  (∀ id ∈ bexprIds r.rhs, id < bound) ∧
  (pattIds.pattIdsList r.patts).Nodup ∧
  rowDisj scruts r.patts (vars.map (·.id)) ∧
  (∀ v ∈ vars, (v.q = .Q0 → bexprUses v.id r.rhs = 0) ∧
               (v.q = .Q1 → bexprUses v.id r.rhs ≤ 1)) ∧
  (∀ pair ∈ pattQuans.pattQuansList r.patts,
    (pair.2 = .Q0 → bexprUses pair.1 r.rhs = 0) ∧
    (pair.2 = .Q1 → bexprUses pair.1 r.rhs ≤ 1)) ∧
  colNonAlias scruts r.patts r.rhs

theorem pattQuans_mem_ids :
    ∀ (p : Patt) {pair : VarId × Quan},
      pair ∈ pattQuans p → pair.1 ∈ pattIds p
  | .pvar id _, _, h => by
    simp only [pattQuans, List.mem_singleton] at h; subst h; exact .head _
  | .pctr _ args, _, h => pattQuansList_mem_ids args h
where
  pattQuansList_mem_ids :
      ∀ (ps : List Patt) {pair : VarId × Quan},
        pair ∈ pattQuans.pattQuansList ps → pair.1 ∈ pattIds.pattIdsList ps
    | [], _, h => by cases h
    | p :: ps, _, h => by
      simp only [pattQuans.pattQuansList, List.mem_append] at h
      cases h with
      | inl h1 => exact List.mem_append_left _ (pattQuans_mem_ids p h1)
      | inr h2 => exact List.mem_append_right _ (pattQuansList_mem_ids ps h2)

theorem colNonAlias_le {ss : List VarId} {ps : List Patt} {e1 e2 : BExpr}
    (h : colNonAlias ss ps e1)
    (hle_s : ∀ s ∈ ss, bexprUses s e2 ≤ bexprUses s e1)
    (hle_p : ∀ id ∈ pattIds.pattIdsList ps, bexprUses id e2 ≤ bexprUses id e1) :
    colNonAlias ss ps e2 := by
  induction ss generalizing ps with
  | nil => cases ps <;> exact h
  | cons s ss ih =>
    cases ps with
    | nil => exact h
    | cons p ps =>
      refine ⟨fun id hid hne => ?_,
        ih h.2 (fun z hz => hle_s z (.tail _ hz))
               (fun z hz => hle_p z (List.mem_append_right _ hz))⟩
      have h1 := hle_s s (.head _)
      have h2 := hle_p id (List.mem_append_left _ hid)
      have h3 := h.1 id hid hne
      omega

theorem colNonAlias_fresh_append {xs : List PVar} {ss : List VarId} {ps : List Patt} {rhs : BExpr}
    (h : colNonAlias ss ps rhs) :
    colNonAlias (xs.map (·.id) ++ ss) (freshPattList xs ++ ps) rhs := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    refine ⟨fun id hid hne => ?_, ih⟩
    simp only [pattIds, List.mem_singleton] at hid
    exact absurd hid hne

theorem colNonAlias_ctr_append {xs : List PVar} {pargs : List Patt} {ss : List VarId} {ps : List Patt}
    {rhs : BExpr} (hlen : xs.length = pargs.length)
    (hxs : ∀ v ∈ xs, ∀ id ∈ pattIds.pattIdsList pargs, bexprUses v.id rhs + bexprUses id rhs ≤ 1)
    (hrest : colNonAlias ss ps rhs) :
    colNonAlias (xs.map (·.id) ++ ss) (pargs ++ ps) rhs := by
  induction xs generalizing pargs with
  | nil =>
    cases pargs with
    | nil => exact hrest
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases pargs with
    | nil => simp at hlen
    | cons p pargs =>
      refine ⟨fun id hid _ => hxs x (.head _) id (List.mem_append_left _ hid),
        ih (Nat.succ.inj hlen) (fun v hv id hid => hxs v (.tail _ hv) id (List.mem_append_right _ hid))⟩

theorem quantJoin_ne_Q2 {a b : Quan} (ha : a ≠ .Q2) (hb : b ≠ .Q2) :
    quantJoin a b ≠ .Q2 := by
  cases a <;> cases b <;> simp_all [quantJoin]

theorem quantJoin_eq_Q0 {a b : Quan} (h : quantJoin a b = .Q0) : a = .Q0 ∧ b = .Q0 := by
  cases a <;> cases b <;> simp_all [quantJoin]

theorem pattMark_ne_Q2 {q0 : Quan} {rs : List Row} (hq : q0 ≠ .Q2)
    (hrs : ∀ r ∈ rs, pattNonCopy.pattNonCopyList r.patts) :
    pattMark q0 rs ≠ .Q2 := by
  induction rs generalizing q0 with
  | nil => exact hq
  | cons r rs ih =>
    simp only [pattMark]
    have hr := hrs r (.head _)
    apply ih _ (fun u hu => hrs u (.tail _ hu))
    cases hp : r.patts with
    | nil => exact hq
    | cons p _ =>
      cases p with
      | pvar _ pq =>
        simp only [hp, pattNonCopy.pattNonCopyList, pattNonCopy] at hr
        exact quantJoin_ne_Q2 hq hr.1
      | pctr _ _ => exact hq

theorem pattMark_eq_Q0 {q0 : Quan} {rs : List Row} (h : pattMark q0 rs = .Q0) :
    q0 = .Q0 ∧ ∀ r ∈ rs, match r.patts with | .pvar _ pq :: _ => pq = .Q0 | _ => True := by
  induction rs generalizing q0 with
  | nil => exact ⟨h, fun _ hm => by cases hm⟩
  | cons r rs ih =>
    simp only [pattMark] at h
    obtain ⟨hq', hrest⟩ := ih h
    cases hp : r.patts with
    | nil =>
      rw [hp] at hq'
      refine ⟨hq', fun u hu => ?_⟩
      cases hu with | head _ => simp [hp] | tail _ hm => exact hrest u hm
    | cons p _ =>
      cases p with
      | pvar _ pq =>
        rw [hp] at hq'
        obtain ⟨hq0, hpq0⟩ := quantJoin_eq_Q0 hq'
        refine ⟨hq0, fun u hu => ?_⟩
        cases hu with | head _ => simp [hp, hpq0] | tail _ hm => exact hrest u hm
      | pctr _ _ =>
        rw [hp] at hq'
        refine ⟨hq', fun u hu => ?_⟩
        cases hu with | head _ => simp [hp] | tail _ hm => exact hrest u hm

theorem bexprUses_sub (id z : VarId) (rep : BExpr) :
    ∀ e : BExpr,
      bexprUses z (bexprSub id rep e) =
        (if z == id then 0 else bexprUses z e) + bexprUses id e * bexprUses z rep := by
  intro e
  match e with
  | .var x =>
    by_cases hxi : x = id
    · subst hxi
      by_cases hzx : z = x
      · subst hzx; simp [bexprSub, bexprUses]
      · simp [bexprSub, bexprUses, beq_false_of_ne hzx, beq_false_of_ne (Ne.symm hzx)]
    · by_cases hzx : z = x
      · subst hzx
        simp [bexprSub, bexprUses, beq_false_of_ne hxi]
      · by_cases hzi : z = id
        · subst hzi; simp [bexprSub, bexprUses, beq_false_of_ne hxi]
        · simp [bexprSub, bexprUses, beq_false_of_ne hxi, beq_false_of_ne hzi, beq_false_of_ne (Ne.symm hzx)]
  | .ctr _ args =>
    simp only [bexprSub, bexprUses]
    exact bexprUsesList_sub id z rep args
where
  bexprUsesList_sub (id z : VarId) (rep : BExpr) :
      ∀ es : List BExpr,
        bexprUses.bexprUsesList z (bexprSub.bexprSubList id rep es) =
          (if z == id then 0 else bexprUses.bexprUsesList z es) +
            bexprUses.bexprUsesList id es * bexprUses z rep
    | [] => by split <;> simp [bexprSub.bexprSubList, bexprUses.bexprUsesList]
    | e :: es => by
      simp only [bexprSub.bexprSubList, bexprUses.bexprUsesList]
      rw [bexprUses_sub id z rep e, bexprUsesList_sub id z rep es, Nat.add_mul]
      split <;> omega

theorem bexprUses_freshCtr (k : CtorTag) (xs : List PVar) (z : VarId) (hnd : (xs.map (·.id)).Nodup) :
    bexprUses z (pattToExpr (.pctr k (freshPattList xs))) = if z ∈ xs.map (·.id) then 1 else 0 := by
  simp only [pattToExpr, bexprUses]
  induction xs with
  | nil => simp [freshPattList, pattToExpr.pattToExprList, bexprUses.bexprUsesList]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [freshPattList, pattToExpr.pattToExprList, pattToExpr, bexprUses.bexprUsesList,
      bexprUses, List.map_cons, List.mem_cons]
    rw [ih hnd.2]
    by_cases hzx : z = x.id
    · subst hzx; simp [hnd.1]
    · simp [beq_false_of_ne (Ne.symm hzx), hzx]

theorem bexprUses_zero_of_not_mem_aux {id : VarId} :
    ∀ (e : BExpr), id ∉ bexprIds e → bexprUses id e = 0
  | .var x, hnot => by
    simp only [bexprIds, List.mem_singleton] at hnot
    simp [bexprUses, beq_false_of_ne (Ne.symm hnot)]
  | .ctr _ args, hnot => bexprUsesList_zero_of_not_mem args hnot
where
  bexprUsesList_zero_of_not_mem {id : VarId} :
      ∀ (es : List BExpr), id ∉ bexprIds.bexprIdsList es → bexprUses.bexprUsesList id es = 0
    | [], _ => rfl
    | e :: es, hnot => by
      simp only [bexprIds.bexprIdsList, List.mem_append, not_or] at hnot
      simp only [bexprUses.bexprUsesList, bexprUses_zero_of_not_mem_aux e hnot.1,
        bexprUsesList_zero_of_not_mem es hnot.2]

theorem bexprUses_zero_of_not_mem {id : VarId} {e : BExpr}
    (h : id ∉ bexprIds e) : bexprUses id e = 0 :=
  bexprUses_zero_of_not_mem_aux e h

theorem treeUses_wrapLams (vs : List PVar) (t : FlatTree) (id : VarId) :
    treeUses id (wrapLams vs t) = if id ∈ vs.map (·.id) then 0 else treeUses id t := by
  induction vs with
  | nil => simp [wrapLams]
  | cons v vs ih =>
    simp only [wrapLams, treeUses, List.map_cons, List.mem_cons]
    by_cases h : v.id = id
    · subst h; simp
    · simp [beq_false_of_ne h, Ne.symm h, ih]

theorem treeAffine_wrapLams (vs : List PVar) (t : FlatTree)
    (ht : treeAffine t)
    (hvs : ∀ v ∈ vs, v.q ≠ .Q2 ∧
      (v.q = .Q0 → treeUses v.id t = 0) ∧
      (v.q = .Q1 → treeUses v.id t ≤ 1)) :
    treeAffine (wrapLams vs t) := by
  induction vs with
  | nil => exact ht
  | cons v vs ih =>
    have ⟨hq2, hq0, hq1⟩ := hvs v (.head _)
    simp only [wrapLams, treeAffine]
    refine ⟨hq2, ?_, ?_, ih (fun w hw => hvs w (.tail _ hw))⟩
    · intro h0; rw [treeUses_wrapLams]; split; rfl; exact hq0 h0
    · intro h1; rw [treeUses_wrapLams]; split; exact Nat.zero_le 1; exact hq1 h1

theorem mkFreshVars_ne_Q2 (next : VarId) (xq : Quan) (ps : List Patt)
    (hxq : xq ≠ .Q2) (hps : pattNonCopy.pattNonCopyList ps) :
    ∀ v ∈ (mkFreshVars next xq ps).1, v.q ≠ .Q2 ∧ (v.q = .Q0 → xq = .Q0) := by
  induction ps generalizing next with
  | nil => intro v hv; cases hv
  | cons p ps ih =>
    simp only [pattNonCopy.pattNonCopyList] at hps
    simp only [mkFreshVars]
    have ihr := ih (next + 1) hps.2
    rcases heq : mkFreshVars (next + 1) xq ps with ⟨rest, next'⟩
    rw [heq] at ihr
    intro v hv
    cases hv with
    | head _ =>
      cases p with
      | pvar _ pq =>
        simp only [pattNonCopy] at hps
        exact ⟨quantJoin_ne_Q2 hps.1 hxq, fun h0 => (quantJoin_eq_Q0 h0).2⟩
      | pctr _ _ => exact ⟨hxq, fun h0 => h0⟩
    | tail _ hm => exact ihr v hm

theorem pattNonCopyList_append {a b : List Patt}
    (ha : pattNonCopy.pattNonCopyList a) (hb : pattNonCopy.pattNonCopyList b) :
    pattNonCopy.pattNonCopyList (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons _ _ ih => exact ⟨ha.1, ih ha.2⟩

theorem pattNonCopyList_fresh (xs : List PVar) (h : ∀ v ∈ xs, v.q ≠ .Q2) :
    pattNonCopy.pattNonCopyList (freshPattList xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (.head _), ih (fun v hv => h v (.tail _ hv))⟩

theorem pattQuansList_append (a b : List Patt) :
    pattQuans.pattQuansList (a ++ b) = pattQuans.pattQuansList a ++ pattQuans.pattQuansList b := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp [pattQuans.pattQuansList, ih, List.append_assoc]

theorem pattQuansList_fresh (xs : List PVar) :
    pattQuans.pattQuansList (freshPattList xs) = xs.map (fun v => (v.id, v.q)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [freshPattList, pattQuans.pattQuansList, pattQuans, ih]

theorem treeUses_matchFlatten_le (scruts : List VarId) (rows : List Row) (vars : List PVar) :
    ∀ (next : VarId) (z : VarId) (bound : Nat)
      (_hnot_vars : z ∉ vars.map (·.id)) (_hz_lt : z < next)
      (_hbound : ∀ r ∈ rows, bexprUses z r.rhs ≤ bound),
    treeUses z (matchFlatten scruts rows vars next) ≤ bound := by
  revert scruts rows vars
  apply match_wf_ind
  intro scruts rows vars ih_rec
  intro next z bound hnot_vars hz_lt hbound
  cases scruts with
  | nil =>
    unfold matchFlatten
    cases rows with
    | nil => simp [treeUses]
    | cons r rs =>
      rw [treeUses_wrapLams]
      simp only [hnot_vars, ↓reduceIte, treeUses]
      exact hbound r (.head _)
  | cons scu srest =>
    cases vars with
    | nil => unfold matchFlatten; simp [treeUses]
    | cons x vrest =>
      cases hctr : findFirstCtrCol0 rows with
      | none =>
        cases rows with
        | nil => rw [matchFlatten_nil_rows]; simp [treeUses]
        | cons r0 rrest =>
          cases hf : findVarIdx scu (x :: vrest) with
          | none => rw [matchFlatten_allVar_none scu srest r0 rrest x vrest next hctr hf]; simp [treeUses]
          | some jv =>
            obtain ⟨j, v⟩ := jv
            rw [matchFlatten_allVar scu srest r0 rrest x vrest next hctr hf]
            have hnot' : z ∉ (updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest)).map (·.id) := by
              rw [updateVarQ_map_id]; exact hnot_vars
            have hv_ne : z ≠ v.id := by
              have : v.id ∈ (x :: vrest).map (·.id) := by
                have hmem : ∀ vs : List PVar, ∀ j w, findVarIdx scu vs = some (j, w) → w.id ∈ vs.map (·.id) := by
                  intro vs; induction vs with
                  | nil => intro _ _ hf; simp [findVarIdx] at hf
                  | cons u us ih =>
                    intro j w hf; simp only [findVarIdx] at hf
                    split at hf
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hf
                      obtain ⟨_, rfl⟩ := hf; exact .head _
                    · simp only [Option.map_eq_some_iff] at hf
                      obtain ⟨⟨j', w'⟩, hf', hmk⟩ := hf; cases hmk
                      exact .tail _ (ih j' w' hf')
                exact hmem (x :: vrest) j v hf
              exact fun heq => hnot_vars (heq ▸ this)
            apply ih_rec srest (allVarRows v.id (r0 :: rrest)) _ (triLex_allVar v.id (r0 :: rrest) scu srest (x :: vrest) _) next z bound hnot' hz_lt
            intro r' hr'
            have hfn : ∀ rs : List Row, (∀ r ∈ rs, bexprUses z r.rhs ≤ bound) →
                ∀ r' ∈ allVarRows v.id rs, bexprUses z r'.rhs ≤ bound := by
              intro rs hrs r' hr'
              induction rs with
              | nil => cases hr'
              | cons r rs ih =>
                cases hp : r.patts with
                | nil => simp [allVarRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                | cons p prest =>
                  cases p with
                  | pctr _ _ => simp [allVarRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                  | pvar pid _ =>
                    simp only [allVarRows, hp, List.mem_cons] at hr'
                    cases hr' with
                    | inl heq =>
                      subst heq
                      rw [bexprUses_sub]
                      have hrep0 : bexprUses z (.var v.id) = 0 := by simp [bexprUses, beq_false_of_ne (Ne.symm hv_ne)]
                      rw [hrep0, Nat.mul_zero, Nat.add_zero]
                      split
                      · exact Nat.zero_le _
                      · exact hrs r (.head _)
                    | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
            exact hfn (r0 :: rrest) hbound r' hr'
      | some kc =>
        obtain ⟨k, cargs⟩ := kc
        cases hidx : findVarIdx scu (x :: vrest) with
        | none => rw [matchFlatten_ctr_none scu srest rows x vrest next hctr hidx]; simp [treeUses]
        | some jw =>
          obtain ⟨j, w⟩ := jw
          cases j with
          | zero =>
            rw [matchFlatten_hit scu srest rows x vrest next hctr hidx]
            rcases hmk : mkFreshVars next (pattMark x.q rows) cargs with ⟨xs, next'⟩
            have hspec := mkFreshVars_spec next (pattMark x.q rows) cargs
            rw [hmk] at hspec; dsimp only at hspec
            obtain ⟨_, hnext', hxs_range, hxs_nd⟩ := hspec
            dsimp only [treeUses]
            have hnot_xs : z ∉ xs.map (·.id) := fun hm => by
              obtain ⟨v, hv, hvid⟩ := List.mem_map.1 hm; have := (hxs_range v hv).1; omega
            have hnot_hit : z ∉ (xs ++ vrest).map (·.id) := by
              rw [List.map_append, List.mem_append, not_or]
              exact ⟨hnot_xs, fun hm => hnot_vars (.tail _ hm)⟩
            have hzx : z ≠ x.id := fun heq => hnot_vars (heq ▸ .head _)
            have hhit_le : treeUses z (matchFlatten (xs.map (·.id) ++ srest) (hitRows x.id k xs rows) (xs ++ vrest) next') ≤ bound := by
              apply ih_rec _ _ _ (Prod.Lex.left _ _ (rowsCtrCount_hit_lt x.id k xs rows hctr)) next' z bound hnot_hit (by omega)
              intro r' hr'
              have hfn : ∀ rs : List Row, (∀ r ∈ rs, bexprUses z r.rhs ≤ bound) →
                  ∀ r' ∈ hitRows x.id k xs rs, bexprUses z r'.rhs ≤ bound := by
                intro rs hrs r' hr'
                induction rs with
                | nil => cases hr'
                | cons r rs ih =>
                  cases hp : r.patts with
                  | nil => simp [hitRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                  | cons p prest =>
                    cases p with
                    | pctr kj pargs =>
                      by_cases hkj : kj == k
                      · simp only [hitRows, hp, hkj, ↓reduceIte, List.mem_cons] at hr'
                        cases hr' with
                        | inl heq =>
                          subst heq
                          rw [bexprUses_sub, bexprUses_freshCtr k xs z hxs_nd]
                          simp only [hnot_xs, ↓reduceIte, Nat.mul_zero, Nat.add_zero, beq_false_of_ne hzx, Bool.false_eq_true]
                          exact hrs r (.head _)
                        | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
                      · simp only [hitRows, hp, hkj, Bool.false_eq_true, ↓reduceIte] at hr'
                        exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                    | pvar pid _ =>
                      simp only [hitRows, hp, List.mem_cons] at hr'
                      cases hr' with
                      | inl heq =>
                        subst heq
                        rw [bexprUses_sub, bexprUses_freshCtr k xs z hxs_nd]
                        simp only [hnot_xs, ↓reduceIte, Nat.mul_zero, Nat.add_zero, beq_false_of_ne hzx, Bool.false_eq_true]
                        rw [bexprUses_sub]
                        have hvx : bexprUses z (.var x.id) = 0 := by simp [bexprUses, beq_false_of_ne (Ne.symm hzx)]
                        rw [hvx, Nat.mul_zero, Nat.add_zero]
                        split
                        · exact Nat.zero_le _
                        · exact hrs r (.head _)
                      | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
              exact hfn rows hbound r' hr'
            have hmiss_le : treeUses z (matchFlatten (scu :: srest) (missRows k rows) (x :: vrest) next') ≤ bound := by
              apply ih_rec _ _ _ (Prod.Lex.left _ _ (rowsCtrCount_miss_lt k rows hctr)) next' z bound hnot_vars (by omega)
              intro r' hr'
              have hsub_mem : ∀ rs : List Row, ∀ r' ∈ missRows k rs, r' ∈ rs := by
                intro rs r' hr'
                induction rs with
                | nil => cases hr'
                | cons r rs ih =>
                  cases hp : r.patts with
                  | nil => simp [missRows, hp] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
                  | cons p _ =>
                    cases p with
                    | pvar _ _ => simp [missRows, hp] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
                    | pctr kj _ =>
                      by_cases hkj : kj == k
                      · simp [missRows, hp, hkj] at hr'; exact .tail _ (ih hr')
                      · simp [missRows, hp, hkj] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
              exact hbound r' (hsub_mem rows r' hr')
            exact Nat.max_le.2 ⟨hhit_le, hmiss_le⟩
          | succ j =>
            rw [matchFlatten_skip scu srest rows x vrest next hctr hidx]
            have _ : j + 1 < (x :: vrest).length := findVarIdx_lt hidx
            rw [treeUses_wrapLams]
            have hnot_take : z ∉ ((x :: vrest).take (j + 1)).map (·.id) := fun hm => by
              obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
              exact hnot_vars (List.mem_map_of_mem (List.mem_of_mem_take hv))
            have hnot_drop : z ∉ ((x :: vrest).drop (j + 1)).map (·.id) := fun hm => by
              obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
              exact hnot_vars (List.mem_map_of_mem (List.mem_of_mem_drop hv))
            simp only [hnot_take, ↓reduceIte]
            exact ih_rec _ _ _ (Prod.Lex.right _ (Prod.Lex.right _ (by simp only [List.length_drop, List.length_cons]; omega))) next z bound hnot_drop hz_lt hbound

-- Main Theorem 2: Binder-order & Linearity/Affinity Preservation (`match_flatten_affine`)!
-- Constructor splitting propagates `+` marks (`pattMark`/`quantJoin`) soundly so:
--   1. No copyable (`Q2`) binder is ever synthesized from non-copyable (`Q0`/`Q1`) inputs,
--   2. Linear (`Q1`) variables are never duplicated across branches (`treeUses ≤ 1`),
--   3. Erased (`Q0`) variables remain completely unused (`treeUses = 0`)!
theorem match_flatten_affine_aux (ar : ArityMap)
    (scruts : List VarId) (rows : List Row) (vars : List PVar) :
    ∀ (next : VarId)
      (_hsub : SubScrut scruts vars)
      (_hnd : (vars.map (·.id)).Nodup)
      (_hvars_lt : ∀ v ∈ vars, v.id < next)
      (_hvars_nc : ∀ v ∈ vars, v.q ≠ .Q2)
      (_hrows_wf : ∀ r ∈ rows, wfPatt.wfPattList ar r.patts)
      (_hrows_aff : ∀ r ∈ rows, rowAffine scruts vars next r),
    treeAffine (matchFlatten scruts rows vars next) := by
  revert scruts rows vars
  apply match_wf_ind
  intro scruts rows vars ih_rec
  intro next hsub hnd hvars_lt hvars_nc hrows_wf hrows_aff
  cases scruts with
  | nil =>
    unfold matchFlatten
    cases rows with
    | nil => trivial
    | cons r rs =>
      apply treeAffine_wrapLams vars (.ret r.rhs) trivial
      intro v hv
      have hr := (hrows_aff r (.head _)).2.2.2.2.2.2.1 v hv
      exact ⟨hvars_nc v hv, hr.1, hr.2⟩
  | cons scu srest =>
    cases vars with
    | nil => cases hsub
    | cons x vrest =>
      have hscu_mem : scu ∈ (x :: vrest).map (·.id) := subScrut_mem hsub scu (.head _)
      have hsub_nd := subScrut_nodup hsub hnd
      simp only [List.nodup_cons] at hsub_nd
      cases hctr : findFirstCtrCol0 rows with
      | none =>
        cases rows with
        | nil => rw [matchFlatten_nil_rows]; trivial
        | cons r0 rrest =>
          obtain ⟨j, v, hfv, hvid⟩ := findVarIdx_of_mem hscu_mem
          rw [matchFlatten_allVar scu srest r0 rrest x vrest next hctr hfv]
          have hv_mem : v ∈ x :: vrest := by
            have hfn : ∀ vs : List PVar, ∀ j w, findVarIdx scu vs = some (j, w) → w ∈ vs := by
              intro vs; induction vs with
              | nil => intro _ _ hf; simp [findVarIdx] at hf
              | cons u us ih =>
                intro j w hf; simp only [findVarIdx] at hf
                split at hf
                · simp only [Option.some.injEq, Prod.mk.injEq] at hf
                  obtain ⟨_, rfl⟩ := hf; exact .head _
                · simp only [Option.map_eq_some_iff] at hf
                  obtain ⟨⟨j', w'⟩, hf', hmk⟩ := hf; cases hmk
                  exact .tail _ (ih j' w' hf')
            exact hfn (x :: vrest) j v hfv
          have hwq_nc : pattMark v.q (r0 :: rrest) ≠ .Q2 :=
            pattMark_ne_Q2 (hvars_nc v hv_mem) (fun r hr => (hrows_aff r hr).2.1)
          have hvars_nc' : ∀ w ∈ updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest), w.q ≠ .Q2 := by
            intro w hw
            have hfn : ∀ vs : List PVar, (∀ u ∈ vs, u.q ≠ .Q2) →
                ∀ w ∈ updateVarQ v.id (pattMark v.q (r0 :: rrest)) vs, w.q ≠ .Q2 := by
              intro vs hvs w hw
              induction vs with
              | nil => cases hw
              | cons u us ih =>
                simp only [updateVarQ, List.mem_cons] at hw
                cases hw with
                | inl heq =>
                  subst heq
                  by_cases h : u.id == v.id
                  · simp [h, hwq_nc]
                  · simp [h, hvs u (.head _)]
                | inr hm => exact ih (fun y hy => hvs y (.tail _ hy)) hm
            exact hfn (x :: vrest) hvars_nc w hw
          have hvars_lt' : ∀ w ∈ updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest), w.id < next := by
            intro w hw
            have hm : w.id ∈ (updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest)).map (·.id) :=
              List.mem_map_of_mem hw
            rw [updateVarQ_map_id] at hm
            obtain ⟨u, hu, huid⟩ := List.mem_map.1 hm
            exact huid ▸ hvars_lt u hu
          have hwf_allvar : ∀ r' ∈ allVarRows v.id (r0 :: rrest), wfPatt.wfPattList ar r'.patts := by
            intro r' hr'
            have hfn : ∀ rs : List Row, (∀ r ∈ rs, wfPatt.wfPattList ar r.patts) →
                ∀ r' ∈ allVarRows v.id rs, wfPatt.wfPattList ar r'.patts := by
              intro rs hrs r' hr'
              induction rs with
              | nil => cases hr'
              | cons r rs ih =>
                have hr := hrs r (.head _)
                cases hp : r.patts with
                | nil => simp [allVarRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                | cons p prest =>
                  cases p with
                  | pctr _ _ => simp [allVarRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                  | pvar _ _ =>
                    simp only [allVarRows, hp, List.mem_cons] at hr'
                    cases hr' with
                    | inl heq => subst heq; simp only [hp, wfPatt.wfPattList] at hr; exact hr.2
                    | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
            exact hfn (r0 :: rrest) hrows_wf r' hr'
          apply ih_rec srest (allVarRows v.id (r0 :: rrest))
            (updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest))
            (triLex_allVar v.id (r0 :: rrest) scu srest (x :: vrest) _) next
            (subScrut_updateVarQ _ _ (subScrut_tail hsub))
            (by rw [updateVarQ_map_id]; exact hnd) hvars_lt' hvars_nc' hwf_allvar
          intro r' hr'
          have hfn : ∀ rs : List Row,
              (∀ r ∈ rs, rowAffine (scu :: srest) (x :: vrest) next r ∧
                (pattMark v.q (r0 :: rrest) = .Q0 →
                  match r.patts with | .pvar _ pq :: _ => pq = .Q0 | _ => True)) →
              ∀ r' ∈ allVarRows v.id rs,
                rowAffine srest (updateVarQ v.id (pattMark v.q (r0 :: rrest)) (x :: vrest)) next r' := by
            intro rs hrs r' hr'
            induction rs with
            | nil => cases hr'
            | cons r rs ih =>
              have ⟨hraff, hrm0⟩ := hrs r (.head _)
              cases hp : r.patts with
              | nil => simp [allVarRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
              | cons p prest =>
                cases p with
                | pctr _ _ => simp [allVarRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                | pvar pid pq =>
                  simp only [allVarRows, hp, List.mem_cons] at hr'
                  cases hr' with
                  | inl heq =>
                    subst heq
                    obtain ⟨hrl, hpnc, hplt, hrlt, hrnd, hdisj, hrvars, hrpatts, hnalias⟩ := hraff
                    simp only [hp, List.length_cons, pattNonCopy.pattNonCopyList, pattNonCopy,
                      pattIds.pattIdsList, pattIds, List.singleton_append, List.nodup_cons,
                      rowDisj, colNonAlias] at hrl hpnc hplt hrnd hdisj hnalias
                    have hpid_bounds := hrpatts (pid, pq) (by simp [hp, pattQuans.pattQuansList, pattQuans])
                    have hv_bounds := hrvars v hv_mem
                    have hsub_v : (pattMark v.q (r0 :: rrest) = .Q0 → bexprUses v.id (bexprSub pid (.var v.id) r.rhs) = 0) ∧
                                  (pattMark v.q (r0 :: rrest) = .Q1 → bexprUses v.id (bexprSub pid (.var v.id) r.rhs) ≤ 1) := by
                      constructor
                      · intro hm0
                        have hpq0 : pq = .Q0 := by have := hrm0 hm0; simpa [hp] using this
                        have hvq0 : v.q = .Q0 := (pattMark_eq_Q0 hm0).1
                        rw [bexprUses_sub]
                        simp only [bexprUses, beq_self_eq_true, ↓reduceIte, Nat.mul_one]
                        have h1 := hv_bounds.1 hvq0
                        have h2 := hpid_bounds.1 hpq0
                        by_cases hvp : v.id = pid
                        · simp [hvp, h2]
                        · simp [beq_false_of_ne hvp, h1, h2]
                      · intro hm1
                        rw [bexprUses_sub]
                        simp only [bexprUses, beq_self_eq_true, ↓reduceIte, Nat.mul_one]
                        have h2 : bexprUses pid r.rhs ≤ 1 := by
                          cases hpq : pq with
                          | Q0 => rw [hpid_bounds.1 hpq]; exact Nat.zero_le 1
                          | Q1 => exact hpid_bounds.2 hpq
                          | Q2 => exact absurd hpq hpnc.1
                        by_cases hvp : v.id = pid
                        · simp [hvp, h2]
                        · simp only [beq_false_of_ne hvp, Bool.false_eq_true, ↓reduceIte]
                          have hna := hnalias.1 pid (.head _) (hvid ▸ Ne.symm hvp)
                          rw [← hvid] at hna; omega
                    have hsub_ne : ∀ z, z ≠ v.id → bexprUses z (bexprSub pid (.var v.id) r.rhs) ≤ bexprUses z r.rhs := by
                      intro z hzne
                      rw [bexprUses_sub]
                      have : bexprUses z (.var v.id) = 0 := by simp [bexprUses, beq_false_of_ne (Ne.symm hzne)]
                      rw [this, Nat.mul_zero, Nat.add_zero]
                      split <;> omega
                    have hv_not_prest : v.id ∉ pattIds.pattIdsList prest :=
                      hvid ▸ rowDisj_not_mem hdisj.2 hscu_mem hsub_nd.1
                    refine ⟨Nat.succ.inj hrl, hpnc.2, fun id hid => hplt id (.tail _ hid),
                      bexprBoundLt_sub (fun z hz => by simp [bexprIds] at hz; subst hz; exact hvars_lt v hv_mem) hrlt,
                      hrnd.2, by rw [updateVarQ_map_id]; exact hdisj.2, ?_, ?_, ?_⟩
                    · intro w hw
                      have hw_ex : ∀ vs : List PVar, ∀ w ∈ updateVarQ v.id (pattMark v.q (r0 :: rrest)) vs,
                          (w.id = v.id ∧ w.q = pattMark v.q (r0 :: rrest)) ∨ (w.id ≠ v.id ∧ w ∈ vs) := by
                        intro vs; induction vs with
                        | nil => intro _ h; cases h
                        | cons u us ihu =>
                          intro w h; simp only [updateVarQ, List.mem_cons] at h
                          cases h with
                          | inl heq =>
                            subst heq
                            by_cases h : u.id = v.id
                            · left; simp [h]
                            · right; simp [beq_false_of_ne h, h]
                          | inr hm =>
                            cases ihu w hm with
                            | inl hl => exact .inl hl
                            | inr hr => exact .inr ⟨hr.1, .tail _ hr.2⟩
                      cases hw_ex (x :: vrest) w hw with
                      | inl hl => obtain ⟨h1, h2⟩ := hl; rw [h1, h2]; exact hsub_v
                      | inr hr =>
                        obtain ⟨hne, hmem⟩ := hr
                        have hle := hsub_ne w.id hne
                        have hwb := hrvars w hmem
                        exact ⟨fun h0 => Nat.le_zero.1 (Nat.le_trans hle (Nat.le_of_eq (hwb.1 h0))),
                          fun h1 => Nat.le_trans hle (hwb.2 h1)⟩
                    · intro pair hpair
                      have hpe : pair.1 ≠ v.id := fun heq =>
                        hv_not_prest (heq ▸ pattQuans_mem_ids.pattQuansList_mem_ids prest hpair)
                      have hle := hsub_ne pair.1 hpe
                      have hpb := hrpatts pair (by simp [hp, pattQuans.pattQuansList, pattQuans]; exact .inr hpair)
                      exact ⟨fun h0 => Nat.le_zero.1 (Nat.le_trans hle (Nat.le_of_eq (hpb.1 h0))),
                        fun h1 => Nat.le_trans hle (hpb.2 h1)⟩
                    · exact colNonAlias_le hnalias.2
                        (fun s hs => hsub_ne s (fun heq => hsub_nd.1 (hvid ▸ heq ▸ hs)))
                        (fun id hid => hsub_ne id (fun heq => hv_not_prest (heq ▸ hid)))
                  | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
          exact hfn (r0 :: rrest) (fun r hr => ⟨hrows_aff r hr, fun hm0 => (pattMark_eq_Q0 hm0).2 r hr⟩) r' hr'
      | some kc =>
        obtain ⟨k, cargs⟩ := kc
        obtain ⟨j, w, hf, hwid⟩ := findVarIdx_of_mem hscu_mem
        cases j with
        | zero =>
          rw [matchFlatten_hit scu srest rows x vrest next hctr hf]
          have hxscu : x.id = scu := by
            simp only [findVarIdx] at hf
            split at hf
            · exact beq_iff_eq.1 ‹_›
            · simp only [Option.map_eq_some_iff] at hf
              obtain ⟨⟨_, _⟩, _, hmk⟩ := hf; cases hmk
          have hsub_tail : SubScrut srest vrest := by
            cases hsub with
            | keep hs => exact hs
            | skip hs =>
              simp only [List.map_cons, List.nodup_cons] at hnd
              exact absurd (hxscu ▸ subScrut_mem hs scu (.head _)) hnd.1
          have hcargs_info : cargs.length = ar k ∧ pattNonCopy.pattNonCopyList cargs := by
            have hfn : ∀ rs : List Row,
                (∀ r ∈ rs, wfPatt.wfPattList ar r.patts ∧ pattNonCopy.pattNonCopyList r.patts) →
                findFirstCtrCol0 rs = some (k, cargs) →
                cargs.length = ar k ∧ pattNonCopy.pattNonCopyList cargs := by
              intro rs hrs hff
              induction rs with
              | nil => simp [findFirstCtrCol0] at hff
              | cons r rs ih =>
                cases hp : r.patts with
                | nil => simp [findFirstCtrCol0, hp] at hff; exact ih (fun u hu => hrs u (.tail _ hu)) hff
                | cons p prest =>
                  cases p with
                  | pvar _ _ => simp [findFirstCtrCol0, hp] at hff; exact ih (fun u hu => hrs u (.tail _ hu)) hff
                  | pctr kj pargs =>
                    simp only [findFirstCtrCol0, hp, Option.some.injEq, Prod.mk.injEq] at hff
                    obtain ⟨rfl, rfl⟩ := hff
                    have ⟨h1, h2⟩ := hrs r (.head _)
                    simp only [hp, wfPatt.wfPattList, wfPatt, pattNonCopy.pattNonCopyList, pattNonCopy] at h1 h2
                    exact ⟨h1.1.1, h2.1⟩
            exact hfn rows (fun r hr => ⟨hrows_wf r hr, (hrows_aff r hr).2.1⟩) hctr
          rcases hmk : mkFreshVars next (pattMark x.q rows) cargs with ⟨xs, next'⟩
          have hmk_spec := mkFreshVars_spec next (pattMark x.q rows) cargs
          have hxq_nc : pattMark x.q rows ≠ .Q2 :=
            pattMark_ne_Q2 (hvars_nc x (.head _)) (fun r hr => (hrows_aff r hr).2.1)
          have hmk_nc := mkFreshVars_ne_Q2 next (pattMark x.q rows) cargs hxq_nc hcargs_info.2
          rw [hmk] at hmk_spec hmk_nc; dsimp only at hmk_spec hmk_nc
          obtain ⟨hxs_len, hnext', hxs_range, hxs_nd⟩ := hmk_spec
          dsimp only; simp only [treeAffine]
          constructor
          · -- hit branch
            simp only [List.map_cons, List.nodup_cons] at hnd
            have hnd_hit : ((xs ++ vrest).map (·.id)).Nodup := by
              rw [List.map_append, List.nodup_append]
              refine ⟨hxs_nd, hnd.2, ?_⟩
              intro a ha b hb heq
              obtain ⟨va, hva, rfl⟩ := List.mem_map.1 ha
              obtain ⟨vb, hvb, rfl⟩ := List.mem_map.1 hb
              have := (hxs_range va hva).1; have := hvars_lt vb (.tail _ hvb); omega
            have hvars_lt_hit : ∀ v ∈ xs ++ vrest, v.id < next' := by
              intro v hv
              cases List.mem_append.1 hv with
              | inl h1 => exact (hxs_range v h1).2
              | inr h2 => have := hvars_lt v (.tail _ h2); omega
            have hvars_nc_hit : ∀ v ∈ xs ++ vrest, v.q ≠ .Q2 := by
              intro v hv
              cases List.mem_append.1 hv with
              | inl h1 => exact (hmk_nc v h1).1
              | inr h2 => exact hvars_nc v (.tail _ h2)
            have hwf_hit : ∀ r' ∈ hitRows x.id k xs rows, wfPatt.wfPattList ar r'.patts := by
              intro r' hr'
              have hfn : ∀ rs : List Row, (∀ r ∈ rs, wfPatt.wfPattList ar r.patts) →
                  ∀ r' ∈ hitRows x.id k xs rs, wfPatt.wfPattList ar r'.patts := by
                intro rs hrs r' hr'
                induction rs with
                | nil => cases hr'
                | cons r rs ih =>
                  have hr := hrs r (.head _)
                  cases hp : r.patts with
                  | nil => simp [hitRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                  | cons p prest =>
                    simp only [hp, wfPatt.wfPattList] at hr
                    cases p with
                    | pctr kj pargs =>
                      by_cases hkj : kj == k
                      · simp only [hitRows, hp, hkj, ↓reduceIte, List.mem_cons] at hr'
                        cases hr' with
                        | inl heq => subst heq; exact wfPattList_append hr.1.2 hr.2
                        | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
                      · simp only [hitRows, hp, hkj, Bool.false_eq_true, ↓reduceIte] at hr'
                        exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                    | pvar _ _ =>
                      simp only [hitRows, hp, List.mem_cons] at hr'
                      cases hr' with
                      | inl heq => subst heq; exact wfPattList_append (wfPattList_fresh ar xs) hr.2
                      | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
              exact hfn rows hrows_wf r' hr'
            apply ih_rec (xs.map (·.id) ++ srest) (hitRows x.id k xs rows)
              (xs ++ vrest) (Prod.Lex.left _ _ (rowsCtrCount_hit_lt x.id k xs rows hctr)) next' (subScrut_append_fresh xs hsub_tail) hnd_hit
              hvars_lt_hit hvars_nc_hit hwf_hit
            intro r' hr'
            have hfn : ∀ rs : List Row,
                (∀ r ∈ rs, wfPatt.wfPattList ar r.patts ∧
                  rowAffine (scu :: srest) (x :: vrest) next r ∧
                  (pattMark x.q rows = .Q0 →
                    match r.patts with | .pvar _ pq :: _ => pq = .Q0 | _ => True)) →
                ∀ r' ∈ hitRows x.id k xs rs,
                  rowAffine (xs.map (·.id) ++ srest) (xs ++ vrest) next' r' := by
              intro rs hrs r' hr'
              induction rs with
              | nil => cases hr'
              | cons r rs ih =>
                have ⟨hwfp, hraff, hrm0⟩ := hrs r (.head _)
                obtain ⟨hrl, hpnc, hplt, hrlt, hrnd, hdisj, hrvars, hrpatts, hnalias⟩ := hraff
                have hx_bounds := hrvars x (.head _)
                have hx_le1 : bexprUses x.id r.rhs ≤ 1 := by
                  cases hxq : x.q with
                  | Q0 => rw [hx_bounds.1 hxq]; exact Nat.zero_le 1
                  | Q1 => exact hx_bounds.2 hxq
                  | Q2 => exact absurd hxq (hvars_nc x (.head _))
                cases hp : r.patts with
                | nil => simp [hitRows, hp] at hr'; exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                | cons p prest =>
                  simp only [hp, List.length_cons, wfPatt.wfPattList, pattNonCopy.pattNonCopyList,
                    pattIds.pattIdsList, colNonAlias] at hwfp hrl hpnc hplt hrnd hdisj hnalias
                  cases p with
                  | pctr kj pargs =>
                    by_cases hkj : kj == k
                    · have hkj_eq : kj = k := beq_iff_eq.1 hkj
                      subst hkj_eq
                      simp only [hitRows, hp, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hr'
                      cases hr' with
                      | inl heq =>
                        subst heq
                        have hpargs_len : pargs.length = xs.length := by rw [hwfp.1.1, ← hcargs_info.1, hxs_len]
                        have hsub_lt : ∀ z < next, z ≠ x.id →
                            bexprUses z (bexprSub x.id (pattToExpr (.pctr kj (freshPattList xs))) r.rhs) =
                              bexprUses z r.rhs := by
                          intro z hz hne
                          rw [bexprUses_sub, bexprUses_freshCtr kj xs z hxs_nd]
                          have hnot_xs : z ∉ xs.map (·.id) := fun hm => by
                            obtain ⟨v, hv, hvid⟩ := List.mem_map.1 hm; have := (hxs_range v hv).1; omega
                          simp [hnot_xs, beq_false_of_ne hne]
                        have hsub_xs : ∀ v ∈ xs,
                            bexprUses v.id (bexprSub x.id (pattToExpr (.pctr kj (freshPattList xs))) r.rhs) =
                              bexprUses x.id r.rhs := by
                          intro v hv
                          rw [bexprUses_sub, bexprUses_freshCtr kj xs v.id hxs_nd]
                          have hvin : v.id ∈ xs.map (·.id) := List.mem_map_of_mem hv
                          have hv_not_rhs : v.id ∉ bexprIds r.rhs := fun hm => by
                            have := (hxs_range v hv).1; have := hrlt v.id hm; omega
                          have hv0 := bexprUses_zero_of_not_mem hv_not_rhs
                          have hne : v.id ≠ x.id := by have := (hxs_range v hv).1; have := hvars_lt x (.head _); omega
                          simp [hvin, beq_false_of_ne hne, hv0]
                        refine ⟨by simp [hpargs_len, Nat.succ.inj hrl],
                          pattNonCopyList_append hpnc.1 hpnc.2,
                          fun id hid => by rw [pattIdsList_append] at hid; have := hplt id hid; omega,
                          bexprBoundLt_sub (bexprBoundLt_freshCtr (fun v hv => (hxs_range v hv).2))
                            (fun z hz => by have := hrlt z hz; omega),
                          by rw [pattIdsList_append]; exact hrnd,
                          ?_, ?_, ?_, ?_⟩
                        · rw [List.map_append]
                          apply rowDisj_ctr_aux (xs.map (·.id) ++ vrest.map (·.id)) hpargs_len.symm
                          · intro id hid hm
                            cases List.mem_append.1 hm with
                            | inl h1 =>
                              obtain ⟨v, hv, hvid⟩ := List.mem_map.1 h1
                              have := (hxs_range v hv).1; have := hplt id (List.mem_append_left _ hid); omega
                            | inr h2 => exact hdisj.1 id hid (.tail _ h2)
                          · exact rowDisj_weaken_bound hdisj.2
                              (fun id hid => hplt id (List.mem_append_right _ hid))
                              (fun z hz hlt => by
                                cases List.mem_append.1 hz with
                                | inl h1 =>
                                  obtain ⟨v, hv, hvid⟩ := List.mem_map.1 h1
                                  have := (hxs_range v hv).1; omega
                                | inr h2 => exact .tail _ h2)
                        · intro v hv
                          cases List.mem_append.1 hv with
                          | inl h1 =>
                            rw [hsub_xs v h1]
                            exact ⟨fun h0 => hx_bounds.1 (pattMark_eq_Q0 ((hmk_nc v h1).2 h0)).1,
                              fun _ => hx_le1⟩
                          | inr h2 =>
                            have hne : v.id ≠ x.id := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem h2)
                            rw [hsub_lt v.id (hvars_lt v (.tail _ h2)) hne]
                            exact hrvars v (.tail _ h2)
                        · intro pair hpair
                          rw [pattQuansList_append] at hpair
                          have hid_in : pair.1 ∈ pattIds.pattIdsList pargs ++ pattIds.pattIdsList prest := by
                            cases List.mem_append.1 hpair with
                            | inl h1 => exact List.mem_append_left _ (pattQuans_mem_ids.pattQuansList_mem_ids pargs h1)
                            | inr h2 => exact List.mem_append_right _ (pattQuans_mem_ids.pattQuansList_mem_ids prest h2)
                          have hne : pair.1 ≠ x.id := by
                            cases List.mem_append.1 hid_in with
                            | inl h1 => exact fun heq => hdisj.1 x.id (heq ▸ h1) (.head _)
                            | inr h2 => exact fun heq =>
                              rowDisj_not_mem hdisj.2 (.head _) (by dsimp only; rw [hxscu]; exact hsub_nd.1) (by dsimp only; rw [← heq]; exact h2)
                          rw [hsub_lt pair.1 (hplt pair.1 hid_in) hne]
                          exact hrpatts pair (by simpa [hp, pattQuans.pattQuansList, pattQuans] using hpair)
                        · apply colNonAlias_ctr_append hpargs_len.symm
                          · intro v hv id hid
                            have hne_id : id ≠ x.id := fun heq => hdisj.1 x.id (heq ▸ hid) (.head _)
                            rw [hsub_xs v hv, hsub_lt id (hplt id (List.mem_append_left _ hid)) hne_id]
                            have hna := hnalias.1 id hid (hxscu ▸ hne_id)
                            rw [← hxscu] at hna; exact hna
                          · apply colNonAlias_le hnalias.2
                            · intro s hs
                              have hlt : s < next := by
                                have hm := subScrut_mem hsub_tail s hs
                                obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm; exact hvars_lt u (.tail _ hu)
                              have hne : s ≠ x.id := fun heq => hsub_nd.1 (hxscu ▸ heq ▸ hs)
                              rw [hsub_lt s hlt hne]; exact Nat.le_refl _
                            · intro id hid
                              have hne : id ≠ x.id := fun heq =>
                                rowDisj_not_mem hdisj.2 (.head _) (by dsimp only; rw [hxscu]; exact hsub_nd.1) (by dsimp only; rw [← heq]; exact hid)
                              rw [hsub_lt id (hplt id (List.mem_append_right _ hid)) hne]; exact Nat.le_refl _
                      | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
                    · simp only [hitRows, hp, hkj, Bool.false_eq_true, ↓reduceIte] at hr'
                      exact ih (fun u hu => hrs u (.tail _ hu)) hr'
                  | pvar pid pq =>
                    simp only [hitRows, hp, List.mem_cons] at hr'
                    cases hr' with
                    | inl heq =>
                      subst heq
                      simp only [pattIds, List.singleton_append, List.nodup_cons] at hplt hrnd
                      have hpid_bounds := hrpatts (pid, pq) (by simp [hp, pattQuans.pattQuansList, pattQuans])
                      have hcomb_le1 : bexprUses x.id (bexprSub pid (.var x.id) r.rhs) ≤ 1 := by
                        rw [bexprUses_sub]
                        simp only [bexprUses, beq_self_eq_true, ↓reduceIte, Nat.mul_one]
                        have h2 : bexprUses pid r.rhs ≤ 1 := by
                          cases hpq : pq with
                          | Q0 => rw [hpid_bounds.1 hpq]; exact Nat.zero_le 1
                          | Q1 => exact hpid_bounds.2 hpq
                          | Q2 => exact absurd hpq hpnc.1
                        by_cases hxp : x.id = pid
                        · simp [hxp, h2]
                        · simp only [beq_false_of_ne hxp, Bool.false_eq_true, ↓reduceIte]
                          have hna := hnalias.1 pid (.head _) (hxscu ▸ Ne.symm hxp)
                          rw [← hxscu] at hna; exact hna
                      have hcomb_q0 : pattMark x.q rows = .Q0 →
                          bexprUses x.id (bexprSub pid (.var x.id) r.rhs) = 0 := by
                        intro hm0
                        have hpq0 : pq = .Q0 := by have := hrm0 hm0; simpa [hp] using this
                        have hxq0 : x.q = .Q0 := (pattMark_eq_Q0 hm0).1
                        rw [bexprUses_sub]
                        simp only [bexprUses, beq_self_eq_true, ↓reduceIte, Nat.mul_one]
                        have h1 := hx_bounds.1 hxq0
                        have h2 := hpid_bounds.1 hpq0
                        by_cases hxp : x.id = pid
                        · simp [hxp, h2]
                        · simp [beq_false_of_ne hxp, h1, h2]
                      have hsub_lt : ∀ z < next, z ≠ x.id →
                          bexprUses z (bexprSub x.id (pattToExpr (.pctr k (freshPattList xs)))
                            (bexprSub pid (.var x.id) r.rhs)) ≤ bexprUses z r.rhs := by
                        intro z hz hne
                        rw [bexprUses_sub, bexprUses_freshCtr k xs z hxs_nd]
                        have hnot_xs : z ∉ xs.map (·.id) := fun hm => by
                          obtain ⟨v, hv, hvid⟩ := List.mem_map.1 hm; have := (hxs_range v hv).1; omega
                        simp only [hnot_xs, ↓reduceIte, Nat.mul_zero, Nat.add_zero, beq_false_of_ne hne, Bool.false_eq_true]
                        rw [bexprUses_sub]
                        have hvx : bexprUses z (.var x.id) = 0 := by simp [bexprUses, beq_false_of_ne (Ne.symm hne)]
                        rw [hvx, Nat.mul_zero, Nat.add_zero]
                        split <;> omega
                      have hsub_xs : ∀ v ∈ xs,
                          bexprUses v.id (bexprSub x.id (pattToExpr (.pctr k (freshPattList xs)))
                            (bexprSub pid (.var x.id) r.rhs)) =
                            bexprUses x.id (bexprSub pid (.var x.id) r.rhs) := by
                        intro v hv
                        rw [bexprUses_sub, bexprUses_freshCtr k xs v.id hxs_nd]
                        have hvin : v.id ∈ xs.map (·.id) := List.mem_map_of_mem hv
                        have hne : v.id ≠ x.id := by have := (hxs_range v hv).1; have := hvars_lt x (.head _); omega
                        have hv_lt_g : ∀ u ∈ bexprIds (bexprSub pid (.var x.id) r.rhs), u < next :=
                          bexprBoundLt_sub (fun z hz => by simp [bexprIds] at hz; subst hz; exact hvars_lt x (.head _)) hrlt
                        have hv_not_g : v.id ∉ bexprIds (bexprSub pid (.var x.id) r.rhs) := fun hm => by
                          have := (hxs_range v hv).1; have := hv_lt_g v.id hm; omega
                        simp [hvin, beq_false_of_ne hne, bexprUses_zero_of_not_mem hv_not_g]
                      refine ⟨by simp [freshPattList_length, Nat.succ.inj hrl],
                        pattNonCopyList_append (pattNonCopyList_fresh xs (fun v hv => (hmk_nc v hv).1)) hpnc.2,
                        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · intro id hid
                        rw [pattIdsList_append, pattIdsList_fresh, List.mem_append] at hid
                        cases hid with
                        | inl h1 => obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1; exact (hxs_range v hv).2
                        | inr h2 => have := hplt id (.tail _ h2); omega
                      · have hx_lt : x.id < next' := by have := hvars_lt x (.head _); omega
                        have hg_lt := bexprBoundLt_sub (bound := next') (id := pid) (rep := .var x.id)
                          (fun z hz => by simp [bexprIds] at hz; subst hz; exact hx_lt)
                          (fun z hz => by have := hrlt z hz; omega)
                        exact bexprBoundLt_sub (bexprBoundLt_freshCtr (fun v hv => (hxs_range v hv).2)) hg_lt
                      · rw [pattIdsList_append, pattIdsList_fresh, List.nodup_append]
                        refine ⟨hxs_nd, hrnd.2, ?_⟩
                        intro a ha b hb heq
                        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
                        have := (hxs_range v hv).1; have := hplt b (.tail _ hb); omega
                      · rw [List.map_append]
                        apply rowDisj_fresh_aux
                        exact rowDisj_weaken_bound hdisj.2
                          (fun id hid => hplt id (.tail _ hid))
                          (fun z hz hlt => by
                            cases List.mem_append.1 hz with
                            | inl h1 =>
                              obtain ⟨v, hv, hvid⟩ := List.mem_map.1 h1
                              have := (hxs_range v hv).1; omega
                            | inr h2 => exact .tail _ h2)
                      · intro v hv
                        cases List.mem_append.1 hv with
                        | inl h1 =>
                          rw [hsub_xs v h1]
                          exact ⟨fun h0 => hcomb_q0 ((hmk_nc v h1).2 h0), fun _ => hcomb_le1⟩
                        | inr h2 =>
                          have hne : v.id ≠ x.id := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem h2)
                          have hle := hsub_lt v.id (hvars_lt v (.tail _ h2)) hne
                          have hvb := hrvars v (.tail _ h2)
                          exact ⟨fun h0 => Nat.le_zero.1 (Nat.le_trans hle (Nat.le_of_eq (hvb.1 h0))),
                            fun h1 => Nat.le_trans hle (hvb.2 h1)⟩
                      · intro pair hpair
                        rw [pattQuansList_append, pattQuansList_fresh, List.mem_append] at hpair
                        cases hpair with
                        | inl h1 =>
                          obtain ⟨v, hv, hveq⟩ := List.mem_map.1 h1
                          subst hveq; simp only
                          rw [hsub_xs v hv]
                          exact ⟨fun h0 => hcomb_q0 ((hmk_nc v hv).2 h0), fun _ => hcomb_le1⟩
                        | inr h2 =>
                          have hid_in : pair.1 ∈ pattIds.pattIdsList prest := pattQuans_mem_ids.pattQuansList_mem_ids prest h2
                          have hne : pair.1 ≠ x.id := fun heq =>
                            rowDisj_not_mem hdisj.2 (.head _) (by dsimp only; rw [hxscu]; exact hsub_nd.1) (by dsimp only; rw [← heq]; exact hid_in)
                          have hle := hsub_lt pair.1 (hplt pair.1 (.tail _ hid_in)) hne
                          have hpb := hrpatts pair (by simp [hp, pattQuans.pattQuansList, pattQuans]; exact .inr h2)
                          exact ⟨fun h0 => Nat.le_zero.1 (Nat.le_trans hle (Nat.le_of_eq (hpb.1 h0))),
                            fun h1 => Nat.le_trans hle (hpb.2 h1)⟩
                      · apply colNonAlias_fresh_append
                        apply colNonAlias_le hnalias.2
                        · intro s hs
                          have hlt : s < next := by
                            have hm := subScrut_mem hsub_tail s hs
                            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm; exact hvars_lt u (.tail _ hu)
                          have hne : s ≠ x.id := fun heq => hsub_nd.1 (hxscu ▸ heq ▸ hs)
                          exact hsub_lt s hlt hne
                        · intro id hid
                          have hne : id ≠ x.id := fun heq =>
                            rowDisj_not_mem hdisj.2 (.head _) (by dsimp only; rw [hxscu]; exact hsub_nd.1) (by dsimp only; rw [← heq]; exact hid)
                          exact hsub_lt id (hplt id (.tail _ hid)) hne
                    | inr ht => exact ih (fun u hu => hrs u (.tail _ hu)) ht
            exact hfn rows (fun r hr => ⟨hrows_wf r hr, hrows_aff r hr, fun hm0 => (pattMark_eq_Q0 hm0).2 r hr⟩) r' hr'
          · -- miss branch
            have hsub_mem : ∀ rs : List Row, ∀ r' ∈ missRows k rs, r' ∈ rs := by
              intro rs r' hr'
              induction rs with
              | nil => cases hr'
              | cons r rs ih =>
                cases hp : r.patts with
                | nil => simp [missRows, hp] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
                | cons p _ =>
                  cases p with
                  | pvar _ _ => simp [missRows, hp] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
                  | pctr kj _ =>
                    by_cases hkj : kj == k
                    · simp [missRows, hp, hkj] at hr'; exact .tail _ (ih hr')
                    · simp [missRows, hp, hkj] at hr'; cases hr' with | inl h => exact h ▸ .head _ | inr h => exact .tail _ (ih h)
            apply ih_rec (scu :: srest) (missRows k rows) (x :: vrest)
              (Prod.Lex.left _ _ (rowsCtrCount_miss_lt k rows hctr)) next'
              hsub hnd (fun v hv => by have := hvars_lt v hv; omega) hvars_nc
              (fun r' hr' => hrows_wf r' (hsub_mem rows r' hr'))
            intro r' hr'
            obtain ⟨hrl, hpnc, hplt, hrlt, hrnd, hdisj, hrvars, hrpatts, hnalias⟩ :=
              hrows_aff r' (hsub_mem rows r' hr')
            exact ⟨hrl, hpnc, fun id hid => by have := hplt id hid; omega,
              fun id hid => by have := hrlt id hid; omega, hrnd, hdisj, hrvars, hrpatts, hnalias⟩
        | succ j =>
          rw [matchFlatten_skip scu srest rows x vrest next hctr hf]
          have hjlt : j + 1 < (x :: vrest).length := findVarIdx_lt hf
          obtain ⟨hsub_drop, _⟩ := subScrut_drop_findVarIdx hsub hnd hf
          have hnd_drop : (((x :: vrest).drop (j + 1)).map (·.id)).Nodup := by
            rw [List.map_drop]; exact hnd.drop
          have hinner : treeAffine (matchFlatten (scu :: srest) rows ((x :: vrest).drop (j + 1)) next) := by
            apply ih_rec (scu :: srest) rows ((x :: vrest).drop (j + 1))
              (Prod.Lex.right _ (Prod.Lex.right _ (by simp only [List.length_drop, List.length_cons]; omega))) next
              hsub_drop hnd_drop
              (fun v hv => hvars_lt v (List.mem_of_mem_drop hv))
              (fun v hv => hvars_nc v (List.mem_of_mem_drop hv))
              hrows_wf
            intro r hr
            obtain ⟨hrl, hpnc, hplt, hrlt, hrnd, hdisj, hrvars, hrpatts, hnalias⟩ := hrows_aff r hr
            exact ⟨hrl, hpnc, hplt, hrlt, hrnd,
              rowDisj_mono hdisj (fun z hz => by
                obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
                exact List.mem_map_of_mem (List.mem_of_mem_drop hv)),
              fun v hv => hrvars v (List.mem_of_mem_drop hv), hrpatts, hnalias⟩
          apply treeAffine_wrapLams ((x :: vrest).take (j + 1)) _ hinner
          intro v hv
          have hv_in : v ∈ x :: vrest := List.mem_of_mem_take hv
          have hv_not_drop : v.id ∉ ((x :: vrest).drop (j + 1)).map (·.id) := by
            have htd : ((x :: vrest).take (j + 1)).map (·.id) ++ ((x :: vrest).drop (j + 1)).map (·.id) =
                (x :: vrest).map (·.id) := by rw [← List.map_append, List.take_append_drop]
            rw [← htd, List.nodup_append] at hnd
            exact fun hm => hnd.2.2 v.id (List.mem_map_of_mem hv) v.id hm rfl
          refine ⟨hvars_nc v hv_in, ?_, ?_⟩
          · intro h0
            exact Nat.le_zero.1 (treeUses_matchFlatten_le (scu :: srest) rows ((x :: vrest).drop (j + 1))
              next v.id 0 hv_not_drop (hvars_lt v hv_in)
              (fun r hr => Nat.le_of_eq (((hrows_aff r hr).2.2.2.2.2.2.1 v hv_in).1 h0)))
          · intro h1
            exact treeUses_matchFlatten_le (scu :: srest) rows ((x :: vrest).drop (j + 1))
              next v.id 1 hv_not_drop (hvars_lt v hv_in)
              (fun r hr => ((hrows_aff r hr).2.2.2.2.2.2.1 v hv_in).2 h1)

theorem match_flatten_affine (ar : ArityMap)
    (scruts : List VarId) (rows : List Row) (vars : List PVar) (next : VarId)
    (hsub : SubScrut scruts vars)
    (hnd : (vars.map (·.id)).Nodup)
    (hvars_lt : ∀ v ∈ vars, v.id < next)
    (hvars_nc : ∀ v ∈ vars, v.q ≠ .Q2)
    (hrows_wf : ∀ r ∈ rows, wfPatt.wfPattList ar r.patts)
    (hrows_aff : ∀ r ∈ rows, rowAffine scruts vars next r) :
    treeAffine (matchFlatten scruts rows vars next) :=
  match_flatten_affine_aux ar scruts rows vars next hsub hnd hvars_lt hvars_nc hrows_wf hrows_aff

end Align.MatchFlatten
