import BendCore.SupGen.MDL

namespace BendCore.SupGen.LibraryLearn

open BendCore.SupGen.MDL

abbrev Corpus := List LExpr
abbrev LibEntry := Name × LExpr
abbrev Lib := List LibEntry

def occursLibRef (name : Name) : LExpr → Bool
  | .var _ => false
  | .const _ => false
  | .prim _ a b => occursLibRef name a || occursLibRef name b
  | .lam b => occursLibRef name b
  | .app f a => occursLibRef name f || occursLibRef name a
  | .ite c t e => occursLibRef name c || occursLibRef name t || occursLibRef name e
  | .libRef n => n == name

def occursLibRefInCorpus (name : Name) : Corpus → Bool
  | [] => false
  | e :: es => occursLibRef name e || occursLibRefInCorpus name es

def substHoleAt (d : Nat) (body arg : LExpr) : LExpr :=
  match body with
  | .var i => if i == d then arg else .var i
  | .const n => .const n
  | .prim op a b => .prim op (substHoleAt d a arg) (substHoleAt d b arg)
  | .lam b => .lam (substHoleAt (d + 1) b arg)
  | .app f a => .app (substHoleAt d f arg) (substHoleAt d a arg)
  | .ite c t e => .ite (substHoleAt d c arg) (substHoleAt d t arg) (substHoleAt d e arg)
  | .libRef n => .libRef n

def substHole (body arg : LExpr) : LExpr := substHoleAt 0 body arg

def holeCount (d : Nat) : LExpr → Nat
  | .var i => if i == d then 1 else 0
  | .const _ => 0
  | .prim _ a b => holeCount d a + holeCount d b
  | .lam b => holeCount (d + 1) b
  | .app (.libRef _) a => holeCount d a
  | .app f a => holeCount d f + holeCount d a
  | .ite c t e => holeCount d c + holeCount d t + holeCount d e
  | .libRef _ => 0

def mergeMatch : Option (Option LExpr) → Option (Option LExpr) → Option (Option LExpr)
  | some none, x => x
  | x, some none => x
  | some (some a1), some (some a2) => if a1 == a2 then some (some a1) else none
  | _, _ => none

def matchHoleAt (d : Nat) : LExpr → LExpr → Option (Option LExpr)
  | .var i, t =>
    if i == d then
      match t with
      | .libRef _ => none
      | _ => some (some t)
    else if t == .var i then some none else none
  | .const n, .const m => if n == m then some none else none
  | .prim op1 a1 b1, .prim op2 a2 b2 =>
    if op1 == op2 then mergeMatch (matchHoleAt d a1 a2) (matchHoleAt d b1 b2) else none
  | .lam b1, .lam b2 => matchHoleAt (d + 1) b1 b2
  | .app f1 a1, .app f2 a2 => mergeMatch (matchHoleAt d f1 f2) (matchHoleAt d a1 a2)
  | .ite c1 t1 e1, .ite c2 t2 e2 =>
    mergeMatch (mergeMatch (matchHoleAt d c1 c2) (matchHoleAt d t1 t2)) (matchHoleAt d e1 e2)
  | .libRef n1, .libRef n2 => if n1 == n2 then some none else none
  | _, _ => none

def matchPattern (body target : LExpr) : Option LExpr :=
  match matchHoleAt 0 body target with
  | some (some arg) => some arg
  | some none => some (.const 0)
  | none => none

private theorem mergeMatch_none {x y : Option (Option LExpr)}
    (hm : mergeMatch x y = some none) : x = some none ∧ y = some none := by
  cases x with
  | none => cases y with | none => cases hm | some oy => cases oy <;> cases hm
  | some ox =>
    cases ox with
    | none => exact ⟨rfl, hm⟩
    | some vx =>
      cases y with
      | none => cases hm
      | some oy =>
        cases oy with
        | none => cases hm
        | some vy => simp only [mergeMatch] at hm; split at hm <;> cases hm

private theorem mergeMatch_some {x y : Option (Option LExpr)} {v : LExpr}
    (hm : mergeMatch x y = some (some v)) :
    (x = some none ∧ y = some (some v)) ∨
    (x = some (some v) ∧ y = some none) ∨
    (x = some (some v) ∧ y = some (some v)) := by
  cases x with
  | none => cases y with | none => cases hm | some oy => cases oy <;> cases hm
  | some ox =>
    cases ox with
    | none => exact Or.inl ⟨rfl, hm⟩
    | some vx =>
      cases y with
      | none => cases hm
      | some oy =>
        cases oy with
        | none =>
          simp only [mergeMatch] at hm
          injection hm with h1; injection h1 with h2; subst h2
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | some vy =>
          simp only [mergeMatch] at hm
          split at hm
          · rename_i hxy
            have hveq : vx = vy := eq_of_beq hxy
            injection hm with h1; injection h1 with h2; subst h2; subst hveq
            exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · cases hm

private theorem matchHoleAt_sound (d : Nat) (body target : LExpr) :
    (matchHoleAt d body target = some none →
      (∀ arg, substHoleAt d body arg = target) ∧ holeCount d body = 0) ∧
    (∀ arg, matchHoleAt d body target = some (some arg) →
      substHoleAt d body arg = target ∧ 1 ≤ holeCount d body ∧ ∀ n, arg ≠ .libRef n) := by
  induction body generalizing d target with
  | var i =>
    constructor
    · intro h
      simp only [matchHoleAt] at h
      split at h
      · cases target <;> simp at h
      · split at h
        · rename_i hne heq
          have ht : target = .var i := eq_of_beq heq
          subst ht
          exact ⟨fun _ => by simp [substHoleAt, hne], by simp [holeCount, hne]⟩
        · cases h
    · intro arg h
      simp only [matchHoleAt] at h
      split at h
      · rename_i heq
        cases target with
        | libRef n => simp at h
        | var _ | const _ | prim _ _ _ | lam _ | app _ _ | ite _ _ _ =>
          simp at h
          subst h
          exact ⟨by simp [substHoleAt, heq], by simp [holeCount, heq], fun _ hc => by cases hc⟩
      · split at h <;> cases h
  | const n =>
    constructor
    · intro h
      cases target with
      | const m =>
        simp only [matchHoleAt] at h
        split at h
        · rename_i heq
          have : n = m := eq_of_beq heq
          subst this
          exact ⟨fun _ => rfl, rfl⟩
        · cases h
      | _ => simp [matchHoleAt] at h
    · intro arg h
      cases target with
      | const m =>
        simp only [matchHoleAt] at h
        split at h <;> cases h
      | _ => simp [matchHoleAt] at h
  | libRef n =>
    constructor
    · intro h
      cases target with
      | libRef m =>
        simp only [matchHoleAt] at h
        split at h
        · rename_i heq
          have : n = m := eq_of_beq heq
          subst this
          exact ⟨fun _ => rfl, rfl⟩
        · cases h
      | _ => simp [matchHoleAt] at h
    · intro arg h
      cases target with
      | libRef m =>
        simp only [matchHoleAt] at h
        split at h <;> cases h
      | _ => simp [matchHoleAt] at h
  | lam b ih =>
    constructor
    · intro h
      cases target with
      | lam b2 =>
        have ⟨hs, hc⟩ := (ih (d + 1) b2).1 h
        exact ⟨fun arg => by simp [substHoleAt, hs arg], hc⟩
      | _ => simp [matchHoleAt] at h
    · intro arg h
      cases target with
      | lam b2 =>
        have ⟨hs, hc, hnr⟩ := (ih (d + 1) b2).2 arg h
        exact ⟨by simp [substHoleAt, hs], hc, hnr⟩
      | _ => simp [matchHoleAt] at h
  | prim op1 a1 b1 iha ihb =>
    constructor
    · intro h
      cases target with
      | prim op2 a2 b2 =>
        simp only [matchHoleAt] at h
        split at h
        · rename_i hop
          have : op1 = op2 := eq_of_beq hop
          subst this
          have ⟨ha, hb⟩ := mergeMatch_none h
          have ⟨hsa, hca⟩ := (iha d a2).1 ha
          have ⟨hsb, hcb⟩ := (ihb d b2).1 hb
          exact ⟨fun arg => by simp [substHoleAt, hsa arg, hsb arg], by simp [holeCount, hca, hcb]⟩
        · cases h
      | _ => simp [matchHoleAt] at h
    · intro arg h
      cases target with
      | prim op2 a2 b2 =>
        simp only [matchHoleAt] at h
        split at h
        · rename_i hop
          have : op1 = op2 := eq_of_beq hop
          subst this
          rcases mergeMatch_some h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have ⟨hsa, _⟩ := (iha d a2).1 ha
            have ⟨hsb, hcb, hnr⟩ := (ihb d b2).2 arg hb
            exact ⟨by simp [substHoleAt, hsa arg, hsb], by simp [holeCount]; omega, hnr⟩
          · have ⟨hsa, hca, hnr⟩ := (iha d a2).2 arg ha
            have ⟨hsb, _⟩ := (ihb d b2).1 hb
            exact ⟨by simp [substHoleAt, hsa, hsb arg], by simp [holeCount]; omega, hnr⟩
          · have ⟨hsa, hca, hnr⟩ := (iha d a2).2 arg ha
            have ⟨hsb, _, _⟩ := (ihb d b2).2 arg hb
            exact ⟨by simp [substHoleAt, hsa, hsb], by simp [holeCount]; omega, hnr⟩
        · cases h
      | _ => simp [matchHoleAt] at h
  | app f1 a1 ihf iha =>
    have hcount_app : ∀ (x y : LExpr), holeCount d (.app x y) = holeCount d x + holeCount d y := by
      intro x y
      cases x <;> simp [holeCount]
    constructor
    · intro h
      cases target with
      | app f2 a2 =>
        simp only [matchHoleAt] at h
        have ⟨hf, ha⟩ := mergeMatch_none h
        have ⟨hsf, hcf⟩ := (ihf d f2).1 hf
        have ⟨hsa, hca⟩ := (iha d a2).1 ha
        exact ⟨fun arg => by simp [substHoleAt, hsf arg, hsa arg], by rw [hcount_app]; omega⟩
      | _ => simp [matchHoleAt] at h
    · intro arg h
      cases target with
      | app f2 a2 =>
        simp only [matchHoleAt] at h
        rcases mergeMatch_some h with ⟨hf, ha⟩ | ⟨hf, ha⟩ | ⟨hf, ha⟩
        · have ⟨hsf, _⟩ := (ihf d f2).1 hf
          have ⟨hsa, hca, hnr⟩ := (iha d a2).2 arg ha
          exact ⟨by simp [substHoleAt, hsf arg, hsa], by rw [hcount_app]; omega, hnr⟩
        · have ⟨hsf, hcf, hnr⟩ := (ihf d f2).2 arg hf
          have ⟨hsa, _⟩ := (iha d a2).1 ha
          exact ⟨by simp [substHoleAt, hsf, hsa arg], by rw [hcount_app]; omega, hnr⟩
        · have ⟨hsf, hcf, hnr⟩ := (ihf d f2).2 arg hf
          have ⟨hsa, _, _⟩ := (iha d a2).2 arg ha
          exact ⟨by simp [substHoleAt, hsf, hsa], by rw [hcount_app]; omega, hnr⟩
      | _ => simp [matchHoleAt] at h
  | ite c1 t1 e1 ihc iht ihe =>
    constructor
    · intro h
      cases target with
      | ite c2 t2 e2 =>
        simp only [matchHoleAt] at h
        have ⟨hct, he⟩ := mergeMatch_none h
        have ⟨hc, ht⟩ := mergeMatch_none hct
        have ⟨hsc, hcc⟩ := (ihc d c2).1 hc
        have ⟨hst, hct'⟩ := (iht d t2).1 ht
        have ⟨hse, hce⟩ := (ihe d e2).1 he
        exact ⟨fun arg => by simp [substHoleAt, hsc arg, hst arg, hse arg],
               by simp [holeCount, hcc, hct', hce]⟩
      | _ => simp [matchHoleAt] at h
    · intro arg h
      cases target with
      | ite c2 t2 e2 =>
        simp only [matchHoleAt] at h
        rcases mergeMatch_some h with ⟨hct, he⟩ | ⟨hct, he⟩ | ⟨hct, he⟩
        · have ⟨hc, ht⟩ := mergeMatch_none hct
          have ⟨hsc, _⟩ := (ihc d c2).1 hc
          have ⟨hst, _⟩ := (iht d t2).1 ht
          have ⟨hse, hce, hnr⟩ := (ihe d e2).2 arg he
          exact ⟨by simp [substHoleAt, hsc arg, hst arg, hse], by simp [holeCount]; omega, hnr⟩
        · have ⟨hse, _⟩ := (ihe d e2).1 he
          rcases mergeMatch_some hct with ⟨hc, ht⟩ | ⟨hc, ht⟩ | ⟨hc, ht⟩
          · have ⟨hsc, _⟩ := (ihc d c2).1 hc
            have ⟨hst, hct', hnr⟩ := (iht d t2).2 arg ht
            exact ⟨by simp [substHoleAt, hsc arg, hst, hse arg], by simp [holeCount]; omega, hnr⟩
          · have ⟨hsc, hcc, hnr⟩ := (ihc d c2).2 arg hc
            have ⟨hst, _⟩ := (iht d t2).1 ht
            exact ⟨by simp [substHoleAt, hsc, hst arg, hse arg], by simp [holeCount]; omega, hnr⟩
          · have ⟨hsc, hcc, hnr⟩ := (ihc d c2).2 arg hc
            have ⟨hst, _, _⟩ := (iht d t2).2 arg ht
            exact ⟨by simp [substHoleAt, hsc, hst, hse arg], by simp [holeCount]; omega, hnr⟩
        · have ⟨hse, hce, hnr⟩ := (ihe d e2).2 arg he
          rcases mergeMatch_some hct with ⟨hc, ht⟩ | ⟨hc, ht⟩ | ⟨hc, ht⟩
          · have ⟨hsc, _⟩ := (ihc d c2).1 hc
            have ⟨hst, _, _⟩ := (iht d t2).2 arg ht
            exact ⟨by simp [substHoleAt, hsc arg, hst, hse], by simp [holeCount]; omega, hnr⟩
          · have ⟨hsc, _, _⟩ := (ihc d c2).2 arg hc
            have ⟨hst, _⟩ := (iht d t2).1 ht
            exact ⟨by simp [substHoleAt, hsc, hst arg, hse], by simp [holeCount]; omega, hnr⟩
          · have ⟨hsc, _, _⟩ := (ihc d c2).2 arg hc
            have ⟨hst, _, _⟩ := (iht d t2).2 arg ht
            exact ⟨by simp [substHoleAt, hsc, hst, hse], by simp [holeCount]; omega, hnr⟩
      | _ => simp [matchHoleAt] at h

theorem matchPattern_sound {body target arg : LExpr}
    (h : matchPattern body target = some arg) :
    substHole body arg = target ∧ (∀ n, arg ≠ .libRef n) := by
  unfold matchPattern at h
  cases hm : matchHoleAt 0 body target with
  | none => rw [hm] at h; cases h
  | some oa =>
    cases oa with
    | none =>
      rw [hm] at h
      injection h with harg; subst harg
      exact ⟨(matchHoleAt_sound 0 body target).1 hm |>.1 (.const 0), fun _ hc => by cases hc⟩
    | some v =>
      rw [hm] at h
      injection h with harg; subst harg
      have ⟨hs, _, hnr⟩ := (matchHoleAt_sound 0 body target).2 v hm
      exact ⟨hs, hnr⟩

def inlineEntry (name : Name) (body : LExpr) : LExpr → LExpr
  | .var i => .var i
  | .const n => .const n
  | .prim op a b => .prim op (inlineEntry name body a) (inlineEntry name body b)
  | .lam b => .lam (inlineEntry name body b)
  | .app (.libRef n) a =>
    if n == name then substHole body (inlineEntry name body a)
    else .app (.libRef n) (inlineEntry name body a)
  | .app f a => .app (inlineEntry name body f) (inlineEntry name body a)
  | .ite c t e =>
    .ite (inlineEntry name body c) (inlineEntry name body t) (inlineEntry name body e)
  | .libRef n => .libRef n

def expandLib (lib : Lib) (e : LExpr) : LExpr :=
  lib.foldr (fun entry acc => inlineEntry entry.1 entry.2 acc) e

theorem expandLib_append_singleton (lib : Lib) (entry : LibEntry) (e : LExpr) :
    expandLib (lib ++ [entry]) e = expandLib lib (inlineEntry entry.1 entry.2 e) := by
  simp [expandLib, List.foldr_append]

private theorem substHoleAt_ne_libRef {d : Nat} {t arg : LExpr} {n : Name}
    (ht : ∀ m, t ≠ .libRef m) (harg : ∀ m, arg ≠ .libRef m) :
    substHoleAt d t arg ≠ .libRef n := by
  cases t with
  | var i =>
    simp only [substHoleAt]
    split
    · exact harg n
    · intro h; cases h
  | libRef m => exact absurd rfl (ht m)
  | const _ | prim _ _ _ | lam _ | app _ _ | ite _ _ _ =>
    simp [substHoleAt]

private theorem inlineEntry_app_of_ne (name : Name) (body f a : LExpr)
    (hf : f ≠ .libRef name) :
    inlineEntry name body (.app f a) = .app (inlineEntry name body f) (inlineEntry name body a) := by
  cases f with
  | libRef n =>
    have hne : n ≠ name := fun hn => hf (by rw [hn])
    have hbeq : (n == name) = false := beq_false_of_ne hne
    simp [inlineEntry, hbeq]
  | var _ | const _ | prim _ _ _ | lam _ | app _ _ | ite _ _ _ => rfl

theorem inlineEntry_substHoleAt (name : Name) (body : LExpr) (d : Nat) (t arg : LExpr)
    (ht : occursLibRef name t = false) (harg : ∀ m, arg ≠ .libRef m) :
    inlineEntry name body (substHoleAt d t arg) =
    substHoleAt d t (inlineEntry name body arg) := by
  induction t generalizing d with
  | var i =>
    simp only [substHoleAt]
    split <;> rfl
  | const n => rfl
  | libRef n => rfl
  | prim op a b iha ihb =>
    simp only [occursLibRef, Bool.or_eq_false_iff] at ht
    simp only [substHoleAt, inlineEntry, iha d ht.1, ihb d ht.2]
  | lam b ih =>
    simp only [occursLibRef] at ht
    simp only [substHoleAt, inlineEntry, ih (d + 1) ht]
  | ite c t e ihc iht ihe =>
    simp only [occursLibRef, Bool.or_eq_false_iff] at ht
    simp only [substHoleAt, inlineEntry, ihc d ht.1.1, iht d ht.1.2, ihe d ht.2]
  | app f a ihf iha =>
    simp only [occursLibRef, Bool.or_eq_false_iff] at ht
    by_cases hlib : ∃ n, f = .libRef n
    · rcases hlib with ⟨n, rfl⟩
      simp only [occursLibRef, beq_eq_false_iff_ne] at ht
      have hne : (n == name) = false := beq_false_of_ne ht.1
      simp only [substHoleAt, inlineEntry, hne, Bool.false_eq_true, ↓reduceIte, iha d ht.2]
    · have hfne : ∀ m, f ≠ .libRef m := fun m hm => hlib ⟨m, hm⟩
      have hsf : substHoleAt d f arg ≠ .libRef name := substHoleAt_ne_libRef hfne harg
      rw [substHoleAt, substHoleAt]
      rw [inlineEntry_app_of_ne name body _ _ hsf, ihf d ht.1, iha d ht.2]

def rewriteRoot (name : Name) (body e' : LExpr) : LExpr :=
  match matchPattern body e' with
  | some arg => .app (.libRef name) arg
  | none => e'

def rewriteTerm (name : Name) (body : LExpr) : LExpr → LExpr
  | .var i => rewriteRoot name body (.var i)
  | .const n => rewriteRoot name body (.const n)
  | .prim op a b => rewriteRoot name body (.prim op (rewriteTerm name body a) (rewriteTerm name body b))
  | .lam b => rewriteRoot name body (.lam (rewriteTerm name body b))
  | .app f a => rewriteRoot name body (.app (rewriteTerm name body f) (rewriteTerm name body a))
  | .ite c t f => rewriteRoot name body (.ite (rewriteTerm name body c) (rewriteTerm name body t) (rewriteTerm name body f))
  | .libRef n => rewriteRoot name body (.libRef n)

def abstractSubterm (name : Name) (body : LExpr) (corpus : Corpus) : LibEntry × Corpus :=
  ((name, body), corpus.map (rewriteTerm name body))

private theorem rewriteRoot_ne_libRef (name : Name) (body e' : LExpr)
    (h : e' ≠ .libRef name) : rewriteRoot name body e' ≠ .libRef name := by
  unfold rewriteRoot
  cases matchPattern body e' with
  | none => exact h
  | some _ => intro hc; cases hc

private theorem rewriteTerm_ne_libRef (name : Name) (body e : LExpr)
    (hfresh : occursLibRef name e = false) :
    rewriteTerm name body e ≠ .libRef name := by
  cases e with
  | libRef n =>
    simp only [occursLibRef, beq_eq_false_iff_ne] at hfresh
    apply rewriteRoot_ne_libRef
    intro hc; injection hc with hn; exact hfresh hn
  | var _ | const _ | prim _ _ _ | lam _ | app _ _ | ite _ _ _ =>
    apply rewriteRoot_ne_libRef
    intro hc; cases hc

private theorem inlineEntry_rewriteRoot (name : Name) (body e' orig : LExpr)
    (hbody : occursLibRef name body = false)
    (hin : inlineEntry name body e' = orig) :
    inlineEntry name body (rewriteRoot name body e') = orig := by
  unfold rewriteRoot
  cases hm : matchPattern body e' with
  | none => exact hin
  | some arg =>
    have ⟨hs, hnr⟩ := matchPattern_sound hm
    simp only [inlineEntry, beq_self_eq_true, ↓reduceIte]
    change substHoleAt 0 body (inlineEntry name body arg) = orig
    rw [← inlineEntry_substHoleAt name body 0 body arg hbody hnr]
    change inlineEntry name body (substHole body arg) = orig
    rw [hs, hin]

theorem inlineEntry_rewriteTerm (name : Name) (body e : LExpr)
    (hbody : occursLibRef name body = false) (he : occursLibRef name e = false) :
    inlineEntry name body (rewriteTerm name body e) = e := by
  induction e with
  | var i => exact inlineEntry_rewriteRoot name body (.var i) (.var i) hbody rfl
  | const n => exact inlineEntry_rewriteRoot name body (.const n) (.const n) hbody rfl
  | libRef n => exact inlineEntry_rewriteRoot name body (.libRef n) (.libRef n) hbody rfl
  | lam b ih =>
    simp only [occursLibRef] at he
    exact inlineEntry_rewriteRoot name body _ _ hbody (by simp [inlineEntry, ih he])
  | prim op a b iha ihb =>
    simp only [occursLibRef, Bool.or_eq_false_iff] at he
    exact inlineEntry_rewriteRoot name body _ _ hbody (by simp [inlineEntry, iha he.1, ihb he.2])
  | ite c t e ihc iht ihe =>
    simp only [occursLibRef, Bool.or_eq_false_iff] at he
    exact inlineEntry_rewriteRoot name body _ _ hbody
      (by simp [inlineEntry, ihc he.1.1, iht he.1.2, ihe he.2])
  | app f a ihf iha =>
    simp only [occursLibRef, Bool.or_eq_false_iff] at he
    apply inlineEntry_rewriteRoot name body _ _ hbody
    rw [inlineEntry_app_of_ne name body _ _ (rewriteTerm_ne_libRef name body f he.1)]
    rw [ihf he.1, iha he.2]

theorem expand_after_abstract (lib : Lib) (name : Name) (body e : LExpr)
    (hbody : occursLibRef name body = false) (he : occursLibRef name e = false) :
    expandLib (lib ++ [(name, body)]) (rewriteTerm name body e) = expandLib lib e := by
  rw [expandLib_append_singleton, inlineEntry_rewriteTerm name body e hbody he]

theorem abstract_preserves_semantics (lib : Lib) (name : Name) (body : LExpr) (corpus : Corpus)
    (hbody : occursLibRef name body = false) (hcorp : occursLibRefInCorpus name corpus = false) :
    let res := abstractSubterm name body corpus
    res.2.map (expandLib (lib ++ [res.1])) = corpus.map (expandLib lib) := by
  induction corpus with
  | nil => rfl
  | cons e es ih =>
    simp only [occursLibRefInCorpus, Bool.or_eq_false_iff] at hcorp
    simp only [abstractSubterm, List.map_cons]
    congr 1
    · exact expand_after_abstract lib name body e hbody hcorp.1
    · exact ih hcorp.2

def exprCost : LExpr → Nat
  | .var _ => 1
  | .const _ => 1
  | .libRef _ => 1
  | .lam b => 1 + exprCost b
  | .app (.libRef _) a => 1 + exprCost a
  | .app f a => 1 + exprCost f + exprCost a
  | .prim _ a b => 1 + exprCost a + exprCost b
  | .ite c t e => 1 + exprCost c + exprCost t + exprCost e

theorem exprCost_pos (e : LExpr) : 1 ≤ exprCost e := by
  cases e with
  | var _ | const _ | libRef _ | lam _ => simp [exprCost]
  | prim _ _ _ | ite _ _ _ => simp [exprCost]; omega
  | app f a => cases f <;> simp [exprCost] <;> omega

private theorem exprCost_app_of_ne (f a : LExpr) (hf : ∀ n, f ≠ .libRef n) :
    exprCost (.app f a) = 1 + exprCost f + exprCost a := by
  cases f with
  | libRef n => exact absurd rfl (hf n)
  | var _ | const _ | prim _ _ _ | lam _ | app _ _ | ite _ _ _ => rfl

private theorem exprCost_app_le (f a : LExpr) :
    exprCost (.app f a) ≤ 1 + exprCost f + exprCost a := by
  cases f <;> simp [exprCost] <;> omega

private theorem exprCost_substHoleAt (d : Nat) (t arg : LExpr) (harg : ∀ n, arg ≠ .libRef n) :
    exprCost (substHoleAt d t arg) + holeCount d t =
    exprCost t + holeCount d t * exprCost arg := by
  induction t generalizing d with
  | var i =>
    simp only [substHoleAt, holeCount]
    split <;> simp [exprCost] <;> omega
  | const _ => simp [substHoleAt, holeCount, exprCost]
  | libRef _ => simp [substHoleAt, holeCount, exprCost]
  | lam b ih =>
    simp only [substHoleAt, holeCount, exprCost]
    have h := ih (d + 1)
    omega
  | prim op a b iha ihb =>
    simp only [substHoleAt, holeCount, exprCost]
    have ha := iha d
    have hb := ihb d
    have hmul : (holeCount d a + holeCount d b) * exprCost arg =
        holeCount d a * exprCost arg + holeCount d b * exprCost arg := Nat.add_mul _ _ _
    omega
  | ite c t e ihc iht ihe =>
    simp only [substHoleAt, holeCount, exprCost]
    have hc := ihc d
    have ht := iht d
    have he := ihe d
    have hmul1 : (holeCount d c + holeCount d t + holeCount d e) * exprCost arg =
        holeCount d c * exprCost arg + holeCount d t * exprCost arg + holeCount d e * exprCost arg := by
      rw [Nat.add_mul, Nat.add_mul]
    omega
  | app f a ihf iha =>
    by_cases hlib : ∃ n, f = .libRef n
    · rcases hlib with ⟨n, rfl⟩
      simp only [substHoleAt, holeCount, exprCost]
      have ha := iha d
      omega
    · have hfne : ∀ m, f ≠ .libRef m := fun m hm => hlib ⟨m, hm⟩
      have hsf : ∀ m, substHoleAt d f arg ≠ .libRef m := fun _ => substHoleAt_ne_libRef hfne harg
      have hcount : holeCount d (.app f a) = holeCount d f + holeCount d a := by
        cases f <;> simp [holeCount]
      rw [substHoleAt, exprCost_app_of_ne _ _ hsf, exprCost_app_of_ne _ _ hfne, hcount]
      have hf := ihf d
      have ha := iha d
      have hmul : (holeCount d f + holeCount d a) * exprCost arg =
          holeCount d f * exprCost arg + holeCount d a * exprCost arg := Nat.add_mul _ _ _
      omega

def rewriteRootCount (body e' : LExpr) (childCount : Nat) : Nat :=
  match matchPattern body e' with
  | some _ => childCount + 1
  | none => childCount

def rewriteCount (name : Name) (body : LExpr) : LExpr → Nat
  | .var i => rewriteRootCount body (.var i) 0
  | .const n => rewriteRootCount body (.const n) 0
  | .prim op a b =>
    rewriteRootCount body (.prim op (rewriteTerm name body a) (rewriteTerm name body b))
      (rewriteCount name body a + rewriteCount name body b)
  | .lam b =>
    rewriteRootCount body (.lam (rewriteTerm name body b)) (rewriteCount name body b)
  | .app f a =>
    rewriteRootCount body (.app (rewriteTerm name body f) (rewriteTerm name body a))
      (rewriteCount name body f + rewriteCount name body a)
  | .ite c t f =>
    rewriteRootCount body (.ite (rewriteTerm name body c) (rewriteTerm name body t) (rewriteTerm name body f))
      (rewriteCount name body c + rewriteCount name body t + rewriteCount name body f)
  | .libRef n => rewriteRootCount body (.libRef n) 0

def corpusRewriteCount (name : Name) (body : LExpr) : Corpus → Nat
  | [] => 0
  | e :: es => rewriteCount name body e + corpusRewriteCount name body es

private theorem matchPattern_saving (name : Name) (body e' arg : LExpr)
    (hS : 3 ≤ exprCost body) (hm : matchPattern body e' = some arg) :
    exprCost (.app (.libRef name) arg) + (exprCost body - 2) ≤ exprCost e' := by
  unfold matchPattern at hm
  cases h : matchHoleAt 0 body e' with
  | none => rw [h] at hm; cases hm
  | some oa =>
    cases oa with
    | none =>
      rw [h] at hm
      injection hm with harg; subst harg
      have ⟨hs, hc⟩ := (matchHoleAt_sound 0 body e').1 h
      have heq : substHoleAt 0 body (.const 0) = e' := hs (.const 0)
      have hcost := exprCost_substHoleAt 0 body (.const 0) (fun _ hc => by cases hc)
      rw [heq, hc] at hcost
      simp only [exprCost] at hcost ⊢
      omega
    | some v =>
      rw [h] at hm
      injection hm with harg; subst harg
      have ⟨hs, hc, hnr⟩ := (matchHoleAt_sound 0 body e').2 v h
      have hcost := exprCost_substHoleAt 0 body v hnr
      rw [hs] at hcost
      have hargPos := exprCost_pos v
      have hmul : 1 * (exprCost v - 1) ≤ holeCount 0 body * (exprCost v - 1) :=
        Nat.mul_le_mul_right _ hc
      have hdist : holeCount 0 body * exprCost v =
          holeCount 0 body * (exprCost v - 1) + holeCount 0 body := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hargPos]
      simp only [exprCost]
      omega

private theorem rewriteRoot_cost_saving (name : Name) (body e' : LExpr) (c origCost : Nat)
    (hS : 3 ≤ exprCost body)
    (hchild : exprCost e' + c * (exprCost body - 2) ≤ origCost) :
    exprCost (rewriteRoot name body e') + rewriteRootCount body e' c * (exprCost body - 2) ≤ origCost := by
  unfold rewriteRoot rewriteRootCount
  cases hm : matchPattern body e' with
  | none => exact hchild
  | some arg =>
    dsimp only
    have hsav := matchPattern_saving name body e' arg hS hm
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem rewriteTerm_cost_saving (name : Name) (body e : LExpr)
    (hS : 3 ≤ exprCost body) :
    exprCost (rewriteTerm name body e) + rewriteCount name body e * (exprCost body - 2) ≤ exprCost e := by
  induction e with
  | var i =>
    apply rewriteRoot_cost_saving name body _ _ _ hS
    simp [exprCost]
  | const n =>
    apply rewriteRoot_cost_saving name body _ _ _ hS
    simp [exprCost]
  | libRef n =>
    apply rewriteRoot_cost_saving name body _ _ _ hS
    simp [exprCost]
  | lam b ih =>
    apply rewriteRoot_cost_saving name body _ _ _ hS
    simp only [exprCost]; omega
  | prim op a b iha ihb =>
    apply rewriteRoot_cost_saving name body _ _ _ hS
    simp only [exprCost]; rw [Nat.add_mul]; omega
  | ite c t e ihc iht ihe =>
    apply rewriteRoot_cost_saving name body _ _ _ hS
    simp only [exprCost]; rw [Nat.add_mul, Nat.add_mul]; omega
  | app f a ihf iha =>
    apply rewriteRoot_cost_saving name body _ _ _ hS
    by_cases hlib : ∃ n, f = .libRef n
    · rcases hlib with ⟨n, rfl⟩
      simp only [rewriteTerm, rewriteCount, rewriteRoot, rewriteRootCount] at ihf ⊢
      cases hrf : matchPattern body (.libRef n) with
      | none =>
        simp only [exprCost, Nat.zero_add]
        omega
      | some arg =>
        have hsav := matchPattern_saving name body (.libRef n) arg hS hrf
        simp only [exprCost] at hsav ⊢
        have hpos := exprCost_pos arg
        rw [Nat.add_mul, Nat.one_mul]
        omega
    · have hfne : ∀ m, f ≠ .libRef m := fun m hm => hlib ⟨m, hm⟩
      have hmul : (rewriteCount name body f + rewriteCount name body a) * (exprCost body - 2) =
          rewriteCount name body f * (exprCost body - 2) +
          rewriteCount name body a * (exprCost body - 2) := Nat.add_mul _ _ _
      have hle := exprCost_app_le (rewriteTerm name body f) (rewriteTerm name body a)
      rw [exprCost_app_of_ne f a hfne]
      omega

def entryOverhead : Nat := 1

def libCost : Lib → Nat
  | [] => 0
  | (_, b) :: rest => (exprCost b + entryOverhead) + libCost rest

def corpusCost : Corpus → Nat
  | [] => 0
  | e :: es => exprCost e + corpusCost es

def totalSize (lib : Lib) (corpus : Corpus) : Nat :=
  libCost lib + corpusCost corpus

theorem libCost_append_singleton (lib : Lib) (entry : LibEntry) :
    libCost (lib ++ [entry]) = libCost lib + exprCost entry.2 + entryOverhead := by
  induction lib with
  | nil => simp [libCost]
  | cons p rest ih => simp [libCost, ih]; omega

theorem corpusCost_rewrite_saving (name : Name) (body : LExpr) (corpus : Corpus)
    (hS : 3 ≤ exprCost body) :
    corpusCost (corpus.map (rewriteTerm name body)) +
      corpusRewriteCount name body corpus * (exprCost body - 2) ≤ corpusCost corpus := by
  induction corpus with
  | nil => simp [corpusCost, corpusRewriteCount]
  | cons e es ih =>
    simp only [List.map_cons, corpusCost, corpusRewriteCount]
    have he := rewriteTerm_cost_saving name body e hS
    rw [Nat.add_mul]
    omega

theorem abstract_strictly_reduces_mdl (lib : Lib) (name : Name) (body : LExpr) (corpus : Corpus)
    (hS : 3 ≤ exprCost body)
    (hk : 2 ≤ corpusRewriteCount name body corpus)
    (hgain : (corpusRewriteCount name body corpus - 1) * (exprCost body - 2) > entryOverhead + 2) :
    let res := abstractSubterm name body corpus
    totalSize (lib ++ [res.1]) res.2 < totalSize lib corpus := by
  simp only [abstractSubterm, totalSize]
  rw [libCost_append_singleton]
  have hsav := corpusCost_rewrite_saving name body corpus hS
  dsimp only
  have hmul : corpusRewriteCount name body corpus * (exprCost body - 2) =
      (corpusRewriteCount name body corpus - 1) * (exprCost body - 2) + (exprCost body - 2) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  omega

def sleepStep (lib : Lib) (corpus : Corpus) (name : Name) (body : LExpr) : Lib × Corpus :=
  let res := abstractSubterm name body corpus
  if totalSize (lib ++ [res.1]) res.2 < totalSize lib corpus ∧
     occursLibRef name body = false ∧
     occursLibRefInCorpus name corpus = false then
    (lib ++ [res.1], res.2)
  else
    (lib, corpus)

def sleepRounds (lib : Lib) (corpus : Corpus) : List (Name × LExpr) → Lib × Corpus
  | [] => (lib, corpus)
  | (name, body) :: rest =>
    let (lib', corpus') := sleepStep lib corpus name body
    sleepRounds lib' corpus' rest

theorem sleepStep_sound (lib : Lib) (corpus : Corpus) (name : Name) (body : LExpr) :
    let res := sleepStep lib corpus name body
    totalSize res.1 res.2 ≤ totalSize lib corpus ∧
    res.2.map (expandLib res.1) = corpus.map (expandLib lib) := by
  dsimp only [sleepStep]
  split
  · rename_i h
    exact ⟨Nat.le_of_lt h.1, abstract_preserves_semantics lib name body corpus h.2.1 h.2.2⟩
  · exact ⟨Nat.le_refl _, rfl⟩

theorem sleep_round_monotone (lib : Lib) (corpus : Corpus) (candidates : List (Name × LExpr)) :
    let res := sleepRounds lib corpus candidates
    totalSize res.1 res.2 ≤ totalSize lib corpus ∧
    res.2.map (expandLib res.1) = corpus.map (expandLib lib) := by
  induction candidates generalizing lib corpus with
  | nil => exact ⟨Nat.le_refl _, rfl⟩
  | cons cand rest ih =>
    rcases cand with ⟨name, body⟩
    simp only [sleepRounds]
    have hstep := sleepStep_sound lib corpus name body
    have hrest := ih (sleepStep lib corpus name body).1 (sleepStep lib corpus name body).2
    exact ⟨Nat.le_trans hrest.1 hstep.1, hrest.2.trans hstep.2⟩

abbrev Subst := List (Nat × LExpr)

def lookupSubst (s : Subst) (k : Nat) : Option LExpr :=
  match s with
  | [] => none
  | (id, v) :: rest => if id == k then some v else lookupSubst rest k

def substAt (d : Nat) (s : Subst) : LExpr → LExpr
  | .var i =>
    if d ≤ i then
      match lookupSubst s (i - d) with
      | some v => v
      | none => .var i
    else .var i
  | .const n => .const n
  | .prim op a b => .prim op (substAt d s a) (substAt d s b)
  | .lam b => .lam (substAt (d + 1) s b)
  | .app f a => .app (substAt d s f) (substAt d s a)
  | .ite c t e => .ite (substAt d s c) (substAt d s t) (substAt d s e)
  | .libRef n => .libRef n

def subst (pattern : LExpr) (s : Subst) : LExpr := substAt 0 s pattern

def maxVar : LExpr → Nat
  | .var i => i + 1
  | .const _ => 0
  | .prim _ a b => max (maxVar a) (maxVar b)
  | .lam b => maxVar b
  | .app f a => max (maxVar f) (maxVar a)
  | .ite c t e => max (maxVar c) (max (maxVar t) (maxVar e))
  | .libRef _ => 0

structure AUState where
  nextId : Nat
  bindings : List (Nat × LExpr × LExpr)

def findPair (t1 t2 : LExpr) : List (Nat × LExpr × LExpr) → Option Nat
  | [] => none
  | (id, u1, u2) :: rest =>
    if u1 == t1 && u2 == t2 then some id else findPair t1 t2 rest

def allocHole (d : Nat) (t1 t2 : LExpr) (st : AUState) : LExpr × AUState :=
  match findPair t1 t2 st.bindings with
  | some id => (.var (id + d), st)
  | none =>
    let id := st.nextId
    (.var (id + d), { nextId := id + 1, bindings := (id, t1, t2) :: st.bindings })

def antiUnifyAux (d : Nat) (t1 t2 : LExpr) (st : AUState) : LExpr × AUState :=
  match t1, t2 with
  | .var i, .var j => if i == j then (.var i, st) else allocHole d (.var i) (.var j) st
  | .const n, .const m => if n == m then (.const n, st) else allocHole d (.const n) (.const m) st
  | .libRef n, .libRef m => if n == m then (.libRef n, st) else allocHole d (.libRef n) (.libRef m) st
  | .lam b1, .lam b2 =>
    let (pb, st1) := antiUnifyAux (d + 1) b1 b2 st
    (.lam pb, st1)
  | .app f1 a1, .app f2 a2 =>
    let (pf, st1) := antiUnifyAux d f1 f2 st
    let (pa, st2) := antiUnifyAux d a1 a2 st1
    (.app pf pa, st2)
  | .prim op1 a1 b1, .prim op2 a2 b2 =>
    if op1 == op2 then
      let (pa, st1) := antiUnifyAux d a1 a2 st
      let (pb, st2) := antiUnifyAux d b1 b2 st1
      (.prim op1 pa pb, st2)
    else allocHole d (.prim op1 a1 b1) (.prim op2 a2 b2) st
  | .ite c1 x1 e1, .ite c2 x2 e2 =>
    let (pc, st1) := antiUnifyAux d c1 c2 st
    let (px, st2) := antiUnifyAux d x1 x2 st1
    let (pe, st3) := antiUnifyAux d e1 e2 st2
    (.ite pc px pe, st3)
  | _, _ => allocHole d t1 t2 st

def AUState.sub1 (st : AUState) : Subst := st.bindings.map (fun (id, u1, _) => (id, u1))
def AUState.sub2 (st : AUState) : Subst := st.bindings.map (fun (id, _, u2) => (id, u2))

def antiUnify (t1 t2 : LExpr) : LExpr × Subst × Subst :=
  let base := max (maxVar t1) (maxVar t2)
  let (pat, st) := antiUnifyAux 0 t1 t2 { nextId := base, bindings := [] }
  (pat, st.sub1, st.sub2)

private def AUInv (base : Nat) (st : AUState) : Prop :=
  base ≤ st.nextId ∧
  (∀ id u1 u2, (id, u1, u2) ∈ st.bindings → base ≤ id ∧ id < st.nextId) ∧
  (st.bindings.map Prod.fst).Nodup

private def AUExtends (st1 st2 : AUState) : Prop :=
  st1.nextId ≤ st2.nextId ∧
  ∀ id u1 u2, (id, u1, u2) ∈ st1.bindings → (id, u1, u2) ∈ st2.bindings

private theorem AUExtends_refl (st : AUState) : AUExtends st st :=
  ⟨Nat.le_refl _, fun _ _ _ h => h⟩

private theorem AUExtends_trans {s1 s2 s3 : AUState}
    (h12 : AUExtends s1 s2) (h23 : AUExtends s2 s3) : AUExtends s1 s3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun id u1 u2 h => h23.2 id u1 u2 (h12.2 id u1 u2 h)⟩

private theorem findPair_mem {t1 t2 : LExpr} {bs : List (Nat × LExpr × LExpr)} {id : Nat}
    (h : findPair t1 t2 bs = some id) : (id, t1, t2) ∈ bs := by
  induction bs with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨k, u1, u2⟩
    simp only [findPair] at h
    split at h
    · rename_i hcond
      injection h with hid; subst hid
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hcond.1, hcond.2]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem lookupSubst_sub1_of_mem {bs : List (Nat × LExpr × LExpr)} {id : Nat} {u1 u2 : LExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hmem : (id, u1, u2) ∈ bs) :
    lookupSubst (bs.map (fun (k, a, _) => (k, a))) id = some u1 := by
  induction bs with
  | nil => cases hmem
  | cons entry rest ih =>
    rcases entry with ⟨k, a, b⟩
    simp only [List.map_cons] at hnd
    rcases List.pairwise_cons.mp hnd with ⟨hnd1, hnd2⟩
    simp only [List.map_cons, lookupSubst]
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with hk hpair
      injection hpair with ha _
      subst hk; subst ha
      simp
    · have hne : k ≠ id := by
        apply hnd1 id
        exact List.mem_map.mpr ⟨(id, u1, u2), htail, rfl⟩
      have hbeq : (k == id) = false := beq_false_of_ne hne
      rw [hbeq]
      exact ih hnd2 htail

private theorem lookupSubst_sub2_of_mem {bs : List (Nat × LExpr × LExpr)} {id : Nat} {u1 u2 : LExpr}
    (hnd : (bs.map Prod.fst).Nodup) (hmem : (id, u1, u2) ∈ bs) :
    lookupSubst (bs.map (fun (k, _, b) => (k, b))) id = some u2 := by
  induction bs with
  | nil => cases hmem
  | cons entry rest ih =>
    rcases entry with ⟨k, a, b⟩
    simp only [List.map_cons] at hnd
    rcases List.pairwise_cons.mp hnd with ⟨hnd1, hnd2⟩
    simp only [List.map_cons, lookupSubst]
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with hk hpair
      injection hpair with _ hb
      subst hk; subst hb
      simp
    · have hne : k ≠ id := by
        apply hnd1 id
        exact List.mem_map.mpr ⟨(id, u1, u2), htail, rfl⟩
      have hbeq : (k == id) = false := beq_false_of_ne hne
      rw [hbeq]
      exact ih hnd2 htail

private theorem lookupSubst_none_of_lt {base k : Nat} {bs : List (Nat × LExpr × LExpr)}
    (hb : ∀ id u1 u2, (id, u1, u2) ∈ bs → base ≤ id) (hk : k < base) :
    lookupSubst (bs.map (fun (id, a, _) => (id, a))) k = none ∧
    lookupSubst (bs.map (fun (id, _, b) => (id, b))) k = none := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons entry rest ih =>
    rcases entry with ⟨id, a, b⟩
    have hid : base ≤ id := hb id a b List.mem_cons_self
    have hne : id ≠ k := by omega
    have hbeq : (id == k) = false := beq_false_of_ne hne
    have hrest := ih (fun i u1 u2 hm => hb i u1 u2 (List.mem_cons_of_mem _ hm))
    simp only [List.map_cons, lookupSubst, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact hrest

private theorem allocHole_spec {base d : Nat} {t1 t2 : LExpr} {st : AUState}
    (hinv : AUInv base st) :
    let res := allocHole d t1 t2 st
    AUInv base res.2 ∧ AUExtends st res.2 ∧
    ∀ stF, AUInv base stF → AUExtends res.2 stF →
      substAt d stF.sub1 res.1 = t1 ∧ substAt d stF.sub2 res.1 = t2 := by
  unfold allocHole
  cases hfp : findPair t1 t2 st.bindings with
  | some id =>
    have hmem := findPair_mem hfp
    refine ⟨hinv, AUExtends_refl st, ?_⟩
    intro stF hinvF hext
    have hmemF := hext.2 id t1 t2 hmem
    have h1 := lookupSubst_sub1_of_mem hinvF.2.2 hmemF
    have h2 := lookupSubst_sub2_of_mem hinvF.2.2 hmemF
    simp only [substAt, AUState.sub1, AUState.sub2]
    have hd : d ≤ id + d := by omega
    have hsub : id + d - d = id := by omega
    simp only [hd, ↓reduceIte, hsub, h1, h2, and_self]
  | none =>
    have hinv' : AUInv base { nextId := st.nextId + 1, bindings := (st.nextId, t1, t2) :: st.bindings } := by
      refine ⟨by dsimp only; have := hinv.1; omega, ?_, ?_⟩
      · intro id u1 u2 hm
        dsimp only at hm ⊢
        rcases List.mem_cons.mp hm with hhead | htail
        · injection hhead with hid _; subst hid; exact ⟨hinv.1, by omega⟩
        · have ⟨hlo, hhi⟩ := hinv.2.1 id u1 u2 htail
          exact ⟨hlo, by omega⟩
      · simp only [List.map_cons]
        apply List.pairwise_cons.mpr
        refine ⟨?_, hinv.2.2⟩
        intro k hk
        rcases List.mem_map.mp hk with ⟨⟨id, u1, u2⟩, hmem, rfl⟩
        have hlt := (hinv.2.1 id u1 u2 hmem).2
        omega
    have hext' : AUExtends st { nextId := st.nextId + 1, bindings := (st.nextId, t1, t2) :: st.bindings } :=
      ⟨by dsimp only; omega, fun id u1 u2 hm => List.mem_cons_of_mem _ hm⟩
    refine ⟨hinv', hext', ?_⟩
    intro stF hinvF hext
    have hmemF := hext.2 st.nextId t1 t2 List.mem_cons_self
    have h1 := lookupSubst_sub1_of_mem hinvF.2.2 hmemF
    have h2 := lookupSubst_sub2_of_mem hinvF.2.2 hmemF
    simp only [substAt, AUState.sub1, AUState.sub2]
    have hd : d ≤ st.nextId + d := by omega
    have hsub : st.nextId + d - d = st.nextId := by omega
    simp only [hd, ↓reduceIte, hsub, h1, h2, and_self]

private theorem antiUnifyAux_spec {base : Nat} (d : Nat) (t1 t2 : LExpr) (st : AUState)
    (hinv : AUInv base st) (hm1 : maxVar t1 ≤ base) (hm2 : maxVar t2 ≤ base) :
    let res := antiUnifyAux d t1 t2 st
    AUInv base res.2 ∧ AUExtends st res.2 ∧
    ∀ stF, AUInv base stF → AUExtends res.2 stF →
      substAt d stF.sub1 res.1 = t1 ∧ substAt d stF.sub2 res.1 = t2 := by
  induction t1 generalizing d t2 st with
  | var i =>
    cases t2 with
    | var j =>
      simp only [antiUnifyAux]
      split
      · rename_i heq
        have hij : i = j := eq_of_beq heq
        subst hij
        refine ⟨hinv, AUExtends_refl st, ?_⟩
        intro stF hinvF _
        simp only [substAt, AUState.sub1, AUState.sub2]
        split
        · have hlt : i - d < base := by simp [maxVar] at hm1; omega
          have ⟨h1, h2⟩ := lookupSubst_none_of_lt (fun id u1 u2 hm => (hinvF.2.1 id u1 u2 hm).1) hlt
          simp [h1, h2]
        · exact ⟨rfl, rfl⟩
      · exact allocHole_spec hinv
    | _ => exact allocHole_spec hinv
  | const n =>
    cases t2 with
    | const m =>
      simp only [antiUnifyAux]
      split
      · rename_i heq
        have hnm : n = m := eq_of_beq heq
        subst hnm
        exact ⟨hinv, AUExtends_refl st, fun _ _ _ => ⟨rfl, rfl⟩⟩
      · exact allocHole_spec hinv
    | _ => exact allocHole_spec hinv
  | libRef n =>
    cases t2 with
    | libRef m =>
      simp only [antiUnifyAux]
      split
      · rename_i heq
        have hnm : n = m := eq_of_beq heq
        subst hnm
        exact ⟨hinv, AUExtends_refl st, fun _ _ _ => ⟨rfl, rfl⟩⟩
      · exact allocHole_spec hinv
    | _ => exact allocHole_spec hinv
  | lam b1 ih =>
    cases t2 with
    | lam b2 =>
      simp only [antiUnifyAux]
      simp only [maxVar] at hm1 hm2
      have hres := ih (d + 1) b2 st hinv hm1 hm2
      refine ⟨hres.1, hres.2.1, ?_⟩
      intro stF hinvF hext
      have ⟨h1, h2⟩ := hres.2.2 stF hinvF hext
      simp only [substAt, h1, h2, and_self]
    | _ => exact allocHole_spec hinv
  | app f1 a1 ihf iha =>
    cases t2 with
    | app f2 a2 =>
      simp only [antiUnifyAux]
      simp only [maxVar] at hm1 hm2
      have hf1 : maxVar f1 ≤ base := Nat.le_trans (Nat.le_max_left _ _) hm1
      have ha1 : maxVar a1 ≤ base := Nat.le_trans (Nat.le_max_right _ _) hm1
      have hf2 : maxVar f2 ≤ base := Nat.le_trans (Nat.le_max_left _ _) hm2
      have ha2 : maxVar a2 ≤ base := Nat.le_trans (Nat.le_max_right _ _) hm2
      have hrf := ihf d f2 st hinv hf1 hf2
      have hra := iha d a2 (antiUnifyAux d f1 f2 st).2 hrf.1 ha1 ha2
      refine ⟨hra.1, AUExtends_trans hrf.2.1 hra.2.1, ?_⟩
      intro stF hinvF hext
      have ⟨hf1', hf2'⟩ := hrf.2.2 stF hinvF (AUExtends_trans hra.2.1 hext)
      have ⟨ha1', ha2'⟩ := hra.2.2 stF hinvF hext
      simp only [substAt, hf1', hf2', ha1', ha2', and_self]
    | _ => exact allocHole_spec hinv
  | prim op1 a1 b1 iha ihb =>
    cases t2 with
    | prim op2 a2 b2 =>
      simp only [antiUnifyAux]
      split
      · rename_i hop
        have heq : op1 = op2 := eq_of_beq hop
        subst heq
        simp only [maxVar] at hm1 hm2
        have ha1 : maxVar a1 ≤ base := Nat.le_trans (Nat.le_max_left _ _) hm1
        have hb1 : maxVar b1 ≤ base := Nat.le_trans (Nat.le_max_right _ _) hm1
        have ha2 : maxVar a2 ≤ base := Nat.le_trans (Nat.le_max_left _ _) hm2
        have hb2 : maxVar b2 ≤ base := Nat.le_trans (Nat.le_max_right _ _) hm2
        have hra := iha d a2 st hinv ha1 ha2
        have hrb := ihb d b2 (antiUnifyAux d a1 a2 st).2 hra.1 hb1 hb2
        refine ⟨hrb.1, AUExtends_trans hra.2.1 hrb.2.1, ?_⟩
        intro stF hinvF hext
        have ⟨ha1', ha2'⟩ := hra.2.2 stF hinvF (AUExtends_trans hrb.2.1 hext)
        have ⟨hb1', hb2'⟩ := hrb.2.2 stF hinvF hext
        simp only [substAt, ha1', ha2', hb1', hb2', and_self]
      · exact allocHole_spec hinv
    | _ => exact allocHole_spec hinv
  | ite c1 x1 e1 ihc ihx ihe =>
    cases t2 with
    | ite c2 x2 e2 =>
      simp only [antiUnifyAux]
      simp only [maxVar] at hm1 hm2
      have hc1 : maxVar c1 ≤ base := Nat.le_trans (Nat.le_max_left _ _) hm1
      have hxe1 : max (maxVar x1) (maxVar e1) ≤ base := Nat.le_trans (Nat.le_max_right _ _) hm1
      have hx1 : maxVar x1 ≤ base := Nat.le_trans (Nat.le_max_left _ _) hxe1
      have he1 : maxVar e1 ≤ base := Nat.le_trans (Nat.le_max_right _ _) hxe1
      have hc2 : maxVar c2 ≤ base := Nat.le_trans (Nat.le_max_left _ _) hm2
      have hxe2 : max (maxVar x2) (maxVar e2) ≤ base := Nat.le_trans (Nat.le_max_right _ _) hm2
      have hx2 : maxVar x2 ≤ base := Nat.le_trans (Nat.le_max_left _ _) hxe2
      have he2 : maxVar e2 ≤ base := Nat.le_trans (Nat.le_max_right _ _) hxe2
      have hrc := ihc d c2 st hinv hc1 hc2
      have hrx := ihx d x2 (antiUnifyAux d c1 c2 st).2 hrc.1 hx1 hx2
      have hre := ihe d e2 (antiUnifyAux d x1 x2 (antiUnifyAux d c1 c2 st).2).2 hrx.1 he1 he2
      refine ⟨hre.1, AUExtends_trans (AUExtends_trans hrc.2.1 hrx.2.1) hre.2.1, ?_⟩
      intro stF hinvF hext
      have ⟨hc1', hc2'⟩ := hrc.2.2 stF hinvF (AUExtends_trans hrx.2.1 (AUExtends_trans hre.2.1 hext))
      have ⟨hx1', hx2'⟩ := hrx.2.2 stF hinvF (AUExtends_trans hre.2.1 hext)
      have ⟨he1', he2'⟩ := hre.2.2 stF hinvF hext
      simp only [substAt, hc1', hc2', hx1', hx2', he1', he2', and_self]
    | _ => exact allocHole_spec hinv

theorem antiUnify_sound (t1 t2 : LExpr) :
    let res := antiUnify t1 t2
    subst res.1 res.2.1 = t1 ∧ subst res.1 res.2.2 = t2 := by
  dsimp only [antiUnify, subst]
  let base := max (maxVar t1) (maxVar t2)
  have hinv0 : AUInv base { nextId := base, bindings := [] } :=
    ⟨Nat.le_refl _, (fun _ _ _ hm => by cases hm), List.Pairwise.nil⟩
  have hspec := antiUnifyAux_spec 0 t1 t2 { nextId := base, bindings := [] }
    hinv0 (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  exact hspec.2.2 _ hspec.1 (AUExtends_refl _)

private theorem antiUnifyAux_self (d : Nat) (t : LExpr) (st : AUState) :
    antiUnifyAux d t t st = (t, st) := by
  induction t generalizing d st with
  | var i => simp [antiUnifyAux]
  | const n => simp [antiUnifyAux]
  | libRef n => simp [antiUnifyAux]
  | lam b ih => simp [antiUnifyAux, ih]
  | app f a ihf iha => simp [antiUnifyAux, ihf, iha]
  | prim op a b iha ihb => simp [antiUnifyAux, iha, ihb]
  | ite c t e ihc iht ihe => simp [antiUnifyAux, ihc, iht, ihe]

theorem antiUnify_self (t : LExpr) :
    antiUnify t t = (t, [], []) := by
  simp [antiUnify, antiUnifyAux_self, AUState.sub1, AUState.sub2]

end BendCore.SupGen.LibraryLearn
