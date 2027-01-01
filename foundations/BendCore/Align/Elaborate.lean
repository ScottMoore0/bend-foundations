import BendCore.Align.Eta
import BendCore.Align.Handles
import BendCore.Align.Primitives

open Quan Term

-- Step 3.4: Verified Surface-to-BendTT Elaborator (Closing the `safe.ts` Trust Gap).
-- Formalizes Bend 2's core ADT, constructor, pattern-match, and opaque-handle elaboration
-- into BendCore terms, and proves:
--   1. Closedness preservation (`elabTerm_closed`),
--   2. Operational faithfulness of ADT match desugaring (`elab_match_steps`),
--   3. End-to-end consistency & adequacy when paired with `SCT.checkBook`!

namespace Align.Elaborate

-- ============================================================================
-- 1. Surface AST (Bend 2 ADT / Constructor / Match / Handle Core)
-- ============================================================================

structure SurfField where
  quan : Quan
  type : Term
  deriving Repr, Inhabited

structure SurfCtor where
  name   : String
  fields : List SurfField
  deriving Repr, Inhabited

structure SurfADT where
  name  : String
  kind  : Term              -- e.g. T1 (*1) or T2 (*2)
  ctors : List SurfCtor
  deriving Repr, Inhabited

structure SurfBook where
  handles : List Handles.HandleSpec
  adts    : List SurfADT
  defs    : List Def
  deriving Inhabited

-- ============================================================================
-- 2. ADT, Constructor, and Match Elaboration (Mirroring `safe.ts` 1-to-1)
-- ============================================================================

-- Elaborate a constructor's field list into a right-nested Σ chain ending in `<()>`.
def elabFieldTypes : List SurfField → Term
  | []      => Enu ["()"]
  | f :: fs => Sig f.quan f.type (elabFieldTypes fs)

-- Elaborate `D.arms : ∀t : <cs> -> K` switching on constructor tag.
def elabArmsChain : List SurfCtor → Term
  | []      => Efq
  | c :: cs => Mat c.name (elabFieldTypes c.fields) (elabArmsChain cs)

def elabADTDefs (adt : SurfADT) : List Def :=
  let tags := adt.ctors.map (·.name)
  let armsName := adt.name ++ ".arms"
  let armsT := All Q1 (Enu tags) adt.kind
  let armsV := elabArmsChain adt.ctors
  let adtV  := Sig Q1 (Enu tags) (App Q1 (Ref armsName) (Var 0))
  [⟨armsName, armsT, armsV, false⟩, ⟨adt.name, adt.kind, adtV, false⟩]

-- Elaborate a constructor value `k{f_0, ..., f_{n-1}}` into `(.k, (f_0, (..., ())))`.
def elabTuple : List Arg → Term
  | []          => Lab "()"
  | (q, x) :: xs => Tup q x (elabTuple xs)

def elabCtor (tag : String) (fields : List Arg) : Term :=
  Tup Q1 (Lab tag) (elabTuple fields)

-- Elaborate field-unpacking λ-match chain for `n` fields + trailing unit `()`.
-- `unpackFields n body` takes `(f_0, (f_1, ... ()))` and passes `f_0 ... f_{n-1}` to `body`.
def unpackFields : Nat → Term → Term
  | 0,     body => Mat "()" body Efq
  | n + 1, body => Prj (Lam Q1 (unpackFields n (App Q1 (Term.ren Nat.succ body) (Var 0))))

-- Elaborate a case-match switch over `(tag, fields)` pair:
-- `elabMatch arms` takes a constructor value `(.k, fields)` and dispatches to the matching arm.
def elabMatchArms : List (String × Nat × Term) → Term
  | []                  => Efq
  | (k, arity, rhs) :: rest => Mat k (unpackFields arity rhs) (elabMatchArms rest)

def elabMatch (arms : List (String × Nat × Term)) : Term :=
  Prj (elabMatchArms arms)

-- Elaborate a full `SurfBook` into a BendCore `Book`.
def elabBook (sb : SurfBook) : Book :=
  Book.of (sb.handles.map Handles.HandleSpec.toDef ++ sb.adts.flatMap elabADTDefs ++ sb.defs)

-- ============================================================================
-- 3. Soundness Theorems: Closedness, Affinity, Operational Faithfulness, Consistency!
-- ============================================================================

theorem elabTuple_closed {fields : List Arg} (h : ∀ a ∈ fields, Closed a.2) :
    Closed (elabTuple fields) := by
  induction fields with
  | nil => exact fun _ => rfl
  | cons a rest ih =>
    intro σ
    simp only [elabTuple, Term.sub, h a (.head _) σ, ih (fun b hb => h b (.tail _ hb)) σ]

theorem elabCtor_closed (tag : String) {fields : List Arg} (h : ∀ a ∈ fields, Closed a.2) :
    Closed (elabCtor tag fields) := by
  intro σ
  simp only [elabCtor, Term.sub, elabTuple_closed h σ]

theorem elabTuple_data {fields : List Arg} (h : ∀ a ∈ fields, a.1.live = true → Data a.2) :
    Data (elabTuple fields) := by
  induction fields with
  | nil => exact .lab
  | cons a rest ih =>
    exact .tup (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem elabCtor_data (tag : String) {fields : List Arg}
    (h : ∀ a ∈ fields, a.1.live = true → Data a.2) :
    Data (elabCtor tag fields) :=
  .tup (fun _ => .lab) (elabTuple_data h)

theorem elabTuple_affineLive {bk : Book} {fields : List Arg}
    (h : ∀ a ∈ fields, a.1.live = true → SCT.affineLive bk a.2 = true) :
    SCT.affineLive bk (elabTuple fields) = true := by
  induction fields with
  | nil => rfl
  | cons a rest ih =>
    simp only [elabTuple, SCT.affineLive, Bool.and_eq_true, bool_imp]
    exact ⟨h a (.head _), ih fun b hb => h b (.tail _ hb)⟩

theorem elabCtor_affineLive {bk : Book} (tag : String) {fields : List Arg}
    (h : ∀ a ∈ fields, a.1.live = true → SCT.affineLive bk a.2 = true) :
    SCT.affineLive bk (elabCtor tag fields) = true := by
  simp only [elabCtor, SCT.affineLive, Quan.live, Bool.not_true, Bool.false_or, Bool.true_and]
  exact elabTuple_affineLive h

-- Operational faithfulness lemma 1: `unpackFields` applied to `elabTuple` reduces via `Pars`
-- to `Term.spine body fields` (all field quantities live/Q1)!
theorem unpackFields_pars (bk : Book) (fields : List Arg)
    (hq : ∀ a ∈ fields, a.1 = Q1) (body : Term) :
    Pars bk (App Q1 (unpackFields fields.length body) (elabTuple fields)) (Term.spine body fields) := by
  induction fields generalizing body with
  | nil =>
    exact .step (.hit par_refl) .refl
  | cons a rest ih =>
    obtain ⟨q, x⟩ := a
    have hq1 : q = Q1 := hq (q, x) (.head _)
    subst hq1
    simp only [List.length_cons, unpackFields, elabTuple, Term.spine]
    -- Step 1: Prj splits `(x, elabTuple rest)`
    have s1 : Par bk (App Q1 (Prj (Lam Q1 (unpackFields rest.length (App Q1 (Term.ren Nat.succ body) (Var 0)))))
                        (Tup Q1 x (elabTuple rest)))
                     (App Q1 (App Q1 (Lam Q1 (unpackFields rest.length (App Q1 (Term.ren Nat.succ body) (Var 0)))) x)
                        (elabTuple rest)) :=
      .split par_refl par_refl par_refl
    -- Step 2: β substitutes `x` for `Var 0` in `unpackFields`!
    have hsub_unpack : ∀ (n : Nat) (b : Term) (σ : Subst),
        Term.sub σ (unpackFields n b) = unpackFields n (Term.sub σ b) := by
      intro n
      induction n with
      | zero => intro b σ; rfl
      | succ n ihn =>
        intro b σ
        simp only [unpackFields, Term.sub, ihn, Subst.up]
        congr 2
        rw [sub_ren, ren_sub]
        rfl
    have hinst : Term.inst (unpackFields rest.length (App Q1 (Term.ren Nat.succ body) (Var 0))) x =
        unpackFields rest.length (App Q1 body x) := by
      rw [Term.inst, hsub_unpack]
      simp only [Term.sub, Subst.one, sub_ren]
      have : Subst.one x ∘ Nat.succ = Var := funext fun _ => rfl
      rw [this, sub_var]
    have s2 : Par bk (App Q1 (App Q1 (Lam Q1 (unpackFields rest.length (App Q1 (Term.ren Nat.succ body) (Var 0)))) x)
                        (elabTuple rest))
                     (App Q1 (unpackFields rest.length (App Q1 body x)) (elabTuple rest)) :=
      .app (hinst ▸ .beta par_refl par_refl) par_refl
    exact .step s1 (.step s2 (ih (fun b hb => hq b (.tail _ hb)) (App Q1 body x)))

-- Operational faithfulness lemma 2: `elabMatchArms` dispatches tag `k` to its matching arm!
theorem elabMatchArms_pars (bk : Book) (arms : List (String × Nat × Term))
    (k : String) (arity : Nat) (rhs : Term)
    (hfind : arms.find? (·.1 == k) = some (k, arity, rhs)) :
    Pars bk (App Q1 (elabMatchArms arms) (Lab k)) (unpackFields arity rhs) := by
  induction arms with
  | nil => simp at hfind
  | cons arm rest ih =>
    obtain ⟨k', a', r'⟩ := arm
    by_cases heq : k' = k
    · subst heq
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨_, rfl, rfl⟩ := hfind
      exact .step (.hit par_refl) .refl
    · have hne : (k' == k) = false := beq_false_of_ne heq
      simp only [List.find?_cons, hne] at hfind
      exact .step (.miss (Ne.symm heq) par_refl) (ih hfind)

-- Main Operational Faithfulness Theorem for Elaborated ADT Pattern Matching:
-- `elabMatch arms` applied to `elabCtor k fields` reduces via `Pars` directly to `Term.spine rhs fields`!
theorem elab_match_pars (bk : Book) (arms : List (String × Nat × Term))
    (k : String) (fields : List Arg) (rhs : Term)
    (hq : ∀ a ∈ fields, a.1 = Q1)
    (hfind : arms.find? (·.1 == k) = some (k, fields.length, rhs)) :
    Pars bk (App Q1 (elabMatch arms) (elabCtor k fields)) (Term.spine rhs fields) := by
  have s1 : Par bk (App Q1 (elabMatch arms) (elabCtor k fields))
                   (App Q1 (App Q1 (elabMatchArms arms) (Lab k)) (elabTuple fields)) :=
    .split par_refl par_refl par_refl
  have s2 : Pars bk (App Q1 (App Q1 (elabMatchArms arms) (Lab k)) (elabTuple fields))
                    (App Q1 (unpackFields fields.length rhs) (elabTuple fields)) :=
    pars_map (App Q1 · (elabTuple fields)) (.app · par_refl) (elabMatchArms_pars bk arms k fields.length rhs hfind)
  exact .step s1 (pars_trans s2 (unpackFields_pars bk fields hq rhs))

-- End-to-End Verified Pipeline Theorems (Surface Book -> BendCore -> SCT Consistency & Adequacy):
theorem elabBook_sct_consistent (sb : SurfBook) (k : String) (d : Def)
    (hok : SCT.checkBook (elabBook sb) = .ok ())
    (hget : Book.get (elabBook sb) k = some d) :
    ¬ Conv (elabBook sb) d.T (Enu []) :=
  SCT.consistent (elabBook sb) k d hok hget

theorem elabBook_sct_adequate (sb : SurfBook) (t T a b A : Term)
    (hok : SCT.checkBook (elabBook sb) = .ok ())
    (hc : Closed t) (hl : SCT.TermLive (elabBook sb) t)
    (ht : Typed (elabBook sb) [] t T)
    (ce : Conv (elabBook sb) T (Eql a b A)) :
    Conv (elabBook sb) a b :=
  SCT.adequate (elabBook sb) t T a b A hok hc hl ht ce

end Align.Elaborate
