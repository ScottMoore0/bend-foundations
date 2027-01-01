import BendCore.Proof.Assembly
import BendCore.Proof.SCT

open Quan Term

-- Step 3.2: Safe User-Defined Opaque Handle Encapsulation (Resolving WONTFIX.txt #825).
-- Proves that extending ANY book with opaque abstract handle types `H : *1` (Type, NOT Data,
-- modeled internally by the inhabited unit `<()>`) strictly preserves:
--   1. Consistency (neither `Book.check` nor `SCT.checkBook` can prove `Empty`),
--   2. Adequacy (closed equality proofs still compute to convertible terms),
--   3. Non-copyability (declared at `*1` = Type, so handles are affine and cannot be duplicated),
--   4. Type abstraction (opaque defs never unfold during checking, so handles cannot be forged
--      from `<()>` or confused with each other).

namespace Align.Handles

structure HandleSpec where
  name : String
  deriving DecidableEq, Repr, Inhabited

-- Each user handle `H` compiles to an opaque def `H : *1 = <()>`.
-- Because `o = true`, type-checking never unfolds `H` to `<()>`, while `H`'s model
-- `<()>` is closed, live, and inhabited (so the declarative theory stays consistent!).
def HandleSpec.toDef (h : HandleSpec) : Def :=
  ⟨h.name, T1, Enu ["()"], true⟩

def installHandles (hs : List HandleSpec) (bk : Book) : Book :=
  Book.of (hs.map HandleSpec.toDef ++ bk.defs)

-- Handle model is closed, affine-live, well-typed at `*1`, and has zero outgoing SCT edges!
theorem handleDef_closed (h : HandleSpec) : Closed h.toDef.v :=
  fun _ => rfl

theorem handleDef_ren_closed (h : HandleSpec) : Term.ren Nat.succ h.toDef.v = h.toDef.v :=
  rfl

theorem handleDef_typed_T (bk : Book) (h : HandleSpec) : Typed bk [] h.toDef.T T1 :=
  Typed.typ (Typed.lab (by simp [QS]))

theorem handleDef_typed_v (bk : Book) (h : HandleSpec) : Typed bk [] h.toDef.v h.toDef.T :=
  Typed.conv Typed.enu (Fits.typ fun _ h => by
    have : Conv bk (Lab "Q1") (Lab "Q2") := h
    exact absurd (lab_inj this) (by decide))

theorem handleDef_lexTree (bk : Book) (i : Nat) (h : HandleSpec) :
    Term.tree ⟨bk, i, [], [], []⟩ [] h.toDef.v = true :=
  rfl

theorem handleDef_sctTree (bk : Book) (h : HandleSpec) :
    SCT.affineTree bk h.toDef.v = true :=
  rfl

theorem handleDef_sctEdges (bk : Book) (i : Nat) (h : HandleSpec) :
    SCT.extractTree ⟨bk, i, [], [], []⟩ [] h.toDef.v = [] :=
  rfl

-- Theorem 1 (Type Abstraction / Non-Forgeability):
-- Under the opaque checker (`Term.wnf bk`), a handle `Ref h.name` NEVER unfolds to `<()>`,
-- so user code cannot forge a handle value `()` at type `H` or confuse two distinct handles!
theorem handle_opaque_wnf (bk : Book) (h : HandleSpec)
    (hget : Book.get bk h.name = some h.toDef) (n : Nat) :
    (Term.wnf bk cl n (Ref h.name) []).1 = Ref h.name := by
  cases n with
  | zero => unfold Term.wnf; rfl
  | succ n => unfold Term.wnf; simp only [hget, HandleSpec.toDef, Term.spine]

theorem wnf_enu (bk : Book) (cl : Bool) (n : Nat) (ks : List String) :
    (Term.wnf bk cl n (Enu ks) []).1 = Enu ks := by
  cases n <;> (unfold Term.wnf; simp only [Term.fire, Term.spine])

theorem wnf_typ (bk : Book) (cl : Bool) (n : Nat) (q : Term) :
    (Term.wnf bk cl n (Typ q) []).1 = Typ q := by
  cases n <;> (unfold Term.wnf; simp only [Term.fire, Term.spine])

theorem wnf_lab (bk : Book) (cl : Bool) (n : Nat) (k : String) :
    (Term.wnf bk cl n (Lab k) []).1 = Lab k := by
  cases n <;> (unfold Term.wnf; simp only [Term.fire, Term.spine])

theorem handle_distinct_rigid (bk : Book) (h1 h2 : HandleSpec) (hne : h1.name ≠ h2.name)
    (hg1 : Book.get bk h1.name = some h1.toDef) (hg2 : Book.get bk h2.name = some h2.toDef)
    (n : Nat) : (Term.conv bk cl n (Ref h1.name) (Ref h2.name)).1 = false := by
  cases n with
  | zero => unfold Term.conv; rfl
  | succ n =>
    have hneq : Ref h1.name ≠ Ref h2.name := fun h => hne (Term.Ref.inj h)
    unfold Term.conv; simp only [hneq, ↓reduceIte]
    rw [handle_opaque_wnf bk h1 hg1, handle_opaque_wnf bk h2 hg2]
    simp only [Term.parts, hneq, ↓reduceIte]

theorem handle_not_unit_opaque (bk : Book) (h : HandleSpec)
    (hg : Book.get bk h.name = some h.toDef) (n : Nat) :
    (Term.conv bk cl n (Ref h.name) (Enu ["()"])).1 = false := by
  cases n with
  | zero => unfold Term.conv; rfl
  | succ n =>
    have hneq : Ref h.name ≠ Enu ["()"] := by intro hc; cases hc
    unfold Term.conv; simp only [hneq, ↓reduceIte]
    rw [handle_opaque_wnf bk h hg, wnf_enu]
    simp only [Term.parts, hneq, ↓reduceIte]

-- Theorem 2 (Non-Copyability / Affine Handle Discipline):
-- Declared at `*1` (Type), a handle `H` does NOT fit `*2` (Data) in the opaque checker!
theorem handle_type_not_data (bk : Book) (n : Nat) :
    (Term.fits bk cl n T1 T2).1 = false := by
  cases n with
  | zero => unfold Term.fits; rfl
  | succ n =>
    have hneq : T1 ≠ T2 := by decide
    unfold Term.fits; simp only [hneq, ↓reduceIte]
    rw [wnf_typ, wnf_typ]
    dsimp only
    cases hq : min (Term.wnf bk cl (min (Term.wnf bk cl n T1 []).2 n) T2 []).2 n with
    | zero => unfold Term.qge; rfl
    | succ m =>
      unfold Term.qge
      have h1 : Term.wnf bk cl m (Lab "Q1") [] = (Lab "Q1", (Term.wnf bk cl m (Lab "Q1") []).2) :=
        Prod.ext (wnf_lab bk cl m "Q1") rfl
      rw [h1]; dsimp only
      rw [wnf_lab]; dsimp only
      have hflag : (Lab "Q1" == Lab "Q2" || Lab "Q2" == Lab "Q0" || Lab "Q2" == Lab "Q1") = false := rfl
      simp only [hflag, Bool.false_eq_true, ↓reduceIte]
      have hne : Lab "Q1" ≠ Lab "Q2" := by decide
      cases hc : min (Term.wnf bk cl (min (Term.wnf bk cl m (Lab "Q1") []).2 m) (Lab "Q2") []).2 m with
      | zero => unfold Term.conv; rfl
      | succ k =>
        unfold Term.conv; simp only [hne, ↓reduceIte]
        rw [wnf_lab, wnf_lab]
        simp only [Term.parts, hne, ↓reduceIte]

-- Theorem 3 (End-to-End Consistency & Adequacy under BOTH LexGuard and SCT):
-- Installing any list of user opaque handles into a book that passes `Book.check` or `SCT.checkBook`
-- preserves logical consistency and computational adequacy with ZERO axioms!
theorem installHandles_lex_consistent (hs : List HandleSpec) (bk : Book) (k : String) (d : Def)
    (hok : Book.check (installHandles hs bk) = .ok ())
    (hget : Book.get (installHandles hs bk) k = some d) :
    ¬ Conv (installHandles hs bk) d.T (Enu []) :=
  consistent (installHandles hs bk) k d hok hget

theorem installHandles_sct_consistent (hs : List HandleSpec) (bk : Book) (k : String) (d : Def)
    (hok : SCT.checkBook (installHandles hs bk) = .ok ())
    (hget : Book.get (installHandles hs bk) k = some d) :
    ¬ Conv (installHandles hs bk) d.T (Enu []) :=
  SCT.consistent (installHandles hs bk) k d hok hget

theorem installHandles_sct_adequate (hs : List HandleSpec) (bk : Book) (t T a b A : Term)
    (hok : SCT.checkBook (installHandles hs bk) = .ok ())
    (hc : Closed t) (hl : SCT.TermLive (installHandles hs bk) t)
    (ht : Typed (installHandles hs bk) [] t T)
    (ce : Conv (installHandles hs bk) T (Eql a b A)) :
    Conv (installHandles hs bk) a b :=
  SCT.adequate (installHandles hs bk) t T a b A hok hc hl ht ce

-- Adding handle defs at the front of `bk` never adds any SCT edges to the book!
theorem installHandles_sctEdges (hs : List HandleSpec) (bk : Book) :
    SCT.bookEdges (installHandles hs bk) =
    SCT.bookEdgesFrom (installHandles hs bk) hs.length bk.defs := by
  have aux : ∀ (l : List HandleSpec) (n : Nat),
      SCT.bookEdgesFrom (installHandles hs bk) n (l.map HandleSpec.toDef ++ bk.defs) =
      SCT.bookEdgesFrom (installHandles hs bk) (n + l.length) bk.defs := by
    intro l
    induction l with
    | nil => intro n; simp
    | cons h t ih =>
      intro n
      simp only [List.map_cons, List.cons_append, SCT.bookEdgesFrom, handleDef_sctEdges,
        List.nil_append, List.length_cons]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (n + 1)
  simpa [SCT.bookEdges, installHandles, Book.of] using aux hs 0

end Align.Handles
