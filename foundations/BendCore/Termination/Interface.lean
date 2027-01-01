import BendCore.Proof.Progress

open Quan Term

-- Parameterized termination & liveness policy.
-- Any policy (LexGuard, Size-Change Termination, or graded/semantic closure models)
-- satisfying this structure immediately inherits `reach`, `consistent`, and `adequate`.
structure TerminationPolicy where
  bookLive       : Book → Prop
  termLive       : Book → Term → Prop
  closed_of_live : ∀ {bk}, bookLive bk → Book.Closed bk
  eval_preserves : ∀ {bk t u}, bookLive bk → Eval bk t u → Closed t → termLive bk t → termLive bk u
  ref_live       : ∀ {bk k d}, bookLive bk → Book.get bk k = some d → termLive bk (Ref k)
  halts          : ∀ bk t, bookLive bk → Closed t → termLive bk t → Acc (fun u t => Eval bk t u) t
  progress_live  : ∀ bk t T, Book.WellTyped bk → bookLive bk → Typed bk [] t T →
                     Value bk t ∨ ∃ u, Eval bk t u

namespace TerminationPolicy

theorem reach (P : TerminationPolicy) {bk t T}
    (wt : Book.WellTyped bk) (bl : P.bookLive bk) (hc : Closed t) (hl : P.termLive bk t)
    (ht : Typed bk [] t T) :
    ∃ u, Value bk u ∧ Typed bk [] u T := by
  induction P.halts bk t bl hc hl; rename_i t _ ih
  exact (P.progress_live bk t _ wt bl ht).elim (⟨t, ·, ht⟩) fun ⟨u, e⟩ =>
    ih u e (pars_closed (eval_pars (P.closed_of_live bl) e) hc)
      (P.eval_preserves bl e hc hl) (pars_sr wt ht (eval_pars (P.closed_of_live bl) e))

theorem consistent (P : TerminationPolicy) {bk k d}
    (wt : Book.WellTyped bk) (bl : P.bookLive bk) (get : Book.get bk k = some d)
    (hc : Conv bk d.T (Enu [])) : False :=
  have ⟨u, v, h⟩ := P.reach wt bl (fun _ => rfl) (P.ref_live bl get)
    (.conv (.ref get) (.conv (conv_sub (σ := Var) hc)))
  empty bk u wt v h

theorem adequate (P : TerminationPolicy) {bk t T a b A}
    (wt : Book.WellTyped bk) (bl : P.bookLive bk) (hc : Closed t) (hl : P.termLive bk t)
    (ht : Typed bk [] t T) (c : Conv bk T (Eql a b A)) : Conv bk a b :=
  have ⟨_, v, h⟩ := P.reach wt bl hc hl ht
  (canon_eql wt v (.conv h (.conv c))).2

end TerminationPolicy
