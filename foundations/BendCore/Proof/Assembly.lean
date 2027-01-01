import BendCore.Termination.Interface
import BendCore.Proof.Checker
import BendCore.Proof.Termination

open Quan Term

-- Bend 2's LexGuard instantiated as a `TerminationPolicy`.
def lexGuardPolicy : TerminationPolicy where
  bookLive       := Book.Live
  termLive       := Term.Live
  closed_of_live := fun h => h.1
  eval_preserves := fun bl e hc hl => (ev bl e (closed_ren hc) hl).1
  ref_live       := fun _ get =>
    have ⟨i, hi⟩ := index_of_get get
    by simp [Live, Term.live, called, unspine, hi, index_lt hi]
  halts          := halts
  progress_live  := progress

theorem reach (ok : Book.check bk = .ok ()) (hc : Closed t) (hl : Live bk t) (ht : Typed bk [] t T) :
    ∃ u, Value bk u ∧ Typed bk [] u T :=
  have ⟨wt, lv⟩ := book_check bk ok
  lexGuardPolicy.reach wt lv hc hl ht

theorem consistent : Claim.consistent := fun bk _ _ ok get hc =>
  have ⟨wt, lv⟩ := book_check bk ok
  lexGuardPolicy.consistent wt lv get hc

theorem adequate : Claim.adequate := fun bk _ _ _ _ _ ok hc hl ht c =>
  have ⟨wt, lv⟩ := book_check bk ok
  lexGuardPolicy.adequate wt lv hc hl ht c
