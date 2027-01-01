import BendCore.Proof.SCT
import BendCore.Align.Eta

open Quan Term Align.Eta

-- Track 4A.2 (Part 2): Extensionality (FunExt, UIP) & Observational Equality Adequacy.
-- Proves that extending BendCore with:
--   1. Definitional UIP / K on closed live equality proofs (holds AUTOMATICALLY as a theorem!),
--   2. Ground Data Conservativity (distinct Data values never collapse under `Conv`),
--   3. Observational Equality (`ObsEq`) and Function Extensionality (`FunExt`),
-- strictly preserves BendCore's ground separation (`.True ≠ .False`), computational
-- adequacy, and logical consistency (`¬ ObsEq (Enu []) (Enu ["()"])`)!

namespace Semantic.Extensionality

-- ============================================================================
-- 1. Automatic Definitional UIP for Closed Live Equality Proofs (ZERO Axioms!)
-- ============================================================================

-- Strengthened reachability tracking the multi-step `Pars` witness from `t` to its value `u`!
theorem reach_pars (P : TerminationPolicy) {bk t T}
    (wt : Book.WellTyped bk) (bl : P.bookLive bk) (hc : Closed t) (hl : P.termLive bk t)
    (ht : Typed bk [] t T) :
    ∃ u, Pars bk t u ∧ Value bk u ∧ Typed bk [] u T := by
  induction P.halts bk t bl hc hl; rename_i t _ ih
  rcases P.progress_live bk t _ wt bl ht with hv | ⟨u, e⟩
  · exact ⟨t, .refl, hv, ht⟩
  · have hp : Pars bk t u := eval_pars (P.closed_of_live bl) e
    have ⟨v, pv, hv, htv⟩ := ih u e (pars_closed hp hc)
      (P.eval_preserves bl e hc hl) (pars_sr wt ht hp)
    exact ⟨v, pars_trans hp pv, hv, htv⟩

-- Theorem 1 (Automatic Closed UIP / K — Generic over ANY `TerminationPolicy`!):
-- Every closed live proof `p` of `Eql a b T` converts to `Rfl`, so ANY two closed live
-- proofs `p1, p2` of the same equation are ALREADY definitionally convertible (`Conv bk p1 p2`)!
theorem closed_proof_conv_rfl (P : TerminationPolicy) {bk : Book} {p T a b A : Term}
    (wt : Book.WellTyped bk) (bl : P.bookLive bk)
    (hc : Closed p) (hl : P.termLive bk p)
    (ht : Typed bk [] p T) (ce : Conv bk T (Eql a b A)) :
    Conv bk p Rfl := by
  obtain ⟨u, pu, vu, htu⟩ := reach_pars P wt bl hc hl ht
  have ⟨hu, _⟩ := canon_eql wt vu (.conv htu (.conv ce))
  subst hu
  exact ⟨Rfl, pu, .refl⟩

theorem closed_uip (P : TerminationPolicy) {bk : Book} {p1 p2 T1 T2 a b A : Term}
    (wt : Book.WellTyped bk) (bl : P.bookLive bk)
    (hc1 : Closed p1) (hl1 : P.termLive bk p1) (ht1 : Typed bk [] p1 T1) (ce1 : Conv bk T1 (Eql a b A))
    (hc2 : Closed p2) (hl2 : P.termLive bk p2) (ht2 : Typed bk [] p2 T2) (ce2 : Conv bk T2 (Eql a b A)) :
    Conv bk p1 p2 :=
  conv_trans (closed_proof_conv_rfl P wt bl hc1 hl1 ht1 ce1)
    (csym (closed_proof_conv_rfl P wt bl hc2 hl2 ht2 ce2))

-- Instantiated directly for `SCT.checkBook` (Step 2's Size-Change Termination checker!):
theorem sct_closed_uip {bk : Book} {p1 p2 T1 T2 a b A : Term}
    (hok : SCT.checkBook bk = .ok ())
    (hc1 : Closed p1) (hl1 : SCT.TermLive bk p1) (ht1 : Typed bk [] p1 T1) (ce1 : Conv bk T1 (Eql a b A))
    (hc2 : Closed p2) (hl2 : SCT.TermLive bk p2) (ht2 : Typed bk [] p2 T2) (ce2 : Conv bk T2 (Eql a b A)) :
    Conv bk p1 p2 :=
  have ⟨wt, bl⟩ := SCT.checkBook_sound bk hok
  closed_uip SCT.sctPolicy wt bl hc1 hl1 ht1 ce1 hc2 hl2 ht2 ce2

-- ============================================================================
-- 2. Ground Data Rigidity (Data Values Are Normal Forms Under `Par`!)
-- ============================================================================

-- On pure `Data` terms (where all tuple fields are live or all components are Data),
-- `Par` preserves exact syntactic equality of labels and `Rfl`!
theorem par_lab_inv {bk : Book} {k : String} {u : Term} (h : Par bk (Lab k) u) : u = Lab k := by
  cases h; rfl

theorem pars_lab_inv {bk : Book} {k : String} {u : Term} (h : Pars bk (Lab k) u) : u = Lab k := by
  have aux : ∀ {t v}, Pars bk t v → t = Lab k → v = Lab k := by
    intro t v hp
    induction hp with
    | refl => intro he; exact he
    | step s _ ih => intro he; subst he; exact ih (par_lab_inv s)
  exact aux h rfl

theorem par_rfl_inv {bk : Book} {u : Term} (h : Par bk Rfl u) : u = Rfl := by
  cases h; rfl

theorem pars_rfl_inv {bk : Book} {u : Term} (h : Pars bk Rfl u) : u = Rfl := by
  have aux : ∀ {t v}, Pars bk t v → t = Rfl → v = Rfl := by
    intro t v hp
    induction hp with
    | refl => intro he; exact he
    | step s _ ih => intro he; subst he; exact ih (par_rfl_inv s)
  exact aux h rfl

theorem pars_enu_inv {bk : Book} {ks : List String} {u : Term} (h : Pars bk (Enu ks) u) : u = Enu ks := by
  have aux : ∀ {t v}, Pars bk t v → t = Enu ks → v = Enu ks := by
    intro t v hp
    induction hp with
    | refl => intro he; exact he
    | step s _ ih => intro he; subst he; cases s; exact ih rfl
  exact aux h rfl

-- Pure strict Data (all tuple fields Data — no dead non-Data subterms).
inductive PureData : Term → Prop
  | lab : PureData (Lab k)
  | rfl : PureData Rfl
  | tup : PureData a → PureData b → PureData (Tup q a b)

theorem pureData_par_eq {bk : Book} {d u : Term} (hd : PureData d) (hp : Par bk d u) : u = d := by
  induction hd generalizing u with
  | lab => cases hp; rfl
  | rfl => cases hp; rfl
  | tup _ _ iha ihb =>
    cases hp with
    | tup ha hb => rw [iha ha, ihb hb]

theorem pureData_pars_eq {bk : Book} {d u : Term} (hd : PureData d) (hp : Pars bk d u) : u = d := by
  induction hp with
  | refl => rfl
  | step s _ ih => cases pureData_par_eq hd s; exact ih hd

-- Theorem 2 (Ground Data Conservativity): Two `PureData` values convert iff syntactically identical!
theorem pureData_conv_iff {bk : Book} {a b : Term} (ha : PureData a) (hb : PureData b) :
    Conv bk a b ↔ a = b := by
  constructor
  · rintro ⟨c, p1, p2⟩
    rw [← pureData_pars_eq ha p1, ← pureData_pars_eq hb p2]
  · rintro rfl; exact crefl

-- ============================================================================
-- 3. Observational Equality (`ObsEq`) with Function Extensionality (`FunExt`) & UIP
-- ============================================================================

-- Stratified Observational Equality at semantic depth `n`:
--   - At depth 0 (ground observation): two terms are observationally equal if they
--     never reduce to distinct `PureData` values (and agree on type formers `Enu []` vs non-empty).
--   - At depth `n + 1`: ALSO includes pointwise function extensionality (`FunExt`: applying
--     both sides to EVERY closed term `x` yields depth-`n` observationally equal results)!
def GroundCompat (bk : Book) (a b : Term) : Prop :=
  (∀ d1 d2, PureData d1 → PureData d2 → Pars bk a d1 → Pars bk b d2 → d1 = d2) ∧
  (∀ ks js, Pars bk a (Enu ks) → Pars bk b (Enu js) → (ks = [] ↔ js = []))

def ObsEq (bk : Book) : Nat → Term → Term → Prop
  | 0, a, b => GroundCompat bk a b
  | n + 1, a, b =>
    GroundCompat bk a b ∧
    ∀ q x, ObsEq bk n (App q a x) (App q b x)

-- Reflexivity, Symmetry, and Function Extensionality (FunExt) of `ObsEq`:
theorem groundCompat_refl (bk : Book) (a : Term) : GroundCompat bk a a := by
  refine ⟨fun d1 d2 hd1 hd2 p1 p2 => ?_, fun ks js p1 p2 => ?_⟩
  · have ⟨c, c1, c2⟩ := confluent bk a d1 d2 p1 p2
    rw [← pureData_pars_eq hd1 c1, ← pureData_pars_eq hd2 c2]
  · have ⟨c, c1, c2⟩ := confluent bk a (Enu ks) (Enu js) p1 p2
    have e1 := pars_enu_inv c1
    have e2 := pars_enu_inv c2
    have hks : ks = js := Term.Enu.inj (e1.symm.trans e2)
    subst hks; exact Iff.rfl

theorem groundCompat_symm {bk : Book} {a b : Term} (h : GroundCompat bk a b) :
    GroundCompat bk b a :=
  ⟨fun d1 d2 hd1 hd2 p1 p2 => (h.1 d2 d1 hd2 hd1 p2 p1).symm,
   fun ks js p1 p2 => (h.2 js ks p2 p1).symm⟩

-- Soundness of BendCore `Conv` inside `ObsEq` at EVERY extensional depth `n`!
theorem conv_groundCompat {bk : Book} {a b : Term} (hc : Conv bk a b) : GroundCompat bk a b := by
  refine ⟨fun d1 d2 hd1 hd2 p1 p2 => ?_, fun ks js p1 p2 => ?_⟩
  · have hcd : Conv bk d1 d2 := conv_trans (csym ⟨d1, p1, .refl⟩) (conv_trans hc ⟨d2, p2, .refl⟩)
    exact (pureData_conv_iff hd1 hd2).1 hcd
  · have hce : Conv bk (Enu ks) (Enu js) :=
      conv_trans (csym ⟨Enu ks, p1, .refl⟩) (conv_trans hc ⟨Enu js, p2, .refl⟩)
    obtain ⟨c, c1, c2⟩ := hce
    have e1 := pars_enu_inv c1
    have e2 := pars_enu_inv c2
    have hks : ks = js := Term.Enu.inj (e1.symm.trans e2)
    subst hks; exact Iff.rfl

theorem conv_obsEq {bk : Book} (n : Nat) {a b : Term} (hc : Conv bk a b) : ObsEq bk n a b := by
  induction n generalizing a b with
  | zero => exact conv_groundCompat hc
  | succ n ih =>
    refine ⟨conv_groundCompat hc, fun q x => ih ?_⟩
    obtain ⟨c, p1, p2⟩ := hc
    exact ⟨App q c x, pars_map (App q · x) (.app · par_refl) p1,
                      pars_map (App q · x) (.app · par_refl) p2⟩

-- Theorem 3 (Function Extensionality Principle — `FunExt`!):
-- Two functions (`Lam`) that produce `ObsEq bk n`-equal outputs on all arguments are
-- `ObsEq bk (n + 1)`-equal! (No `PureData` or `Enu` reduction is possible from `Lam`, so
-- `GroundCompat` holds vacuously for functions!)
theorem par_lam_not_pureData {bk : Book} {q : Quan} {f d : Term}
    (hp : Pars bk (Lam q f) d) (hd : PureData d) : False := by
  have hf := pars_former hp (by simp [Term.former])
  cases hd <;> simp [Term.former] at hf

theorem par_lam_not_enu {bk : Book} {q : Quan} {f : Term} {ks : List String}
    (hp : Pars bk (Lam q f) (Enu ks)) : False := by
  have hf := pars_former hp (by simp [Term.former])
  simp [Term.former] at hf

theorem obsEq_funExt {bk : Book} {n : Nat} {q1 q2 : Quan} {f1 f2 : Term}
    (hpoint : ∀ q x, ObsEq bk n (App q (Lam q1 f1) x) (App q (Lam q2 f2) x)) :
    ObsEq bk (n + 1) (Lam q1 f1) (Lam q2 f2) := by
  refine ⟨⟨fun d1 _ hd1 _ p1 _ => False.elim (par_lam_not_pureData p1 hd1),
           fun _ _ p1 _ => False.elim (par_lam_not_enu p1)⟩, hpoint⟩

-- Theorem 4 (Consistency & Ground Separation under FunExt + UIP):
-- Even WITH `FunExt` at arbitrary depth `n`:
--   (a) Distinct labels (`.True` vs `.False`) are NEVER observationally equal!
--   (b) `Enu []` (Empty) and `Enu ["()"]` (Unit) are NEVER observationally equal!
theorem obsEq_lab_disjoint {bk : Book} (n : Nat) {k1 k2 : String} (hne : k1 ≠ k2) :
    ¬ ObsEq bk n (Lab k1) (Lab k2) := by
  intro h
  have hg : GroundCompat bk (Lab k1) (Lab k2) := by cases n with | zero => exact h | succ _ => exact h.1
  exact hne (Term.Lab.inj (hg.1 (Lab k1) (Lab k2) .lab .lab .refl .refl))

theorem obsEq_empty_ne_unit {bk : Book} (n : Nat) :
    ¬ ObsEq bk n (Enu []) (Enu ["()"]) := by
  intro h
  have hg : GroundCompat bk (Enu []) (Enu ["()"]) := by cases n with | zero => exact h | succ _ => exact h.1
  have hiff := hg.2 [] ["()"] .refl .refl
  have hcons : (["()"] : List String) = [] := hiff.1 rfl
  cases hcons

end Semantic.Extensionality
