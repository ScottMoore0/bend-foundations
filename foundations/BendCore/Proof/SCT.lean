import BendCore.Proof.SCTGraph
import BendCore.Proof.Termination
import BendCore.Termination.Interface
import BendCore.Proof.Checker

open Quan Term

-- Untyped Size-Change Termination + Mutual Recursion soundness for BendTT.
-- Reuses `Term.labels`, `DM`/`dm_wf`, `pat_below`, and plugs directly into
-- Step 1's `TerminationPolicy` and `Book.checkWith` to inherit `consistent` & `adequate`.

namespace SCT

-- Book-level and term-level live invariants for SCT.
def BookLive (bk : Book) : Prop :=
  Book.Closed bk ∧
  (∀ k i d, Book.index bk k = some i → Book.get bk k = some d → affineTree bk d.v = true) ∧
  checkEdges (bookEdges bk) = true

def TermLive (bk : Book) (t : Term) : Prop :=
  affineLive bk t = true

-- Lift `SctLabel.lt` onto `Termination.lean`'s `Label := Nat × List (Option Nat)`.
def toSctLabel : Label → SctLabel
  | (0, _)     => none
  | (i + 1, l) => some (i, l)

def LabelLt (edges : List Edge) (l1 l2 : Label) : Prop :=
  SctLabel.lt edges (toSctLabel l1) (toSctLabel l2)

-- Certified base edge set used by `checkEdges`: normalized & deduped `bookEdges bk`.
def normBase (bk : Book) : List Edge :=
  dedupEdges ((bookEdges bk).map Edge.norm)

theorem mem_dedupEdges {es : List Edge} : ∀ {e : Edge}, e ∈ dedupEdges es ↔ e ∈ es := by
  induction es with
  | nil => intro e; simp [dedupEdges]
  | cons x xs ih =>
    intro e; unfold dedupEdges; dsimp only
    split
    · rename_i hc
      simp only [List.contains_iff_mem] at hc
      rw [ih, List.mem_cons]
      exact ⟨.inr, fun h => h.elim (· ▸ ih.1 hc) id⟩
    · simp [ih]

theorem mem_normBase {bk : Book} {e : Edge} (h : e ∈ bookEdges bk) :
    e.norm ∈ normBase bk :=
  mem_dedupEdges.2 (List.mem_map.2 ⟨e, h, rfl⟩)

theorem labelLt_wf {bk : Book} (hchk : checkEdges (bookEdges bk) = true) :
    WellFounded (LabelLt (normBase bk)) := by
  simp only [checkEdges, Bool.and_eq_true] at hchk
  exact InvImage.wf toSctLabel (sctLabel_wf hchk.1 hchk.2)

theorem termSize_eq (t : Term) : termSize t = Term.size t := by
  induction t <;> simp [termSize, Term.size, *]

-- ============================================================================
-- Helper lemmas for Pad and ArgRefinesEq
-- ============================================================================

theorem pad_getElem? (n : Nat) (l : List (Option Nat)) (i : Nat) (hi : i < n) :
    (Pad n l)[i]? = some (l[i]?.getD none) := by
  induction n generalizing l i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases l <;> simp [Pad]
    | succ i =>
      cases l with
      | nil => simp [Pad, ih [] i (by omega)]
      | cons x xs => simpa [Pad] using ih xs i (by omega)

-- Strict/weak refinement relation on `Option Nat`: only turns `none` into `some s`.
def OptRef (a b : Option Nat) : Prop :=
  a = b ∨ b = none

inductive RefL : List (Option Nat) → List (Option Nat) → Prop
  | nil  : RefL l []
  | cons : OptRef a b → RefL l m → RefL (a :: l) (b :: m)

abbrev ArgsRef (bk : Book) (xs ys : List Arg) : Prop :=
  RefL (xs.map (Arg.size bk)) (ys.map (Arg.size bk))

theorem optRef_refl : OptRef a a := .inl rfl
theorem optRef_none : OptRef a none := .inr rfl

theorem refL_app : RefL (l ++ m) l := by
  induction l; exact .nil; exact .cons optRef_refl ‹_›

theorem refL_refl : RefL l l := by simpa using refL_app (l := l) (m := [])

theorem refL_mid (h : OptRef a b) : RefL (l ++ a :: r) (l ++ b :: r) := by
  induction l; exact .cons h refL_refl; exact .cons optRef_refl ‹_›

theorem size_ref : OptRef (Arg.size bk (q, sub σ y)) (Arg.size bk (q, y)) := by
  by_cases h : Value bk y ∧ Closed y
  · rw [h.2 σ]; exact .inl rfl
  · simp only [Arg.size, h]; split <;> first | exact .inr rfl | exact .inl rfl

theorem pad_refEq {n : Nat} {A B : List (Option Nat)} (h : RefL A B) :
    ArgRefinesEq (Pad n A) (Pad n B) := by
  refine ⟨by simp [pad_len], fun i s hi => ?_⟩
  by_cases hin : i < n
  · rw [pad_getElem? n B i hin] at hi
    rw [pad_getElem? n A i hin]
    have hB : B[i]? = some (some s) := by
      cases e : B[i]? with
      | none => simp [e] at hi
      | some v => simp [e] at hi; exact congrArg some hi
    have aux : ∀ {A B : List (Option Nat)} {i : Nat}, RefL A B → B[i]? = some (some s) → A[i]? = some (some s) := by
      intro A B i hr hBi
      induction hr generalizing i with
      | nil => simp at hBi
      | cons hab _ ih =>
        cases i with
        | zero => rcases hab with rfl | hnone; exact hBi; simp at hBi; cases hnone.symm.trans hBi
        | succ i => exact ih hBi
    simp [aux h hB]
  · have : (Pad n B)[i]? = none := List.getElem?_eq_none (by simp [pad_len]; omega)
    rw [this] at hi; cases hi

theorem argRefinesEq_or_lt {A B : List (Option Nat)} (h : ArgRefinesEq A B) :
    A = B ∨ ArgRefines A B := by
  by_cases heq : A = B
  · exact .inl heq
  · right
    refine ⟨h.1, h.2, ?_⟩
    apply Classical.byContradiction; intro hno
    apply heq
    apply List.ext_getElem h.1
    intro i hiA hiB
    have hAi : A[i]? = some A[i] := List.getElem?_eq_getElem hiA
    have hBi : B[i]? = some B[i] := List.getElem?_eq_getElem hiB
    cases hBv : B[i] with
    | some s =>
      have := h.2 i s (hBv ▸ hBi)
      rw [hAi] at this; exact Option.some.inj this
    | none =>
      cases hAv : A[i] with
      | none => rfl
      | some s => exact absurd ⟨i, s, hBv ▸ hBi, hAv ▸ hAi⟩ hno

theorem sct_label_le {edges : List Edge} (h : ArgsRef bk xs ys) :
    DMle (LabelLt edges) [label bk k xs] [label bk k ys] := by
  rcases argRefinesEq_or_lt (pad_refEq (n := ((Book.get bk k).map (fun d => size d.v)).getD 0) h) with heq | hlt
  · exact .inl (by simp [label, heq])
  · exact .inr (dm_repl (O := [_]) le_nil (List.forall_mem_singleton.2 (by
      show SctLt edges _ _; exact .inl ⟨rfl, hlt⟩)))

theorem sct_hd_le {edges : List Edge} (h : ArgsRef bk xs ys) :
    DMle (LabelLt edges) (Term.hd bk (t, xs)) (Term.hd bk (t, ys)) := by
  cases t <;> first | exact le_rfl | exact sct_label_le h

theorem sct_hd_ext {edges : List Edge} :
    DMle (LabelLt edges) (Term.hd bk (unspine u es)) (Term.hd bk (unspine u [])) := by
  rw [unspine_app (xs := es)]; exact sct_hd_le (by simpa [ArgsRef] using refL_app)

theorem sct_labels_ext {edges : List Edge} (u : Term) (es : List Arg) :
    DMle (LabelLt edges) (labels bk true (spine u es)) (labels bk true u ++ Args.labels bk es) := by
  rw [labels_spine, labels_top]; exact le_app (le_app sct_hd_ext le_rfl) le_rfl

-- Generic `bud_once` polymorphic in `r` (avoids duplicating Label.lt specialization).
theorem bud_once_gen {r : Label → Label → Prop} (t : Term) :
    ∀ {ls : Nat → List Label} {i}, (2 ≤ uses t i → ls i = []) →
    DMle r (bud ls t)
      (bud (fun v => if v = i then [] else ls v) t ++ (if uses t i = 0 then [] else ls i)) := by
  have up : ∀ {ls : Nat → List Label} {i}, Bud.up (fun v => if v = i then [] else ls v) =
      fun v => if v = i + 1 then [] else Bud.up ls v := funext fun v => by cases v <;> simp [Bud.up]
  induction t <;> intro ls i h <;> simp only [bud, uses, up] at h ⊢
  case Var j => by_cases e : j = i <;> simp [e, Ne.symm] <;> exact le_rfl
  all_goals first | exact le_nil | (try refine once2 ?_ ?_ (once_add h)) <;>
    (try split <;> simp_all only [↓reduceIte, List.nil_append, le_nil]) <;>
    apply_assumption <;> exact fun e => h (by first | omega | simp [*]; omega)

-- ============================================================================
-- AffineLive substitution & spine properties
-- ============================================================================

macro "alv" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [TermLive, affineLive, Bool.and_eq_true, bool_imp] $[$l]?)

def ALiveV (bk : Book) (σ : Subst) (t : Term) : Prop :=
  ∀ v, (∃ w, σ v = Var w) ∨ (Closed (σ v) ∧ (uses t v ≠ 0 → affineLive bk (σ v) = true))

theorem alivev_mono (h : ALiveV bk σ t)
    (hu : ∀ v, uses t' v ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses]) :
    ALiveV bk σ t' :=
  fun v => (h v).imp_right fun ⟨c, u⟩ => ⟨c, fun n => u (hu v n)⟩

theorem alivev_up (h : ALiveV bk σ t)
    (hu : ∀ v, uses f (v + 1) ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses]) :
    ALiveV bk (Subst.up σ) f := by
  rintro (_ | v)
  · exact .inl ⟨0, rfl⟩
  rcases h v with ⟨w, e⟩ | ⟨c, u⟩ <;> simp [Subst.up, ren, closed_ren, *]
  exact .inr fun n => u (hu v n)

theorem uh_alive (h : ALiveV bk σ t) : UH (Subst.up σ) 1 :=
  uh_up fun v => ⟨by omega, fun _ => (h v).imp (fun ⟨w, e⟩ => ⟨w, by omega, e⟩) And.left⟩

theorem affineLive_sub (t : Term) : ∀ {bk σ}, ALiveV bk σ t → affineLive bk t = true →
    affineLive bk (sub σ t) = true := by
  induction t <;> intro bk σ hv h <;> simp only [sub] <;> alv at h ⊢
  case Var v =>
    rcases hv v with ⟨w, e⟩ | ⟨_, h⟩
    · simp [e, affineLive]
    · exact h (by simp [uses])
  case Ref => exact h
  case App q f x ihf ihx =>
    exact ⟨ihf (alivev_mono hv) h.1, fun hq => ihx (alivev_mono hv) (h.2 hq)⟩
  case Lam f ih =>
    exact ⟨uses_sub f (uh_alive hv) Nat.one_pos ▸ h.1, ih (alivev_up hv) h.2⟩
  case Let f ihv ihf =>
    exact ⟨⟨uses_sub f (uh_alive hv) Nat.one_pos ▸ h.1.1,
      fun hq => ihv (alivev_mono hv) (h.1.2 hq)⟩, ihf (alivev_up hv) h.2⟩
  case Tup iha ihb =>
    exact ⟨fun hq => iha (alivev_mono hv) (h.1 hq), ihb (alivev_mono hv) h.2⟩
  case Mat iha ihb | Rwt iha _ ihb | Min iha ihb =>
    exact ⟨iha (alivev_mono hv) h.1, ihb (alivev_mono hv) h.2⟩
  case Prj ih | Ann ih _ => exact ih (alivev_mono hv) h

theorem affineLive_app : affineLive bk (App q f x) = true ↔
    affineLive bk f = true ∧ (q.live = true → affineLive bk x = true) := by
  cases hq : q.live <;> simp [affineLive, hq]

theorem affineLive_spine : affineLive bk (spine t as) = true ↔
    affineLive bk t = true ∧ ∀ a ∈ as, a.1.live = true → affineLive bk a.2 = true := by
  induction as generalizing t <;> simp [spine, affineLive_app, and_assoc, *]

theorem affineTree_leaf (h : node t = false) : affineTree bk t = affineLive bk t := by
  cases t <;> simp_all [node, takes, affineTree]; cases ‹Term› <;> simp_all [affineTree, takes, node]

theorem extractTree_leaf (h : node t = false) : extractTree g ps t = extractLive g true t := by
  cases t <;> simp_all [node, takes, extractTree]; cases ‹Term› <;> simp_all [extractTree, takes, node]

-- ============================================================================
-- Extracting edges from bookEdges and proving `Edge.holds` via `pat_below`!
-- ============================================================================

theorem bookEdgesFrom_mem {bk : Book} :
    ∀ (ds : List Def) (n : Nat) (d : Def) (k : String) (i : Nat),
      ds.findIdx? (·.k == k) = some i → ds.find? (·.k == k) = some d →
      ∀ e ∈ extractTree ⟨bk, n + i, [], [], []⟩ [] d.v, e ∈ bookEdgesFrom bk n ds := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ h; simp at h
  | cons x xs ih =>
    intro n d k i hi hd e he
    simp only [bookEdgesFrom, List.mem_append]
    by_cases hxk : (x.k == k) = true
    · simp only [List.findIdx?_cons, List.find?_cons, hxk, ↓reduceIte, Option.some.injEq] at hi hd
      subst hi hd
      exact .inl (by simpa using he)
    · have hxf : (x.k == k) = false := Bool.eq_false_iff.2 hxk
      simp only [List.findIdx?_cons, List.find?_cons, hxf, Bool.false_eq_true, ↓reduceIte,
        Option.map_eq_some_iff] at hi hd
      obtain ⟨j, hj, rfl⟩ := hi
      refine .inr (ih (n + 1) d k j hj hd e (by simpa [Nat.add_assoc, Nat.add_comm 1] using he))

theorem bookEdges_of_def {bk : Book} {k : String} {i : Nat} {d : Def}
    (hi : Book.index bk k = some i) (hd : Book.get bk k = some d) :
    ∀ e ∈ extractTree ⟨bk, i, [], [], []⟩ [] d.v, e ∈ bookEdges bk := by
  rw [index_find] at hi; rw [get_find] at hd
  exact fun e he => bookEdgesFrom_mem bk.defs 0 d k i hi hd e (by simpa using he)

-- SCT version of `AOK` and `Frame.ok` (identical to Termination.lean except using `TermLive`).
def SAOK (bk : Book) (as : List Arg) : Prop :=
  ∀ a ∈ as, Closed a.2 ∧ (a.1.live = true → Value bk a.2 ∧ TermLive bk a.2)

def SFrameOk (F : Frame) : Prop :=
  Book.index F.bk F.k = some F.i ∧ Book.get F.bk F.k = some F.d ∧ SAOK F.bk F.xs ∧
  F.cs.length ≤ size F.d.v ∧ CS F.xs F.cs ∧ Hits F.xs F.hs

-- Note: `pat_below` in `Termination.lean` only uses `F.ok` for `F.xs` values/closedness/hits,
-- NOT `Live` on `F.xs`! We prove a tiny bridge `pat_below_sct` (or check what `pat_below` uses:
-- only `ho.2.2.2.2.2` = `Hits`!). Wait: `pat_below` takes `ho : F.ok` ONLY for `ho.2.2.2.2.2`!
-- Even simpler: prove `sct_pat_below` cleanly by reusing `Below` directly, OR notice `F.ok`
-- only differs in `AOK` vs `SAOK`! Wait: let's check if we can extract `pat_below` cleanly!
theorem sct_pat_below {F : Frame} (hh : Hits F.xs F.hs) (ha : F.xs[c]? = some (qa, X))
    (hv : Value F.bk X) (p : Pat) :
    (∀ π x, F.tags ts σ x → Pat.cmp (F.g ts) c p π x ≠ .gt →
      Below F.bk σ X π x (if Pat.cmp (F.g ts) c p π x = .lt then 1 else 0)) ∧
    (∀ π x o, F.tags ts σ x →
      Pat.fields (F.g ts) c p π x = .ok o → Below F.bk σ X π x (if o = .lt then 1 else 0)) ∧
    (∀ bad ρ x, F.tags ts σ x →
      Pat.visit (F.g ts) c bad p ρ x = true → Below F.bk σ X ρ x 0) := by
  have A : ∀ {π}, Arg.at F.xs c π = Term.get π X := by simp [Arg.at, ha]
  have E {π x} (ht : F.tags ts σ x) (hx : (F.g ts).at c π x = true) : Below F.bk σ X π x 0 := by
    unfold Guard.at at hx; split at hx
    · rename_i v; have ⟨hc, h⟩ := ht v c π (by simpa using hx)
      have h := A ▸ h (by simp [uses])
      exact ⟨_, h, get_val h hv, hc, by simp [sub]⟩
    · rename_i k; exact ⟨_, A ▸ hh c π k (by simpa using hx), .lab, fun _ => rfl, by simp [sub]⟩
    · cases hx
  induction p with
  | hole =>
    refine ⟨fun π x ht hg => ?_, fun π x o ht h => ?_, fun _ _ _ _ h => by simp [Pat.visit] at h⟩ <;>
      simp only [Pat.cmp, Pat.fields] at * <;> by_cases (F.g ts).at c π x <;> simp_all [E ht, @eq_comm Ordering]
  | pair a b iha ihb =>
    refine (fun h => ⟨fun π x ht hg => ?_, h⟩) ⟨fun π x o ht h => ?_, fun bad ρ x ht h => ?_⟩
    · revert hg; unfold Pat.cmp; split
      · exact fun _ => h.1 _ _ _ ht ‹_›
      · simp only; split; exact fun _ => below_up (ihb.2.2 _ _ _ ht ‹_›); simp
    · unfold Pat.fields at h
      split at h
      · cases h; exact E ht ‹_›
      split at h
      · rename_i q x0 x1 e _; cases e
        generalize eo : (if q.live then _ else _) = o0 at h
        simp only at h; split at h
        · cases h
        rename_i g
        simp only [Except.map] at h; split at h <;> cases h
        rename_i hf
        refine below_le (below_tup (k0 := if o0 = .lt then 1 else 0) ?_ (ihb.2.1 _ _ _ (tags_mono ht) hf)) ?_
        · split at eo
          · subst eo; exact .inl (iha.1 _ _ (tags_mono ht) g)
          rename_i hl; split at eo <;> subst eo
          · rename_i hx; refine .inr ⟨by simpa using hl, ?_, rfl⟩
            unfold Guard.at at hx; split at hx
            · simpa [sub] using (ht _ _ _ (by simpa using hx)).1
            · exact fun _ => rfl
            · cases hx
          · exact absurd rfl g
        revert g; cases o0 <;> rename_i o2 <;> cases o2 <;> simp [Ordering.then]
      · cases h
    · simp only [Pat.visit, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
      rcases h with ⟨-, h⟩ | h
      · exact below_le (below_up (iha.1 _ _ ht h)) (by omega)
      · exact below_le (below_up (ihb.2.2 _ _ _ ht h)) (by omega)

-- Core SCT bridge lemma: at any live call site `(Ref k, ys)` whose extracted edge is in `bookEdges F.bk`,
-- the child call label is STRICTLY BELOW `F.L` under `LabelLt (normBase F.bk)`!
theorem sct_call_lt {F : Frame} (ho : SFrameOk F) (ht : F.tags ts σ t)
    (he_sub : ∀ e ∈ callEdge (F.g ts) t, e ∈ bookEdges F.bk)
    (hk_in : affineLive F.bk t = true) (eu : Term.unspine t [] = (Ref k, ys)) :
    LabelLt (normBase F.bk) (Term.label F.bk k (ys.map (fun a => (a.1, sub σ a.2)) ++ es)) F.L := by
  -- Since `affineLive F.bk t = true` and `unspine t [] = (Ref k, ys)`, `Book.index F.bk k = some j` and `Book.get = some dj`.
  have href : (Book.index F.bk k).isSome = true := by
    clear he_sub ht
    induction t generalizing ys with
    | Ref k' => simp [unspine] at eu; cases eu.1; simpa [affineLive] using hk_in
    | App q f x ih _ =>
      rw [unspine, unspine_app] at eu; simp only [Prod.mk.injEq] at eu
      have hf : affineLive F.bk f = true := (affineLive_app.1 hk_in).1
      exact ih hf (Prod.ext eu.1 rfl)
    | _ => simp [unspine] at eu
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 href
  have hget_isSome : (Book.get F.bk k).isSome = true := by
    simpa [Book.index, Book.get] using congrArg Option.isSome hj
  obtain ⟨dj, hdj⟩ := Option.isSome_iff_exists.1 hget_isSome
  -- Let `e0` be the exact normalized edge emitted by `callEdge (F.g ts) t`.
  let e0 := Edge.norm ⟨F.i, j, callArcs (F.g ts) (termSize dj.v) ys⟩
  have he0_call : e0 ∈ callEdge (F.g ts) t := by
    simp [callEdge, eu, hj, hdj, e0]
  have he0_mem : e0.norm ∈ normBase F.bk := mem_normBase (he_sub e0 he0_call)
  -- Show `Edge.holds e0` on the padded size lists of `F.L` and the child call!
  have hholds_raw : Edge.holds ⟨F.i, j, callArcs (F.g ts) (termSize dj.v) ys⟩
      (Pad (size F.d.v) ((F.xs ++ F.zs).map (Arg.size F.bk)))
      (Pad (size dj.v) ((ys.map (fun a => (a.1, sub σ a.2)) ++ es).map (Arg.size F.bk))) := by
    intro arc harc
    simp only [callArcs, List.mem_flatMap, List.mem_range] at harc
    obtain ⟨a, ha_lt, harc⟩ := harc
    split at harc
    · rename_i hcol
      simp only [beq_iff_eq] at hcol
      simp only [List.mem_filterMap] at harc
      obtain ⟨⟨⟨q, y⟩, b⟩, hzip, harc⟩ := harc
      split at harc
      · rename_i hqb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hqb
        obtain ⟨hq, hb_lt⟩ := hqb
        have hb_lt' : b < size dj.v := termSize_eq dj.v ▸ hb_lt
        have hcs_eq := ho.2.2.2.2.1
        have hxa_ex : ∃ qa X, F.xs[a]? = some (qa, X) ∧ qa.live = true := by
          rw [hcs_eq] at hcol
          simp only [List.getElem?_take, ha_lt, ↓reduceIte, List.getElem?_map] at hcol
          cases e : F.xs[a]? with
          | none => simp [e] at hcol
          | some p => simp [e] at hcol; exact ⟨p.1, p.2, by simp, hcol⟩
        obtain ⟨qa, X, hxa, hqa⟩ := hxa_ex
        have ⟨hcX, hvX⟩ := ho.2.2.1 _ (List.mem_of_getElem? hxa)
        have hyb : ys[b]? = some (q, y) := by
          have ⟨_, hbl, hget⟩ := List.mem_zipIdx hzip
          simp only [Nat.zero_add, Nat.sub_zero] at hbl hget
          rw [List.getElem?_eq_getElem hbl, ← hget]
        have ht_y : F.tags ts σ y := tags_mono ht fun v nv => by
          have := uses_unspine (t := t) (v := v) (a := (q, y)) (by rw [eu]; exact List.mem_of_getElem? hyb) hq
          simp only at this; omega
        have hbelow := (sct_pat_below ho.2.2.2.2.2 hxa (hvX hqa).1 ((F.g ts).pat a)).1 [] y ht_y
        have ha_pad : (Pad (size F.d.v) ((F.xs ++ F.zs).map (Arg.size F.bk)))[a]? = some (some (size X)) := by
          rw [pad_getElem? (size F.d.v) _ a (by have := ho.2.2.2.1; omega)]
          have hal : a < F.xs.length := (List.getElem?_eq_some_iff.1 hxa).1
          rw [List.getElem?_map, List.getElem?_append_left hal, hxa]
          simp [Arg.size, hqa, (hvX hqa).1, hcX]
        have hbl : b < ys.length := (List.getElem?_eq_some_iff.1 hyb).1
        cases hcmp : Pat.cmp (F.g ts) a ((F.g ts).pat a) [] y with
        | gt => simp [hcmp] at harc
        | eq =>
          simp only [hcmp, Option.some.injEq] at harc; subst harc
          have hb := hbelow (by simp [hcmp])
          simp only [hcmp, Below, Term.get, Option.some.injEq, exists_eq_left'] at hb
          obtain ⟨hvy, hcy, hsz⟩ := hb
          have hb_pad : (Pad (size dj.v) ((ys.map (fun a => (a.1, sub σ a.2)) ++ es).map (Arg.size F.bk)))[b]? =
              some (some (size (sub σ y))) := by
            rw [pad_getElem? (size dj.v) _ b hb_lt']
            rw [List.getElem?_map, List.getElem?_append_left (by simp [hbl]), List.getElem?_map, hyb]
            simp [Arg.size, hq, hvy, hcy]
          exact ⟨size X, size (sub σ y), ha_pad, hb_pad, (fun h => by cases h), (fun _ => by simp at hsz; omega)⟩
        | lt =>
          simp only [hcmp, Option.some.injEq] at harc; subst harc
          have hb := hbelow (by simp [hcmp])
          simp only [hcmp, Below, Term.get, Option.some.injEq, exists_eq_left'] at hb
          obtain ⟨hvy, hcy, hsz⟩ := hb
          have hb_pad : (Pad (size dj.v) ((ys.map (fun a => (a.1, sub σ a.2)) ++ es).map (Arg.size F.bk)))[b]? =
              some (some (size (sub σ y))) := by
            rw [pad_getElem? (size dj.v) _ b hb_lt']
            rw [List.getElem?_map, List.getElem?_append_left (by simp [hbl]), List.getElem?_map, hyb]
            simp [Arg.size, hq, hvy, hcy]
          exact ⟨size X, size (sub σ y), ha_pad, hb_pad, (fun _ => by simp at hsz; omega), (fun h => by cases h)⟩
      · cases harc
    · cases harc
  -- Assemble `LabelLt (normBase F.bk)`!
  simp only [LabelLt, toSctLabel, Frame.L, label, hj, hdj, ho.1, ho.2.1,
    Option.getD_some, Option.map_some, SctLabel.lt, SctLt]
  refine .inr ⟨e0.norm, he0_mem, rfl, rfl, edge_holds_norm (edge_holds_norm hholds_raw)⟩

-- ============================================================================
-- SCT Substitution Lemma (`sct_gsl`), Tree Walk (`sct_tp`), and `sct_ev`
-- ============================================================================

def SGood (edges : List Edge) (L : Label) (P : Prop) (A B C : List Label) : Prop :=
  ∃ O, DMle (LabelLt edges) A (O ++ B) ∧ DMle (LabelLt edges) O C ∧ (P → ∀ l ∈ O, LabelLt edges l L)

theorem sgood_nil : SGood edges L P [] B [] := ⟨[], le_nil, le_rfl, by simp⟩

theorem sgood_app (h1 : SGood edges L P A1 B1 C1) (h2 : SGood edges L P A2 B2 C2) :
    SGood edges L P (A1 ++ A2) (B1 ++ B2) (C1 ++ C2) :=
  let ⟨O1, a1, b1, c1⟩ := h1; let ⟨O2, a2, b2, c2⟩ := h2
  ⟨O1 ++ O2, once2 a1 a2 le_rfl, le_app b1 b2,
    fun p l hl => (List.mem_append.1 hl).elim (c1 p l) (c2 p l)⟩

theorem sgood_cons {L : Label} (hL : 0 < L.1) (h : SGood edges L P A B C) :
    SGood edges L P ((0, []) :: A) B ((0, []) :: C) :=
  sgood_app (B1 := []) ⟨[(0, [])], by simpa using le_rfl, le_rfl, fun _ =>
    List.forall_mem_singleton.2 (by cases L with | mk n xs => cases n; omega; trivial)⟩ h

theorem sgood_mono (h : SGood edges L P A B C) (hp : P' → P) : SGood edges L P' A B C :=
  let ⟨O, a, b, c⟩ := h; ⟨O, a, b, fun p => c (hp p)⟩

theorem sgood_if {q : Quan} (h : q.live = true → SGood edges L P A B C) :
    SGood edges L P (if q.live then A else []) (if q.live then B else []) (if q.live then C else []) := by
  cases hq : q.live <;> simp [sgood_nil, h, hq]

def SFrameHC (F : Frame) (σ : Subst) (t : Term) (es : List Arg) : Prop :=
  ∀ k ys, Term.unspine t [] = (Ref k, ys) →
    LabelLt (normBase F.bk) (Term.label F.bk k (ys.map (fun a => (a.1, sub σ a.2)) ++ es)) F.L

theorem extractLive_sub_app_f : ∀ e ∈ extractLive g false f, e ∈ extractLive g top (App q f x) := by
  intro e he; simp [extractLive, he]

theorem extractLive_sub_app_x (hq : q.live = true) :
    ∀ e ∈ extractLive g true x, e ∈ extractLive g top (App q f x) := by
  intro e he; simp [extractLive, hq, he]

theorem sct_hcl {F : Frame} (ho : SFrameOk F) (hl : affineLive F.bk t = true) (ht : F.tags ts σ t)
    (he : ∀ e ∈ extractLive (F.g ts) true t, e ∈ bookEdges F.bk) :
    SFrameHC F σ t es := by
  intro k ys eu
  have hce : ∀ e ∈ callEdge (F.g ts) t, e ∈ bookEdges F.bk := by
    intro e hm; apply he
    cases t <;> simp_all [unspine, extractLive]
  exact sct_call_lt ho ht hce hl eu

theorem extractLive_false_sub (g : Guard) (t : Term) :
    ∀ e ∈ extractLive g false t, e ∈ extractLive g true t := by
  cases t <;> intro e he <;> simp_all [extractLive]

theorem sgood_ch {F : Frame}
    (ih : SGood (normBase F.bk) F.L
      (SFrameOk F ∧ affineLive F.bk c = true ∧ F.tags ts σ c ∧
       (∀ e ∈ extractLive (F.g ts) false c, e ∈ bookEdges F.bk) ∧ SFrameHC F σ c []) A B C)
    (hu : ∀ v, uses c v ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses])
    (hl : affineLive F.bk t = true → affineLive F.bk c = true := by intro l; simp_all [affineLive])
    (he : ∀ e ∈ extractLive (F.g ts) true c, e ∈ extractLive (F.g ts) false t := by intro e h; simp_all [extractLive]) :
    SGood (normBase F.bk) F.L
      (SFrameOk F ∧ affineLive F.bk t = true ∧ F.tags ts σ t ∧
       (∀ e ∈ extractLive (F.g ts) false t, e ∈ bookEdges F.bk) ∧ SFrameHC F σ t es) A B C := by
  refine sgood_mono ih fun ⟨o, l, tg, hex, _⟩ => ?_
  have lc := hl l; have tgc := tags_mono tg hu
  have hec : ∀ e ∈ extractLive (F.g ts) true c, e ∈ bookEdges F.bk := fun e h => hex e (he e h)
  have hecf : ∀ e ∈ extractLive (F.g ts) false c, e ∈ bookEdges F.bk := fun e h => hec e (extractLive_false_sub _ _ e h)
  exact ⟨o, lc, tgc, hecf, sct_hcl o lc tgc hec⟩

theorem sct_gsl (F : Frame) (t : Term) : ∀ {ts : List Tag} {σ : Subst} {es es₀ : List Arg},
    VM σ → ArgsRef F.bk es es₀ →
    SGood (normBase F.bk) F.L
      (SFrameOk F ∧ affineLive F.bk t = true ∧ F.tags ts σ t ∧
       (∀ e ∈ extractLive (F.g ts) false t, e ∈ bookEdges F.bk) ∧ SFrameHC F σ t es)
      (Lhs F.bk σ t es) (bud (fun v => labels F.bk true (σ v)) t) (Lhs F.bk Var t es₀) := by
  have hL : 0 < F.L.1 := Nat.succ_pos _
  induction t <;> intro ts σ es es₀ hv hE
  case Var => exact ⟨[], le_le (le_app sct_hd_ext le_rfl) (.inl (by simp [sub, bud, labels_top])), le_nil, by simp⟩
  case App q f x ihf ihx =>
    have e (σ es) : Lhs F.bk σ (App q f x) es =
        Lhs F.bk σ f ((q, sub σ x) :: es) ++ (if q.live then Lhs F.bk σ x [] else []) := by
      simp [Lhs, sub, unspine, labels, labels_top]
    rw [e, e, sub_var]
    refine sgood_app (sgood_mono (ihf (ts := ts) hv (.cons size_ref hE)) ?_)
      (sgood_if fun hq => sgood_ch (ihx hv .nil) (he := extractLive_sub_app_x hq))
    rintro ⟨o, l, tg, hex, hc⟩
    alv at l
    refine ⟨o, l.1, tags_mono tg, fun e he => hex e (extractLive_sub_app_f e he), fun k ys e' => ?_⟩
    simpa using hc k (ys ++ [(q, x)]) (by show unspine f [(q, x)] = _; rw [unspine_app, e'])
  all_goals try simp only [Lhs, sub, unspine, Term.hd, labels, List.nil_append] <;> simp only [lhs_nil]
  case Ref k =>
    exact ⟨_, le_sub, sct_label_le hE, fun ⟨_, _, _, _, h⟩ => List.forall_mem_singleton.2 (by simpa using h k [] rfl)⟩
  case Lam q f ih =>
    rw [up_var]
    have ⟨V, E⟩ : VM (Subst.up σ) ∧
        (fun v => labels F.bk true (Subst.up σ v)) = Bud.up (fun v => labels F.bk true (σ v)) := by
      refine ⟨?_, funext ?_⟩ <;> rintro (_ | v) <;> first | exact .inl ⟨0, rfl⟩ | rfl |
        rcases hv v with ⟨w, e⟩ | hc <;> simp [Subst.up, ren, labels, Bud.up, closed_ren, *]
    have := E ▸ ih (ts := none :: ts) (es := []) (es₀ := []) V .nil
    refine sgood_cons hL (sgood_mono this ?_)
    rintro ⟨o, l, tg, hex, _⟩
    alv at l
    have he_body : ∀ e ∈ extractLive (F.g (none :: ts)) true f, e ∈ bookEdges F.bk :=
      fun e h => hex e (by simpa [extractLive, Guard.bind] using h)
    exact ⟨o, l.2, tags_up tg, fun e h => he_body e (extractLive_false_sub _ _ e h), sct_hcl o l.2 (tags_up tg) he_body⟩
  case Let q v f ihv ih =>
    rw [up_var]
    have ⟨V, E⟩ : VM (Subst.up σ) ∧
        (fun v => labels F.bk true (Subst.up σ v)) = Bud.up (fun v => labels F.bk true (σ v)) := by
      refine ⟨?_, funext ?_⟩ <;> rintro (_ | v) <;> first | exact .inl ⟨0, rfl⟩ | rfl |
        rcases hv v with ⟨w, e⟩ | hc <;> simp [Subst.up, ren, labels, Bud.up, closed_ren, *]
    have := E ▸ ih (ts := none :: ts) (es := []) (es₀ := []) V .nil
    refine sgood_cons hL (sgood_app (sgood_if fun hq => sgood_ch (ihv hv .nil)
      (he := fun e h => by simp [extractLive, hq, h])) (sgood_mono this ?_))
    rintro ⟨o, l, tg, hex, _⟩
    alv at l
    have he_body : ∀ e ∈ extractLive (F.g (none :: ts)) true f, e ∈ bookEdges F.bk :=
      fun e h => hex e (by simp [extractLive, Guard.bind, h])
    exact ⟨o, l.2, tags_up tg, fun e h => he_body e (extractLive_false_sub _ _ e h), sct_hcl o l.2 (tags_up tg) he_body⟩
  case Tup iha ihb =>
    exact sgood_app (sgood_if fun hq => sgood_ch (iha hv .nil) (he := fun e h => by simp [extractLive, hq, h]))
      (sgood_ch (ihb hv .nil) (he := fun e h => by simp [extractLive, h]))
  case Mat iha ihb | Rwt iha _ ihb | Min iha ihb =>
    exact sgood_cons hL (sgood_app (sgood_ch (iha hv .nil)) (sgood_ch (ihb hv .nil)))
  case Prj ih | Ann ih _ => exact sgood_cons hL (sgood_ch (ih hv .nil))
  all_goals exact sgood_nil

-- Walk invariant for SCT.
def SEOK (bk : Book) (e : List Term) (t : Term) : Prop :=
  ∀ v, v < e.length → Closed (Env.sub e v) ∧
    (uses t v ≠ 0 → Value bk (Env.sub e v) ∧ TermLive bk (Env.sub e v))

theorem seok_mono (h : SEOK bk e t) (hu : ∀ v, uses t' v ≠ 0 → uses t v ≠ 0 := by intro v n; simp_all [uses]) :
    SEOK bk e t' :=
  fun v l => (h v l).imp_right (· ∘ hu v)

def SWInv (bk : Book) (k : String) (i : Nat) (d : Def) (xs : List Arg) (t : Term) (e : List Term)
    (as : List Arg) (ts : List Tag) (cs : List Bool) (hs : List ((Nat × List Bool) × String))
    (ps : List Tag) : Prop :=
  affineTree bk t = true ∧
  (∀ edge ∈ extractTree ⟨bk, i, cs, ts, hs⟩ ps t, edge ∈ bookEdges bk) ∧
  ren (Ren.lift e.length) t = t ∧ SEOK bk e t ∧
  Frame.tags ⟨bk, k, i, d, xs, [], cs, hs⟩ ts (Env.sub e) t ∧
  (∃ pend, as = pend ++ xs.drop cs.length ∧ PR xs ps pend) ∧
  cs.length + size t ≤ size d.v ∧ CS xs cs ∧ SAOK bk as ∧
  DMle (LabelLt (normBase bk)) (bud (fun v => labels bk true (Env.sub e v)) t ++ Args.labels bk as)
    (Args.labels bk xs) ∧ Hits xs hs

theorem sct_tp (hk : Book.index bk k = some i) (hd : Book.get bk k = some d) (hx : SAOK bk xs)
    (w : Walk bk t e as o) : ∀ {ts cs ls ps r}, o = some r → SWInv bk k i d xs t e as ts cs ls ps →
    TermLive bk r ∧ ∀ zs, DM (LabelLt (normBase bk)) (labels bk true (spine r zs))
      (label bk k (xs ++ zs) :: (Args.labels bk xs ++ Args.labels bk zs)) := by
  induction w <;> rintro ts cs ls ps r0 ⟨⟩ ⟨ht, hex, hr, hE, htg, ⟨pend, hpe, hp⟩, hsz, hcs, ha, hbud, hh⟩
  all_goals (try simp [size, ren] at hsz hr); try
    obtain ⟨pt, cs', ps', pend', hn, hpe', hp', hx', hcs', hlen⟩ :=
      next_ok (by first | assumption | exact .symm (by assumption)) hpe hp hcs
    simp only [affineTree, extractTree] at ht hex; rw [hn] at hex; try simp only [Bool.and_eq_true] at ht
  case lam f e xs' q pl dx w ih =>
    have lq : uses f 0 ≠ 0 → q.live = true := (pl ▸ allows_live ht.1 ·)
    refine ih (cs := cs') rfl ⟨ht.2, hex, hr,
      fun | 0, _ => (ha _ (.head _)).imp_right (· ∘ lq) | v + 1, hv => hE v (by simpa using hv),
      fun | 0 => fun c o e' => ⟨(ha _ (.head _)).1, hx' c o (Option.some.inj e') ∘ lq⟩ | v + 1 => htg v,
      ⟨pend', hpe', hp'⟩, by omega, hcs', (ha · <| .tail _ ·),
      le_le (le_app (le_le (bud_once_gen (i := 0) f fun h => data_labels (dx (allows_two ht.1 h)))
        (le_app (.inl (.of_eq (congrArg (bud · f) (funext fun v => by cases v <;> rfl))))
          (by split; exact le_nil; simp [lq ‹_›]; exact le_rfl))) le_rfl)
        (List.append_assoc .. ▸ hbud), hh⟩
  case prj r q a b xs' hq w ih =>
    obtain ⟨ct, ⟨va, vb⟩, lt⟩ := (ha _ (.head _)).imp_right fun h => (h hq).imp_left value_tup
    have ⟨ca, cb⟩ : Closed a ∧ Closed b := by cl ct
    have fl := fld_live (r := r) hq
    alv at lt
    refine ih (cs := cs') rfl ⟨ht, hex, hr, hE, htg,
      ⟨(Quan.fld r q, a) :: (q, b) :: pend', by simp [hpe'], .cons (fun c o e l => ?_) (.cons (fun c o e _ => ?_) hp')⟩,
      by omega, hcs', fun
        | _, .head _ => ⟨ca, fun l => ⟨va (fl ▸ l), lt.1 (fl ▸ l)⟩⟩
        | _, .tail _ (.head _) => ⟨cb, fun _ => ⟨vb, lt.2⟩⟩
        | _, .tail _ (.tail _ hy) => ha _ (.tail _ hy),
      by simpa [Args.labels, fl, hq, labels, List.append_assoc, bud] using hbud, hh⟩
    all_goals
      simp at e; obtain ⟨_, _, rfl, rfl, rfl⟩ := e; have := at_cons (hx' _ _ rfl hq)
      first | exact this.1 | exact this.2 (fl ▸ l)
  case hit hq w ih =>
    refine ih (cs := cs') rfl ⟨ht.1, fun e hm => hex e (List.mem_append_left _ hm), hr.1, seok_mono hE, tags_mono htg,
      ⟨pend', hpe', hp'⟩, by omega, hcs', (ha · <| .tail _ ·), le_le (le_app le_sub le_rfl)
      (by simpa [Args.labels, labels, bud] using hbud), fun c π k hm => by
        simp at hm; rcases hm with ⟨_, _, e, ⟨rfl, rfl⟩, rfl⟩ | hm <;> solve_by_elim⟩
  case miss q xs' h hq hj w ih =>
    refine ih (cs := cs') rfl ⟨ht.2, fun e hm => hex e (List.mem_append_right _ hm), hr.2, seok_mono hE, tags_mono htg,
      ⟨(q, _) :: pend', by simp [hpe'], .cons (fun c o e _ => hx' c o e hq) hp'⟩,
      by omega, hcs', ha, le_le (le_app le_sub' le_rfl) hbud, hh⟩
  case app q f v e xs' hn w ih =>
    simp only [affineTree, extractTree, hn] at ht hex
    have huv : q.live = true → uses (App q f (Var v)) v ≠ 0 := by simp +contextual [uses]
    exact ih rfl ⟨ht, hex, hr.1, seok_mono hE, tags_mono htg,
      ⟨(q, _) :: pend, by simp [hpe], .cons (fun c o e l => (htg v c o (Option.join_eq_some_iff.1 e)).2 (huv l)) hp⟩,
      by omega, hcs, fun | _, .head _ => (hE v (lift_fix hr.2)).imp_right (· ∘ huv) | _, .tail _ hy => ha _ hy,
      List.append_assoc .. ▸ hbud, hh⟩
  case done t e xs' hn =>
    rw [affineTree_leaf hn] at ht
    rw [extractTree_leaf hn] at hex
    have hV : ALiveV bk (Env.sub e) t := fun v => if hv : v < e.length then
      .inr ((hE v hv).imp_right fun h n => (h n).2)
      else .inl ⟨_, env_var (by omega)⟩
    refine ⟨affineLive_spine.2 ⟨affineLive_sub t hV ht, fun a h l => ((ha a h).2 l).2⟩, fun zs => ?_⟩
    let F : Frame := ⟨bk, k, i, d, xs, zs, cs, ls⟩
    have hF : SFrameOk F := ⟨hk, hd, hx, Nat.le_of_add_right_le hsz, hcs, hh⟩
    obtain ⟨O, h1, _, h3⟩ := sct_gsl F t (es := xs' ++ zs) (fun v => (hV v).imp_right And.left) refL_refl
    rw [← spine_append, labels_spine, args_append]
    have hexf : ∀ edge ∈ extractLive (F.g ts) false t, edge ∈ bookEdges bk :=
      fun edge hm => hex edge (extractLive_false_sub _ _ edge hm)
    exact le_dm (le_le (le_app h1 le_rfl) (by simp only [List.append_assoc]; exact le_rfl))
      (dm_repl (le_app hbud le_rfl) (h3 ⟨hF, ht, htg, hexf, sct_hcl hF ht htg hex⟩))

theorem sct_inst_ok {p q : Quan} (ha : Quan.allows p (uses f 0) = true) (pq : p.live = q.live)
    (hf : affineLive bk f = true) (hx : Closed x)
    (hl : q.live = true → TermLive bk x) (hd : p = Q2 → Data x) :
    TermLive bk (inst f x) ∧ DMle (LabelLt (normBase bk)) (labels bk true (inst f x))
      (labels bk true f ++ (if q.live then labels bk true x else [])) := by
  refine ⟨affineLive_sub f (fun
    | 0 => .inr ⟨hx, fun n => hl (pq ▸ allows_live ha n)⟩
    | v + 1 => .inl ⟨v, rfl⟩) hf, ?_⟩
  obtain ⟨_, h1, h2, _⟩ := sct_gsl ⟨bk, "", 0, default, [], [], [], []⟩ f (ts := []) (es₀ := [])
    (σ := Subst.one x) (fun | 0 => .inr hx | v + 1 => .inl ⟨v, rfl⟩) .nil
  rw [← lhs_nil] at h1 h2; rw [sub_var] at h2
  refine le_le h1 (le_app h2 (le_le (bud_once_gen (i := 0) f fun h => data_labels (hd (allows_two ha h))) ?_))
  rw [bud_nil f fun v => by cases v <;> rfl, List.nil_append]
  split; exact le_nil; simp [← pq, allows_live ha ‹_›]; exact le_rfl

theorem sct_dm_spine {edges : List Edge} (h : DM (LabelLt edges) (labels bk true u) (labels bk true t))
    (ht : ∀ zs, Term.hd bk (unspine t zs) = [] := by exact fun _ => rfl) (zs : List Arg) :
    DM (LabelLt edges) (labels bk true (spine u zs)) (labels bk true (spine t zs)) := by
  rw [labels_top t, ht] at h
  exact le_dm (sct_labels_ext u zs) (by rw [labels_spine, ht]; exact dm_app h)

theorem termLive_app : TermLive bk (App q f x) ↔ TermLive bk f ∧ (q.live = true → TermLive bk x) :=
  affineLive_app

theorem sct_ev (hb : BookLive bk) (h : Eval bk t u) : ren Nat.succ t = t → TermLive bk t →
    TermLive bk u ∧ ∀ zs, DM (LabelLt (normBase bk)) (labels bk true (spine u zs)) (labels bk true (spine t zs)) := by
  induction h <;> intro hc hl <;> (try exact ⟨hl, sct_dm_spine (dm_cons le_rfl)⟩) <;>
    (try (have ⟨lf, lx⟩ := termLive_app.1 hl; clear hl)) <;> (try alv at hl) <;> (try alv at lf) <;> try simp [ren] at hc
  case app_f ih =>
    have ⟨l, dd⟩ := ih hc.1 lf
    exact ⟨termLive_app.2 ⟨l, lx⟩, fun zs => dd ((_, _) :: zs)⟩
  case app_x f x x' q vf hq hx ih =>
    have ⟨l, dd⟩ := ih hc.2 (lx hq)
    refine ⟨termLive_app.2 ⟨lf, fun _ => l⟩, fun zs => ?_⟩
    erw [labels_spine f ((q, x') :: zs), labels_spine f ((q, x) :: zs)]
    simp only [unspine_app (xs := _ :: zs), Args.labels, hq]
    exact dm_mono (le_app (sct_hd_le (by
      simp only [ArgsRef, List.map_append, List.map_cons, Arg.size, hq,
        show ¬(Value bk x ∧ Closed x) from fun h => eval_value hx h.1]
      exact refL_mid optRef_none)) le_rfl) (dm_app (dd []))
  case beta =>
    have ⟨li, di⟩ := sct_inst_ok lf.1 ‹_› lf.2 (ren_closed hc.2) lx ‹_›
    exact ⟨li, sct_dm_spine (dm_cons di)⟩
  case split r a b q h hq vt =>
    have lt := lx hq; have fl := fld_live (r := r) hq; alv at lt
    exact ⟨termLive_app.2 ⟨termLive_app.2 ⟨lf, fun l => lt.1 (fl ▸ l)⟩,
      fun _ => lt.2⟩, sct_dm_spine (dm_cons (le_le (sct_labels_ext _ [(_, _), (_, _)])
        (.inl (.of_eq (by simp [Args.labels, fl, hq, labels])))))⟩
  case hit => exact ⟨lf.1, sct_dm_spine (dm_cons (le_le le_sub le_sub))⟩
  case miss =>
    exact ⟨termLive_app.2 ⟨lf.2, fun _ => rfl⟩, sct_dm_spine (dm_cons (le_le (sct_labels_ext _ [(_, _)])
      (le_app le_sub' (.inl (.of_eq (List.append_nil _))))))⟩
  case call k d xs t hd hv w =>
    obtain ⟨i, hk⟩ := index_of_get hd
    have hx : SAOK bk xs := fun a h =>
      ⟨(closed_spine.1 (ren_closed hc)).2 a h, fun l => ⟨values_mem hv h l, (affineLive_spine.1 hl).2 a h l⟩⟩
    have ⟨l, dd⟩ := sct_tp hk hd hx w rfl ⟨hb.2.1 k i d hk hd, bookEdges_of_def hk hd,
      closed_ren (hb.1 k d hd), nofun, nofun, ⟨[], rfl, .nil⟩, by simp,
      rfl, hx, by rw [bud_nil]; exact le_rfl; exact fun _ => rfl, nofun⟩
    refine ⟨l, fun zs => ?_⟩
    rw [← spine_append, labels_spine (Ref k), args_append]
    simpa [unspine, Term.hd, labels] using dd zs
  case lett hq _ ih | tup_a hq _ ih | tup_b ih | min_b ih | rwt ih | min_a ih =>
    have ⟨l, dd⟩ := ih (by simp_all) (by simp_all [TermLive])
    refine ⟨by alv; simp_all [TermLive], sct_dm_spine ?_⟩
    (try simp only [labels, hq]); first | exact dm_app (dd []) | exact dm_left (dd []) |
      exact dm_left (P := [(0, [])]) (dm_app (dd [])) | exact dm_app (dm_left (P := [(0, [])]) (dd []))
  case unlet =>
    have ⟨li, di⟩ := sct_inst_ok hl.1.1 rfl hl.2 (ren_closed hc.1) hl.1.2 ‹_›
    exact ⟨li, sct_dm_spine (dm_cons (le_le di (.inl List.perm_append_comm)))⟩
  case meet hi hj =>
    simp [QS] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      exact ⟨rfl, sct_dm_spine (dm_cons (.inl (.of_eq rfl)))⟩

theorem sct_halts : ∀ bk t, BookLive bk → Closed t → TermLive bk t →
    Acc (fun u t => Eval bk t u) t := by
  intro bk t hb hc hl
  induction (InvImage.wf (labels bk true) (dm_wf (labelLt_wf hb.2.2))).apply t; rename_i ih
  exact ⟨_, fun u h => let ⟨l, d⟩ := sct_ev hb h (closed_ren hc) hl; ih u (d []) (pars_closed (eval_pars hb.1 h) hc) l⟩

-- ============================================================================
-- Progress for `affineTree` (identical to `Progress.lean`, without LexGuard!)
-- ============================================================================

theorem sct_walk_go (wt : Book.WellTyped bk) (t : Term) : ∀ e xs {T}, affineTree bk t = true →
    EnvOk bk e t → Values bk xs → Typed bk [] (spine (sub (Env.sub e) t) xs) T →
    ∃ o, Walk bk t e xs o := by
  have S := fun {t u T} => sr bk [] t u T wt
  have M {e s t} (hu : EnvOk bk e t) (le : ∀ i, uses s i ≤ uses t i := by simp [uses]) : EnvOk bk e s :=
    fun i => (hu i).imp_right (Or.imp_left fun h => by have := le i; omega)
  induction t <;> intro e xs T ht hu vs hty
  case App q f y ihf ihy =>
    cases y
    case Var v =>
      cases hn : takes (unspine f []).1; exact ⟨_, .done hn⟩
      simp only [affineTree, node, hn] at ht
      refine (ihf _ _ ht (M hu) (.cons (fun l => ?_) vs) hty).imp fun _ => .app hn
      rcases hu v with h | h | ⟨_, h⟩; exact h; simp [uses, l] at h
      have ⟨_, _, _, hx⟩ := spine_arg hty; exact (no_var hx rfl h).elim
    all_goals exact ⟨_, .done rfl⟩
  all_goals first | exact ⟨_, .done rfl⟩ | (cases vs; exact ⟨_, .need rfl⟩)
  case Lam.cons p f ih x xs q vx vs =>
    have ⟨pl, dx⟩ : Fire q x (Lam p _) := arg_fire wt hty vx
    simp only [affineTree, Bool.and_eq_true] at ht
    refine (ih (x :: e) xs ht.2 (fun | 0 => ?_ | i + 1 => hu i) vs
      (env_inst ▸ S hty (par_spine (a := App ..) (.beta par_refl par_refl)))).imp
      fun _ => .lam pl dx
    cases p <;> first | exact .inl (vx (pl ▸ rfl)) | exact .inr (.inl (beq_iff_eq.1 ht.1))
  case Prj.cons h ih x xs q vx vs =>
    obtain ⟨l, r, _, _, rfl⟩ : Fire q x (Prj _) := arg_fire wt hty vx
    have ⟨va, vb⟩ := value_tup (vx l)
    exact (ih _ _ ht hu
      (.cons (fun l' => va (by cases r <;> trivial)) (.cons (fun _ => vb) vs))
      (S hty (par_spine (a := App ..) (.split par_refl par_refl par_refl)))).imp fun _ => .prj l
  case Mat.cons k h m ihh ihm x xs q vx vs =>
    obtain ⟨l, j, rfl⟩ : Fire q x (Mat _ _ _) := arg_fire wt hty vx
    simp only [affineTree, Bool.and_eq_true] at ht
    by_cases ej : j = k; subst ej
    exact (ihh _ _ ht.1 (M hu) vs (S hty (par_spine (a := App ..) (.hit par_refl)))).imp fun _ => .hit l
    exact (ihm _ _ ht.2 (M hu)
      (.cons (fun _ => .lab) vs) (S hty (par_spine (a := App ..) (.miss ej par_refl)))).imp fun _ => .miss l ej
  case Efq.cons => exact (arg_fire (t := Efq) wt hty ‹_›).elim

theorem sct_call_ok (wt : Book.WellTyped bk) (lv : BookLive bk) (hk : Book.get bk k = some d)
    (vs : Values bk xs) (h : Typed bk [] (spine (Ref k) xs) T) :
    Value bk (spine (Ref k) xs) ∨ ∃ u, Eval bk (spine (Ref k) xs) u := by
  have ⟨i, hi⟩ := index_of_get hk
  obtain ⟨_ | _, w⟩ := sct_walk_go wt _ _ _ (lv.2.1 k i d hi hk) (fun i => .inr (.inr ⟨i, rfl⟩)) vs
    (by rw [env_nil]; exact sr _ _ _ _ _ wt h (par_spine (.delta hk (wt _ _ hk).2.2)))
  exact .inl (.call hk vs w); exact .inr ⟨_, .call hk vs w⟩

theorem sct_progress : ∀ bk t T, Book.WellTyped bk → BookLive bk → Typed bk [] t T →
    Value bk t ∨ ∃ u, Eval bk t u := by
  intro bk t T wt lv h
  generalize eΓ : ([] : List Term) = Γ at h
  induction h <;> subst eΓ
  case ref hk => exact sct_call_ok (xs := []) wt lv hk .nil (.ref (σ := Var) hk)
  case ann => exact .inr ⟨_, .ann⟩
  case lett hv hq _ ihv _ _ =>
    exact .inr <| (live_or (ihv rfl)).elim
      (fun v => ⟨_, .unlet v fun e => canon_data wt (v (e ▸ rfl)) hv (hq e)⟩) fun ⟨_, l, s⟩ => ⟨_, .lett l s⟩
  case app hf hx ihf ihx =>
    refine (ihf rfl).elim (fun vf => ?_) fun ⟨_, s⟩ => .inr ⟨_, .app_f s⟩
    refine (live_or (ihx rfl)).elim (fun vx => ?_) fun ⟨_, l, s⟩ => .inr ⟨_, .app_x vf l s⟩
    have F := fire_ok wt hf hx vx
    have C := value_form wt vf hf nofun
    cases vf
    case lam => exact .inr ⟨_, .beta F.1 vx F.2⟩
    case prj => obtain ⟨l, _, _, _, rfl⟩ := F; exact .inr ⟨_, .split l (vx l)⟩
    case mat k _ _ => obtain ⟨l, j, rfl⟩ := F; exact .inr (if e : j = k then e ▸ ⟨_, .hit l⟩ else ⟨_, .miss l e⟩)
    case call hk vs _ =>
      exact spine_snoc ▸ sct_call_ok wt lv hk (values_snoc.2 ⟨vs, vx⟩) (spine_snoc ▸ Typed.app hf hx)
    all_goals simp [tform, former, Fire] at C F
  case tup _ _ iha ihb =>
    exact (live_or (iha rfl)).elim (fun va => (ihb rfl).imp (.tup va) fun ⟨_, s⟩ => ⟨_, .tup_b va s⟩)
      fun ⟨_, l, s⟩ => .inr ⟨_, .tup_a l s⟩
  case rwt _ he _ _ ihe _ _ =>
    exact .inr <| (ihe rfl).elim (fun ve => (canon_eql wt ve he).1 ▸ ⟨_, .cast⟩) fun ⟨_, s⟩ => ⟨_, .rwt s⟩
  case min ha hb iha ihb =>
    refine .inr <| (iha rfl).elim (fun va => (ihb rfl).elim (fun vb => ?_) fun ⟨_, s⟩ => ⟨_, .min_b va s⟩)
      fun ⟨_, s⟩ => ⟨_, .min_a s⟩
    obtain ⟨_, mi, rfl⟩ := canon_enu wt va ha
    obtain ⟨_, mj, rfl⟩ := canon_enu wt vb hb
    exact ⟨_, .meet mi mj⟩
  all_goals first | exact .inl (by constructor) | simp_all

-- ============================================================================
-- Plug directly into Step 1's `TerminationPolicy` and `Book.checkWith`!
-- ============================================================================

def sctPolicy : TerminationPolicy where
  bookLive       := BookLive
  termLive       := TermLive
  closed_of_live := fun h => h.1
  eval_preserves := fun bl e hc hl => (sct_ev bl e (closed_ren hc) hl).1
  ref_live       := fun _ get =>
    have ⟨i, hi⟩ := index_of_get get
    by simp [TermLive, affineLive, hi]
  halts          := sct_halts
  progress_live  := sct_progress

theorem checkBook_sound (bk : Book) (h : checkBook bk = .ok ()) :
    Book.WellTyped bk ∧ BookLive bk := by
  simp only [checkBook, bind, Except.bind, Res.need] at h
  cases hc : Book.checkWith (fun bk _ v => affineTree bk v) bk with
  | error e => simp [hc] at h
  | ok u =>
    simp only [hc] at h
    split at h
    · have ⟨wt, hcl, htr⟩ := book_checkWith_sound (fun bk _ v => affineTree bk v) bk hc
      exact ⟨wt, hcl, htr, ‹_›⟩
    · cases h

theorem consistent (bk : Book) (k : String) (d : Def)
    (ok : checkBook bk = .ok ()) (get : Book.get bk k = some d) :
    ¬ Conv bk d.T (Enu []) :=
  have ⟨wt, lv⟩ := checkBook_sound bk ok
  sctPolicy.consistent wt lv get

theorem adequate (bk : Book) (t T a b A : Term)
    (ok : checkBook bk = .ok ()) (hc : Closed t) (hl : TermLive bk t)
    (ht : Typed bk [] t T) (c : Conv bk T (Eql a b A)) :
    Conv bk a b :=
  have ⟨wt, lv⟩ := checkBook_sound bk ok
  sctPolicy.adequate wt lv hc hl ht c

end SCT
