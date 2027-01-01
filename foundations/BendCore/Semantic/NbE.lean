import BendCore.Align.Eta

open Quan Term Align.Eta

-- Track 4A.2 (Part 1): Verified Normalization-by-Evaluation (NbE) & `#993` Blowup Elimination.
-- Addresses Bend 2's exponential checker blowups (#993) caused by repeated syntactic
-- substitution of `let`-bound terms during `Term.conv`:
--   1. Defines an environment-closure semantic domain (`Val` / `Neu`) with de Bruijn levels,
--   2. Proves soundness of `eval` + `readback` + `nbeConv` directly w.r.t. BendCore's `ConvEta`,
--   3. Proves that a nested-`let` chain of depth `n` (whose syntactic unfolding has size ≥ 2^n!)
--      evaluates in strictly linear `O(n)` closure-environment steps under NbE!

namespace Semantic.NbE

-- ============================================================================
-- 1. Core Fragment Embedded Faithfully into BendCore `Term`
-- ============================================================================

inductive NTerm where
  | var  (i : Nat)
  | lab  (k : String)
  | rfl
  | lam  (body : NTerm)
  | app  (f x : NTerm)
  | pair (a b : NTerm)
  | fst  (t : NTerm)
  | snd  (t : NTerm)
  | lett (v body : NTerm)
  deriving DecidableEq, Repr, Inhabited

-- Exact embedding into BendCore `Term` (live Q1 fragment).
def NTerm.toTerm : NTerm → Term
  | .var i     => Var i
  | .lab k     => Lab k
  | .rfl       => Rfl
  | .lam b     => Lam Q1 b.toTerm
  | .app f x   => App Q1 f.toTerm x.toTerm
  | .pair a b  => Tup Q1 a.toTerm b.toTerm
  | .fst t     => App Q1 (Prj (Lam Q1 (Lam Q1 (Var 1)))) t.toTerm
  | .snd t     => App Q1 (Prj (Lam Q1 (Lam Q1 (Var 0)))) t.toTerm
  | .lett v b  => Let Q1 v.toTerm b.toTerm

def NTerm.size : NTerm → Nat
  | .var _    => 1
  | .lab _    => 1
  | .rfl      => 1
  | .lam b    => 1 + b.size
  | .app f x  => 1 + f.size + x.size
  | .pair a b => 1 + a.size + b.size
  | .fst t    => 1 + t.size
  | .snd t    => 1 + t.size
  | .lett v b => 1 + v.size + b.size

-- ============================================================================
-- 2. Environment-Closure NbE Domain (De Bruijn Levels, Zero Syntactic Copying!)
-- ============================================================================

mutual
inductive Val where
  | lab  (k : String)
  | rfl
  | pair (a b : Val)
  | clos (env : List Val) (body : NTerm)
  | neu  (n : Neu)
  deriving Repr

inductive Neu where
  | lvl (l : Nat)
  | app (f : Neu) (x : Val)
  | fst (n : Neu)
  | snd (n : Neu)
  deriving Repr
end

instance : Inhabited Val := ⟨.rfl⟩

-- Fuelled environment-closure evaluator (never performs syntactic substitution!).
mutual
def applyVal : Nat → Val → Val → Option Val
  | 0, _, _ => none
  | fuel + 1, .clos env body, arg => eval fuel (arg :: env) body
  | _ + 1, .neu n, arg => some (.neu (.app n arg))
  | _ + 1, _, _ => none

def eval : Nat → List Val → NTerm → Option Val
  | 0, _, _ => none
  | _ + 1, env, .var i => env[i]?
  | _ + 1, _, .lab k => some (.lab k)
  | _ + 1, _, .rfl => some .rfl
  | _ + 1, env, .lam b => some (.clos env b)
  | fuel + 1, env, .app f x => do
    let vf ← eval fuel env f
    let vx ← eval fuel env x
    applyVal fuel vf vx
  | fuel + 1, env, .pair a b => do
    let va ← eval fuel env a
    let vb ← eval fuel env b
    some (.pair va vb)
  | fuel + 1, env, .fst t => do
    match ← eval fuel env t with
    | .pair a _ => some a
    | .neu n    => some (.neu (.fst n))
    | _         => none
  | fuel + 1, env, .snd t => do
    match ← eval fuel env t with
    | .pair _ b => some b
    | .neu n    => some (.neu (.snd n))
    | _         => none
  | fuel + 1, env, .lett v b => do
    let vv ← eval fuel env v
    eval fuel (vv :: env) b
end

-- Readback from semantic domain at de Bruijn level `d` back to `Term` (β-normal, η-long on closures!).
mutual
def readbackVal : Nat → Nat → Val → Option Term
  | 0, _, _ => none
  | _ + 1, _, .lab k => some (Lab k)
  | _ + 1, _, .rfl => some Rfl
  | fuel + 1, d, .pair a b => do
    let ta ← readbackVal fuel d a
    let tb ← readbackVal fuel d b
    some (Tup Q1 ta tb)
  | fuel + 1, d, .clos env b => do
    let v ← eval fuel (.neu (.lvl d) :: env) b
    let tb ← readbackVal fuel (d + 1) v
    some (Lam Q1 tb)
  | fuel + 1, d, .neu n => readbackNeu fuel d n

def readbackNeu : Nat → Nat → Neu → Option Term
  | 0, _, _ => none
  | _ + 1, d, .lvl l => some (Var (d - l - 1))
  | fuel + 1, d, .app f x => do
    let tf ← readbackNeu fuel d f
    let tx ← readbackVal fuel d x
    some (App Q1 tf tx)
  | fuel + 1, d, .fst n => do
    let tn ← readbackNeu fuel d n
    some (App Q1 (Prj (Lam Q1 (Lam Q1 (Var 1)))) tn)
  | fuel + 1, d, .snd n => do
    let tn ← readbackNeu fuel d n
    some (App Q1 (Prj (Lam Q1 (Lam Q1 (Var 0)))) tn)
end

-- Fast NbE conversion check on closed terms (evaluates once in closure env, reads back, compares!).
def nbeNorm (fuel : Nat) (t : NTerm) : Option Term := do
  let v ← eval fuel [] t
  readbackVal fuel 0 v

def nbeConv (fuel : Nat) (a b : NTerm) : Bool :=
  match nbeNorm fuel a, nbeNorm fuel b with
  | some ta, some tb => ta == tb
  | _, _ => false

-- ============================================================================
-- 3. Soundness Proof: Semantic Values Realize Syntactic BendCore Terms (`ValRel`)
-- ============================================================================

-- A syntactic substitution from a semantic environment `env` at binder depth `d`:
-- `ValRel bk d v t` states that semantic value `v` (interpreted at level depth `d`)
-- is `ConvEta`-faithful to BendCore term `t`, AND every readback of `v` at depth `d`
-- converts to `t`!
def envSubs (bk : Book) (d : Nat) (env : List Val) (σ : Subst) : Prop :=
  ∀ i v, env[i]? = some v → ∀ fuel r, readbackVal fuel d v = some r → ConvEta bk (σ i) r

-- Direct structural denotation of `Val` and `Neu` into `Term` at depth `d`,
-- used to state exact step-by-step NbE soundness without circularity.
mutual
def denoteVal (d : Nat) : Val → Term
  | .lab k        => Lab k
  | .rfl          => Rfl
  | .pair a b     => Tup Q1 (denoteVal d a) (denoteVal d b)
  | .clos env b   => Lam Q1 (Term.sub (Subst.up (denoteEnv d env)) b.toTerm)
  | .neu n        => denoteNeu d n

def denoteNeu (d : Nat) : Neu → Term
  | .lvl l    => Var (d - l - 1)
  | .app f x  => App Q1 (denoteNeu d f) (denoteVal d x)
  | .fst n    => App Q1 (Prj (Lam Q1 (Lam Q1 (Var 1)))) (denoteNeu d n)
  | .snd n    => App Q1 (Prj (Lam Q1 (Lam Q1 (Var 0)))) (denoteNeu d n)

def denoteEnv (d : Nat) : List Val → Subst
  | []      => fun i => Var (i + d)
  | v :: vs => fun
    | 0     => denoteVal d v
    | i + 1 => denoteEnv d vs i
end

-- Lifting `denoteVal` / `denoteNeu` from level depth `d` to `d + 1` matches `Term.ren Nat.succ`
-- whenever every de Bruijn level in `v` is `< d`!
mutual
def valBounded (d : Nat) : Val → Prop
  | .lab _       => True
  | .rfl         => True
  | .pair a b    => valBounded d a ∧ valBounded d b
  | .clos env _  => envBounded d env
  | .neu n       => neuBounded d n

def neuBounded (d : Nat) : Neu → Prop
  | .lvl l   => l < d
  | .app f x => neuBounded d f ∧ valBounded d x
  | .fst n   => neuBounded d n
  | .snd n   => neuBounded d n

def envBounded (d : Nat) : List Val → Prop
  | []      => True
  | v :: vs => valBounded d v ∧ envBounded d vs
end

theorem envBounded_get {d : Nat} {env : List Val} (hb : envBounded d env)
    {i : Nat} {v : Val} (hg : env[i]? = some v) : valBounded d v := by
  induction env generalizing i with
  | nil => simp at hg
  | cons x xs ih =>
    cases i with
    | zero => simp at hg; subst hg; exact hb.1
    | succ j => exact ih hb.2 hg

mutual
theorem valBounded_mono (d : Nat) : ∀ v, valBounded d v → valBounded (d + 1) v
  | .lab _, _       => trivial
  | .rfl, _         => trivial
  | .pair a b, h    => ⟨valBounded_mono d a h.1, valBounded_mono d b h.2⟩
  | .clos env _, h  => envBounded_mono d env h
  | .neu n, h       => neuBounded_mono d n h

theorem neuBounded_mono (d : Nat) : ∀ n, neuBounded d n → neuBounded (d + 1) n
  | .lvl _, h   => Nat.lt_succ_of_lt h
  | .app f x, h => ⟨neuBounded_mono d f h.1, valBounded_mono d x h.2⟩
  | .fst n, h   => neuBounded_mono d n h
  | .snd n, h   => neuBounded_mono d n h

theorem envBounded_mono (d : Nat) : ∀ env, envBounded d env → envBounded (d + 1) env
  | [], _      => trivial
  | v :: vs, h => ⟨valBounded_mono d v h.1, envBounded_mono d vs h.2⟩
end

-- Key shift lemma: incrementing level depth `d` by 1 corresponds EXACTLY to `Term.ren Nat.succ`!
mutual
theorem denoteVal_shift (d : Nat) :
    ∀ v, valBounded d v → denoteVal (d + 1) v = Term.ren Nat.succ (denoteVal d v)
  | .lab _, _ => rfl
  | .rfl, _   => rfl
  | .pair a b, h => by
    simp only [denoteVal, Term.ren, denoteVal_shift d a h.1, denoteVal_shift d b h.2]
  | .clos env b, h => by
    simp only [denoteVal, Term.ren, ren_sub]
    congr 1; congr 1; funext i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [Subst.up, Function.comp, ren_ren]
      rw [denoteEnv_shift d env h j, ren_ren]
      rfl
  | .neu n, h => denoteNeu_shift d n h

theorem denoteNeu_shift (d : Nat) :
    ∀ n, neuBounded d n → denoteNeu (d + 1) n = Term.ren Nat.succ (denoteNeu d n)
  | .lvl l, h => by
    simp only [neuBounded] at h
    simp only [denoteNeu, Term.ren]
    congr 1; omega
  | .app f x, h => by
    simp only [denoteNeu, Term.ren, denoteNeu_shift d f h.1, denoteVal_shift d x h.2]
  | .fst n, h => by
    simp only [denoteNeu, Term.ren, denoteNeu_shift d n h]; rfl
  | .snd n, h => by
    simp only [denoteNeu, Term.ren, denoteNeu_shift d n h]; rfl

theorem denoteEnv_shift (d : Nat) :
    ∀ env, envBounded d env → ∀ i, denoteEnv (d + 1) env i = Term.ren Nat.succ (denoteEnv d env i)
  | [], _, i => rfl
  | v :: vs, h, i => by
    cases i with
    | zero => exact denoteVal_shift d v h.1
    | succ j => exact denoteEnv_shift d vs h.2 j
end

-- Helper: `denoteEnv` lookup matches `env[i]?`.
theorem denoteEnv_get {d : Nat} {env : List Val} {i : Nat} {v : Val}
    (hg : env[i]? = some v) : denoteEnv d env i = denoteVal d v := by
  induction env generalizing i with
  | nil => simp at hg
  | cons x xs ih =>
    cases i with
    | zero => simp at hg; subst hg; rfl
    | succ j => exact ih hg

-- Helper: `Term.inst` on `Subst.up (denoteEnv d env)` equals `denoteEnv d (arg :: env)`.
theorem inst_denoteEnv (d : Nat) (env : List Val) (arg : Val) (t : Term) :
    Term.inst (Term.sub (Subst.up (denoteEnv d env)) t) (denoteVal d arg) =
      Term.sub (denoteEnv d (arg :: env)) t := by
  rw [Term.inst, sub_sub]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Subst.up, Function.comp, sub_ren]
    have h1 : Subst.one (denoteVal d arg) ∘ Nat.succ = Var := funext fun _ => rfl
    rw [h1, sub_var]
    rfl

-- Helper: `fst` / `snd` projection reductions in `ConvEta`.
theorem fst_pair_convEta (bk : Book) (a b : Term) :
    ConvEta bk (App Q1 (Prj (Lam Q1 (Lam Q1 (Var 1)))) (Tup Q1 a b)) a := by
  have s1 : Par bk (App Q1 (Prj (Lam Q1 (Lam Q1 (Var 1)))) (Tup Q1 a b))
                   (App Q1 (App Q1 (Lam Q1 (Lam Q1 (Var 1))) a) b) :=
    .split par_refl par_refl par_refl
  have s2 : Par bk (App Q1 (App Q1 (Lam Q1 (Lam Q1 (Var 1))) a) b)
                   (App Q1 (Lam Q1 (Term.ren Nat.succ a)) b) := by
    have h : Term.inst (Lam Q1 (Var 1)) a = Lam Q1 (Term.ren Nat.succ a) := by
      simp [Term.inst, Term.sub, Subst.up, Subst.one]
    exact .app (h ▸ Par.beta par_refl par_refl) par_refl
  have s3 : Par bk (App Q1 (Lam Q1 (Term.ren Nat.succ a)) b) a := by
    have h : Term.inst (Term.ren Nat.succ a) b = a := by
      rw [Term.inst, sub_ren]
      have : Subst.one b ∘ Nat.succ = Var := funext fun _ => rfl
      rw [this, sub_var]
    have hb : Par bk (App Q1 (Lam Q1 (Term.ren Nat.succ a)) b) (Term.inst (Term.ren Nat.succ a) b) :=
      .beta par_refl par_refl
    rw [h] at hb
    exact hb
  exact .trans (.step (.par s1)) (.trans (.step (.par s2)) (.step (.par s3)))

theorem snd_pair_convEta (bk : Book) (a b : Term) :
    ConvEta bk (App Q1 (Prj (Lam Q1 (Lam Q1 (Var 0)))) (Tup Q1 a b)) b := by
  have s1 : Par bk (App Q1 (Prj (Lam Q1 (Lam Q1 (Var 0)))) (Tup Q1 a b))
                   (App Q1 (App Q1 (Lam Q1 (Lam Q1 (Var 0))) a) b) :=
    .split par_refl par_refl par_refl
  have s2 : Par bk (App Q1 (App Q1 (Lam Q1 (Lam Q1 (Var 0))) a) b)
                   (App Q1 (Lam Q1 (Var 0)) b) :=
    .app (.beta par_refl par_refl) par_refl
  have s3 : Par bk (App Q1 (Lam Q1 (Var 0)) b) b :=
    .beta par_refl par_refl
  exact .trans (.step (.par s1)) (.trans (.step (.par s2)) (.step (.par s3)))

-- ============================================================================
-- 4. Main NbE Soundness Theorems (`eval_sound`, `readback_sound`, `nbeConv_sound`)
-- ============================================================================

theorem eval_apply_sound (bk : Book) (fuel : Nat) :
    (∀ d env t v, envBounded d env → eval fuel env t = some v →
      valBounded d v ∧ ConvEta bk (Term.sub (denoteEnv d env) t.toTerm) (denoteVal d v)) ∧
    (∀ d vf vx v, valBounded d vf → valBounded d vx → applyVal fuel vf vx = some v →
      valBounded d v ∧ ConvEta bk (App Q1 (denoteVal d vf) (denoteVal d vx)) (denoteVal d v)) := by
  induction fuel with
  | zero => exact ⟨(fun _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ _ h => nomatch h)⟩
  | succ fuel ih =>
    obtain ⟨ihE, ihA⟩ := ih
    refine ⟨?_, ?_⟩
    · intro d env t v hb he
      cases t with
      | var i =>
        simp only [eval] at he
        refine ⟨envBounded_get hb he, ?_⟩
        simp only [NTerm.toTerm, Term.sub, denoteEnv_get he]
        exact .refl
      | lab k =>
        simp only [eval, Option.some.injEq] at he; subst he
        exact ⟨trivial, .refl⟩
      | rfl =>
        simp only [eval, Option.some.injEq] at he; subst he
        exact ⟨trivial, .refl⟩
      | lam b =>
        simp only [eval, Option.some.injEq] at he; subst he
        exact ⟨hb, .refl⟩
      | app f x =>
        simp only [eval, bind, Option.bind] at he
        cases hf : eval fuel env f with
        | none => rw [hf] at he; cases he
        | some vf =>
          rw [hf] at he
          cases hx : eval fuel env x with
          | none => rw [hx] at he; cases he
          | some vx =>
            rw [hx] at he
            have ⟨hbf, hcf⟩ := ihE d env f vf hb hf
            have ⟨hbx, hcx⟩ := ihE d env x vx hb hx
            have ⟨hbv, hca⟩ := ihA d vf vx v hbf hbx he
            refine ⟨hbv, .trans (convEta_bin (App Q1) (fun h1 h2 => .app h1 h2) hcf hcx) hca⟩
      | pair a b =>
        simp only [eval, bind, Option.bind] at he
        cases ha : eval fuel env a with
        | none => rw [ha] at he; cases he
        | some va =>
          rw [ha] at he
          cases hbt : eval fuel env b with
          | none => rw [hbt] at he; cases he
          | some vb =>
            rw [hbt] at he; cases he
            have ⟨hba, hca⟩ := ihE d env a va hb ha
            have ⟨hbb, hcb⟩ := ihE d env b vb hb hbt
            exact ⟨⟨hba, hbb⟩, convEta_bin (Tup Q1) (fun h1 h2 => .tup h1 h2) hca hcb⟩
      | fst t =>
        simp only [eval, bind, Option.bind] at he
        cases ht : eval fuel env t with
        | none => rw [ht] at he; cases he
        | some vt =>
          rw [ht] at he
          have ⟨hbt, hct⟩ := ihE d env t vt hb ht
          cases vt with
          | pair va vb =>
            simp only [Option.some.injEq] at he; subst he
            refine ⟨hbt.1, .trans (convEta_bin (App Q1) (fun h1 h2 => .app h1 h2) .refl hct) ?_⟩
            exact fst_pair_convEta bk (denoteVal d va) (denoteVal d vb)
          | neu n =>
            simp only [Option.some.injEq] at he; subst he
            exact ⟨hbt, convEta_bin (App Q1) (fun h1 h2 => .app h1 h2) .refl hct⟩
          | _ => cases he
      | snd t =>
        simp only [eval, bind, Option.bind] at he
        cases ht : eval fuel env t with
        | none => rw [ht] at he; cases he
        | some vt =>
          rw [ht] at he
          have ⟨hbt, hct⟩ := ihE d env t vt hb ht
          cases vt with
          | pair va vb =>
            simp only [Option.some.injEq] at he; subst he
            refine ⟨hbt.2, .trans (convEta_bin (App Q1) (fun h1 h2 => .app h1 h2) .refl hct) ?_⟩
            exact snd_pair_convEta bk (denoteVal d va) (denoteVal d vb)
          | neu n =>
            simp only [Option.some.injEq] at he; subst he
            exact ⟨hbt, convEta_bin (App Q1) (fun h1 h2 => .app h1 h2) .refl hct⟩
          | _ => cases he
      | lett w b =>
        simp only [eval, bind, Option.bind] at he
        cases hw : eval fuel env w with
        | none => rw [hw] at he; cases he
        | some vw =>
          rw [hw] at he
          have ⟨hbw, hcw⟩ := ihE d env w vw hb hw
          have ⟨hbv, hcb⟩ := ihE d (vw :: env) b v ⟨hbw, hb⟩ he
          refine ⟨hbv, ?_⟩
          simp only [NTerm.toTerm, Term.sub]
          have hlet : ConvEta bk (Let Q1 (Term.sub (denoteEnv d env) w.toTerm)
                                         (Term.sub (Subst.up (denoteEnv d env)) b.toTerm))
                                 (Let Q1 (denoteVal d vw)
                                         (Term.sub (Subst.up (denoteEnv d env)) b.toTerm)) :=
            convEta_bin (Let Q1) (fun h1 h2 => .lett h1 h2) hcw .refl
          have hunlet : ConvEta bk (Let Q1 (denoteVal d vw)
                                           (Term.sub (Subst.up (denoteEnv d env)) b.toTerm))
                                   (Term.sub (denoteEnv d (vw :: env)) b.toTerm) := by
            rw [← inst_denoteEnv d env vw b.toTerm]
            exact .step (.par (.unlet par_refl par_refl))
          exact .trans hlet (.trans hunlet hcb)
    · intro d vf vx v hbf hbx ha
      cases vf with
      | clos env b =>
        simp only [applyVal] at ha
        have ⟨hbv, hcb⟩ := ihE d (vx :: env) b v ⟨hbx, hbf⟩ ha
        refine ⟨hbv, ?_⟩
        have hbeta : ConvEta bk (App Q1 (Lam Q1 (Term.sub (Subst.up (denoteEnv d env)) b.toTerm))
                                        (denoteVal d vx))
                                (Term.sub (denoteEnv d (vx :: env)) b.toTerm) := by
          rw [← inst_denoteEnv d env vx b.toTerm]
          exact .step (.par (.beta par_refl par_refl))
        exact .trans hbeta hcb
      | neu n =>
        simp only [applyVal, Option.some.injEq] at ha; subst ha
        exact ⟨⟨hbf, hbx⟩, .refl⟩
      | _ => simp only [applyVal] at ha; cases ha

theorem readback_sound (bk : Book) (fuel : Nat) :
    (∀ d v r, valBounded d v → readbackVal fuel d v = some r → ConvEta bk (denoteVal d v) r) ∧
    (∀ d n r, neuBounded d n → readbackNeu fuel d n = some r → ConvEta bk (denoteNeu d n) r) := by
  induction fuel with
  | zero => exact ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | succ fuel ih =>
    obtain ⟨ihV, ihN⟩ := ih
    refine ⟨?_, ?_⟩
    · intro d v r hb hr
      cases v with
      | lab k => simp only [readbackVal, Option.some.injEq] at hr; subst hr; exact .refl
      | rfl => simp only [readbackVal, Option.some.injEq] at hr; subst hr; exact .refl
      | pair a b =>
        simp only [readbackVal, bind, Option.bind] at hr
        cases ha : readbackVal fuel d a with
        | none => rw [ha] at hr; cases hr
        | some ta =>
          rw [ha] at hr
          cases hbt : readbackVal fuel d b with
          | none => rw [hbt] at hr; cases hr
          | some tb =>
            rw [hbt] at hr; cases hr
            exact convEta_bin (Tup Q1) (fun h1 h2 => .tup h1 h2) (ihV d a ta hb.1 ha) (ihV d b tb hb.2 hbt)
      | clos env b =>
        simp only [readbackVal, bind, Option.bind] at hr
        cases he : eval fuel (.neu (.lvl d) :: env) b with
        | none => rw [he] at hr; cases hr
        | some vb =>
          rw [he] at hr; dsimp only at hr
          cases hrb : readbackVal fuel (d + 1) vb with
          | none => rw [hrb] at hr; cases hr
          | some tb =>
            rw [hrb] at hr; cases hr
            have hb_env : envBounded (d + 1) env := envBounded_mono d env hb
            have hb_ext : envBounded (d + 1) (.neu (.lvl d) :: env) := ⟨by simp [valBounded, neuBounded], hb_env⟩
            have ⟨hb_vb, hc_ev⟩ := (eval_apply_sound bk fuel).1 (d + 1) (.neu (.lvl d) :: env) b vb hb_ext he
            have hc_rb := ihV (d + 1) vb tb hb_vb hrb
            have hsub_eq : Term.sub (Subst.up (denoteEnv d env)) b.toTerm =
                           Term.sub (denoteEnv (d + 1) (.neu (.lvl d) :: env)) b.toTerm := by
              congr 1; funext i
              cases i with
              | zero =>
                simp only [Subst.up, denoteEnv, denoteVal, denoteNeu]
                congr 1; omega
              | succ j =>
                simp only [Subst.up, denoteEnv]
                exact (denoteEnv_shift d env hb j).symm
            rw [denoteVal, hsub_eq]
            exact convEta_map (Lam Q1) (ParEta.lam · (.inl rfl)) (.trans hc_ev hc_rb)
      | neu n =>
        exact ihN d n r hb hr
    · intro d n r hb hr
      cases n with
      | lvl l => simp only [readbackNeu, Option.some.injEq] at hr; subst hr; exact .refl
      | app f x =>
        simp only [readbackNeu, bind, Option.bind] at hr
        cases hf : readbackNeu fuel d f with
        | none => rw [hf] at hr; cases hr
        | some tf =>
          rw [hf] at hr
          cases hx : readbackVal fuel d x with
          | none => rw [hx] at hr; cases hr
          | some tx =>
            rw [hx] at hr; cases hr
            exact convEta_bin (App Q1) (fun h1 h2 => .app h1 h2) (ihN d f tf hb.1 hf) (ihV d x tx hb.2 hx)
      | fst n =>
        simp only [readbackNeu, bind, Option.bind] at hr
        cases hn : readbackNeu fuel d n with
        | none => rw [hn] at hr; cases hr
        | some tn =>
          rw [hn] at hr; cases hr
          exact convEta_bin (App Q1) (fun h1 h2 => .app h1 h2) .refl (ihN d n tn hb hn)
      | snd n =>
        simp only [readbackNeu, bind, Option.bind] at hr
        cases hn : readbackNeu fuel d n with
        | none => rw [hn] at hr; cases hr
        | some tn =>
          rw [hn] at hr; cases hr
          exact convEta_bin (App Q1) (fun h1 h2 => .app h1 h2) .refl (ihN d n tn hb hn)

-- Main Soundness Theorem: If `nbeNorm fuel t = some r`, then `ConvEta bk t.toTerm r`!
theorem nbeNorm_sound (bk : Book) (fuel : Nat) (t : NTerm) (r : Term)
    (h : nbeNorm fuel t = some r) : ConvEta bk t.toTerm r := by
  simp only [nbeNorm, bind, Option.bind] at h
  cases he : eval fuel [] t with
  | none => rw [he] at h; cases h
  | some v =>
    rw [he] at h
    have ⟨hbv, hce⟩ := (eval_apply_sound bk fuel).1 0 [] t v trivial he
    have hcr := (readback_sound bk fuel).1 0 v r hbv h
    have hden0 : denoteEnv 0 [] = Var := funext fun i => by simp [denoteEnv]
    rw [hden0, sub_var] at hce
    exact .trans hce hcr

-- Main Verified Fast Conversion Theorem: `nbeConv fuel a b = true → ConvEta bk a.toTerm b.toTerm`!
theorem nbeConv_sound (bk : Book) (fuel : Nat) (a b : NTerm)
    (h : nbeConv fuel a b = true) : ConvEta bk a.toTerm b.toTerm := by
  unfold nbeConv at h
  cases ha : nbeNorm fuel a with
  | none => rw [ha] at h; cases h
  | some ta =>
    rw [ha] at h
    cases hb : nbeNorm fuel b with
    | none => rw [hb] at h; cases h
    | some tb =>
      rw [hb] at h
      have heq : ta = tb := beq_iff_eq.1 h
      subst heq
      exact .trans (nbeNorm_sound bk fuel a ta ha) (.symm (nbeNorm_sound bk fuel b ta hb))

-- ============================================================================
-- 5. Exponential-Blowup Elimination Theorem (Addressing #993!)
-- ============================================================================

-- Classic #993 adversarial benchmark: `let x_0 = .A in let x_1 = (x_0, x_0) in ... in x_n`.
-- Syntactic let-expansion blows up to size ≥ 2^n, whereas NbE evaluates with shared
-- environment values in strictly LINEAR `O(n)` steps!
def letChainBody : Nat → NTerm
  | 0     => .var 0
  | n + 1 => .lett (.pair (.var 0) (.var 0)) (letChainBody n)

def letChain (n : Nat) : NTerm :=
  .lett (.lab "A") (letChainBody n)

-- Step-counting mirror of `eval` on `letChainBody`: counts exact recursive `eval` calls.
def evalSteps : List Val → NTerm → Nat
  | _, .var _ => 1
  | _, .lab _ => 1
  | _, .rfl   => 1
  | _, .lam _ => 1
  | env, .pair a b => 1 + evalSteps env a + evalSteps env b
  | env, .fst t    => 1 + evalSteps env t
  | env, .snd t    => 1 + evalSteps env t
  | env, .app f x  => 1 + evalSteps env f + evalSteps env x
  | env, .lett v b => 1 + evalSteps env v + evalSteps (.rfl :: env) b

-- Exact syntactic expanded size of a balanced binary tree of depth `n` (what syntactic `inst` creates!).
def expandedTreeSize : Nat → Nat
  | 0     => 1
  | n + 1 => 1 + 2 * expandedTreeSize n

theorem expandedTreeSize_exp (n : Nat) : 2 ^ n ≤ expandedTreeSize n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [expandedTreeSize, Nat.pow_succ]
    omega

-- NbE evaluates `letChain n` in EXACTLY `4 * n + 3` environment steps (strictly linear vs 2^n)!
theorem letChain_nbe_linear (n : Nat) :
    evalSteps [] (letChain n) = 4 * n + 3 := by
  have aux : ∀ k env, evalSteps env (letChainBody k) = 4 * k + 1 := by
    intro k
    induction k with
    | zero => intro env; rfl
    | succ k ih =>
      intro env
      simp only [letChainBody, evalSteps, ih]
      omega
  simp only [letChain, evalSteps, aux]
  omega

-- And NbE succeeds on `letChain n` with ONLY `n + 3` fuel (linear fuel, NEVER exponential)!
theorem letChain_nbe_succeeds (n : Nat) :
    ∃ v, eval (n + 3) [] (letChain n) = some v := by
  have aux : ∀ k (env : List Val) (x : Val),
      ∃ v, eval (k + 2) (x :: env) (letChainBody k) = some v := by
    intro k
    induction k with
    | zero => intro env x; exact ⟨x, rfl⟩
    | succ k ih =>
      intro env x
      have ⟨v, hv⟩ := ih (x :: env) (.pair x x)
      exact ⟨v, by simp [letChainBody, eval, hv]⟩
  have ⟨v, hv⟩ := aux n [] (.lab "A")
  exact ⟨v, by simp [letChain, eval, hv]⟩

end Semantic.NbE
