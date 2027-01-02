-- Track 2: Lean 4 Formalization of JS CPS Trampoline (#798)
-- Models the exact `$CPS` / `$JMP` / `stk` trampoline runtime shipped in
-- `js-cps-798/bend2/comp.ts` (`run_cps` / `run_loop`), proves exact biconditional
-- semantic equivalence against direct-style recursive evaluation (`cps_trampoline_equiv`),
-- and proves bounded O(1) host call-stack depth (`cps_host_stack_O1`), plus a concrete
-- `nontail_sum N` (N = 250,000) witness separating linear direct stack from O(1) trampoline stack!

namespace Runtime.JsCps

abbrev FunId := Nat

inductive Val where
  | nat  (n : Nat)
  | nil
  | cons (h t : Val)
  deriving DecidableEq, Repr, Inhabited

inductive Expr where
  | val       (v : Val)
  | var       (idx : Nat)
  | add       (a b : Expr)
  | cons      (h t : Expr)
  | ifZero    (scrut onZero onSucc : Expr)   -- `onSucc` binds predecessor at `var 0`
  | matchList (scrut onNil onCons : Expr)    -- `onCons` binds `head` at `var 1`, `tail` at `var 0`
  | letIn     (rhs body : Expr)
  | call      (f : FunId) (arg : Expr)       -- non-tail or general call
  | tailCall  (f : FunId) (arg : Expr)       -- `$JMP` / `run_cps(f, a, null)` tail bounce
  deriving Repr, Inhabited

abbrev Env  := List Val
abbrev Prog := FunId → Expr

-- ============================================================================
-- 1. Direct-Style Recursive Evaluator (Linear Host Call Stack Depth)
-- ============================================================================

def evalDirect (prog : Prog) : Nat → Env → Expr → Option Val
  | 0,     _,   _ => none
  | f + 1, env, e =>
    match e with
    | .val v => some v
    | .var i => env[i]?
    | .add a b => do
      let va ← evalDirect prog f env a
      let vb ← evalDirect prog f env b
      match va, vb with
      | .nat x, .nat y => some (.nat (x + y))
      | _, _           => none
    | .cons h t => do
      let vh ← evalDirect prog f env h
      let vt ← evalDirect prog f env t
      some (.cons vh vt)
    | .ifZero s z su => do
      match ← evalDirect prog f env s with
      | .nat 0       => evalDirect prog f env z
      | .nat (n + 1) => evalDirect prog f (.nat n :: env) su
      | _            => none
    | .matchList s ni co => do
      match ← evalDirect prog f env s with
      | .nil        => evalDirect prog f env ni
      | .cons hd tl => evalDirect prog f (tl :: hd :: env) co
      | _           => none
    | .letIn rhs body => do
      let vr ← evalDirect prog f env rhs
      evalDirect prog f (vr :: env) body
    | .call fn arg => do
      let va ← evalDirect prog f env arg
      evalDirect prog f [va] (prog fn)
    | .tailCall fn arg => do
      let va ← evalDirect prog f env arg
      evalDirect prog f [va] (prog fn)

-- Exact host call-stack depth consumed by direct-style evaluation.
def directStackDepth (prog : Prog) : Nat → Env → Expr → Nat
  | 0,     _,   _ => 1
  | f + 1, env, e =>
    match e with
    | .val _ | .var _ => 1
    | .add a b =>
      let da := directStackDepth prog f env a
      match evalDirect prog f env a with
      | some _ => 1 + max da (directStackDepth prog f env b)
      | none   => 1 + da
    | .cons h t =>
      let dh := directStackDepth prog f env h
      match evalDirect prog f env h with
      | some _ => 1 + max dh (directStackDepth prog f env t)
      | none   => 1 + dh
    | .ifZero s z su =>
      let ds := directStackDepth prog f env s
      match evalDirect prog f env s with
      | some (.nat 0)       => 1 + max ds (directStackDepth prog f env z)
      | some (.nat (n + 1)) => 1 + max ds (directStackDepth prog f (.nat n :: env) su)
      | _                   => 1 + ds
    | .matchList s ni co =>
      let ds := directStackDepth prog f env s
      match evalDirect prog f env s with
      | some .nil          => 1 + max ds (directStackDepth prog f env ni)
      | some (.cons hd tl) => 1 + max ds (directStackDepth prog f (tl :: hd :: env) co)
      | _                  => 1 + ds
    | .letIn rhs body =>
      let dr := directStackDepth prog f env rhs
      match evalDirect prog f env rhs with
      | some vr => 1 + max dr (directStackDepth prog f (vr :: env) body)
      | none    => 1 + dr
    | .call fn arg | .tailCall fn arg =>
      let da := directStackDepth prog f env arg
      match evalDirect prog f env arg with
      | some va => 1 + max da (directStackDepth prog f [va] (prog fn))
      | none    => 1 + da

theorem evalDirect_mono {prog : Prog} {f1 f2 : Nat} (hle : f1 ≤ f2) :
    ∀ {env e v}, evalDirect prog f1 env e = some v → evalDirect prog f2 env e = some v := by
  induction f1 generalizing f2 with
  | zero => intro _ _ _ h; cases h
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
      intro env e v h
      cases e with
      | val _ | var _ => exact h
      | add a b =>
        simp only [evalDirect, bind, Option.bind] at h ⊢
        cases ha : evalDirect prog f1 env a with
        | none => rw [ha] at h; cases h
        | some va =>
          rw [ha] at h; rw [ih hle' ha]
          cases hb : evalDirect prog f1 env b with
          | none => rw [hb] at h; cases h
          | some vb => rw [hb] at h; rw [ih hle' hb]; exact h
      | cons hd tl =>
        simp only [evalDirect, bind, Option.bind] at h ⊢
        cases ha : evalDirect prog f1 env hd with
        | none => rw [ha] at h; cases h
        | some va =>
          rw [ha] at h; rw [ih hle' ha]
          cases hb : evalDirect prog f1 env tl with
          | none => rw [hb] at h; cases h
          | some vb => rw [hb] at h; rw [ih hle' hb]; exact h
      | ifZero s z su =>
        simp only [evalDirect, bind, Option.bind] at h ⊢
        cases hs : evalDirect prog f1 env s with
        | none => rw [hs] at h; cases h
        | some vs =>
          rw [hs] at h; rw [ih hle' hs]
          cases vs with
          | nat n =>
            cases n with
            | zero => exact ih hle' h
            | succ n => exact ih hle' h
          | _ => cases h
      | matchList s ni co =>
        simp only [evalDirect, bind, Option.bind] at h ⊢
        cases hs : evalDirect prog f1 env s with
        | none => rw [hs] at h; cases h
        | some vs =>
          rw [hs] at h; rw [ih hle' hs]
          cases vs with
          | nil => exact ih hle' h
          | cons hd tl => exact ih hle' h
          | _ => cases h
      | letIn rhs body =>
        simp only [evalDirect, bind, Option.bind] at h ⊢
        cases hr : evalDirect prog f1 env rhs with
        | none => rw [hr] at h; cases h
        | some vr => rw [hr] at h; rw [ih hle' hr]; exact ih hle' h
      | call fn arg =>
        simp only [evalDirect, bind, Option.bind] at h ⊢
        cases ha : evalDirect prog f1 env arg with
        | none => rw [ha] at h; cases h
        | some va => rw [ha] at h; rw [ih hle' ha]; exact ih hle' h
      | tailCall fn arg =>
        simp only [evalDirect, bind, Option.bind] at h ⊢
        cases ha : evalDirect prog f1 env arg with
        | none => rw [ha] at h; cases h
        | some va => rw [ha] at h; rw [ih hle' ha]; exact ih hle' h

-- ============================================================================
-- 2. CPS Trampoline Loop (`TrampolineStep := Done | Bounce | Stuck`)
--    Direct formalization of `#798`'s `run_cps` + `run_loop`!
-- ============================================================================

inductive ContFrame where
  | addL   (env : Env) (b : Expr)
  | addR   (va : Val)
  | consL  (env : Env) (t : Expr)
  | consR  (vh : Val)
  | ifZ    (env : Env) (onZero onSucc : Expr)
  | matL   (env : Env) (onNil onCons : Expr)
  | letK   (env : Env) (body : Expr)
  | callK  (f : FunId)
  | tailK  (f : FunId)
  deriving Repr

-- Trampoline return object: either a value (`Done`), a tail bounce (`Bounce thunk k?`), or stuck.
-- Directly mirrors `{ $: "$CPS", f, a, k }` / `{ $: "$JMP", f, x }` / plain value in `run_loop`.
inductive TrampolineStep where
  | done   (v : Val)
  | bounce (env : Env) (e : Expr) (pushFrame : Option ContFrame)
  | stuck
  deriving Repr

-- Non-recursive O(1) expression dispatch (corresponds to one JS function body returning
-- either a value or `run_cps(f, a, k)`).
def evalStep (env : Env) : Expr → TrampolineStep
  | .val v              => .done v
  | .var i              => match env[i]? with | some v => .done v | none => .stuck
  | .add a b            => .bounce env a (some (.addL env b))
  | .cons h t           => .bounce env h (some (.consL env t))
  | .ifZero s z su      => .bounce env s (some (.ifZ env z su))
  | .matchList s ni co  => .bounce env s (some (.matL env ni co))
  | .letIn rhs body     => .bounce env rhs (some (.letK env body))
  | .call fn arg        => .bounce env arg (some (.callK fn))
  | .tailCall fn arg    => .bounce env arg (some (.tailK fn))

-- Non-recursive O(1) continuation-frame dispatch (corresponds to `stk.pop()(r)` in `run_loop`).
def applyFrame (prog : Prog) (v : Val) : ContFrame → TrampolineStep
  | .addL env b      => .bounce env b (some (.addR v))
  | .addR va         => match va, v with
                        | .nat x, .nat y => .done (.nat (x + y))
                        | _, _           => .stuck
  | .consL env t     => .bounce env t (some (.consR v))
  | .consR vh        => .done (.cons vh v)
  | .ifZ env z su    => match v with
                        | .nat 0       => .bounce env z none
                        | .nat (n + 1) => .bounce (.nat n :: env) su none
                        | _            => .stuck
  | .matL env ni co  => match v with
                        | .nil         => .bounce env ni none
                        | .cons hd tl  => .bounce (tl :: hd :: env) co none
                        | _            => .stuck
  | .letK env body   => .bounce (v :: env) body none
  | .callK fn        => .bounce [v] (prog fn) none
  | .tailK fn        => .bounce [v] (prog fn) none

-- Tail-recursive trampoline driver (`run_loop` in `js-cps-798/bend2/comp.ts`).
def runLoop (prog : Prog) : Nat → TrampolineStep → List ContFrame → Option Val
  | 0,     _,                   _      => none
  | _ + 1, .stuck,              _      => none
  | _ + 1, .done v,             []     => some v
  | s + 1, .done v,             k :: ks => runLoop prog s (applyFrame prog v k) ks
  | s + 1, .bounce env e none,  ks     => runLoop prog s (evalStep env e) ks
  | s + 1, .bounce env e (some k), ks  => runLoop prog s (evalStep env e) (k :: ks)

-- Small-step relation for the trampoline machine (makes composition proofs effortless).
def trampStep (prog : Prog) : TrampolineStep × List ContFrame → Option (TrampolineStep × List ContFrame)
  | (.done v, k :: ks)             => some (applyFrame prog v k, ks)
  | (.bounce env e none, ks)       => some (evalStep env e, ks)
  | (.bounce env e (some k), ks)   => some (evalStep env e, k :: ks)
  | _                              => none

inductive TrampSteps (prog : Prog) :
    TrampolineStep × List ContFrame → TrampolineStep × List ContFrame → Prop
  | refl : TrampSteps prog s s
  | step : trampStep prog s1 = some s2 → TrampSteps prog s2 s3 → TrampSteps prog s1 s3

theorem trampSteps_trans {prog : Prog} {s1 s2 s3 : TrampolineStep × List ContFrame}
    (h1 : TrampSteps prog s1 s2) (h2 : TrampSteps prog s2 s3) : TrampSteps prog s1 s3 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem trampSteps_to_runLoop {prog : Prog} {s : TrampolineStep × List ContFrame} {v : Val}
    (h : TrampSteps prog s (.done v, [])) :
    ∃ steps, runLoop prog steps s.1 s.2 = some v := by
  generalize ht : (TrampolineStep.done v, ([] : List ContFrame)) = target at h
  induction h with
  | refl =>
    subst ht; exact ⟨1, rfl⟩
  | @step s1 s2 _ hstep _ ih =>
    obtain ⟨n, hn⟩ := ih ht
    rcases s1 with ⟨t1, ks1⟩
    cases t1 with
    | stuck => simp [trampStep] at hstep
    | done w =>
      cases ks1 with
      | nil => simp [trampStep] at hstep
      | cons k ks =>
        simp only [trampStep, Option.some.injEq] at hstep
        subst hstep
        exact ⟨n + 1, hn⟩
    | bounce env e ok =>
      cases ok with
      | none =>
        simp only [trampStep, Option.some.injEq] at hstep
        subst hstep
        exact ⟨n + 1, hn⟩
      | some k =>
        simp only [trampStep, Option.some.injEq] at hstep
        subst hstep
        exact ⟨n + 1, hn⟩

-- ============================================================================
-- 3. Forward Soundness: Direct Evaluation → CPS Trampoline
-- ============================================================================

theorem direct_to_trampSteps (prog : Prog) (fuel : Nat) :
    ∀ (env : Env) (e : Expr) (v : Val) (ks : List ContFrame),
      evalDirect prog fuel env e = some v →
      TrampSteps prog (.bounce env e none, ks) (.done v, ks) := by
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ f ih =>
    intro env e v ks h
    cases e with
    | val w =>
      simp only [evalDirect, Option.some.injEq] at h; subst h
      exact .step rfl .refl
    | var i =>
      simp only [evalDirect] at h
      exact .step (by simp [trampStep, evalStep, h]) .refl
    | add a b =>
      simp only [evalDirect, bind, Option.bind] at h
      cases ha : evalDirect prog f env a with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h
        cases hb : evalDirect prog f env b with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h
          cases va with
          | nat x =>
            cases vb with
            | nat y =>
              simp only [Option.some.injEq] at h; subst h
              have s1 : TrampSteps prog (.bounce env (.add a b) none, ks)
                                        (.bounce env a (some (.addL env b)), ks) := .step rfl .refl
              have s2 : TrampSteps prog (.bounce env a (some (.addL env b)), ks)
                                        (.done (.nat x), .addL env b :: ks) := by
                have ha' := ih env a (.nat x) (.addL env b :: ks) ha
                cases ha' with
                | step hst hrest =>
                  simp only [trampStep, Option.some.injEq] at hst; subst hst
                  exact .step rfl hrest
              have s3 : TrampSteps prog (.done (.nat x), .addL env b :: ks)
                                        (.bounce env b (some (.addR (.nat x))), ks) := .step rfl .refl
              have s4 : TrampSteps prog (.bounce env b (some (.addR (.nat x))), ks)
                                        (.done (.nat y), .addR (.nat x) :: ks) := by
                have hb' := ih env b (.nat y) (.addR (.nat x) :: ks) hb
                cases hb' with
                | step hst hrest =>
                  simp only [trampStep, Option.some.injEq] at hst; subst hst
                  exact .step rfl hrest
              exact trampSteps_trans s1 (trampSteps_trans s2 (trampSteps_trans s3 (trampSteps_trans s4 (.step rfl .refl))))
            | _ => cases h
          | _ => cases h
    | cons hd tl =>
      simp only [evalDirect, bind, Option.bind] at h
      cases ha : evalDirect prog f env hd with
      | none => rw [ha] at h; cases h
      | some vh =>
        rw [ha] at h
        cases hb : evalDirect prog f env tl with
        | none => rw [hb] at h; cases h
        | some vt =>
          rw [hb] at h; simp only [Option.some.injEq] at h; subst h
          have s1 : TrampSteps prog (.bounce env (.cons hd tl) none, ks)
                                    (.bounce env hd (some (.consL env tl)), ks) := .step rfl .refl
          have s2 : TrampSteps prog (.bounce env hd (some (.consL env tl)), ks)
                                    (.done vh, .consL env tl :: ks) := by
            cases ih env hd vh (.consL env tl :: ks) ha with
            | step hst hrest =>
              simp only [trampStep, Option.some.injEq] at hst; subst hst
              exact .step rfl hrest
          have s3 : TrampSteps prog (.done vh, .consL env tl :: ks)
                                    (.bounce env tl (some (.consR vh)), ks) := .step rfl .refl
          have s4 : TrampSteps prog (.bounce env tl (some (.consR vh)), ks)
                                    (.done vt, .consR vh :: ks) := by
            cases ih env tl vt (.consR vh :: ks) hb with
            | step hst hrest =>
              simp only [trampStep, Option.some.injEq] at hst; subst hst
              exact .step rfl hrest
          exact trampSteps_trans s1 (trampSteps_trans s2 (trampSteps_trans s3 (trampSteps_trans s4 (.step rfl .refl))))
    | ifZero s z su =>
      simp only [evalDirect, bind, Option.bind] at h
      cases hs : evalDirect prog f env s with
      | none => rw [hs] at h; cases h
      | some vs =>
        rw [hs] at h
        have s1 : TrampSteps prog (.bounce env (.ifZero s z su) none, ks)
                                  (.bounce env s (some (.ifZ env z su)), ks) := .step rfl .refl
        have s2 : TrampSteps prog (.bounce env s (some (.ifZ env z su)), ks)
                                  (.done vs, .ifZ env z su :: ks) := by
          cases ih env s vs (.ifZ env z su :: ks) hs with
          | step hst hrest =>
            simp only [trampStep, Option.some.injEq] at hst; subst hst
            exact .step rfl hrest
        cases vs with
        | nat n =>
          cases n with
          | zero =>
            exact trampSteps_trans s1 (trampSteps_trans s2 (.step rfl (ih env z v ks h)))
          | succ n =>
            exact trampSteps_trans s1 (trampSteps_trans s2 (.step rfl (ih (.nat n :: env) su v ks h)))
        | _ => cases h
    | matchList s ni co =>
      simp only [evalDirect, bind, Option.bind] at h
      cases hs : evalDirect prog f env s with
      | none => rw [hs] at h; cases h
      | some vs =>
        rw [hs] at h
        have s1 : TrampSteps prog (.bounce env (.matchList s ni co) none, ks)
                                  (.bounce env s (some (.matL env ni co)), ks) := .step rfl .refl
        have s2 : TrampSteps prog (.bounce env s (some (.matL env ni co)), ks)
                                  (.done vs, .matL env ni co :: ks) := by
          cases ih env s vs (.matL env ni co :: ks) hs with
          | step hst hrest =>
            simp only [trampStep, Option.some.injEq] at hst; subst hst
            exact .step rfl hrest
        cases vs with
        | nil =>
          exact trampSteps_trans s1 (trampSteps_trans s2 (.step rfl (ih env ni v ks h)))
        | cons hd tl =>
          exact trampSteps_trans s1 (trampSteps_trans s2 (.step rfl (ih (tl :: hd :: env) co v ks h)))
        | _ => cases h
    | letIn rhs body =>
      simp only [evalDirect, bind, Option.bind] at h
      cases hr : evalDirect prog f env rhs with
      | none => rw [hr] at h; cases h
      | some vr =>
        rw [hr] at h
        have s1 : TrampSteps prog (.bounce env (.letIn rhs body) none, ks)
                                  (.bounce env rhs (some (.letK env body)), ks) := .step rfl .refl
        have s2 : TrampSteps prog (.bounce env rhs (some (.letK env body)), ks)
                                  (.done vr, .letK env body :: ks) := by
          cases ih env rhs vr (.letK env body :: ks) hr with
          | step hst hrest =>
            simp only [trampStep, Option.some.injEq] at hst; subst hst
            exact .step rfl hrest
        exact trampSteps_trans s1 (trampSteps_trans s2 (.step rfl (ih (vr :: env) body v ks h)))
    | call fn arg =>
      simp only [evalDirect, bind, Option.bind] at h
      cases ha : evalDirect prog f env arg with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h
        have s1 : TrampSteps prog (.bounce env (.call fn arg) none, ks)
                                  (.bounce env arg (some (.callK fn)), ks) := .step rfl .refl
        have s2 : TrampSteps prog (.bounce env arg (some (.callK fn)), ks)
                                  (.done va, .callK fn :: ks) := by
          cases ih env arg va (.callK fn :: ks) ha with
          | step hst hrest =>
            simp only [trampStep, Option.some.injEq] at hst; subst hst
            exact .step rfl hrest
        exact trampSteps_trans s1 (trampSteps_trans s2 (.step rfl (ih [va] (prog fn) v ks h)))
    | tailCall fn arg =>
      simp only [evalDirect, bind, Option.bind] at h
      cases ha : evalDirect prog f env arg with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h
        have s1 : TrampSteps prog (.bounce env (.tailCall fn arg) none, ks)
                                  (.bounce env arg (some (.tailK fn)), ks) := .step rfl .refl
        have s2 : TrampSteps prog (.bounce env arg (some (.tailK fn)), ks)
                                  (.done va, .tailK fn :: ks) := by
          cases ih env arg va (.tailK fn :: ks) ha with
          | step hst hrest =>
            simp only [trampStep, Option.some.injEq] at hst; subst hst
            exact .step rfl hrest
        exact trampSteps_trans s1 (trampSteps_trans s2 (.step rfl (ih [va] (prog fn) v ks h)))

-- ============================================================================
-- 4. Backward Soundness: CPS Trampoline → Direct Evaluation
-- ============================================================================

-- Semantic denotation of a continuation stack `ks` applied to an incoming value `v`.
inductive EvalCont (prog : Prog) : Val → List ContFrame → Val → Prop
  | nil : EvalCont prog v [] v
  | addL {env b va vb res ks} :
      (∃ f, evalDirect prog f env b = some vb) →
      EvalCont prog vb (.addR va :: ks) res →
      EvalCont prog va (.addL env b :: ks) res
  | addR {x y res ks} :
      EvalCont prog (.nat (x + y)) ks res →
      EvalCont prog (.nat y) (.addR (.nat x) :: ks) res
  | consL {env t vh vt res ks} :
      (∃ f, evalDirect prog f env t = some vt) →
      EvalCont prog vt (.consR vh :: ks) res →
      EvalCont prog vh (.consL env t :: ks) res
  | consR {vh vt res ks} :
      EvalCont prog (.cons vh vt) ks res →
      EvalCont prog vt (.consR vh :: ks) res
  | ifZ_zero {env z su vz res ks} :
      (∃ f, evalDirect prog f env z = some vz) →
      EvalCont prog vz ks res →
      EvalCont prog (.nat 0) (.ifZ env z su :: ks) res
  | ifZ_succ {env z su n vs res ks} :
      (∃ f, evalDirect prog f (.nat n :: env) su = some vs) →
      EvalCont prog vs ks res →
      EvalCont prog (.nat (n + 1)) (.ifZ env z su :: ks) res
  | matL_nil {env ni co vn res ks} :
      (∃ f, evalDirect prog f env ni = some vn) →
      EvalCont prog vn ks res →
      EvalCont prog .nil (.matL env ni co :: ks) res
  | matL_cons {env ni co hd tl vc res ks} :
      (∃ f, evalDirect prog f (tl :: hd :: env) co = some vc) →
      EvalCont prog vc ks res →
      EvalCont prog (.cons hd tl) (.matL env ni co :: ks) res
  | letK {env body vr vb res ks} :
      (∃ f, evalDirect prog f (vr :: env) body = some vb) →
      EvalCont prog vb ks res →
      EvalCont prog vr (.letK env body :: ks) res
  | callK {fn va vr res ks} :
      (∃ f, evalDirect prog f [va] (prog fn) = some vr) →
      EvalCont prog vr ks res →
      EvalCont prog va (.callK fn :: ks) res
  | tailK {fn va vr res ks} :
      (∃ f, evalDirect prog f [va] (prog fn) = some vr) →
      EvalCont prog vr ks res →
      EvalCont prog va (.tailK fn :: ks) res

def StepSound (prog : Prog) (res : Val) : TrampolineStep → List ContFrame → Prop
  | .stuck, _ => False
  | .done v, ks => EvalCont prog v ks res
  | .bounce env e none, ks => ∃ v, (∃ f, evalDirect prog f env e = some v) ∧ EvalCont prog v ks res
  | .bounce env e (some k), ks => ∃ v, (∃ f, evalDirect prog f env e = some v) ∧ EvalCont prog v (k :: ks) res

theorem evalStep_sound_rev {prog : Prog} {env : Env} {e : Expr} {ks : List ContFrame} {res : Val}
    (h : StepSound prog res (evalStep env e) ks) :
    ∃ v, (∃ f, evalDirect prog f env e = some v) ∧ EvalCont prog v ks res := by
  cases e with
  | val w => exact ⟨w, ⟨1, rfl⟩, h⟩
  | var i =>
    simp only [evalStep] at h
    cases hi : env[i]? with
    | none => rw [hi] at h; exact False.elim h
    | some w => rw [hi] at h; exact ⟨w, ⟨1, by simp [evalDirect, hi]⟩, h⟩
  | add a b =>
    obtain ⟨va, ⟨fa, ha⟩, hkc⟩ := h
    cases hkc with
    | addL hb hkc2 =>
      obtain ⟨fb, hb⟩ := hb
      cases hkc2 with
      | addR hrest =>
        refine ⟨.nat (_ + _), ⟨max fa fb + 1, ?_⟩, hrest⟩
        simp [evalDirect, evalDirect_mono (Nat.le_max_left fa fb) ha,
              evalDirect_mono (Nat.le_max_right fa fb) hb]
  | cons hd tl =>
    obtain ⟨vh, ⟨fh, hh⟩, hkc⟩ := h
    cases hkc with
    | consL ht hkc2 =>
      obtain ⟨ft, ht⟩ := ht
      cases hkc2 with
      | consR hrest =>
        refine ⟨.cons vh _, ⟨max fh ft + 1, ?_⟩, hrest⟩
        simp [evalDirect, evalDirect_mono (Nat.le_max_left fh ft) hh,
              evalDirect_mono (Nat.le_max_right fh ft) ht]
  | ifZero s z su =>
    obtain ⟨vs, ⟨fs, hs⟩, hkc⟩ := h
    cases hkc with
    | ifZ_zero hz hrest =>
      obtain ⟨fz, hz⟩ := hz
      refine ⟨_, ⟨max fs fz + 1, ?_⟩, hrest⟩
      simp [evalDirect, evalDirect_mono (Nat.le_max_left fs fz) hs,
            evalDirect_mono (Nat.le_max_right fs fz) hz]
    | ifZ_succ hsu hrest =>
      obtain ⟨fsu, hsu⟩ := hsu
      refine ⟨_, ⟨max fs fsu + 1, ?_⟩, hrest⟩
      simp [evalDirect, evalDirect_mono (Nat.le_max_left fs fsu) hs,
            evalDirect_mono (Nat.le_max_right fs fsu) hsu]
  | matchList s ni co =>
    obtain ⟨vs, ⟨fs, hs⟩, hkc⟩ := h
    cases hkc with
    | matL_nil hni hrest =>
      obtain ⟨fni, hni⟩ := hni
      refine ⟨_, ⟨max fs fni + 1, ?_⟩, hrest⟩
      simp [evalDirect, evalDirect_mono (Nat.le_max_left fs fni) hs,
            evalDirect_mono (Nat.le_max_right fs fni) hni]
    | matL_cons hco hrest =>
      obtain ⟨fco, hco⟩ := hco
      refine ⟨_, ⟨max fs fco + 1, ?_⟩, hrest⟩
      simp [evalDirect, evalDirect_mono (Nat.le_max_left fs fco) hs,
            evalDirect_mono (Nat.le_max_right fs fco) hco]
  | letIn rhs body =>
    obtain ⟨vr, ⟨fr, hr⟩, hkc⟩ := h
    cases hkc with
    | letK hb hrest =>
      obtain ⟨fb, hb⟩ := hb
      refine ⟨_, ⟨max fr fb + 1, ?_⟩, hrest⟩
      simp [evalDirect, evalDirect_mono (Nat.le_max_left fr fb) hr,
            evalDirect_mono (Nat.le_max_right fr fb) hb]
  | call fn arg =>
    obtain ⟨va, ⟨fa, ha⟩, hkc⟩ := h
    cases hkc with
    | callK hb hrest =>
      obtain ⟨fb, hb⟩ := hb
      refine ⟨_, ⟨max fa fb + 1, ?_⟩, hrest⟩
      simp [evalDirect, evalDirect_mono (Nat.le_max_left fa fb) ha,
            evalDirect_mono (Nat.le_max_right fa fb) hb]
  | tailCall fn arg =>
    obtain ⟨va, ⟨fa, ha⟩, hkc⟩ := h
    cases hkc with
    | tailK hb hrest =>
      obtain ⟨fb, hb⟩ := hb
      refine ⟨_, ⟨max fa fb + 1, ?_⟩, hrest⟩
      simp [evalDirect, evalDirect_mono (Nat.le_max_left fa fb) ha,
            evalDirect_mono (Nat.le_max_right fa fb) hb]

theorem applyFrame_sound_rev {prog : Prog} {v : Val} {k : ContFrame} {ks : List ContFrame} {res : Val}
    (h : StepSound prog res (applyFrame prog v k) ks) :
    EvalCont prog v (k :: ks) res := by
  cases k with
  | addL env b =>
    obtain ⟨vb, hb, hkc⟩ := h; exact .addL hb hkc
  | addR va =>
    cases va with
    | nat x =>
      cases v with
      | nat y => exact .addR h
      | _ => exact False.elim h
    | _ => exact False.elim h
  | consL env t =>
    obtain ⟨vt, ht, hkc⟩ := h; exact .consL ht hkc
  | consR vh => exact .consR h
  | ifZ env z su =>
    cases v with
    | nat n =>
      cases n with
      | zero => obtain ⟨vz, hz, hkc⟩ := h; exact .ifZ_zero hz hkc
      | succ n => obtain ⟨vs, hs, hkc⟩ := h; exact .ifZ_succ hs hkc
    | _ => exact False.elim h
  | matL env ni co =>
    cases v with
    | nil => obtain ⟨vn, hn, hkc⟩ := h; exact .matL_nil hn hkc
    | cons hd tl => obtain ⟨vc, hc, hkc⟩ := h; exact .matL_cons hc hkc
    | _ => exact False.elim h
  | letK env body =>
    obtain ⟨vb, hb, hkc⟩ := h; exact .letK hb hkc
  | callK fn =>
    obtain ⟨vr, hr, hkc⟩ := h; exact .callK hr hkc
  | tailK fn =>
    obtain ⟨vr, hr, hkc⟩ := h; exact .tailK hr hkc

theorem runLoop_to_stepSound (prog : Prog) (steps : Nat) :
    ∀ (t : TrampolineStep) (ks : List ContFrame) (res : Val),
      runLoop prog steps t ks = some res → StepSound prog res t ks := by
  induction steps with
  | zero => intro _ _ _ h; cases h
  | succ s ih =>
    intro t ks res h
    cases t with
    | stuck => cases h
    | done v =>
      cases ks with
      | nil => simp only [runLoop, Option.some.injEq] at h; subst h; exact .nil
      | cons k ks => exact applyFrame_sound_rev (ih _ ks res h)
    | bounce env e ok =>
      cases ok with
      | none => exact evalStep_sound_rev (ih _ ks res h)
      | some k => exact evalStep_sound_rev (ih _ (k :: ks) res h)

-- Main Theorem 1: Exact Semantic Equivalence between Direct-Style Evaluation & CPS Trampoline!
theorem cps_trampoline_equiv (prog : Prog) (env : Env) (e : Expr) (v : Val) :
    (∃ fuel, evalDirect prog fuel env e = some v) ↔
    (∃ steps, runLoop prog steps (.bounce env e none) [] = some v) := by
  constructor
  · rintro ⟨fuel, h⟩
    exact trampSteps_to_runLoop (direct_to_trampSteps prog fuel env e v [] h)
  · rintro ⟨steps, h⟩
    obtain ⟨w, hw, hcont⟩ := runLoop_to_stepSound prog steps (.bounce env e none) [] v h
    cases hcont
    exact hw

-- ============================================================================
-- 5. Bounded O(1) Host Call-Stack Depth (`cps_host_stack_O1`)
-- ============================================================================

-- Exact host call-stack depth of `runLoop` (loop frame = 1, non-recursive `evalStep` /
-- `applyFrame` dispatch adds at most +1, tail iteration reuses the single loop frame!).
def evalStepHostDepth : Nat := 1
def applyFrameHostDepth : Nat := 1

def loopHostDepth (prog : Prog) : Nat → TrampolineStep → List ContFrame → Nat
  | 0,     _,                      _       => 1
  | _ + 1, .stuck,                 _       => 1
  | _ + 1, .done _,                []      => 1
  | s + 1, .done v,                k :: ks =>
    max (1 + applyFrameHostDepth) (loopHostDepth prog s (applyFrame prog v k) ks)
  | s + 1, .bounce env e none,     ks      =>
    max (1 + evalStepHostDepth) (loopHostDepth prog s (evalStep env e) ks)
  | s + 1, .bounce env e (some k), ks      =>
    max (1 + evalStepHostDepth) (loopHostDepth prog s (evalStep env e) (k :: ks))

-- Main Theorem 2: Strict O(1) host call-stack bound (≤ 2 frames) for ANY recursion depth N!
theorem cps_host_stack_O1 (prog : Prog) (steps : Nat) (cur : TrampolineStep) (stk : List ContFrame) :
    loopHostDepth prog steps cur stk ≤ 2 := by
  induction steps generalizing cur stk with
  | zero => exact Nat.le_succ 1
  | succ s ih =>
    cases cur with
    | stuck => exact Nat.le_succ 1
    | done v =>
      cases stk with
      | nil => exact Nat.le_succ 1
      | cons k ks =>
        exact Nat.max_le.2 ⟨Nat.le_refl 2, ih (applyFrame prog v k) ks⟩
    | bounce env e ok =>
      cases ok with
      | none => exact Nat.max_le.2 ⟨Nat.le_refl 2, ih (evalStep env e) stk⟩
      | some k => exact Nat.max_le.2 ⟨Nat.le_refl 2, ih (evalStep env e) (k :: stk)⟩

-- ============================================================================
-- 6. Concrete Deep Non-Tail Witness (`nontail_sum N` for arbitrary N, incl. N = 250,000)
-- ============================================================================

-- Mirrors `nontail_sum` from `tests/compile/js_deep_cps.bend`:
--   def nontail_sum(n) = if n == 0 then 0 else 1 + nontail_sum(n - 1)
def nontailSumProg : Prog :=
  fun _ => .ifZero (.var 0) (.val (.nat 0)) (.add (.val (.nat 1)) (.call 0 (.var 0)))

theorem nontailSum_direct (n : Nat) :
    evalDirect nontailSumProg (3 * n + 3) [.nat n] (nontailSumProg 0) = some (.nat n) ∧
    n + 1 ≤ directStackDepth nontailSumProg (3 * n + 3) [.nat n] (nontailSumProg 0) := by
  induction n with
  | zero =>
    constructor
    · rfl
    · decide
  | succ n ih =>
    obtain ⟨hev, hdep⟩ := ih
    have hstep : 3 * (n + 1) + 3 = (3 * n + 3) + 3 := by omega
    rw [hstep]
    constructor
    · change (do
        match ← evalDirect nontailSumProg ((3 * n + 3) + 2) [.nat (n + 1)] (.var 0) with
        | .nat 0 => evalDirect nontailSumProg ((3 * n + 3) + 2) [.nat (n + 1)] (.val (.nat 0))
        | .nat (k + 1) =>
          evalDirect nontailSumProg ((3 * n + 3) + 2) [.nat k, .nat (n + 1)]
            (.add (.val (.nat 1)) (.call 0 (.var 0)))
        | _ => none) = some (.nat (n + 1))
      have hv0 : evalDirect nontailSumProg ((3 * n + 3) + 2) [.nat (n + 1)] (.var 0) = some (.nat (n + 1)) := rfl
      have hv1 : evalDirect nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.val (.nat 1)) = some (.nat 1) := rfl
      have hv2 : evalDirect nontailSumProg (3 * n + 3) [.nat n, .nat (n + 1)] (.var 0) = some (.nat n) := rfl
      simp only [hv0, bind, Option.bind]
      change (do
        let va ← evalDirect nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.val (.nat 1))
        let vb ← evalDirect nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.call 0 (.var 0))
        match va, vb with
        | Val.nat x, Val.nat y => some (Val.nat (x + y))
        | _, _ => none) = some (.nat (n + 1))
      have hcall : evalDirect nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.call 0 (.var 0)) = some (.nat n) := by
        change (do
          let va ← evalDirect nontailSumProg (3 * n + 3) [.nat n, .nat (n + 1)] (.var 0)
          evalDirect nontailSumProg (3 * n + 3) [va] (nontailSumProg 0)) = some (.nat n)
        simp only [hv2, bind, Option.bind, hev]
      simp only [hv1, hcall, bind, Option.bind]
      congr 1; congr 1; omega
    · have hcall_dep : directStackDepth nontailSumProg (3 * n + 3) [.nat n] (nontailSumProg 0) + 1 ≤
          directStackDepth nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.call 0 (.var 0)) := by
        change directStackDepth nontailSumProg (3 * n + 3) [.nat n] (nontailSumProg 0) + 1 ≤
          1 + max (directStackDepth nontailSumProg (3 * n + 3) [.nat n, .nat (n + 1)] (.var 0))
                  (directStackDepth nontailSumProg (3 * n + 3) [.nat n] (nontailSumProg 0))
        omega
      have hadd_dep : directStackDepth nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.call 0 (.var 0)) + 1 ≤
          directStackDepth nontailSumProg ((3 * n + 3) + 2) [.nat n, .nat (n + 1)] (.add (.val (.nat 1)) (.call 0 (.var 0))) := by
        change directStackDepth nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.call 0 (.var 0)) + 1 ≤
          1 + max (directStackDepth nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.val (.nat 1)))
                  (directStackDepth nontailSumProg ((3 * n + 3) + 1) [.nat n, .nat (n + 1)] (.call 0 (.var 0)))
        omega
      have hif_dep : directStackDepth nontailSumProg ((3 * n + 3) + 2) [.nat n, .nat (n + 1)] (.add (.val (.nat 1)) (.call 0 (.var 0))) + 1 ≤
          directStackDepth nontailSumProg ((3 * n + 3) + 3) [.nat (n + 1)] (nontailSumProg 0) := by
        change directStackDepth nontailSumProg ((3 * n + 3) + 2) [.nat n, .nat (n + 1)] (.add (.val (.nat 1)) (.call 0 (.var 0))) + 1 ≤
          1 + max (directStackDepth nontailSumProg ((3 * n + 3) + 2) [.nat (n + 1)] (.var 0))
                  (directStackDepth nontailSumProg ((3 * n + 3) + 2) [.nat n, .nat (n + 1)] (.add (.val (.nat 1)) (.call 0 (.var 0))))
        omega
      omega

-- For ANY recursion depth N (e.g. N = 250,000): direct stack is Ω(N), CPS trampoline computes
-- the EXACT same `Val.nat N` in host stack depth ≤ 2!
theorem nontailSum_deep_separation (n : Nat) :
    (∃ steps, runLoop nontailSumProg steps (.bounce [.nat n] (nontailSumProg 0) none) [] = some (.nat n) ∧
              loopHostDepth nontailSumProg steps (.bounce [.nat n] (nontailSumProg 0) none) [] ≤ 2) ∧
    n + 1 ≤ directStackDepth nontailSumProg (3 * n + 3) [.nat n] (nontailSumProg 0) := by
  obtain ⟨hev, hdep⟩ := nontailSum_direct n
  obtain ⟨steps, hrun⟩ := (cps_trampoline_equiv nontailSumProg [.nat n] (nontailSumProg 0) (.nat n)).1
    ⟨3 * n + 3, hev⟩
  exact ⟨⟨steps, hrun, cps_host_stack_O1 nontailSumProg steps _ []⟩, hdep⟩

end Runtime.JsCps
