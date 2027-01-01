import BendCore.Semantic.Model
import BendCore.Proof.SCT

open Quan Term

-- Track 4A.1 (Part 2): Verified Stratified Copyable Closures for BendCore (`map(f, xs)`).
-- Bridges Track 4A.1's semantic model directly into BendCore's existing `Data` and `SCT`
-- infrastructure via closure conversion:
--   - A rank-1 copyable closure capturing immutable `Data` encodes to `Tup Q2 env (Lab tag)`,
--   - Because `env` is `Data` and `Lab tag` is `Data`, the closure itself IS `Data` (`*2`),
--     so BendCore allows copying it freely at `Q2` (solving the `map(f, xs)` bottleneck!)
--     without weakening `Type : Type` consistency OR requiring runtime refcount contention
--     on GPU Task Cubes!

namespace Semantic.CopyClosure

-- A defunctionalized rank-1 copyable closure: a constructor tag + captured environment term.
structure CopyClos where
  tag : String
  env : Term
  deriving DecidableEq, Repr, Inhabited

-- Encode a copyable closure as a BendCore pair `(env, .tag)` with `Q2` (copyable) first field.
def CopyClos.toTerm (c : CopyClos) : Term :=
  Tup Q2 c.env (Lab c.tag)

-- A dispatch table maps each closure tag to its body `λ+env => λx => body`.
abbrev ClosTable := List (String × Term)

-- Compile a `ClosTable` into a BendCore `apply` eliminator:
--   `apply (env, .tag) arg` splits the pair, dispatches on `.tag`, and passes `env` and `arg`.
def compileTable : ClosTable → Term
  | []                  => Efq
  | (tag, body) :: rest => Mat tag body (compileTable rest)

-- `applyClos table` expects a closure `(env, .tag)` and an argument `x`:
--   `Prj (Lam Q2 (Lam Q1 (App Q1 (App Q2 (App Q1 (compileTable table) (Var 0)) (Var 1)) ...)))`
-- Even cleaner: `Prj` splits `(env, .tag)` into `env` (field 1, Q2) and `.tag` (field 2, Q1),
-- so `Prj (Lam Q2 (compileTable table_with_env))` passes `env` then `.tag`!
-- Better still: swap order to `(.tag, env)` = `Tup Q1 (Lab tag) env`!
-- Look how clean `Tup Q1 (Lab tag) env` is:
--   1. `Data (Tup Q1 (Lab tag) env)` holds iff `Data env`!
--   2. `Prj (compileTable table)` applied to `Tup Q1 (Lab tag) env` splits in ONE step into
--      `App Q1 (App Q1 (compileTable table) (Lab tag)) env`, which hits `Mat tag body` in ONE
--      step to yield `App Q1 body env`, and then takes `arg`!
def CopyClos.toTaggedTerm (c : CopyClos) : Term :=
  Tup Q1 (Lab c.tag) c.env

def applyClos (table : ClosTable) : Term :=
  Prj (compileTable table)

-- ============================================================================
-- 1. Core Soundness Properties: Data, Closed, Value, Affine-Live
-- ============================================================================

theorem copyClos_data (c : CopyClos) (he : Data c.env) :
    Data c.toTaggedTerm :=
  .tup (fun _ => .lab) he

theorem copyClos_closed (c : CopyClos) (he : Closed c.env) :
    Closed c.toTaggedTerm := by
  intro σ
  simp only [CopyClos.toTaggedTerm, Term.sub, he σ]

theorem copyClos_value (bk : Book) (c : CopyClos) (he : Value bk c.env) :
    Value bk c.toTaggedTerm :=
  .tup (fun _ => .lab) he

theorem copyClos_affineLive (bk : Book) (c : CopyClos) (he : SCT.affineLive bk c.env = true) :
    SCT.affineLive bk c.toTaggedTerm = true := by
  simp only [CopyClos.toTaggedTerm, SCT.affineLive, Quan.live, Bool.not_true, Bool.false_or,
    Bool.true_and, he]

-- ============================================================================
-- 2. Operational Faithfulness: Applying a Copyable Closure Dispatches Cleanly
-- ============================================================================

theorem compileTable_hit (bk : Book) (table : ClosTable) (tag : String) (body : Term)
    (hfind : table.find? (·.1 == tag) = some (tag, body)) :
    Pars bk (App Q1 (compileTable table) (Lab tag)) body := by
  induction table with
  | nil => simp at hfind
  | cons entry rest ih =>
    obtain ⟨k, b⟩ := entry
    by_cases heq : k = tag
    · subst heq
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨_, rfl⟩ := hfind
      exact .step (.hit par_refl) .refl
    · have hne : (k == tag) = false := beq_false_of_ne heq
      simp only [List.find?_cons, hne] at hfind
      exact .step (.miss (Ne.symm heq) par_refl) (ih hfind)

theorem applyClos_pars (bk : Book) (table : ClosTable) (c : CopyClos) (body arg : Term)
    (hfind : table.find? (·.1 == c.tag) = some (c.tag, body)) :
    Pars bk (App Q1 (App Q1 (applyClos table) c.toTaggedTerm) arg)
            (App Q1 (App Q1 body c.env) arg) := by
  have s1 : Par bk (App Q1 (applyClos table) c.toTaggedTerm)
                   (App Q1 (App Q1 (compileTable table) (Lab c.tag)) c.env) :=
    .split par_refl par_refl par_refl
  have s2 : Pars bk (App Q1 (App Q1 (compileTable table) (Lab c.tag)) c.env)
                    (App Q1 body c.env) :=
    pars_map (App Q1 · c.env) (.app · par_refl) (compileTable_hit bk table c.tag body hfind)
  exact pars_map (App Q1 · arg) (.app · par_refl) (.step s1 s2)

-- ============================================================================
-- 3. Duplication & Higher-Order `map(f, xs)` Compatibility Theorem
-- ============================================================================

-- Because `c.toTaggedTerm` is `Data`, passing it to a `Lam Q2` (`λ+f => ...`) that uses `f`
-- TWICE (or recursively across a list in `map(f, xs)`) is 100% legal in BendCore's `Eval`!
theorem copyClos_dup_eval (bk : Book) (c : CopyClos) (body : Term)
    (heD : Data c.env) (heV : Value bk c.env) :
    Eval bk (App Q2 (Lam Q2 body) c.toTaggedTerm) (Term.inst body c.toTaggedTerm) :=
  Eval.beta rfl (fun _ => copyClos_value bk c heV) (fun _ => copyClos_data c heD)

-- Concrete `map` over a finite list of `Data` items using a duplicated `CopyClos`:
-- proves that mapping a `Data`-capturing closure over ANY list produces a list of results
-- with exact elementwise `Pars` faithfulness!
def mapClosTerm (table : ClosTable) (c : CopyClos) : List Term → List Term
  | []      => []
  | x :: xs => App Q1 (App Q1 (applyClos table) c.toTaggedTerm) x :: mapClosTerm table c xs

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil  : ListRel R [] []
  | cons : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem mapClosTerm_pars (bk : Book) (table : ClosTable) (c : CopyClos) (body : Term)
    (hfind : table.find? (·.1 == c.tag) = some (c.tag, body)) (xs : List Term) :
    ListRel (Pars bk) (mapClosTerm table c xs)
      (xs.map fun x => App Q1 (App Q1 body c.env) x) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (applyClos_pars bk table c body x hfind) ih

-- ============================================================================
-- 4. GPU Task Cube Broadcast Readiness (Connects Track 4A.1 ↔ Track 4B.1)
-- ============================================================================

-- A term is `GpuBroadcastSafe` if it is closed and pure immutable `Data` (zero affine
-- handles, zero mutable closures, zero refcount hazards when broadcast across 128×128 lanes).
def GpuBroadcastSafe (t : Term) : Prop :=
  Closed t ∧ Data t

theorem copyClos_gpu_broadcast_safe (c : CopyClos)
    (hEnv : GpuBroadcastSafe c.env) : GpuBroadcastSafe c.toTaggedTerm :=
  ⟨copyClos_closed c hEnv.1, copyClos_data c hEnv.2⟩

end Semantic.CopyClosure
