import BendCore.Spec

open Quan Term

theorem up_sub_ren : Subst.up σ ∘ Ren.up r = Subst.up (σ ∘ r) := by
  funext i; cases i <;> rfl

theorem sub_ren (t : Term) : sub σ (ren r t) = sub (σ ∘ r) t := by
  induction t generalizing σ r <;> simp [ren, sub, up_sub_ren, *]

theorem up_ren_sub : ren (Ren.up r) ∘ Subst.up σ = Subst.up (ren r ∘ σ) := by
  funext i; cases i; rfl; simp [Subst.up, ren_ren]; rfl

theorem ren_sub (t : Term) :
    ren r (sub σ t) = sub (ren r ∘ σ) t := by
  induction t generalizing σ r <;> simp [ren, sub, ← up_ren_sub, *]

theorem up_sub : sub (Subst.up τ) ∘ Subst.up σ = Subst.up (sub τ ∘ σ) := by
  funext i; cases i; rfl; simp [Subst.up, sub_ren, ren_sub]; rfl

theorem sub_sub (t : Term) :
    sub τ (sub σ t) = sub (sub τ ∘ σ) t := by
  induction t generalizing σ τ <;> simp [sub, ← up_sub, *]

theorem up_var : Subst.up Var = Var := by
  funext i; cases i <;> rfl

theorem sub_var (t : Term) : sub Var t = t := by
  induction t <;> simp [sub, up_var, *]

theorem ren_as_sub (t : Term) : ren r t = sub (Var ∘ r) t := by
  rw [← sub_ren, sub_var]

-- a term that r fixes is fixed by s, if s fixes r's fixed points
theorem ren_fix (t : Term) : ren r t = t → (∀ i, r i = i → s i = Var i) →
    sub s t = t := by
  have hu {r s} (h : ∀ i, r i = i → s i = Var i) i : Ren.up r i = i → Subst.up s i = Var i := by
    cases i <;> simp_all [Ren.up, Subst.up, ren]
  induction t generalizing r s <;> simp [ren, sub] <;> intros <;> apply_rules [hu, And.intro]

-- the closedness test of Def.check
theorem ren_closed : ren Nat.succ t = t → Closed t :=
  fun h _ => ren_fix t h fun _ _ => by omega

theorem inst_sub : sub σ (inst f v) =
    inst (sub (Subst.up σ) f) (sub σ v) := by
  simp only [inst, sub_sub]; congr 1; funext i
  cases i; rfl; simp [Subst.up, sub_ren]; exact (sub_var _).symm

theorem sub_succ : sub (Subst.up σ) (ren Nat.succ t) = ren Nat.succ (sub σ t) := by
  rw [sub_ren, ren_sub]; rfl

theorem pick_inst : inst (ren (Ren.pick i) T) (Var i) = T := by
  have : Subst.one (Var i) ∘ Ren.pick i = Var := by
    funext j; simp [Ren.pick]; split <;> simp_all [Subst.one]
  rw [inst, sub_ren, this, sub_var]

theorem unspine_spine : unspine (spine t xs) [] = unspine t xs := by
  induction xs generalizing t; rfl; apply_assumption

-- a checker context, declaratively: a let variable is its value
def Ctx.drop : Ctx → Subst
  | [] => Var
  | (_, some v) :: c => Term.sub (Ctx.drop c) ∘ Subst.one v
  | (_, none) :: c => Subst.up (Ctx.drop c)

def Ctx.decl : Ctx → List Term
  | [] => []
  | (_, some _) :: c => Ctx.decl c
  | (A, none) :: c => Term.sub (Ctx.drop c) A :: Ctx.decl c

theorem drop_sub (c : Ctx) : sub (Ctx.drop c) ∘ Ctx.sub c = Ctx.drop c := by
  induction c; rfl
  rename_i e c ih; funext i; obtain ⟨_, _ | v⟩ := e <;> cases i <;> simp [Ctx.sub, sub_ren]; rfl
  exact (ren_sub _).symm.trans (congrArg _ (congrFun ih _))
  exact (sub_sub _).trans (congrArg (sub · v) ih)
  exact congrFun ih _

-- the checker's zeta vanishes under Ctx.drop
theorem zeta_drop : sub (Ctx.drop c) (Ctx.zeta c t) = sub (Ctx.drop c) t := by
  unfold Ctx.zeta; split <;> simp [sub_sub, drop_sub]


theorem table_at : ((Book.table n ds)[k]?).map (·.1) = (ds.findIdx? (·.k == k)).map (· + n) ∧
    ((Book.table n ds)[k]?).map (·.2) = ds.find? (·.k == k) := by
  induction ds generalizing n <;> try by_cases ‹Def›.k = k
  all_goals simp_all [Book.table, Std.HashMap.getElem?_insert, List.findIdx?_cons,
      Option.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem get_find : Book.get bk k = bk.defs.find? (·.k == k) := by
  simpa [Book.get, bk.ok] using (table_at (n := 0)).2

theorem index_find : Book.index bk k = bk.defs.findIdx? (·.k == k) := by
  simpa [Book.index, bk.ok] using (table_at (n := 0)).1

theorem index_lt (h : Book.index bk k = some j) : j < bk.length := by
  rw [index_find] at h; exact (List.findIdx?_eq_some_iff_findIdx_eq.1 h).1


theorem index_of_get (h : Book.get bk k = some d) : ∃ i, Book.index bk k = some i :=
  Option.isSome_iff_exists.1 (by simpa [Book.index, Book.get] using congrArg Option.isSome h)


-- Reusable de Bruijn renaming/substitution normalization tactic.
macro "bend_subst" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [up_ren, ren_ren, up_sub_ren, sub_ren, up_ren_sub, ren_sub,
    up_sub, sub_sub, up_var, sub_var, inst_sub, sub_succ, pick_inst, unspine_spine] $[$l]?)
