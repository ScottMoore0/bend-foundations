import Std.Data.HashMap
import BendCore.Resource

inductive Term where
  | Var (i : Nat)
  | Ref (k : String)
  | Ann (x T : Term)
  | Let (q : Quan) (v f : Term)
  | Typ (q : Term)
  | Min (a b : Term)
  | All (q : Quan) (A B : Term)
  | Lam (q : Quan) (f : Term)
  | App (q : Quan) (f x : Term)
  | Sig (q : Quan) (A B : Term)
  | Tup (q : Quan) (a b : Term)
  | Prj (h : Term)
  | Enu (ks : List String)
  | Lab (k : String)
  | Mat (k : String) (h m : Term)
  | Efq
  | Eql (a b T : Term)
  | Rfl
  | Rwt (e P f : Term)
  deriving DecidableEq, Repr, Inhabited

open Quan Term

-- an opaque def (o) never unfolds; its body is a model, checked with
-- every def transparent, so no other def learns what it computes
structure Def where
  k : String
  T : Term
  v : Term
  o : Bool
  deriving Inhabited

-- each def at its index, from n on (a def's first copy wins)
def Book.table : Nat → List Def → Std.HashMap String (Nat × Def)
  | _, [] => {}
  | n, d :: ds => (Book.table (n + 1) ds).insert d.k (n, d)

-- a Book lists defs, and a def's index orders its live calls; lib is
-- their table, so a lookup is one map read
structure Book where
  defs : List Def
  lib  : Std.HashMap String (Nat × Def)
  ok   : lib = Book.table 0 defs

-- a Ctx lists, innermost first, each variable's type and let value
abbrev Ctx := List (Term × Option Term)

-- an Env lists, innermost first, the values a case tree's λs bound
abbrev Env := List Term

-- an Arg is one spine argument and its quantity
abbrev Arg := Quan × Term

-- a Step is where a walk goes on: a term, its environment and spine
abbrev Step := Term × Env × List Arg

abbrev Ren := Nat → Nat

abbrev Subst := Nat → Term

abbrev Res := Except String

-- a Tag says a variable is the piece of column j at a path: each step,
-- innermost first, takes a pair's first (false) or second (true) field
abbrev Tag := Option (Nat × List Bool)

-- a Guard carries a def's book, its own index, column liveness, var
-- tags, and the labels its matches hit, with their columns and paths
structure Guard where
  book : Book
  self : Nat
  cols : List Bool
  tags : List Tag
  hits : List ((Nat × List Bool) × String)

abbrev Parse := ReaderT ByteArray (StateT Nat (Except String))

-- Constants
-- =========

-- the step budget of each wnf, conv and check (a comparison's rigid and
-- full passes get one each); a native build at -O3 runs it within a 4 GB
-- stack (LEAN_STACK_SIZE_KB=4194304)
def FUEL : Nat := 400000000


-- Type and Data
abbrev T1 : Term := Typ (Lab "Q1")
abbrev T2 : Term := Typ (Lab "Q2")

-- the kind a q binder's domain needs, inside a type of kind K
def Term.kindof : Quan → Term → Term
  | Q0, _ => T1
  | Q1, K => K
  | Q2, _ => T2

-- the labels of a quantity
def QS : List String := ["Q0", "Q1", "Q2"]

-- the meet of two quantities, as far as they are known: .Q2 is its
-- identity and .Q0 absorbs it, on either side, as bend2's
def Term.qmin : Term → Term → Term
  | Lab "Q2", b | b, Lab "Q2" => b
  | Lab "Q0", _ | _, Lab "Q0" => Lab "Q0"
  | Lab "Q1", Lab "Q1" => Lab "Q1"
  | a, b => Min a b

-- a q binder allows n live uses

-- Ren
-- ===

def Ren.up (r : Ren) : Nat → Nat
  | 0     => 0
  | i + 1 => r i + 1

-- moves variable v to index 0, under a new binder
def Ren.pick (v i : Nat) : Nat :=
  if i == v then 0 else i + 1

-- Term
-- ====

def Term.ren (r : Ren) : Term → Term
  | Var i => Var (r i)
  | Ref k => Ref k
  | Ann x T =>
    let x := Term.ren r x
    let T := Term.ren r T
    Ann x T
  | Let q v f =>
    let v := Term.ren r v
    let f := Term.ren (Ren.up r) f
    Let q v f
  | Typ q => Typ (Term.ren r q)
  | Min a b => Min (Term.ren r a) (Term.ren r b)
  | All q A B =>
    let A := Term.ren r A
    let B := Term.ren (Ren.up r) B
    All q A B
  | Lam q f =>
    let f := Term.ren (Ren.up r) f
    Lam q f
  | App q f x =>
    let f := Term.ren r f
    let x := Term.ren r x
    App q f x
  | Sig q A B =>
    let A := Term.ren r A
    let B := Term.ren (Ren.up r) B
    Sig q A B
  | Tup q a b =>
    let a := Term.ren r a
    let b := Term.ren r b
    Tup q a b
  | Prj h =>
    let h := Term.ren r h
    Prj h
  | Enu ks => Enu ks
  | Lab k => Lab k
  | Mat k h m =>
    let h := Term.ren r h
    let m := Term.ren r m
    Mat k h m
  | Efq => Efq
  | Eql a b T =>
    let a := Term.ren r a
    let b := Term.ren r b
    let T := Term.ren r T
    Eql a b T
  | Rfl => Rfl
  | Rwt e P f =>
    let e := Term.ren r e
    let P := Term.ren (Ren.up (Ren.up r)) P
    let f := Term.ren r f
    Rwt e P f

def Term.spine (t : Term) : List Arg → Term
  | []           => t
  | (q, x) :: xs => Term.spine (App q t x) xs

def Term.unspine : Term → List Arg → Term × List Arg
  | App q f x, xs => Term.unspine f ((q, x) :: xs)
  | t,         xs => (t, xs)

-- a λ or a λ-match: a node of a case tree, which takes an argument
def Term.takes : Term → Bool
  | Lam _ _   => true
  | Prj _     => true
  | Mat _ _ _ => true
  | Efq       => true
  | _         => false

-- an argument as it enters a type: a λ goes annotated, so its calls infer
def Term.arg (x A : Term) : Term :=
  if Term.takes x then Ann x A else x

-- a former whose parts may bind a variable
def Term.binds : Term → Bool
  | All .. | Lam .. | Sig .. | Rwt .. => true
  | _ => false

-- a node of a case tree: a λ, a λ-match, or a spine of one on a variable
def Term.node : Term → Bool
  | App _ f (Var _) => Term.takes (Term.unspine f []).1
  | t               => Term.takes t

-- Subst
-- =====

def Subst.up (s : Subst) : Nat → Term
  | 0     => Var 0
  | i + 1 => Term.ren Nat.succ (s i)

def Term.sub (s : Subst) : Term → Term
  | Var i => s i
  | Ref k => Ref k
  | Ann x T =>
    let x := Term.sub s x
    let T := Term.sub s T
    Ann x T
  | Let q v f =>
    let v := Term.sub s v
    let f := Term.sub (Subst.up s) f
    Let q v f
  | Typ q => Typ (Term.sub s q)
  | Min a b => Min (Term.sub s a) (Term.sub s b)
  | All q A B =>
    let A := Term.sub s A
    let B := Term.sub (Subst.up s) B
    All q A B
  | Lam q f =>
    let f := Term.sub (Subst.up s) f
    Lam q f
  | App q f x =>
    let f := Term.sub s f
    let x := Term.sub s x
    App q f x
  | Sig q A B =>
    let A := Term.sub s A
    let B := Term.sub (Subst.up s) B
    Sig q A B
  | Tup q a b =>
    let a := Term.sub s a
    let b := Term.sub s b
    Tup q a b
  | Prj h =>
    let h := Term.sub s h
    Prj h
  | Enu ks => Enu ks
  | Lab k => Lab k
  | Mat k h m =>
    let h := Term.sub s h
    let m := Term.sub s m
    Mat k h m
  | Efq => Efq
  | Eql a b T =>
    let a := Term.sub s a
    let b := Term.sub s b
    let T := Term.sub s T
    Eql a b T
  | Rfl => Rfl
  | Rwt e P f =>
    let e := Term.sub s e
    let P := Term.sub (Subst.up (Subst.up s)) P
    let f := Term.sub s f
    Rwt e P f

-- The CLI runs Term.sub as Term.subz (sub_subz): the same map, but it
-- passes the binder depth d down, so a value shifts once, not once per
-- binder, and a variable costs one lookup, not one per binder.

-- s under d binders
def Subst.lift (s : Subst) (d : Nat) (i : Nat) : Term :=
  if i < d then Var i else if d = 0 then s i else Term.ren (· + d) (s (i - d))

def Term.subk (s : Subst) (d : Nat) : Term → Term
  | Var i => Subst.lift s d i
  | Ref k => Ref k
  | Ann x T =>
    let x := Term.subk s d x
    let T := Term.subk s d T
    Ann x T
  | Let q v f =>
    let v := Term.subk s d v
    let f := Term.subk s (d + 1) f
    Let q v f
  | Typ q => Typ (Term.subk s d q)
  | Min a b => Min (Term.subk s d a) (Term.subk s d b)
  | All q A B =>
    let A := Term.subk s d A
    let B := Term.subk s (d + 1) B
    All q A B
  | Lam q f =>
    let f := Term.subk s (d + 1) f
    Lam q f
  | App q f x =>
    let f := Term.subk s d f
    let x := Term.subk s d x
    App q f x
  | Sig q A B =>
    let A := Term.subk s d A
    let B := Term.subk s (d + 1) B
    Sig q A B
  | Tup q a b =>
    let a := Term.subk s d a
    let b := Term.subk s d b
    Tup q a b
  | Prj h =>
    let h := Term.subk s d h
    Prj h
  | Enu ks => Enu ks
  | Lab k => Lab k
  | Mat k h m =>
    let h := Term.subk s d h
    let m := Term.subk s d m
    Mat k h m
  | Efq => Efq
  | Eql a b T =>
    let a := Term.subk s d a
    let b := Term.subk s d b
    let T := Term.subk s d T
    Eql a b T
  | Rfl => Rfl
  | Rwt e P f =>
    let e := Term.subk s d e
    let P := Term.subk s (d + 2) P
    let f := Term.subk s d f
    Rwt e P f

def Term.subz (s : Subst) (t : Term) : Term :=
  Term.subk s 0 t

theorem up_ren : Ren.up r ∘ Ren.up s = Ren.up (r ∘ s) := by
  funext i; cases i <;> rfl

theorem ren_ren (t : Term) : Term.ren r (Term.ren s t) = Term.ren (r ∘ s) t := by
  induction t generalizing r s <;> simp [Term.ren, up_ren, *]

theorem subk_sub (t : Term) : Term.subk s d t = Term.sub (Subst.lift s d) t := by
  have up d : Subst.up (Subst.lift s d) = Subst.lift s (d + 1) := by
    funext i; cases i; rfl
    simp [Subst.up, Subst.lift]; split <;> (try split) <;> simp_all [Term.ren, ren_ren]; rfl
  induction t generalizing d <;> simp [Term.subk, Term.sub, *]

@[csimp] theorem sub_subz : @Term.sub = @Term.subz := by
  funext s t; rw [Term.subz, subk_sub]; rfl

def Subst.one (v : Term) : Nat → Term
  | 0     => v
  | i + 1 => Var i

-- a pair match's motive, at the pair of its two new variables
def Subst.tup (q : Quan) : Nat → Term
  | 0     => Tup q (Var 1) (Var 0)
  | i + 1 => Var (i + 2)

def Term.inst (f v : Term) : Term :=
  Term.sub (Subst.one v) f

-- Env
-- ===

def Env.sub : Env → Nat → Term
  | [],     i     => Var i
  | x :: _, 0     => x
  | _ :: e, i + 1 => Env.sub e i

-- Book
-- ====

def Book.get (bk : Book) (k : String) : Option Def :=
  (bk.lib[k]?).map (·.2)

def Book.index (bk : Book) (k : String) : Option Nat :=
  (bk.lib[k]?).map (·.1)

def Book.length (bk : Book) : Nat :=
  bk.defs.length

def Book.of (ds : List Def) : Book :=
  ⟨ds, Book.table 0 ds, rfl⟩

-- the empty book: it unfolds no def
def Book.nil : Book :=
  Book.of []

-- Ctx
-- ===

-- replaces each let variable by its value; every index stays
def Ctx.sub : Ctx → Nat → Term
  | [],               i     => Var i
  | (_, some v) :: c, 0     => Term.ren Nat.succ (Term.sub (Ctx.sub c) v)
  | (_, none) :: _,   0     => Var 0
  | _ :: c,           i + 1 => Term.ren Nat.succ (Ctx.sub c i)

-- (a context without lets leaves t as is)
def Ctx.zeta (c : Ctx) (t : Term) : Term :=
  if c.any (·.2.isSome) then Term.sub (Ctx.sub c) t else t

-- Guard
-- =====

def Guard.bind (g : Guard) (o : Tag) : Guard :=
  { g with tags := o :: g.tags }

-- the tag of the next argument of a case tree: a pending piece, or
-- a new column of the given liveness
def Guard.next (g : Guard) : List Tag → Bool → Tag × Guard × List Tag
  | p :: ps, _ => (p, g, ps)
  | [],      l =>
    let p := some (g.cols.length, [])
    let g := { g with cols := g.cols ++ [l] }
    (p, g, [])


-- the name of the variable bound at depth d
def Nat.name (d : Nat) : String :=
  "x" ++ toString d

def Term.show (d : Nat) : Term → String
  | Var i => Nat.name (d - i - 1)
  | Ref k => k
  | Ann x T =>
    let x := Term.show d x
    let T := Term.show d T
    "{" ++ x ++ " : " ++ T ++ "}"
  | Let q v f =>
    let v := Term.show d v
    let f := Term.show (d + 1) f
    "!" ++ Quan.mark q ++ Nat.name d ++ " = " ++ v ++ "; " ++ f
  | Typ (Lab "Q1") => "*1"
  | Typ (Lab "Q2") => "*2"
  | Typ q => "*(" ++ Term.show d q ++ ")"
  | Min a b => "(" ++ Term.show d a ++ " <&> " ++ Term.show d b ++ ")"
  | All q A B =>
    let A := Term.show d A
    let B := Term.show (d + 1) B
    "∀" ++ Quan.mark q ++ Nat.name d ++ " : " ++ A ++ " -> " ++ B
  | Lam q f =>
    let f := Term.show (d + 1) f
    "λ" ++ Quan.mark q ++ Nat.name d ++ " => " ++ f
  | App q f x =>
    let f := Term.show d f
    let x := Term.show d x
    "(" ++ f ++ " " ++ Quan.mark q ++ x ++ ")"
  | Sig q A B =>
    let A := Term.show d A
    let B := Term.show (d + 1) B
    "Σ" ++ Quan.mark q ++ Nat.name d ++ " : " ++ A ++ " -> " ++ B
  | Tup q a b =>
    let a := Term.show d a
    let b := Term.show d b
    "(" ++ Quan.mark q ++ a ++ ", " ++ b ++ ")"
  | Prj h =>
    let h := Term.show d h
    "λ{(,): " ++ h ++ "}"
  | Enu ks => "<" ++ ", ".intercalate ks ++ ">"
  | Lab k => if k == "()" then k else "." ++ k
  | Mat k h m =>
    let k := if k == "()" then k else "." ++ k
    let h := Term.show d h
    let m := Term.show d m
    "λ{" ++ k ++ ": " ++ h ++ "; " ++ m ++ "}"
  | Efq => "λ{}"
  | Eql a b T =>
    let a := Term.show d a
    let b := Term.show d b
    let T := Term.show d T
    "{" ++ a ++ " == " ++ b ++ " : " ++ T ++ "}"
  | Rfl => "{==}"
  | Rwt e P f =>
    let e := Term.show d e
    let P := Term.show (d + 2) P
    let f := Term.show d f
    "%" ++ e ++ " : " ++ Nat.name d ++ ", " ++ Nat.name (d + 1) ++ " => " ++ P ++ "; " ++ f
