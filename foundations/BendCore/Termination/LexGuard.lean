import BendCore.Checker

open Quan Term

-- Termination
-- ===========

-- The live check reads only the live part. A binder's variable is used
-- live at most as its quantity allows (Term.uses); the two arms of a
-- match add up. A def's case tree gives each variable it binds a tag:
-- a column j and a path into it; a λ-match on a tagged variable splits
-- it into pieces one step deeper, or hits a label, which the guard
-- records. A live call must name an earlier def, or its own def with
-- arguments that descend: compared left to right, each live column gets
-- a value no bigger than itself (eq) until one gets a smaller one (lt),
-- as bend2's term_descend decides against the column's pattern (Pat.cmp).
-- Dead columns are skipped.

-- the live uses of variable i in t
def Term.uses : Term → Nat → Nat
  | Var j, i => if i == j then 1 else 0
  | Ann x _, i => Term.uses x i
  | Let q v f, i =>
    let v := if Quan.live q then Term.uses v i else 0
    let f := Term.uses f (i + 1)
    v + f
  | Lam _ f, i => Term.uses f (i + 1)
  | App q f x, i =>
    let f := Term.uses f i
    let x := if Quan.live q then Term.uses x i else 0
    f + x
  | Tup q a b, i =>
    let a := if Quan.live q then Term.uses a i else 0
    let b := Term.uses b i
    a + b
  | Prj h, i => Term.uses h i
  | Mat _ h m, i =>
    let h := Term.uses h i
    let m := Term.uses m i
    h + m
  | Rwt e _ f, i =>
    let e := Term.uses e i
    let f := Term.uses f i
    e + f
  | Min a b, i =>
    let a := Term.uses a i
    let b := Term.uses b i
    a + b
  | _, _ => 0

-- A column's pattern: the pieces the def's case tree split open, each a
-- pair of its parts, and holes for the rest
inductive Pat where
  | hole
  | pair (a b : Pat)

-- p, split open down to the piece at π (outermost step first)
def Pat.ins : List Bool → Pat → Pat
  | [], p => p
  | b :: π, p =>
    let (x, y) := match p with | .pair x y => (x, y) | .hole => (.hole, .hole)
    if b then .pair x (Pat.ins π y) else .pair (Pat.ins π x) y

-- column j's pattern: split down to every variable the case tree bound in
-- it and every label a match hit
def Guard.pat (g : Guard) (j : Nat) : Pat :=
  let ps := (g.tags.filterMap id ++ g.hits.map (·.1)).filterMap fun (c, π) =>
    if c == j then some π else none
  ps.foldl (fun p π => Pat.ins π.reverse p) .hole

-- x is the piece at π of column j as the case tree saw it: the variable it
-- bound there, or the label a match hit there
def Guard.at (g : Guard) (j : Nat) (π : List Bool) : Term → Bool
  | Var v => g.tags[v]? == some (some (j, π))
  | Lab k => g.hits.contains ((j, π), k)
  | _ => false

mutual
-- how x compares to the piece at π of column j, whose pattern is p, as
-- bend2's term_descend: field by field (Pat.fields), and when one may be
-- bigger, x is lt if it is no bigger than another of those fields
def Pat.cmp (g : Guard) (j : Nat) (p : Pat) (π : List Bool) (x : Term) : Ordering :=
  match Pat.fields g j p π x with
  | .ok o => o
  | .error bad => match p with
    | .pair _ b => if Pat.visit g j bad b (true :: π) x then .lt else .gt
    | .hole => .gt
termination_by 2 * sizeOf p + 1

-- x against the piece at π, whose pattern is p: eq when it is the
-- variable the case tree bound there, or the label a match hit there;
-- else a constructor's fields in turn, down its right spine (a dead one
-- must be such a variable): how they compare, or the path of the first
-- that may be bigger, or x's when it is no constructor
def Pat.fields (g : Guard) (j : Nat) (p : Pat) (π : List Bool) (x : Term) :
    Except (List Bool) Ordering :=
  if g.at j π x then .ok .eq else
  match p, x with
  | .pair a b, Tup q x y =>
    let o := if Quan.live q then Pat.cmp g j a (false :: π) x
      else if g.at j (false :: π) x then .eq else .gt
    match o with
    | .gt => .error (false :: π)
    | o => (Pat.fields g j b (true :: π) y).map o.then
  | _, _ => .error π
termination_by 2 * sizeOf p

-- x is no bigger than a field on the chain q at ρ, other than the one
-- that failed: as bend2, only the constructor's fields are tried, not its
-- tag or the pairs that chain them
def Pat.visit (g : Guard) (j : Nat) (bad : List Bool) (q : Pat) (ρ : List Bool)
    (x : Term) : Bool :=
  match q with
  | .pair a b =>
    (bad != false :: ρ && Pat.cmp g j a (false :: ρ) x != .gt) || Pat.visit g j bad b (true :: ρ) x
  | .hole => false
termination_by 2 * sizeOf q
end

def Arg.cmp (g : Guard) (j : Nat) : Arg → Ordering
  | (q, x) =>
    if g.cols[j]? != some (Quan.live q) then
      .gt
    else if Quan.live q then
      Pat.cmp g j (g.pat j) [] x
    else
      .eq

def Arg.descend (g : Guard) : Nat → List Arg → Ordering
  | _, [] => .eq
  | j, x :: xs =>
    match Arg.cmp g j x with
    | .eq => Arg.descend g (j + 1) xs
    | o   => o

-- a live call names an earlier def, or its own def on a descent
def Term.called (g : Guard) (t : Term) : Bool :=
  match Term.unspine t [] with
  | (Ref k, xs) =>
    match Book.index g.book k with
    | some j => j < g.self || (j == g.self && Arg.descend g 0 xs == .lt)
    | none   => false
  | _ => true

-- the live check of a term; top is false on the head of an App
def Term.live (g : Guard) : Bool → Term → Bool
  | top, App q f x =>
    let s := !top || Term.called g (App q f x)
    let f := Term.live g false f
    let x := !Quan.live q || Term.live g true x
    s && f && x
  | top, Ref k => !top || Term.called g (Ref k)
  | _, Ann x _ => Term.live g true x
  | _, Let q v f =>
    let a := Quan.allows q (Term.uses f 0)
    let v := !Quan.live q || Term.live g true v
    let f := Term.live (Guard.bind g none) true f
    a && v && f
  | _, Lam q f =>
    let a := Quan.allows q (Term.uses f 0)
    let f := Term.live (Guard.bind g none) true f
    a && f
  | _, Tup q a b =>
    let a := !Quan.live q || Term.live g true a
    let b := Term.live g true b
    a && b
  | _, Prj h => Term.live g true h
  | _, Mat _ h m =>
    let h := Term.live g true h
    let m := Term.live g true m
    h && m
  | _, Rwt e _ f =>
    let e := Term.live g true e
    let f := Term.live g true f
    e && f
  | _, Min a b =>
    let a := Term.live g true a
    let b := Term.live g true b
    a && b
  | _, _ => true

-- the live check of a def's case tree: ps are the pending arguments
def Term.tree (g : Guard) (ps : List Tag) : Term → Bool
  | Lam q f =>
    let (p, g, ps) := Guard.next g ps (Quan.live q)
    let a := Quan.allows q (Term.uses f 0)
    let f := Term.tree (Guard.bind g p) ps f
    a && f
  | Prj h =>
    let (p, g, ps) := Guard.next g ps true
    let a := p.map (fun (j, π) => (j, false :: π))
    let b := p.map (fun (j, π) => (j, true :: π))
    Term.tree g (a :: b :: ps) h
  | Mat k h m =>
    let (p, g, ps) := Guard.next g ps true
    let hits := p.toList.map (·, k) ++ g.hits
    let h := Term.tree { g with hits := hits } ps h
    let m := Term.tree g (p :: ps) m
    h && m
  | Efq => true
  | t@(App _ f (Var v)) =>
    if Term.node t then
      Term.tree g ((g.tags[v]?).join :: ps) f
    else
      Term.live g true t
  | t => Term.live g true t

-- Validator
-- =========

def Def.check (bk tb : Book) (i : Nat) (d : Def) : Res Unit := do
  let ck := if d.o then tb else bk
  Res.need (Book.index bk d.k == some i) "a fresh name"
  Term.check ck FUEL [] d.T T1
  Term.check ck FUEL [] d.v d.T
  Res.need (Term.ren Nat.succ d.v == d.v) "a closed def"
  let g : Guard := ⟨bk, i, [], [], []⟩
  Res.need (Term.tree g [] d.v) "affine live code, calls that descend"

-- tb is bk with every def transparent
def Book.check_from (bk tb : Book) : Nat → List Def → Res Unit
  | _, [] => pure ()
  | i, d :: ds => do
    (Def.check bk tb i d).mapError (fun e => "In " ++ d.k ++ ":\n" ++ e)
    Book.check_from bk tb (i + 1) ds

def Book.check (bk : Book) : Res Unit :=
  Book.check_from bk (Book.of (bk.defs.map ({ · with o := false }))) 0 bk.defs


-- Parameterized validator accepting any custom case-tree termination checker.
def Def.checkWith (treeCheck : Book → Nat → Term → Bool) (bk tb : Book) (i : Nat) (d : Def) : Res Unit := do
  let ck := if d.o then tb else bk
  Res.need (Book.index bk d.k == some i) "a fresh name"
  Term.check ck FUEL [] d.T T1
  Term.check ck FUEL [] d.v d.T
  Res.need (Term.ren Nat.succ d.v == d.v) "a closed def"
  Res.need (treeCheck bk i d.v) "termination policy check failed"

def Book.check_fromWith (treeCheck : Book → Nat → Term → Bool) (bk tb : Book) : Nat → List Def → Res Unit
  | _, [] => pure ()
  | i, d :: ds => do
    (Def.checkWith treeCheck bk tb i d).mapError (fun e => "In " ++ d.k ++ ":\n" ++ e)
    Book.check_fromWith treeCheck bk tb (i + 1) ds

def Book.checkWith (treeCheck : Book → Nat → Term → Bool) (bk : Book) : Res Unit :=
  Book.check_fromWith treeCheck bk (Book.of (bk.defs.map ({ · with o := false }))) 0 bk.defs

abbrev lexTreeCheck (bk : Book) (i : Nat) (v : Term) : Bool :=
  Term.tree ⟨bk, i, [], [], []⟩ [] v
