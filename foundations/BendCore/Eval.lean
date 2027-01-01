import BendCore.Syntax

open Quan Term

-- Evaluator
-- =========

-- wnf reduces a head on a spine. A λ or a λ-match fires on its next
-- argument; a def unfolds only when it is not opaque and its case tree
-- takes the whole walk (run), else the call stays, so a stuck call
-- folds back to itself. Each takes fuel and returns the fuel it left,
-- so one budget bounds all the work. A caller goes on with min m n, as
-- Lean needs to see the fuel shrink (m ≤ n holds anyway).
-- On a closed term (cl), a q=2 let value or argument, which is Data,
-- goes to normal form (val) before it is bound, so its copies share the
-- work. An open term stays lazy: its stuck parts can grow without end.

mutual

def Term.wnf (ck : Book) (cl : Bool) : Nat → Term → List Arg → Term × Nat
  | 0, t, xs => (Term.spine t xs, 0)
  | n + 1, Ann x _, xs => Term.wnf ck cl n x xs
  | n + 1, Let q v f, xs =>
    let (v, m) := Term.val ck cl n q v
    Term.wnf ck cl (min m n) (Term.inst f v) xs
  | n + 1, App q f x, xs => Term.wnf ck cl n f ((q, x) :: xs)
  | n + 1, Rwt e P f, xs =>
    match Term.wnf ck cl n e [] with
    | (Rfl, m) => Term.wnf ck cl (min m n) f xs
    | (e, m)   => (Term.spine (Rwt e P f) xs, m)
  | n + 1, Min a b, xs =>
    let (a, m) := Term.wnf ck cl n a []
    let (b, m) := Term.wnf ck cl (min m n) b []
    (Term.spine (Term.qmin a b) xs, m)
  | n + 1, Ref k, xs =>
    match ck.get k with
    | some ⟨_, _, v, false⟩ =>
      match Term.run ck cl n v [] xs with
      | (some t, m) => Term.wnf ck cl (min m n) t []
      | (none, m)   => (Term.spine (Ref k) xs, m)
    | _ => (Term.spine (Ref k) xs, n)
  | n + 1, t, xs =>
    match Term.fire ck cl n t [] xs with
    | (some (t, e, xs), m) =>
      let t := Term.sub (Env.sub e) t
      Term.wnf ck cl (min m n) t xs
    | (none, m) => (Term.spine t xs, m)

-- walks a def's case tree on a spine, binding its variables in the
-- environment e: some leaf when the walk leaves the tree
def Term.run (ck : Book) (cl : Bool) : Nat → Term → Env → List Arg → Option Term × Nat
  | 0, _, _, _ => (none, 0)
  | n + 1, t, e, xs =>
    match Term.fire ck cl n t e xs with
    | (some (t, e, xs), m) => Term.run ck cl (min m n) t e xs
    | (none, m) =>
      if Term.takes t then
        (none, m)
      else
        let t := Term.sub (Env.sub e) t
        let t := Term.spine t xs
        (some t, m)

-- fires a λ or a λ-match on its next argument; a λ binds it in e, and
-- a spine of a λ-match on a variable takes the variable's value. That
-- step comes only from run, which took its fuel, so it takes none here
def Term.fire (ck : Book) (cl : Bool) : Nat → Term → Env → List Arg → Option Step × Nat
  | n, t@(App q f (Var v)), e, xs =>
    if Term.node t then
      (some (f, e, (q, Env.sub e v) :: xs), n)
    else
      (none, n)
  | n + 1, Lam q f, e, (_, x) :: xs =>
    let (x, m) := Term.val ck cl n q x
    (some (f, x :: e, xs), m)
  | n + 1, Prj h, e, (q, x) :: xs =>
    match Term.wnf ck cl n x [] with
    | (Tup r a b, n) =>
      let xs := (Quan.fld r q, a) :: (q, b) :: xs
      (some (h, e, xs), n)
    | (_, n)         => (none, n)
  | n + 1, Mat k h m, e, (q, x) :: xs =>
    match Term.wnf ck cl n x [] with
    | (Lab j, n) =>
      if j == k then
        (some (h, e, xs), n)
      else
        (some (m, e, (q, Lab j) :: xs), n)
    | (_, n)     => (none, n)
  | n, _, _, _ => (none, n)

-- a value bound at q: on a closed term, a q=2 one goes to normal form
def Term.val (ck : Book) : Bool → Nat → Quan → Term → Term × Nat
  | true, n + 1, Q2, t =>
    match Term.wnf ck true n t [] with
    | (Tup q a b, m) =>
      let (a, m) := Term.val ck true (min m n) (Quan.fld q Q2) a
      let (b, m) := Term.val ck true (min m n) Q2 b
      (Tup q a b, m)
    | r => r
  | _, n, _, t => (t, n)

end

def Ctx.wnf (ck : Book) (c : Ctx) (t : Term) : Term :=
  (Term.wnf ck c.isEmpty FUEL (Ctx.zeta c t) []).1

-- Equality
-- ========

-- the parts two weak heads must match on: the children of one former,
-- as pairs; none when the heads differ. A λ+ matches a λ
def Term.parts : Term → Term → Option (List (Term × Term))
  | All q A B, All p C D => if q = p then some [(A, C), (B, D)] else none
  | Lam q f,   Lam p g   => if q.lin = p.lin then some [(f, g)] else none
  | App q f x, App p g y => if q = p then some [(f, g), (x, y)] else none
  | Sig q A B, Sig p C D => if q = p then some [(A, C), (B, D)] else none
  | Tup q a b, Tup p c d => if q = p then some [(a, c), (b, d)] else none
  | Prj h,     Prj g     => some [(h, g)]
  | Typ q,     Typ p     => some [(q, p)]
  | Min a b,   Min c d   => some [(a, c), (b, d)]
  | Mat k h m, Mat j g n => if k = j then some [(h, g), (m, n)] else none
  | Eql a b T, Eql c d U => some [(a, c), (b, d), (T, U)]
  | Rwt e P f, Rwt d Q g => some [(e, d), (P, Q), (f, g)]
  | a,         b         => if a = b then some [] else none

-- a and b convert, lazily: they are equal, or their weak heads match
-- and each pair of parts converts, in turn. Returns the fuel left:
-- 0 when it ran out. A binder's parts may be open.
def Term.conv (ck : Book) (cl : Bool) : Nat → Term → Term → Bool × Nat
  | 0, _, _ => (false, 0)
  | n + 1, a, b =>
    if a = b then
      (true, n)
    else
      let (a, m) := Term.wnf ck cl n a []
      let (b, m) := Term.wnf ck cl (min m n) b []
      match Term.parts a b with
      | some ps =>
        let go := fun (r : Bool × Nat) (p : Term × Term) =>
          if r.1 then Term.conv ck (cl && !Term.binds a) (min r.2 n) p.1 p.2 else r
        ps.foldl go (true, min m n)
      | none => (false, m)

-- g is at least h, in the quantity order: .Q2 is the top, .Q0 and .Q1
-- the bottom, a meet on the left needs both sides, on the right either;
-- and the fuel left, as conv gives it
def Term.qge (ck : Book) (cl : Bool) : Nat → Term → Term → Bool × Nat
  | 0, _, _ => (false, 0)
  | n + 1, g, h =>
    let (g, m) := Term.wnf ck cl n g []
    let (h, m) := Term.wnf ck cl (min m n) h []
    match g, h with
    | Min a b, h =>
      let r := Term.qge ck cl (min m n) a h
      if r.1 then Term.qge ck cl (min r.2 n) b h else r
    | g, Min a b =>
      let r := Term.qge ck cl (min m n) g a
      if r.1 then r else Term.qge ck cl (min r.2 n) g b
    | g, h =>
      if g == Lab "Q2" || h == Lab "Q0" || h == Lab "Q1" then (true, m) else Term.conv ck cl (min m n) g h

-- U fits T: they convert, or both are kinds and U's quantity is at least
-- T's, or U is an enum with fewer labels, or both are ∀s at one quantity,
-- T's domain fitting U's and U's codomain T's; and the fuel left
def Term.fits (ck : Book) (cl : Bool) : Nat → Term → Term → Bool × Nat
  | 0, _, _ => (false, 0)
  | n + 1, U, T =>
    if U = T then
      (true, n)
    else
      let (U, m) := Term.wnf ck cl n U []
      let (T, m) := Term.wnf ck cl (min m n) T []
      match U, T with
      | Typ g, Typ h => Term.qge ck cl (min m n) g h
      | Enu ks, Enu js => (ks.all js.contains, m)
      | All q A B, All p C D =>
        let r := if q == p then Term.fits ck cl (min m n) C A else (false, m)
        if r.1 then Term.fits ck false (min r.2 n) B D else r
      | U, T => Term.conv ck cl (min m n) U T

-- f's comparison of a and b, first with every def rigid (a book with
-- none unfolds none), then with ck's; each pass from n fuel
def Term.rigid (f : Book → Bool → Nat → Term → Term → Bool × Nat)
    (ck : Book) (cl : Bool) (n : Nat) (a b : Term) : Bool × Nat :=
  let r := f Book.nil cl n a b
  if r.1 then r else f ck cl n a b
