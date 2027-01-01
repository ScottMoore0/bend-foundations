import BendCore.Termination.LexGuard

open Quan Term

-- Size-Change Termination (Lee, Jones, Ben-Amram 2001) for untyped affine BendTT.
-- Supports arbitrary mutual recursion, non-left-to-right descent (#770), and argument permutations.

namespace SCT

inductive Rel where
  | eq
  | lt
  deriving DecidableEq, Repr, Inhabited

def Rel.comp : Rel → Rel → Rel
  | .eq, .eq => .eq
  | _,   _   => .lt

def Rel.join : Rel → Rel → Rel
  | .eq, .eq => .eq
  | _,   _   => .lt

def Rel.le : Rel → Rel → Bool
  | .lt, _   => true
  | .eq, .eq => true
  | .eq, .lt => false

structure Arc where
  src : Nat
  rel : Rel
  dst : Nat
  deriving DecidableEq, Repr, Inhabited

structure Edge where
  src  : Nat
  dst  : Nat
  arcs : List Arc
  deriving DecidableEq, Repr, Inhabited

-- Canonical arc key ordering for deterministic edge normalization.
def Arc.ltKey (a b : Arc) : Bool :=
  a.src < b.src || (a.src == b.src && a.dst < b.dst)

-- Insert an arc into a normalized (sorted by (src, dst), unique per pair, lt absorbs eq) list.
def insertArc (a : Arc) : List Arc → List Arc
  | [] => [a]
  | b :: bs =>
    if a.src == b.src && a.dst == b.dst then
      ⟨a.src, a.rel.join b.rel, a.dst⟩ :: bs
    else if Arc.ltKey a b then
      a :: b :: bs
    else
      b :: insertArc a bs

def normArcs : List Arc → List Arc
  | [] => []
  | a :: as => insertArc a (normArcs as)

def Edge.norm (e : Edge) : Edge :=
  { e with arcs := normArcs e.arcs }

-- Size-change graph composition: e1 (i -> j) composed with e2 (j -> k) gives (i -> k).
def Edge.comp (e1 e2 : Edge) : Option Edge :=
  if e1.dst == e2.src then
    let raw := e1.arcs.flatMap fun a =>
      e2.arcs.filterMap fun b =>
        if a.dst == b.src then some ⟨a.src, a.rel.comp b.rel, b.dst⟩ else none
    some (Edge.norm ⟨e1.src, e2.dst, raw⟩)
  else
    none

def Edge.isIdem (e : Edge) : Bool :=
  e.src == e.dst && Edge.comp e e == some e

def Edge.hasStrictLoop (e : Edge) : Bool :=
  e.arcs.any fun a => a.src == a.dst && a.rel == .lt

-- Certified closure predicates: sound purely by boolean check, independent of closure search.
def isClosed (base cl : List Edge) : Bool :=
  base.all (cl.contains ·) &&
  cl.all fun e1 => cl.all fun e2 =>
    match Edge.comp e1 e2 with
    | some e3 => cl.contains e3
    | none    => true

def allIdemSafe (cl : List Edge) : Bool :=
  cl.all fun e => !e.isIdem || e.hasStrictLoop

def dedupEdges : List Edge → List Edge
  | [] => []
  | e :: es =>
    let r := dedupEdges es
    if r.contains e then r else e :: r

def closureStep (cl : List Edge) : List Edge × Bool :=
  cl.foldl (fun (acc, changed) e1 =>
    cl.foldl (fun (acc, changed) e2 =>
      match Edge.comp e1 e2 with
      | some e3 => if acc.contains e3 then (acc, changed) else (e3 :: acc, true)
      | none    => (acc, changed)) (acc, changed)) (cl, false)

def computeClosure : Nat → List Edge → List Edge
  | 0, cl => cl
  | n + 1, cl =>
    let (cl', changed) := closureStep cl
    if changed then computeClosure n cl' else cl

def checkEdges (base : List Edge) : Bool :=
  let nb := dedupEdges (base.map Edge.norm)
  let cl := computeClosure 10000 nb
  isClosed nb cl && allIdemSafe cl

-- Affine live check for SCT: allows live calls to ANY defined name in `bk`
-- (enabling mutual recursion and forward calls), while strictly enforcing affinity.
def affineLive (bk : Book) : Term → Bool
  | Ref k => (Book.index bk k).isSome
  | Ann x _ => affineLive bk x
  | Let q v f =>
    Quan.allows q (Term.uses f 0) && (!Quan.live q || affineLive bk v) && affineLive bk f
  | Lam q f =>
    Quan.allows q (Term.uses f 0) && affineLive bk f
  | App q f x =>
    affineLive bk f && (!Quan.live q || affineLive bk x)
  | Tup q a b =>
    (!Quan.live q || affineLive bk a) && affineLive bk b
  | Prj h => affineLive bk h
  | Mat _ h m => affineLive bk h && affineLive bk m
  | Rwt e _ f => affineLive bk e && affineLive bk f
  | Term.Min a b => affineLive bk a && affineLive bk b
  | _ => true

def affineTree (bk : Book) : Term → Bool
  | Lam q f => Quan.allows q (Term.uses f 0) && affineTree bk f
  | Prj h => affineTree bk h
  | Mat _ h m => affineTree bk h && affineTree bk m
  | Efq => true
  | t@(App _ f (Var _)) => if Term.node t then affineTree bk f else affineLive bk t
  | t => affineLive bk t

-- Mirrors `Term.size`: upper bound on the number of case-tree columns of a def body.
def termSize : Term → Nat
  | Ann x _ => termSize x + 1
  | Let q v f => (if Quan.live q then termSize v else 0) + termSize f + 1
  | Lam _ f => termSize f + 1
  | App q f x => termSize f + (if Quan.live q then termSize x else 0) + 1
  | Tup q a b => (if Quan.live q then termSize a else 0) + termSize b + 1
  | Prj h => termSize h + 1
  | Mat _ h m => termSize h + termSize m + 1
  | Rwt e _ f => termSize e + termSize f + 1
  | _ => 1

-- Extract a size-change edge for a live call `(Ref k, ys)` under guard `g`.
-- Compares every live argument `ys[b]` (with `b < maxDst`) against EVERY live source column `a` of `g`.
def callArcs (g : Guard) (maxDst : Nat) (ys : List Arg) : List Arc :=
  (List.range g.cols.length).flatMap fun a =>
    if g.cols[a]? == some true then
      let pat := g.pat a
      (ys.zipIdx).filterMap fun ((q, y), b) =>
        if Quan.live q && (b < maxDst : Bool) then
          match Pat.cmp g a pat [] y with
          | .lt => some ⟨a, .lt, b⟩
          | .eq => some ⟨a, .eq, b⟩
          | .gt => none
        else
          none
    else
      []

def callEdge (g : Guard) (t : Term) : List Edge :=
  match Term.unspine t [] with
  | (Ref k, ys) =>
    match Book.index g.book k, Book.get g.book k with
    | some j, some d => [Edge.norm ⟨g.self, j, callArcs g (termSize d.v) ys⟩]
    | _, _           => []
  | _ => []

def extractLive (g : Guard) : Bool → Term → List Edge
  | top, App q f x =>
    let here := if top then callEdge g (App q f x) else []
    let ef := extractLive g false f
    let ex := if Quan.live q then extractLive g true x else []
    here ++ ef ++ ex
  | top, Ref k => if top then callEdge g (Ref k) else []
  | _, Ann x _ => extractLive g true x
  | _, Let q v f =>
    let ev := if Quan.live q then extractLive g true v else []
    let ef := extractLive (Guard.bind g none) true f
    ev ++ ef
  | _, Lam _ f => extractLive (Guard.bind g none) true f
  | _, Tup q a b =>
    let ea := if Quan.live q then extractLive g true a else []
    let eb := extractLive g true b
    ea ++ eb
  | _, Prj h => extractLive g true h
  | _, Mat _ h m => extractLive g true h ++ extractLive g true m
  | _, Rwt e _ f => extractLive g true e ++ extractLive g true f
  | _, Term.Min a b => extractLive g true a ++ extractLive g true b
  | _, _ => []

def extractTree (g : Guard) (ps : List Tag) : Term → List Edge
  | Lam q f =>
    let (p, g, ps) := Guard.next g ps (Quan.live q)
    extractTree (Guard.bind g p) ps f
  | Prj h =>
    let (p, g, ps) := Guard.next g ps true
    let a := p.map fun (j, π) => (j, false :: π)
    let b := p.map fun (j, π) => (j, true :: π)
    extractTree g (a :: b :: ps) h
  | Mat k h m =>
    let (p, g, ps) := Guard.next g ps true
    let hits := p.toList.map (·, k) ++ g.hits
    extractTree { g with hits := hits } ps h ++ extractTree g (p :: ps) m
  | Efq => []
  | t@(App _ f (Var v)) =>
    if Term.node t then
      extractTree g ((g.tags[v]?).join :: ps) f
    else
      extractLive g true t
  | t => extractLive g true t

def bookEdgesFrom (bk : Book) : Nat → List Def → List Edge
  | _, [] => []
  | i, d :: ds => extractTree ⟨bk, i, [], [], []⟩ [] d.v ++ bookEdgesFrom bk (i + 1) ds

def bookEdges (bk : Book) : List Edge :=
  bookEdgesFrom bk 0 bk.defs

-- Complete SCT book validator: reuses Step 1's `Book.checkWith` for type soundness,
-- then checks affine case-tree discipline + certified SCT closure.
def checkBook (bk : Book) : Res Unit := do
  Book.checkWith (fun bk _ v => affineTree bk v) bk
  Res.need (checkEdges (bookEdges bk)) "size-change termination failed"

end SCT
