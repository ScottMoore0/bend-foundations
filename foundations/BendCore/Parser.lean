import BendCore.Syntax

open Quan Term

-- Parser
-- ======

-- the parser reads the text's UTF-8 bytes at a position; a name, a space
-- and every mark but ∀, Σ and λ is one ASCII byte

-- the first byte at or after i where p fails
partial def Parse.upto (p : Char → Bool) (b : ByteArray) (i : Nat) : Nat :=
  if i < b.size && p (Char.ofUInt8 b[i]!) then Parse.upto p b (i + 1) else i

-- shows the 30 chars at i: they fit in 120 bytes, cut at a char's start
def Parse.fail (e : String) : Parse α := do
  let b ← read
  let i ← get
  let j := Parse.upto (fun c => c.toNat &&& 0xC0 == 0x80) b (i + 120)
  let s := (String.fromUTF8? (b.extract i j)).getD ""
  throw ("parse error: expected " ++ e ++ " at '" ++ (s.take 30).toString ++ "'")

-- the first byte at or after i that is not a space or in a comment
partial def Parse.gap (b : ByteArray) (i : Nat) : Nat :=
  if i < b.size then
    let c := Char.ofUInt8 b[i]!
    if c == '#' then Parse.gap b (Parse.upto (fun c => c != '\n') b i)
    else if c.isWhitespace then Parse.gap b (i + 1)
    else i
  else i

def Parse.skip : Parse Unit := do
  let b ← read
  modify (Parse.gap b)

def Parse.peek : Parse Char := do
  Parse.skip
  let b ← read
  let i ← get
  pure (if i < b.size then Char.ofUInt8 b[i]! else ' ')

-- whether the text at i starts with w
partial def Parse.at (b : ByteArray) (i : Nat) (w : String) (j : Nat := 0) : Bool :=
  if h : j < w.utf8ByteSize then
    i + j < b.size && b[i + j]! == w.getUTF8Byte ⟨j⟩ h && Parse.at b i w (j + 1)
  else true

-- whether w comes next, without taking it
def Parse.sees (w : String) : Parse Bool := do
  Parse.skip
  pure (Parse.at (← read) (← get) w)

def Parse.take (w : String) : Parse Bool := do
  if ← Parse.sees w then
    modify (· + w.utf8ByteSize)
    pure true
  else
    pure false

def Parse.eat (w : String) : Parse Unit := do
  let ok ← Parse.take w
  if !ok then
    Parse.fail ("'" ++ w ++ "'")

def Parse.name : Parse String := do
  Parse.skip
  let b ← read
  let i ← get
  let j := Parse.upto (fun c => c.isAlphanum || c == '_' || c == '.') b i
  if j == i then
    Parse.fail "a name"
  set j
  pure ((String.fromUTF8? (b.extract i j)).getD "")

-- a label name: a name, or (); as a key, .k or ()
def Parse.label (key : Bool) : Parse String := do
  if ← Parse.take "()" then
    return "()"
  if key then
    Parse.eat "."
  Parse.name

def Quan.parse : Parse Quan := do
  if ← Parse.take "-" then
    return Q0
  if ← Parse.take "+" then
    return Q2
  return Q1

mutual

partial def Term.parse (vs : List String) : Parse Term := do
  let c ← Parse.peek
  if c.toNat ≥ 128 then
    if ← Parse.sees "∀" then
      return ← Term.parse_bind vs "∀"
    if ← Parse.sees "Σ" then
      return ← Term.parse_bind vs "Σ"
    if ← Parse.sees "λ" then
      return ← Term.parse_lam vs
  match c with
  | '{' => Term.parse_brace vs
  | '*' => Term.parse_typ vs
  | '!' => Term.parse_let vs
  | '(' => Term.parse_paren vs
  | '<' =>
    Parse.eat "<"
    Term.parse_enum []
  | '.' => Lab <$> Parse.label true
  | '%' => Term.parse_rwt vs
  | _   => Term.parse_name vs

partial def Term.parse_name (vs : List String) : Parse Term := do
  let k ← Parse.name
  match vs.findIdx? (· == k) with
  | some i => return Var i
  | none   => return Ref k

partial def Term.parse_brace (vs : List String) : Parse Term := do
  Parse.eat "{"
  if ← Parse.take "==" then
    Parse.eat "}"
    return Rfl
  let a ← Term.parse vs
  if ← Parse.take "==" then
    let b ← Term.parse vs
    Parse.eat ":"
    let T ← Term.parse vs
    Parse.eat "}"
    return Eql a b T
  Parse.eat ":"
  let T ← Term.parse vs
  Parse.eat "}"
  return Ann a T

partial def Term.parse_typ (vs : List String) : Parse Term := do
  Parse.eat "*"
  if ← Parse.take "(" then
    let q ← Term.parse vs
    Parse.eat ")"
    return Typ q
  if ← Parse.take "2" then
    return T2
  Parse.eat "1"
  return T1

partial def Term.parse_let (vs : List String) : Parse Term := do
  Parse.eat "!"
  let q ← Quan.parse
  let k ← Parse.name
  Parse.eat "="
  let v ← Term.parse vs
  Parse.eat ";"
  let f ← Term.parse (k :: vs)
  return Let q v f

partial def Term.parse_bind (vs : List String) (c : String) : Parse Term := do
  Parse.eat c
  let q ← Quan.parse
  let k ← Parse.name
  Parse.eat ":"
  let A ← Term.parse vs
  Parse.eat "->"
  let B ← Term.parse (k :: vs)
  return if c == "∀" then All q A B else Sig q A B

partial def Term.parse_lam (vs : List String) : Parse Term := do
  Parse.eat "λ"
  if ← Parse.take "{" then
    Term.parse_match vs
  else
    let q ← Quan.parse
    let k ← Parse.name
    Parse.eat "=>"
    let f ← Term.parse (k :: vs)
    return Lam q f

partial def Term.parse_match (vs : List String) : Parse Term := do
  if ← Parse.take "}" then
    return Efq
  if ← Parse.take "(,)" then
    Parse.eat ":"
    let h ← Term.parse vs
    Parse.eat "}"
    return Prj h
  let k ← Parse.label true
  Parse.eat ":"
  let h ← Term.parse vs
  Parse.eat ";"
  let m ← Term.parse vs
  Parse.eat "}"
  return Mat k h m

partial def Term.parse_paren (vs : List String) : Parse Term := do
  Parse.eat "("
  if ← Parse.take ")" then
    return Lab "()"
  Term.parse_tup vs true

-- the rest of a parenthesis (top), or of a tuple after a ","
partial def Term.parse_tup (vs : List String) (top : Bool) : Parse Term := do
  let q ← Quan.parse
  let a ← Term.parse vs
  if ← Parse.take "," then
    let b ← Term.parse_tup vs false
    return Tup q a b
  else if q == Q1 then
    if !top then
      Parse.eat ")"
      return a
    if ← Parse.take "<&>" then
      let b ← Term.parse vs
      Parse.eat ")"
      return Min a b
    Term.parse_args vs a
  else
    Parse.fail "a pair after a quantity mark"

partial def Term.parse_args (vs : List String) (f : Term) : Parse Term := do
  if ← Parse.take ")" then
    return f
  let q ← Quan.parse
  let x ← Term.parse vs
  Term.parse_args vs (App q f x)

partial def Term.parse_enum (ks : List String) : Parse Term := do
  if ← Parse.take ">" then
    return Enu ks.reverse
  let k ← Parse.label false
  if ks.contains k then
    Parse.fail "a fresh label"
  let _ ← Parse.take ","
  Term.parse_enum (k :: ks)

partial def Term.parse_rwt (vs : List String) : Parse Term := do
  Parse.eat "%"
  let e ← Term.parse vs
  Parse.eat ":"
  let x ← Parse.name
  Parse.eat ","
  let h ← Parse.name
  Parse.eat "=>"
  let P ← Term.parse (h :: x :: vs)
  Parse.eat ";"
  let f ← Term.parse vs
  return Rwt e P f

end

partial def Book.parse_defs : Parse (List Def) := do
  Parse.skip
  if (← getThe Nat) ≥ (← readThe ByteArray).size then
    return []
  let k ← Parse.name
  let o := k == "opaque" && (← Parse.peek) != ':'
  let k ← if o then Parse.name else pure k
  Parse.eat ":"
  let T ← Term.parse []
  Parse.eat "="
  let v ← Term.parse []
  let ds ← Book.parse_defs
  return ⟨k, T, v, o⟩ :: ds

def Book.parse (s : String) : Res Book :=
  ((Book.parse_defs.run s.toUTF8).run' 0).map Book.of
