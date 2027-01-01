import BendCore.Spec

open Quan Term

-- Step 3.3: Bit-Exact Machine Primitives (U32, U64, F32, F64) & Canonical-NaN Discipline.
-- Directly resolves:
--   - WONTFIX.txt #872 (JS vs C F32 NaN payload divergence breaking affine matching),
--   - WONTFIX.txt #1017 (executable bit-level F32 semantics inside the checker),
--   - WONTFIX.txt #1027 / #1120 (64-bit word U64 & F64 bit-exact foundations),
--   - WONTFIX.txt #779 (exact 48-bit Nat immediate boundary specification).

namespace Align.Primitives

-- ============================================================================
-- 1. Bit-Exact U32, U64, and Nat48 Immediate Boundary (#779, #1027)
-- ============================================================================

abbrev U32 := BitVec 32
abbrev U64 := BitVec 64

def NAT48_MAX : Nat := (1 <<< 48) - 1

def Nat48.inBounds (n : Nat) : Bool := n ≤ NAT48_MAX

theorem nat48_add_safe {a b : Nat} (ha : a + b ≤ NAT48_MAX) :
    Nat48.inBounds a = true ∧ Nat48.inBounds b = true ∧ Nat48.inBounds (a + b) = true := by
  simp only [Nat48.inBounds, decide_eq_true_eq]
  omega

-- Encode any n-bit vector as a BendTT `Data` term (nested `.B0`/`.B1` pairs ending in `()`).
-- Every encoded word is strictly Closed, Value, and Data (safely copyable at Q2).
def bitToTerm (b : Bool) : Term :=
  if b then Lab "B1" else Lab "B0"

def bitsToTerm : List Bool → Term
  | []      => Lab "()"
  | b :: bs => Tup Q1 (bitToTerm b) (bitsToTerm bs)

def termToBits : Term → Option (List Bool)
  | Lab "()" => some []
  | Tup Q1 (Lab "B0") rest => (termToBits rest).map (false :: ·)
  | Tup Q1 (Lab "B1") rest => (termToBits rest).map (true :: ·)
  | _ => none

theorem termToBits_bitsToTerm (bs : List Bool) : termToBits (bitsToTerm bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [bitsToTerm, bitToTerm, termToBits, ih]

theorem bitsToTerm_closed (bs : List Bool) : Closed (bitsToTerm bs) := by
  induction bs with
  | nil => exact fun _ => rfl
  | cons b bs ih =>
    intro σ
    cases b <;> simp [bitsToTerm, bitToTerm, Term.sub, ih σ]

theorem bitsToTerm_data (bs : List Bool) : Data (bitsToTerm bs) := by
  induction bs with
  | nil => exact .lab
  | cons b bs ih =>
    cases b <;> exact .tup (fun _ => .lab) ih

theorem bitsToTerm_value (bk : Book) (bs : List Bool) : Value bk (bitsToTerm bs) := by
  induction bs with
  | nil => exact .lab
  | cons b bs ih =>
    cases b <;> exact .tup (fun _ => .lab) ih

def bvToBits {n : Nat} (x : BitVec n) : List Bool :=
  (List.range n).map fun i => x.getLsbD i

def u32ToTerm (x : U32) : Term := bitsToTerm (bvToBits x)
def u64ToTerm (x : U64) : Term := bitsToTerm (bvToBits x)

theorem u32ToTerm_data (x : U32) : Data (u32ToTerm x) := bitsToTerm_data _
theorem u64ToTerm_data (x : U64) : Data (u64ToTerm x) := bitsToTerm_data _
theorem u32ToTerm_closed (x : U32) : Closed (u32ToTerm x) := bitsToTerm_closed _
theorem u64ToTerm_closed (x : U64) : Closed (u64ToTerm x) := bitsToTerm_closed _

theorem u32_add_comm (a b : U32) : a + b = b + a := BitVec.add_comm a b
theorem u64_add_comm (a b : U64) : a + b = b + a := BitVec.add_comm a b
theorem u32_xor_self (a : U32) : a ^^^ a = 0 := BitVec.xor_self
theorem u64_xor_self (a : U64) : a ^^^ a = 0 := BitVec.xor_self

-- ============================================================================
-- 2. IEEE-754 Binary32 (F32) & Binary64 (F64) with Canonical-NaN Discipline (#872, #1017, #1120)
-- ============================================================================

-- IEEE-754 binary32 bit layout: [31: sign | 30..23: exp (8 bits) | 22..0: frac (23 bits)].
def F32_SIGN_MASK : UInt32 := 0x80000000
def F32_EXP_MASK  : UInt32 := 0x7f800000
def F32_FRAC_MASK : UInt32 := 0x007fffff
def F32_CANON_NAN : UInt32 := 0x7fc00000  -- Quiet canonical NaN (+qNaN, zero payload)

def f32Sign (b : UInt32) : Bool   := (b &&& F32_SIGN_MASK) != 0
def f32Exp  (b : UInt32) : UInt32 := (b &&& F32_EXP_MASK) >>> 23
def f32Frac (b : UInt32) : UInt32 := b &&& F32_FRAC_MASK

def f32IsNaN (b : UInt32) : Bool := f32Exp b == 0xff && f32Frac b != 0
def f32IsInf (b : UInt32) : Bool := f32Exp b == 0xff && f32Frac b == 0
def f32IsZero (b : UInt32) : Bool := (b &&& 0x7fffffff) == 0
def f32IsFinite (b : UInt32) : Bool := f32Exp b != 0xff

-- Canonicalizing NaN payload bits guarantees identical bit representation across C, Metal, CUDA, and JS!
def canonF32 (b : UInt32) : UInt32 :=
  if f32IsNaN b then F32_CANON_NAN else b

-- IEEE-754 binary64 bit layout: [63: sign | 62..52: exp (11 bits) | 51..0: frac (52 bits)].
def F64_SIGN_MASK : UInt64 := 0x8000000000000000
def F64_EXP_MASK  : UInt64 := 0x7ff0000000000000
def F64_FRAC_MASK : UInt64 := 0x000fffffffffffff
def F64_CANON_NAN : UInt64 := 0x7ff8000000000000

def f64Sign (b : UInt64) : Bool   := (b &&& F64_SIGN_MASK) != 0
def f64Exp  (b : UInt64) : UInt64 := (b &&& F64_EXP_MASK) >>> 52
def f64Frac (b : UInt64) : UInt64 := b &&& F64_FRAC_MASK

def f64IsNaN (b : UInt64) : Bool := f64Exp b == 0x7ff && f64Frac b != 0
def f64IsInf (b : UInt64) : Bool := f64Exp b == 0x7ff && f64Frac b == 0
def f64IsZero (b : UInt64) : Bool := (b &&& 0x7fffffffffffffff) == 0

def canonF64 (b : UInt64) : UInt64 :=
  if f64IsNaN b then F64_CANON_NAN else b

-- Verified canonicalization properties.
theorem f32IsNaN_canon : f32IsNaN F32_CANON_NAN = true := by decide
theorem f64IsNaN_canon : f64IsNaN F64_CANON_NAN = true := by decide

theorem canonF32_idem (b : UInt32) : canonF32 (canonF32 b) = canonF32 b := by
  unfold canonF32
  split
  · simp [f32IsNaN_canon]
  · simp

theorem canonF64_idem (b : UInt64) : canonF64 (canonF64 b) = canonF64 b := by
  unfold canonF64
  split
  · simp [f64IsNaN_canon]
  · simp

-- Cross-lane observational equivalence of two IEEE-754 bit representations:
-- either both are NaN (possibly with differing payloads across C vs JS!), or their bits are identical.
def F32LaneEquiv (cBits jsBits : UInt32) : Prop :=
  (f32IsNaN cBits = true ∧ f32IsNaN jsBits = true) ∨ cBits = jsBits

def F64LaneEquiv (cBits jsBits : UInt64) : Prop :=
  (f64IsNaN cBits = true ∧ f64IsNaN jsBits = true) ∨ cBits = jsBits

-- Theorem (#872 Fix — Cross-Lane Determinism):
-- Canonicalizing on bit-observation (`to_bits` / dependent tag extraction) guarantees C, Metal,
-- CUDA, and JS ALWAYS agree on the exact bit pattern and therefore ALWAYS take the same match arm!
theorem canonF32_lane_agree {cBits jsBits : UInt32} (h : F32LaneEquiv cBits jsBits) :
    canonF32 cBits = canonF32 jsBits := by
  rcases h with ⟨h1, h2⟩ | rfl
  · simp [canonF32, h1, h2]
  · rfl

theorem canonF64_lane_agree {cBits jsBits : UInt64} (h : F64LaneEquiv cBits jsBits) :
    canonF64 cBits = canonF64 jsBits := by
  rcases h with ⟨h1, h2⟩ | rfl
  · simp [canonF64, h1, h2]
  · rfl

-- Executable bit-exact canonical F32 operations (#1017: compute in the checker without axioms!).
structure CanonF32 where
  bits  : UInt32
  canon : canonF32 bits = bits
  deriving DecidableEq, Repr

def CanonF32.ofBits (b : UInt32) : CanonF32 :=
  ⟨canonF32 b, canonF32_idem b⟩

def CanonF32.neg (x : CanonF32) : CanonF32 :=
  CanonF32.ofBits (x.bits ^^^ F32_SIGN_MASK)

def CanonF32.abs (x : CanonF32) : CanonF32 :=
  CanonF32.ofBits (x.bits &&& 0x7fffffff)

-- IEEE-754 equality: NaN != anything (including itself), +0.0 == -0.0, else bit equality.
def CanonF32.ieeeEq (a b : CanonF32) : Bool :=
  if f32IsNaN a.bits || f32IsNaN b.bits then false
  else if f32IsZero a.bits && f32IsZero b.bits then true
  else a.bits == b.bits

-- IEEE-754 ordered less-than (using sign-magnitude order on finite & infinite floats).
def f32OrdKey (b : UInt32) : Int :=
  if f32IsZero b then 0
  else if f32Sign b then -(Int.ofNat (b &&& 0x7fffffff).toNat)
  else Int.ofNat (b &&& 0x7fffffff).toNat

def CanonF32.ieeeLt (a b : CanonF32) : Bool :=
  if f32IsNaN a.bits || f32IsNaN b.bits then false
  else f32OrdKey a.bits < f32OrdKey b.bits

def CanonF32.ieeeLe (a b : CanonF32) : Bool :=
  if f32IsNaN a.bits || f32IsNaN b.bits then false
  else f32OrdKey a.bits ≤ f32OrdKey b.bits

def CanonF32.toTerm (x : CanonF32) : Term :=
  u32ToTerm x.bits.toBitVec

theorem CanonF32.toTerm_data (x : CanonF32) : Data x.toTerm :=
  u32ToTerm_data x.bits.toBitVec

theorem CanonF32.ieeeEq_nan_left (x y : CanonF32) (h : f32IsNaN x.bits = true) :
    x.ieeeEq y = false := by
  simp [CanonF32.ieeeEq, h]

theorem CanonF32.ieeeEq_symm (x y : CanonF32) : x.ieeeEq y = y.ieeeEq x := by
  unfold CanonF32.ieeeEq
  cases hx : f32IsNaN x.bits <;> cases hy : f32IsNaN y.bits <;>
    simp only [Bool.true_or, Bool.or_true, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
  cases zx : f32IsZero x.bits <;> cases zy : f32IsZero y.bits <;>
    simp only [Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
  all_goals (
    cases h : (x.bits == y.bits)
    · exact (beq_false_of_ne (Ne.symm (ne_of_beq_false h))).symm
    · exact (beq_iff_eq.2 (beq_iff_eq.1 h).symm).symm)

theorem CanonF32.ieeeLt_irrefl (x : CanonF32) : x.ieeeLt x = false := by
  unfold CanonF32.ieeeLt
  cases f32IsNaN x.bits <;> simp

theorem CanonF32.ieeeLt_asymm (x y : CanonF32) (h : x.ieeeLt y = true) : y.ieeeLt x = false := by
  unfold CanonF32.ieeeLt at h ⊢
  cases hx : f32IsNaN x.bits <;> cases hy : f32IsNaN y.bits <;> simp_all
  omega

-- Bit-exact deterministic tag projection from any backend's raw F32 bits:
-- any two lane-equivalent F32 values map to the EXACT same BendTT term!
theorem CanonF32.ofBits_lane_term_eq {cBits jsBits : UInt32} (h : F32LaneEquiv cBits jsBits) :
    (CanonF32.ofBits cBits).toTerm = (CanonF32.ofBits jsBits).toTerm := by
  simp only [CanonF32.ofBits, CanonF32.toTerm, canonF32_lane_agree h]

end Align.Primitives
