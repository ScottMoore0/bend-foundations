# Canonical NaN at bit-observation boundaries (#872):
# All IEEE-754 NaN producers (0/0, -0/0, sqrt(-1), inf-inf) and dynamic
# non-canonical NaN payloads (-qNaN 0xffc00001, +sNaN 0x7f800001) canonicalize
# to +qNaN (0x7fc00000 = 2143289344) on both F32.bits and F32 match across C and JS.
import Base

def as_f32(u: U32) -> F32:
  U32{w} = u
  F32{w}

def match_bits(f: F32) -> U32:
  F32{w} = f
  U32{w}

def b2u(b: Bool) -> U32:
  match b:
    case False{}:
      0
    case True{}:
      1

def check(+f: F32) -> U32:
  c1 = b2u(U32.is_eq(F32.bits(f), 2143289344))
  c2 = b2u(U32.is_eq(match_bits(f), 2143289344))
  U32.add(c1, c2)

def payload_of(i: U32) -> F32:
  match i:
    case 0:
      as_f32(4290772993)   # 0xffc00001 (-qNaN payload)
    case _:
      as_f32(2139095041)   # 0x7f800001 (+sNaN payload)

def low2(f: F32) -> U32:
  match f:
    case F32{WCon{False{}, WCon{False{}, _}}}:
      0
    case F32{WCon{True{}, WCon{False{}, _}}}:
      1
    case F32{WCon{False{}, WCon{True{}, _}}}:
      2
    case F32{WCon{True{}, WCon{True{}, _}}}:
      3
    case _:
      9

def tbl_bits(i: U32) -> U32:
  match i:
    case 0:
      match_bits(as_f32(4290772993))
    case 1:
      match_bits(as_f32(2139095041))
    case 2:
      match_bits(1.0)
    case _:
      0

def walk(+n: Nat) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      U32.add(check(payload_of(U32.from_nat(p))), walk(p))

def main() -> U32:
  z = F32.div(0.0, 0.0)
  nz = F32.neg(F32.div(0.0, 0.0))
  sq = F32.sqrt(F32.neg(1.0))
  inf = F32.div(1.0, 0.0)
  inf2 = F32.div(1.0, 0.0)
  ii = F32.sub(inf, inf2)
  s1 = U32.add(check(z), check(nz))
  s2 = U32.add(check(sq), check(ii))
  s3 = U32.add(b2u(U32.is_eq(match_bits(as_f32(4290772993)), 2143289344)),
    b2u(U32.is_eq(low2(as_f32(4290772995)), 0)))
  s4 = U32.add(b2u(U32.is_eq(tbl_bits(0), 2143289344)),
    b2u(U32.is_eq(tbl_bits(1), 2143289344)))
  U32.add(U32.add(U32.add(s1, s2), walk(2n)), U32.add(s3, s4))

#|16
