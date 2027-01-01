# Native C library export test (#813):
# Pure scalar defs (U32, F32, Nat, Bool) exported via `bend file.bend -o lib.so` / `lib.a`.
import Base

def add_u32(a: U32, b: U32) -> U32:
  U32.add(a, b)

def fib_nat(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      match p:
        case 0n:
          1n
        case 1n+q:
          Nat.add(fib_nat(1n+q), fib_nat(q))

def dot2_f32(x1: F32, y1: F32, x2: F32, y2: F32) -> F32:
  F32.add(F32.mul(x1, x2), F32.mul(y1, y2))

def is_even_u32(n: U32) -> Bool:
  U32.is_eq(U32.mod(n, 2), 0)

def main() -> U32:
  add_u32(19, 23)

#|42
