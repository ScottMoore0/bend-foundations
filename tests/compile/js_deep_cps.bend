# JS CPS trampoline for deep non-tail recursion (#798):
# 250,000-element non-tail recursive list build, non-tail length, and non-tail sum
# must run on the JS lane without hitting Maximum call stack size exceeded.
import Base

def mk_list(n: Nat, acc: List<U32>) -> List<U32>:
  match n:
    case 0n:
      acc
    case 1n+p:
      mk_list(p, Con{1, acc})

def nontail_len(xs: List<U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{_, t}:
      U32.add(1, nontail_len(t))

def nontail_sum(n: Nat) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      U32.add(1, nontail_sum(p))

def main() -> U32:
  a = nontail_len(mk_list(250000n, Nil{}))
  b = nontail_sum(250000n)
  U32.add(a, b)

#|500000
