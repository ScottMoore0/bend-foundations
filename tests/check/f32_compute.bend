# F32 bit-level arithmetic computes directly in the checker (#1017).
import Base

def f32_of(u: U32) -> F32:
  U32{w} = u
  F32{w}

law p_bits:
  {F32.bits(1.5) == 1069547520 : U32}

def p_bits(): {==}

law p_neg_abs:
  {F32.bits(F32.neg(0.0)) == 2147483648 : U32}

def p_neg_abs(): {==}

law p_abs:
  {F32.abs(F32.neg(3.5)) == 3.5 : F32}

def p_abs(): {==}

law p_add:
  {F32.add(1.5, 2.25) == 3.75 : F32}

def p_add(): {==}

law p_add_tie_even:
  {F32.add(16777216.0, 1.0) == 16777216.0 : F32}

def p_add_tie_even(): {==}

law p_add_tie_odd:
  {F32.add(16777218.0, 1.0) == 16777220.0 : F32}

def p_add_tie_odd(): {==}

law p_add_neg_zero:
  {F32.bits(F32.add(F32.neg(0.0), F32.neg(0.0))) == 2147483648 : U32}

def p_add_neg_zero(): {==}

law p_add_pos_zero:
  {F32.bits(F32.add(0.0, F32.neg(0.0))) == 0 : U32}

def p_add_pos_zero(): {==}

law p_sub_cancel:
  {F32.bits(F32.sub(1.5, 1.5)) == 0 : U32}

def p_sub_cancel(): {==}

law p_add_subnorm:
  {F32.bits(F32.add(f32_of(4194304), f32_of(4194304))) == 8388608 : U32}

def p_add_subnorm(): {==}

law p_mul:
  {F32.mul(3.0, 4.5) == 13.5 : F32}

def p_mul(): {==}

law p_mul_subnorm:
  {F32.bits(F32.mul(f32_of(1), 2.0)) == 2 : U32}

def p_mul_subnorm(): {==}

law p_div:
  {F32.bits(F32.div(1.0, 3.0)) == 1051372203 : U32}

def p_div(): {==}

law p_div_zero:
  {F32.bits(F32.div(1.0, 0.0)) == 2139095040 : U32}

def p_div_zero(): {==}

law p_div_nan:
  {F32.bits(F32.div(0.0, 0.0)) == 2143289344 : U32}

def p_div_nan(): {==}

law p_sqrt_exact:
  {F32.sqrt(4.0) == 2.0 : F32}

def p_sqrt_exact(): {==}

law p_sqrt_two:
  {F32.bits(F32.sqrt(2.0)) == 1068827891 : U32}

def p_sqrt_two(): {==}

law p_sqrt_neg_zero:
  {F32.bits(F32.sqrt(F32.neg(0.0))) == 2147483648 : U32}

def p_sqrt_neg_zero(): {==}

law p_sqrt_neg:
  {F32.bits(F32.sqrt(F32.neg(1.0))) == 2143289344 : U32}

def p_sqrt_neg(): {==}

law p_floor:
  {F32.floor(F32.neg(0.5)) == F32.neg(1.0) : F32}

def p_floor(): {==}

law p_ceil:
  {F32.bits(F32.ceil(F32.neg(0.5))) == 2147483648 : U32}

def p_ceil(): {==}

law p_trunc:
  {F32.trunc(F32.neg(2.75)) == F32.neg(2.0) : F32}

def p_trunc(): {==}

law p_mod:
  {F32.mod(5.5, 2.0) == 1.5 : F32}

def p_mod(): {==}

law p_mod_neg:
  {F32.mod(F32.neg(5.5), 2.0) == F32.neg(1.5) : F32}

def p_mod_neg(): {==}

law p_cmp_zero:
  {F32.is_eq(0.0, F32.neg(0.0)) == True{} : Bool}

def p_cmp_zero(): {==}

law p_cmp_nan_eq:
  {F32.is_eq(F32.div(0.0, 0.0), F32.div(0.0, 0.0)) == False{} : Bool}

def p_cmp_nan_eq(): {==}

law p_cmp_nan_ne:
  {F32.is_ne(F32.div(0.0, 0.0), F32.div(0.0, 0.0)) == True{} : Bool}

def p_cmp_nan_ne(): {==}

law p_cmp_lt:
  {F32.is_lt(F32.neg(2.0), F32.neg(1.0)) == True{} : Bool}

def p_cmp_lt(): {==}

law p_cmp_ge:
  {F32.is_ge(2.0, 2.0) == True{} : Bool}

def p_cmp_ge(): {==}

law p_u32_to_f32_even:
  {U32.to_f32(16777217) == 16777216.0 : F32}

def p_u32_to_f32_even(): {==}

law p_u32_to_f32_odd:
  {U32.to_f32(16777219) == 16777220.0 : F32}

def p_u32_to_f32_odd(): {==}

law p_u32_to_f32_max:
  {U32.to_f32(4294967295) == 4294967296.0 : F32}

def p_u32_to_f32_max(): {==}

law p_f32_to_u32:
  {F32.to_u32(42.75) == 42 : U32}

def p_f32_to_u32(): {==}

law p_f32_to_u32_oob:
  {F32.to_u32(F32.neg(1.0)) == 0 : U32}

def p_f32_to_u32_oob(): {==}

law p_f32_to_u32_hi:
  {F32.to_u32(4294967296.0) == 0 : U32}

def p_f32_to_u32_hi(): {==}

law p_from_nat:
  {F32.from_nat(42n) == 42.0 : F32}

def p_from_nat(): {==}

law p_to_nat:
  {F32.to_nat(42.75) == 42n : Nat}

def p_to_nat(): {==}

def main() -> U32:
  0

#|0
