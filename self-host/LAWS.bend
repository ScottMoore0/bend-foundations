# self-host: intrinsic compiler correctness laws (30 invariants).
# Pure specifications over Ast, Lexer, Core, and Flatten.

import Base
import ./Ast.bend as A
import ./Lexer.bend as LX
import ./Core.bend as C
import ./Flatten.bend as FL

# Core Byte-List, String & Cross-Pass Codec Laws

law rev_u32_inv:
  for xs: List<&2, U32>
  {C.rev_u32(C.rev_u32(xs, Nil{}), Nil{}) == xs : List<&2, U32>}

law rev_u32_app_assoc:
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  for -zs: List<&2, U32>
  {C.rev_u32_app(C.rev_u32_app(xs, ys), zs) == C.rev_u32_app(xs, C.rev_u32_app(ys, zs)) : List<&2, U32>}

law len_u32_rev:
  for xs: List<&2, U32>
  {C.len_u32(C.rev_u32(xs, Nil{})) == C.len_u32(xs) : U32}

law u32_list_eq_refl:
  for +xs: List<&2, U32>
  {C.u32_list_eq(xs, xs) == True{} : Bool}

law u32_list_eq_sym:
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  {C.u32_list_eq(xs, ys) == C.u32_list_eq(ys, xs) : Bool}

law str_rev_inv:
  for s: String
  {C.str_rev(C.str_rev(s, SNil{}), SNil{}) == s : String}

law core_ast_bytes_to_str_eq:
  for +xs: List<&2, U32>
  {C.bytes_to_str(xs) == A.bytes_to_str(xs) : String}

law str_bytes_roundtrip:
  for +xs: List<&2, U32>
  {C.str_to_bytes(C.bytes_to_str(xs)) == xs : List<&2, U32>}

law lex_core_bytes_eq:
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  {LX.bytes_eq(xs, ys) == C.u32_list_eq(xs, ys) : Bool}

# Core 32-Bit Radix Trie & FNV-1a NameMap Laws

law it_get_empty:
  for -V: Data
  for -k: U32
  {C.it_get(V, C.ITEmp{}, k) == None{} : Maybe<&2, V>}

law it_get_leaf_hit:
  for -V: Data
  for +k: U32
  for -v: V
  {C.it_get(V, C.ITLeaf{k, v}, k) == Some{v} : Maybe<&2, V>}

law it_set_empty_get:
  for -V: Data
  for +k: U32
  for -v: V
  {C.it_get(V, C.it_set(V, C.ITEmp{}, k, v), k) == Some{v} : Maybe<&2, V>}

law it_set_leaf_overwrite:
  for -V: Data
  for +k: U32
  for -v1: V
  for -v2: V
  {C.it_get(V, C.it_set(V, C.ITLeaf{k, v1}, k, v2), k) == Some{v2} : Maybe<&2, V>}

law nm_get_empty:
  for -V: Data
  for -k: List<&2, U32>
  {C.nm_get(V, C.nm_emp(V), k) == None{} : Maybe<&2, V>}

law nm_set_empty_get:
  for -V: Data
  for +k: List<&2, U32>
  for -v: V
  {C.nm_get(V, C.nm_set(V, C.nm_emp(V), k, v), k) == Some{v} : Maybe<&2, V>}

# Quantity & Affinity Semilattice Laws

law quant_join_comm:
  for a: A.Quan
  for b: A.Quan
  {C.quant_join(a, b) == C.quant_join(b, a) : A.Quan}

law quant_join_assoc:
  for a: A.Quan
  for b: A.Quan
  for c: A.Quan
  {C.quant_join(C.quant_join(a, b), c) == C.quant_join(a, C.quant_join(b, c)) : A.Quan}

law quant_join_idem:
  for a: A.Quan
  {C.quant_join(a, a) == a : A.Quan}

law quant_join_id_r:
  for a: A.Quan
  {C.quant_join(a, A.QNone{}) == a : A.Quan}

law quant_add_comm:
  for a: A.Quan
  for b: A.Quan
  {C.quant_add(a, b) == C.quant_add(b, a) : A.Quan}

law quant_add_assoc:
  for a: A.Quan
  for b: A.Quan
  for c: A.Quan
  {C.quant_add(C.quant_add(a, b), c) == C.quant_add(a, C.quant_add(b, c)) : A.Quan}

law quant_dem_dist_join:
  for q: A.Quan
  for -a: A.Quan
  for -b: A.Quan
  {C.quant_dem(q, C.quant_join(a, b)) == C.quant_join(C.quant_dem(q, a), C.quant_dem(q, b)) : A.Quan}

law patt_mark_monotone:
  for -k: List<&2, U32>
  for -i: U32
  for +q: A.Quan
  for +rs: List<&2, C.CCase>
  {C.quant_join(q, FL.patt_mark(C.CPVar{k, i, q}, rs)) == FL.patt_mark(C.CPVar{k, i, q}, rs) : A.Quan}

law patt_mark_preserves_many:
  for -k: List<&2, U32>
  for -i: U32
  for rs: List<&2, C.CCase>
  {FL.patt_mark(C.CPVar{k, i, A.QMany{}}, rs) == A.QMany{} : A.Quan}

# Pattern-Match Flattening, Substitution & Lexer Laws

law patt_term_var:
  for -k: List<&2, U32>
  for -i: U32
  for -q: A.Quan
  {FL.patt_term(C.PV{C.CPVar{k, i, q}}) == C.CVar{k, i, False{}, None{}} : C.CTerm}

law sub_scrut_hit:
  for -k: List<&2, U32>
  for +i: U32
  for -v: C.CPatt
  {FL.sub_scrut(C.CVar{k, i, False{}, None{}}, i, v) == FL.patt_term(v) : C.CTerm}

law unwrap_wrap_lams:
  for +ws: List<&2, C.CPVar>
  for -body: C.CTerm
  {FL.unwrap_lams(ws, FL.wrap_lams(ws, body)) == FL.UnwrapOk{body} : FL.UnwrapRes}

law patts_as_pvars_roundtrip:
  for +xs: List<&2, C.CPVar>
  {FL.patts_as_pvars(FL.cpvars_to_patts_go(xs, Nil{}), Nil{}) == FL.PVListOk{xs} : FL.PVarListRes}

law lex_digit_implies_hex:
  for +c: U32
  for e: {LX.is_digit(c) == True{} : Bool}
  {LX.is_hex(c) == True{} : Bool}

law lex_head_implies_name:
  for +c: U32
  for e: {LX.is_head(c) == True{} : Bool}
  {LX.is_name(c) == True{} : Bool}
