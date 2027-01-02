# self-host: constructive proofs discharging all 30 laws in LAWS.bend.
# Zero @unsafe, zero ?TODO, zero axioms.

import Base
import ./Ast.bend as A
import ./Lexer.bend as LX
import ./Core.bend as C
import ./Flatten.bend as FL
import ./LAWS.bend as Laws

# ---- Word / U32 Equality Helpers ----

def cmp_flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def cmp_fin_refl(b: Bool) -> {Word.cmp.fin(b, b, EQ{}) == EQ{} : Cmp}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word_cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, word_cmp_refl(p, t)) : {Word.cmp.fin(b, b, _) == EQ{} : Cmp}
          cmp_fin_refl(b)

def u32_is_eq_refl(x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  match x:
    case U32{w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, word_cmp_refl(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def cmp_fin_flip(ab: Bool, bb: Bool, c: Cmp) -> {Word.cmp.fin(ab, bb, cmp_flip(c)) == cmp_flip(Word.cmp.fin(bb, ab, c)) : Cmp}:
  match ab bb c:
    case True{} True{} LT{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case True{} True{} GT{}:
      {==}
    case True{} False{} LT{}:
      {==}
    case True{} False{} EQ{}:
      {==}
    case True{} False{} GT{}:
      {==}
    case False{} True{} LT{}:
      {==}
    case False{} True{} EQ{}:
      {==}
    case False{} True{} GT{}:
      {==}
    case False{} False{} LT{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case False{} False{} GT{}:
      {==}

def word_cmp_sym(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.cmp(n, a, b) == cmp_flip(Word.cmp(n, b, a)) : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          %Equal.sym(Cmp, Word.cmp(p, at, bt), cmp_flip(Word.cmp(p, bt, at)), word_cmp_sym(p, at, bt)) : {Word.cmp.fin(ab, bb, _) == cmp_flip(Word.cmp.fin(bb, ab, Word.cmp(p, bt, at))) : Cmp}
          cmp_fin_flip(ab, bb, Word.cmp(p, bt, at))

def cmp_is_eq_flip(c: Cmp) -> {Cmp.is_eq(cmp_flip(c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def u32_is_eq_sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, x, y), cmp_flip(Word.cmp(32n, y, x)), word_cmp_sym(32n, x, y)) : {Cmp.is_eq(_) == Cmp.is_eq(Word.cmp(32n, y, x)) : Bool}
      cmp_is_eq_flip(Word.cmp(32n, y, x))

# ---- Core Byte-List, String & Cross-Pass Codec Proofs ----

def rev_u32_rev(xs: List<&2, U32>, acc: List<&2, U32>) -> {C.rev_u32(C.rev_u32(xs, acc), Nil{}) == C.rev_u32(acc, xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      rev_u32_rev(rest, Con{x, acc})

def Laws.rev_u32_inv(xs):
  rev_u32_rev(xs, Nil{})

def rev_u32_pull(+xs: List<&2, U32>, -acc: List<&2, U32>, -ys: List<&2, U32>) -> {C.rev_u32(acc, C.rev_u32_app(xs, ys)) == C.rev_u32(C.rev_u32(xs, acc), ys) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %rev_u32_pull(t, Con{h, Nil{}}, ys) : {C.rev_u32(acc, _) == C.rev_u32(C.rev_u32(t, Con{h, acc}), ys) : List<&2, U32>}
      rev_u32_pull(t, Con{h, acc}, ys)

def Laws.rev_u32_app_assoc(xs, ys, zs):
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %rev_u32_pull(t, Con{h, Nil{}}, ys) : {C.rev_u32_app(_, zs) == C.rev_u32_app(Con{h, t}, C.rev_u32_app(ys, zs)) : List<&2, U32>}
      %rev_u32_pull(C.rev_u32_app(t, ys), Con{h, Nil{}}, zs) : {_ == C.rev_u32_app(Con{h, t}, C.rev_u32_app(ys, zs)) : List<&2, U32>}
      %rev_u32_pull(t, Con{h, Nil{}}, C.rev_u32_app(ys, zs)) : {Con{h, C.rev_u32_app(C.rev_u32_app(t, ys), zs)} == _ : List<&2, U32>}
      %Laws.rev_u32_app_assoc(t, ys, zs) : {Con{h, C.rev_u32_app(C.rev_u32_app(t, ys), zs)} == Con{h, _} : List<&2, U32>}
      {==}

def len_u32_go_shift(ys: List<&2, U32>, -a: U32) -> {C.len_u32_go(ys, U32.add(a, 1)) == U32.add(C.len_u32_go(ys, a), 1) : U32}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, rest}:
      len_u32_go_shift(rest, U32.add(a, 1))

def len_u32_rev_go(xs: List<&2, U32>, +ys: List<&2, U32>, -acc: U32) -> {C.len_u32_go(C.rev_u32(xs, ys), acc) == C.len_u32_go(xs, C.len_u32_go(ys, acc)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      %len_u32_go_shift(ys, acc) : {C.len_u32_go(C.rev_u32(rest, Con{x, ys}), acc) == C.len_u32_go(rest, _) : U32}
      len_u32_rev_go(rest, Con{x, ys}, acc)

def Laws.len_u32_rev(xs):
  len_u32_rev_go(xs, Nil{}, 0)

def Laws.u32_list_eq_refl(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, U32.is_eq(x, x), True{}, u32_is_eq_refl(x)) : {C.u32_list_eq_step(rest, rest, _) == True{} : Bool}
      Laws.u32_list_eq_refl(rest)

def u32_list_eq_step_sym(+xs: List<&2, U32>, +ys: List<&2, U32>, eq: Bool) -> {C.u32_list_eq_step(xs, ys, eq) == C.u32_list_eq_step(ys, xs, eq) : Bool}:
  match xs ys eq:
    case Nil{} Nil{} True{}:
      {==}
    case Nil{} Nil{} False{}:
      {==}
    case Nil{} Con{_, _} True{}:
      {==}
    case Nil{} Con{_, _} False{}:
      {==}
    case Con{_, _} Nil{} True{}:
      {==}
    case Con{_, _} Nil{} False{}:
      {==}
    case Con{_, _} Con{_, _} False{}:
      {==}
    case Con{+a, +ta} Con{+b, +tb} True{}:
      %u32_is_eq_sym(a, b) : {C.u32_list_eq_step(ta, tb, U32.is_eq(a, b)) == C.u32_list_eq_step(tb, ta, _) : Bool}
      u32_list_eq_step_sym(ta, tb, U32.is_eq(a, b))

def Laws.u32_list_eq_sym(xs, ys):
  u32_list_eq_step_sym(xs, ys, True{})

def str_rev_rev(s: String, acc: String) -> {C.str_rev(C.str_rev(s, acc), SNil{}) == C.str_rev(acc, s) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, rest}:
      str_rev_rev(rest, SCon{c, acc})

def Laws.str_rev_inv(s):
  str_rev_rev(s, SNil{})

def bytes_to_str_pull(+xs: List<&2, U32>, -acc: List<&2, U32>, -s: String) -> {C.bytes_to_str_go(acc, C.bytes_to_str_go(C.rev_u32(xs, Nil{}), s)) == C.bytes_to_str_go(C.rev_u32(xs, acc), s) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %bytes_to_str_pull(rest, Con{b, Nil{}}, s) : {C.bytes_to_str_go(acc, _) == C.bytes_to_str_go(C.rev_u32(rest, Con{b, acc}), s) : String}
      bytes_to_str_pull(rest, Con{b, acc}, s)

def Laws.core_ast_bytes_to_str_eq(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %bytes_to_str_pull(rest, Con{b, Nil{}}, SNil{}) : {_ == SCon{Char.from_u32(b), A.bytes_to_str(rest)} : String}
      %Laws.core_ast_bytes_to_str_eq(rest) : {SCon{Char.from_u32(b), C.bytes_to_str(rest)} == SCon{Char.from_u32(b), _} : String}
      {==}

def str_bytes_go(+xs: List<&2, U32>, -s: String, -acc: List<&2, U32>) -> {C.str_to_bytes_go(C.bytes_to_str_go(xs, s), acc) == C.str_to_bytes_go(s, C.rev_u32_app(xs, acc)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %rev_u32_pull(rest, Con{b, Nil{}}, acc) : {C.str_to_bytes_go(C.bytes_to_str_go(rest, SCon{Char.from_u32(b), s}), acc) == C.str_to_bytes_go(s, _) : List<&2, U32>}
      str_bytes_go(rest, SCon{Char.from_u32(b), s}, acc)

def Laws.str_bytes_roundtrip(xs):
  %Equal.sym(List<&2, U32>, C.str_to_bytes_go(C.bytes_to_str_go(C.rev_u32(xs, Nil{}), SNil{}), Nil{}), C.str_to_bytes_go(SNil{}, C.rev_u32_app(C.rev_u32(xs, Nil{}), Nil{})), str_bytes_go(C.rev_u32(xs, Nil{}), SNil{}, Nil{})) : {_ == xs : List<&2, U32>}
  %Equal.sym(List<&2, U32>, C.rev_u32(C.rev_u32(xs, Nil{}), Nil{}), xs, Laws.rev_u32_inv(xs)) : {C.rev_u32(C.rev_u32(_, Nil{}), Nil{}) == xs : List<&2, U32>}
  Laws.rev_u32_inv(xs)

def lex_core_bytes_eq_step(b: Bool, rx: List<&2, U32>, ry: List<&2, U32>, ih: {LX.bytes_eq(rx, ry) == C.u32_list_eq(rx, ry) : Bool}) -> {Bool.and(b, LX.bytes_eq(rx, ry)) == C.u32_list_eq_step(rx, ry, b) : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      match rx ry:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{_, _}:
          {==}
        case Con{_, _} Nil{}:
          {==}
        case Con{_, _} Con{_, _}:
          {==}

def Laws.lex_core_bytes_eq(xs, ys):
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{x, +rx} Con{y, +ry}:
      lex_core_bytes_eq_step(U32.is_eq(x, y), rx, ry, Laws.lex_core_bytes_eq(rx, ry))

# ---- Core 32-Bit Radix Trie & FNV-1a NameMap Proofs ----

def Laws.it_get_empty(V, k):
  {==}

def Laws.it_get_leaf_hit(V, k, v):
  %Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_is_eq_refl(k)) : {C.it_get_leaf(V, _, v) == Some{v} : Maybe<&2, V>}
  {==}

def Laws.it_set_empty_get(V, k, v):
  %Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_is_eq_refl(k)) : {C.it_get_leaf(V, _, v) == Some{v} : Maybe<&2, V>}
  {==}

def Laws.it_set_leaf_overwrite(V, k, v1, v2):
  %Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_is_eq_refl(k)) : {C.it_get(V, C.it_set_loop(V, 32n, C.it_set_leaf(V, _, 33n, 0n, k, v1, k, k, v2, Nil{})), k) == Some{v2} : Maybe<&2, V>}
  Laws.it_get_leaf_hit(V, k, v2)

def Laws.nm_get_empty(V, k):
  {==}

def Laws.nm_set_empty_get(V, k, v):
  +h = C.name_hash(k)
  %Equal.sym(Bool, U32.is_eq(h, h), True{}, u32_is_eq_refl(h)) : {C.nm_get_bucket(V, C.it_get_leaf(List<&2, C.NMEntry<V>>, _, Con{C.NMEntry{k, v}, Nil{}}), k) == Some{v} : Maybe<&2, V>}
  %Equal.sym(Bool, C.u32_list_eq(k, k), True{}, Laws.u32_list_eq_refl(k)) : {C.nm_bucket_get_if(V, Nil{}, _, v, k) == Some{v} : Maybe<&2, V>}
  {==}

# ---- Quantity & Affinity Semilattice Proofs ----

def Laws.quant_join_comm(a, b):
  match a b:
    case A.QNone{} A.QNone{}:
      {==}
    case A.QNone{} A.QLone{}:
      {==}
    case A.QNone{} A.QMany{}:
      {==}
    case A.QLone{} A.QNone{}:
      {==}
    case A.QLone{} A.QLone{}:
      {==}
    case A.QLone{} A.QMany{}:
      {==}
    case A.QMany{} A.QNone{}:
      {==}
    case A.QMany{} A.QLone{}:
      {==}
    case A.QMany{} A.QMany{}:
      {==}

def Laws.quant_join_assoc(a, b, c):
  match a b c:
    case A.QNone{} A.QNone{} A.QNone{}:
      {==}
    case A.QNone{} A.QNone{} A.QLone{}:
      {==}
    case A.QNone{} A.QNone{} A.QMany{}:
      {==}
    case A.QNone{} A.QLone{} A.QNone{}:
      {==}
    case A.QNone{} A.QLone{} A.QLone{}:
      {==}
    case A.QNone{} A.QLone{} A.QMany{}:
      {==}
    case A.QNone{} A.QMany{} A.QNone{}:
      {==}
    case A.QNone{} A.QMany{} A.QLone{}:
      {==}
    case A.QNone{} A.QMany{} A.QMany{}:
      {==}
    case A.QLone{} A.QNone{} A.QNone{}:
      {==}
    case A.QLone{} A.QNone{} A.QLone{}:
      {==}
    case A.QLone{} A.QNone{} A.QMany{}:
      {==}
    case A.QLone{} A.QLone{} A.QNone{}:
      {==}
    case A.QLone{} A.QLone{} A.QLone{}:
      {==}
    case A.QLone{} A.QLone{} A.QMany{}:
      {==}
    case A.QLone{} A.QMany{} A.QNone{}:
      {==}
    case A.QLone{} A.QMany{} A.QLone{}:
      {==}
    case A.QLone{} A.QMany{} A.QMany{}:
      {==}
    case A.QMany{} A.QNone{} A.QNone{}:
      {==}
    case A.QMany{} A.QNone{} A.QLone{}:
      {==}
    case A.QMany{} A.QNone{} A.QMany{}:
      {==}
    case A.QMany{} A.QLone{} A.QNone{}:
      {==}
    case A.QMany{} A.QLone{} A.QLone{}:
      {==}
    case A.QMany{} A.QLone{} A.QMany{}:
      {==}
    case A.QMany{} A.QMany{} A.QNone{}:
      {==}
    case A.QMany{} A.QMany{} A.QLone{}:
      {==}
    case A.QMany{} A.QMany{} A.QMany{}:
      {==}

def Laws.quant_join_idem(a):
  match a:
    case A.QNone{}:
      {==}
    case A.QLone{}:
      {==}
    case A.QMany{}:
      {==}

def Laws.quant_join_id_r(a):
  match a:
    case A.QNone{}:
      {==}
    case A.QLone{}:
      {==}
    case A.QMany{}:
      {==}

def Laws.quant_add_comm(a, b):
  match a b:
    case A.QNone{} A.QNone{}:
      {==}
    case A.QNone{} A.QLone{}:
      {==}
    case A.QNone{} A.QMany{}:
      {==}
    case A.QLone{} A.QNone{}:
      {==}
    case A.QLone{} A.QLone{}:
      {==}
    case A.QLone{} A.QMany{}:
      {==}
    case A.QMany{} A.QNone{}:
      {==}
    case A.QMany{} A.QLone{}:
      {==}
    case A.QMany{} A.QMany{}:
      {==}

def Laws.quant_add_assoc(a, b, c):
  match a b c:
    case A.QNone{} A.QNone{} A.QNone{}:
      {==}
    case A.QNone{} A.QNone{} A.QLone{}:
      {==}
    case A.QNone{} A.QNone{} A.QMany{}:
      {==}
    case A.QNone{} A.QLone{} A.QNone{}:
      {==}
    case A.QNone{} A.QLone{} A.QLone{}:
      {==}
    case A.QNone{} A.QLone{} A.QMany{}:
      {==}
    case A.QNone{} A.QMany{} A.QNone{}:
      {==}
    case A.QNone{} A.QMany{} A.QLone{}:
      {==}
    case A.QNone{} A.QMany{} A.QMany{}:
      {==}
    case A.QLone{} A.QNone{} A.QNone{}:
      {==}
    case A.QLone{} A.QNone{} A.QLone{}:
      {==}
    case A.QLone{} A.QNone{} A.QMany{}:
      {==}
    case A.QLone{} A.QLone{} A.QNone{}:
      {==}
    case A.QLone{} A.QLone{} A.QLone{}:
      {==}
    case A.QLone{} A.QLone{} A.QMany{}:
      {==}
    case A.QLone{} A.QMany{} A.QNone{}:
      {==}
    case A.QLone{} A.QMany{} A.QLone{}:
      {==}
    case A.QLone{} A.QMany{} A.QMany{}:
      {==}
    case A.QMany{} A.QNone{} A.QNone{}:
      {==}
    case A.QMany{} A.QNone{} A.QLone{}:
      {==}
    case A.QMany{} A.QNone{} A.QMany{}:
      {==}
    case A.QMany{} A.QLone{} A.QNone{}:
      {==}
    case A.QMany{} A.QLone{} A.QLone{}:
      {==}
    case A.QMany{} A.QLone{} A.QMany{}:
      {==}
    case A.QMany{} A.QMany{} A.QNone{}:
      {==}
    case A.QMany{} A.QMany{} A.QLone{}:
      {==}
    case A.QMany{} A.QMany{} A.QMany{}:
      {==}

def Laws.quant_dem_dist_join(q, a, b):
  match q:
    case A.QNone{}:
      {==}
    case A.QLone{}:
      {==}
    case A.QMany{}:
      {==}

def patt_mark_go_join(rs: List<&2, C.CCase>, +a: A.Quan, +b: A.Quan) -> {FL.patt_mark_go(rs, C.quant_join(a, b)) == C.quant_join(a, FL.patt_mark_go(rs, b)) : A.Quan}:
  match rs:
    case Nil{}:
      {==}
    case Con{C.CCase{ps, _}, rest}:
      match ps:
        case Nil{}:
          patt_mark_go_join(rest, a, b)
        case Con{C.PC{_, _}, _}:
          patt_mark_go_join(rest, a, b)
        case Con{C.PV{C.CPVar{_, _, +pq}}, _}:
          %Equal.sym(A.Quan, C.quant_join(C.quant_join(a, b), pq), C.quant_join(a, C.quant_join(b, pq)), Laws.quant_join_assoc(a, b, pq)) : {FL.patt_mark_go(rest, _) == C.quant_join(a, FL.patt_mark_go(rest, C.quant_join(b, pq))) : A.Quan}
          patt_mark_go_join(rest, a, C.quant_join(b, pq))

def Laws.patt_mark_monotone(k, i, q, rs):
  %patt_mark_go_join(rs, q, q) : {_ == FL.patt_mark_go(rs, q) : A.Quan}
  %Equal.sym(A.Quan, C.quant_join(q, q), q, Laws.quant_join_idem(q)) : {FL.patt_mark_go(rs, _) == FL.patt_mark_go(rs, q) : A.Quan}
  {==}

def Laws.patt_mark_preserves_many(k, i, rs):
  match rs:
    case Nil{}:
      {==}
    case Con{C.CCase{ps, _}, rest}:
      match ps:
        case Nil{}:
          Laws.patt_mark_preserves_many(k, i, rest)
        case Con{C.PC{_, _}, _}:
          Laws.patt_mark_preserves_many(k, i, rest)
        case Con{C.PV{C.CPVar{_, _, pq}}, _}:
          match pq:
            case A.QNone{}:
              Laws.patt_mark_preserves_many(k, i, rest)
            case A.QLone{}:
              Laws.patt_mark_preserves_many(k, i, rest)
            case A.QMany{}:
              Laws.patt_mark_preserves_many(k, i, rest)

# ---- Pattern-Match Flattening, Substitution & Lexer Proofs ----

def Laws.patt_term_var(k, i, q):
  {==}

def Laws.sub_scrut_hit(k, i, v):
  %Equal.sym(Bool, U32.is_eq(i, i), True{}, u32_is_eq_refl(i)) : {FL.sub_scrut_eq(_, C.CVar{k, i, False{}, None{}}, v) == FL.patt_term(v) : C.CTerm}
  {==}

def wrap_lams_rev_pull(+ws: List<&2, C.CPVar>, -acc: List<&2, C.CPVar>, -body: C.CTerm) -> {FL.wrap_lams_rev(acc, FL.wrap_lams(ws, body)) == FL.wrap_lams_rev(C.rev_cpvars(ws, acc), body) : C.CTerm}:
  match ws:
    case Nil{}:
      {==}
    case Con{C.CPVar{+k, +i, +q}, +rest}:
      %wrap_lams_rev_pull(rest, Con{C.CPVar{k, i, q}, Nil{}}, body) : {FL.wrap_lams_rev(acc, _) == FL.wrap_lams_rev(C.rev_cpvars(rest, Con{C.CPVar{k, i, q}, acc}), body) : C.CTerm}
      wrap_lams_rev_pull(rest, Con{C.CPVar{k, i, q}, acc}, body)

def Laws.unwrap_wrap_lams(ws, body):
  match ws:
    case Nil{}:
      {==}
    case Con{C.CPVar{+k, +i, +q}, +rest}:
      %wrap_lams_rev_pull(rest, Con{C.CPVar{k, i, q}, Nil{}}, body) : {FL.unwrap_lams(Con{C.CPVar{k, i, q}, rest}, _) == FL.UnwrapOk{body} : FL.UnwrapRes}
      Laws.unwrap_wrap_lams(rest, body)

def cpvars_to_patts_pull(+xs: List<&2, C.CPVar>, -acc: List<&2, C.CPatt>) -> {C.rev_cpatts(acc, FL.cpvars_to_patts_go(xs, Nil{})) == FL.cpvars_to_patts_go(xs, acc) : List<&2, C.CPatt>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      %cpvars_to_patts_pull(rest, Con{C.PV{v}, Nil{}}) : {C.rev_cpatts(acc, _) == FL.cpvars_to_patts_go(rest, Con{C.PV{v}, acc}) : List<&2, C.CPatt>}
      cpvars_to_patts_pull(rest, Con{C.PV{v}, acc})

def patts_as_pvars_go(+xs: List<&2, C.CPVar>, -acc: List<&2, C.CPVar>) -> {FL.patts_as_pvars(FL.cpvars_to_patts_go(xs, Nil{}), acc) == FL.PVListOk{C.rev_cpvars(acc, xs)} : FL.PVarListRes}:
  match xs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      %cpvars_to_patts_pull(rest, Con{C.PV{v}, Nil{}}) : {FL.patts_as_pvars(_, acc) == FL.PVListOk{C.rev_cpvars(acc, Con{v, rest})} : FL.PVarListRes}
      patts_as_pvars_go(rest, Con{v, acc})

def Laws.patts_as_pvars_roundtrip(xs):
  patts_as_pvars_go(xs, Nil{})

def Laws.lex_digit_implies_hex(c, e):
  %Equal.sym(Bool, LX.is_digit(c), True{}, e) : {Bool.or(_, Bool.or(Bool.and(U32.is_ge(c, 97), U32.is_le(c, 102)), Bool.and(U32.is_ge(c, 65), U32.is_le(c, 70)))) == True{} : Bool}
  {==}

def Laws.lex_head_implies_name(c, e):
  %Equal.sym(Bool, LX.is_head(c), True{}, e) : {Bool.or(_, Bool.or(LX.is_digit(c), U32.is_eq(c, 46))) == True{} : Bool}
  {==}
