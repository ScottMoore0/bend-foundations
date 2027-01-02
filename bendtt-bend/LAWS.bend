# Intrinsic kernel invariants for bendtt-bend (pure specifications; proofs in PROOF.bend).
import Base
import ./Syntax.bend as S
import ./Eval.bend as E
import ./SCT.bend as T
import ./Checker.bend as C

# ---- 1. Quantity, Subtyping & Conversion Algebra ----

law q_eq_refl_sym:
  for a: S.Quan
  for b: S.Quan
  {S.q_eq(a, a) == True{} : Bool}
  & {S.q_eq(a, b) == S.q_eq(b, a) : Bool}

law q_eq_sound:
  for a: S.Quan
  for b: S.Quan
  for h: {S.q_eq(a, b) == True{} : Bool}
  {a == b : S.Quan}

law q_fld_assoc:
  for a: S.Quan
  for -b: S.Quan
  for -c: S.Quan
  {S.q_fld(S.q_fld(a, b), c) == S.q_fld(a, S.q_fld(b, c)) : S.Quan}

law q_lin_idem_live:
  for q: S.Quan
  {S.q_lin(S.q_lin(q)) == S.q_lin(q) : S.Quan}
  & {S.q_live(S.q_lin(q)) == S.q_live(q) : Bool}

law qmin_unit_zero:
  for +a: S.Term
  {S.qmin(S.TLab{2}, a) == a : S.Term}
  & {S.qmin(a, S.TLab{2}) == a : S.Term}
  & {S.qmin(S.TLab{0}, a) == S.TLab{0} : S.Term}
  & {S.qmin(a, S.TLab{0}) == S.TLab{0} : S.Term}

law qge_leaf_bounds:
  for -bk: S.Book
  for -cl: Bool
  for +g: S.Term
  for -h: S.Term
  for -ks: List<&2, E.QK>
  {E.qge_leaf(bk, cl, S.TLab{2}, h, ks) == E.QRet{True{}, True{}, ks} : E.QSt}
  & {E.qge_leaf(bk, cl, g, S.TLab{0}, ks) == E.QRet{True{}, True{}, ks} : E.QSt}
  & {E.qge_leaf(bk, cl, g, S.TLab{1}, ks) == E.QRet{True{}, True{}, ks} : E.QSt}

law fits_enu_refl:
  for -bk: S.Book
  for -cl: Bool
  for +ks: List<&2, U32>
  for -rest: List<&2, E.TermPair>
  {E.fits_pair(bk, cl, S.TEnu{ks}, S.TEnu{ks}, rest) == E.FWork{rest} : E.FitsSt}

law fits_enu_trans:
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  for +zs: List<&2, U32>
  for +h1: {S.u32_list_sub(xs, ys) == True{} : Bool}
  for +h2: {S.u32_list_sub(ys, zs) == True{} : Bool}
  {S.u32_list_sub(xs, zs) == True{} : Bool}

# ---- 2. Term, Substitution, Equality & Trie Invariants ----

law term_shift_zero:
  for +t: S.Term
  for +cut: U32
  {S.term_shift(t, cut, 0) == t : S.Term}
  & {S.term_shift_go(t, cut, 0) == t : S.Term}

law u32_list_eq_refl_sym:
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  {S.u32_list_eq(xs, xs) == True{} : Bool}
  & {S.u32_list_eq(xs, ys) == S.u32_list_eq(ys, xs) : Bool}

law eq_step_atom_refl:
  for +k: U32
  for +ks: List<&2, U32>
  for -rest: List<&2, S.EqPair>
  {S.eq_step_pair(S.TVar{k}, S.TVar{k}, rest) == S.EqWork{rest} : S.EqSt}
  & {S.eq_step_pair(S.TRef{k}, S.TRef{k}, rest) == S.EqWork{rest} : S.EqSt}
  & {S.eq_step_pair(S.TLab{k}, S.TLab{k}, rest) == S.EqWork{rest} : S.EqSt}
  & {S.eq_step_pair(S.TEnu{ks}, S.TEnu{ks}, rest) == S.EqWork{rest} : S.EqSt}
  & {S.eq_step_pair(S.TEfq{}, S.TEfq{}, rest) == S.EqWork{rest} : S.EqSt}
  & {S.eq_step_pair(S.TRfl{}, S.TRfl{}, rest) == S.EqWork{rest} : S.EqSt}

law book_get_empty:
  for -k: U32
  {S.book_get(S.book_nil(), k) == None{} : Maybe<&2, S.Def>}
  & {S.book_index(S.book_nil(), k) == None{} : Maybe<&2, U32>}

law book_get_singleton:
  for +id: U32
  for -T: S.Term
  for -v: S.Term
  for -opq: Bool
  {S.book_get(S.book_of(Con{S.Def{id, T, v, opq}, Nil{}}), id) == Some{S.Def{id, T, v, opq}} : Maybe<&2, S.Def>}
  & {S.book_index(S.book_of(Con{S.Def{id, T, v, opq}, Nil{}}), id) == Some{0} : Maybe<&2, U32>}

law us_has_empty:
  for -k: U32
  {T.us_has(T.USEmpty{}, k) == False{} : Bool}

law us_has_after_add:
  for +s: T.U32Set
  for +k: U32
  {T.us_has(T.us_add(s, k), k) == True{} : Bool}

# ---- 3. SCT Call-Matrix & Lexicographic Algebra ----

law rel_comp_laws:
  for a: T.Rel
  for -b: T.Rel
  for -c: T.Rel
  {T.rel_comp(T.rel_comp(a, b), c) == T.rel_comp(a, T.rel_comp(b, c)) : T.Rel}
  & {T.rel_comp(T.REq{}, a) == a : T.Rel}
  & {T.rel_comp(a, T.REq{}) == a : T.Rel}
  & {T.rel_comp(T.RLt{}, a) == T.RLt{} : T.Rel}
  & {T.rel_comp(a, T.RLt{}) == T.RLt{} : T.Rel}

law rel_join_laws:
  for a: T.Rel
  for b: T.Rel
  for -c: T.Rel
  {T.rel_join(a, b) == T.rel_join(b, a) : T.Rel}
  & {T.rel_join(T.rel_join(a, b), c) == T.rel_join(a, T.rel_join(b, c)) : T.Rel}
  & {T.rel_join(a, a) == a : T.Rel}

law ord_then_laws:
  for a: T.Ord
  for -b: T.Ord
  for -c: T.Ord
  {T.ord_then(T.ord_then(a, b), c) == T.ord_then(a, T.ord_then(b, c)) : T.Ord}
  & {T.ord_then(T.OEq{}, a) == a : T.Ord}
  & {T.ord_then(a, T.OEq{}) == a : T.Ord}

law edge_eq_refl_sym:
  for +e1: T.Edge
  for +e2: T.Edge
  {T.edge_eq(e1, e1) == True{} : Bool}
  & {T.edge_eq(e1, e2) == T.edge_eq(e2, e1) : Bool}

law edge_comp_endpoints:
  for -s1: U32
  for +mid: U32
  for -d2: U32
  for -a1: List<&2, T.Arc>
  for -a2: List<&2, T.Arc>
  {T.edge_comp(T.Edge{s1, mid, a1}, T.Edge{mid, d2, a2})
    == Some{T.Edge{s1, d2, T.norm_arcs(T.comp_arcs(a1, a2))}} : Maybe<&2, T.Edge>}

law edge_is_idem_self_loop:
  for +s: U32
  for +d: U32
  for -arcs: List<&2, T.Arc>
  for h: {T.edge_is_idem(T.Edge{s, d, arcs}) == True{} : Bool}
  {s == d : U32}

law all_idem_safe_sound:
  for +e: T.Edge
  for -rest: List<&2, T.Edge>
  for h_safe: {T.all_idem_safe(Con{e, rest}) == True{} : Bool}
  for h_idem: {T.edge_is_idem(e) == True{} : Bool}
  {T.edge_has_strict_loop(e) == True{} : Bool}

# ---- 4. Deterministic Parallel Merge & Checker Algebra ----

law par_merge_units:
  for a: C.ParRes
  {C.par_merge(C.POk{}, a) == a : C.ParRes}
  & {C.par_merge(a, C.POk{}) == a : C.ParRes}

law par_merge_assoc:
  for +a: C.ParRes
  for +b: C.ParRes
  for +c: C.ParRes
  {C.par_merge(C.par_merge(a, b), c) == C.par_merge(a, C.par_merge(b, c)) : C.ParRes}

law par_merge_min_err:
  for +ia: U32
  for +ib: U32
  for -ra: C.ChkRes
  for -rb: C.ChkRes
  for +h: {U32.is_lt(ia, ib) == True{} : Bool}
  {C.par_merge(C.PErr{ia, ra}, C.PErr{ib, rb}) == C.PErr{ia, ra} : C.ParRes}
  & {C.par_merge(C.PErr{ib, rb}, C.PErr{ia, ra}) == C.PErr{ia, ra} : C.ParRes}
