# BendCore Syntax, Substitutions, Book, and .bendttb Binary Decoder (Pure Bend 2)
# Exact 1-to-1 mirror of foundations/BendCore/Syntax.lean using interned U32 IDs:
#   0 = "Q0", 1 = "Q1", 2 = "Q2", 3 = "()", 4+ = user names/labels.
import Base

type Quan is Data:
  Q0{}
  Q1{}
  Q2{}

type Term is Data:
  TVar{i: U32}
  TRef{k: U32}
  TAnn{x: Term, T: Term}
  TLet{q: Quan, v: Term, f: Term}
  TTyp{q: Term}
  TMin{a: Term, b: Term}
  TAll{q: Quan, A: Term, B: Term}
  TLam{q: Quan, f: Term}
  TApp{q: Quan, f: Term, x: Term}
  TSig{q: Quan, A: Term, B: Term}
  TTup{q: Quan, a: Term, b: Term}
  TPrj{h: Term}
  TEnu{ks: List<&2, U32>}
  TLab{k: U32}
  TMat{k: U32, h: Term, m: Term}
  TEfq{}
  TEql{a: Term, b: Term, T: Term}
  TRfl{}
  TRwt{e: Term, P: Term, f: Term}

type Def is Data:
  Def{id: U32, T: Term, v: Term, opq: Bool}

type Arg is Data:
  Arg{q: Quan, x: Term}

type CtxEntry is Data:
  CtxEntry{ty: Term, val: Maybe<&2, Term>}

def T1() -> Term:
  TTyp{TLab{1}}

def T2() -> Term:
  TTyp{TLab{2}}

def QS() -> List<&2, U32>:
  Con{0, Con{1, Con{2, Nil{}}}}

def pick_u32(b: Bool, x: U32, y: U32) -> U32:
  match b:
    case True{}:
      x
    case False{}:
      y

def pick_term(b: Bool, x: Term, y: Term) -> Term:
  match b:
    case True{}:
      x
    case False{}:
      y

# ---- Quan operations ----

def q_live(q: Quan) -> Bool:
  match q:
    case Q0{}:
      False{}
    case Q1{}:
      True{}
    case Q2{}:
      True{}

def q_lin(q: Quan) -> Quan:
  match q:
    case Q0{}:
      Q0{}
    case Q1{}:
      Q1{}
    case Q2{}:
      Q1{}

def q_fld(r: Quan, q: Quan) -> Quan:
  match r:
    case Q0{}:
      Q0{}
    case Q1{}:
      q
    case Q2{}:
      Q2{}

def q_eq(a: Quan, b: Quan) -> Bool:
  match a:
    case Q0{}:
      match b:
        case Q0{}:
          True{}
        case _:
          False{}
    case Q1{}:
      match b:
        case Q1{}:
          True{}
        case _:
          False{}
    case Q2{}:
      match b:
        case Q2{}:
          True{}
        case _:
          False{}

def q_is2(q: Quan) -> Bool:
  match q:
    case Q2{}:
      True{}
    case _:
      False{}

def q_allows(q: Quan, n: U32) -> Bool:
  match q:
    case Q0{}:
      U32.is_eq(n, 0)
    case Q1{}:
      U32.is_le(n, 1)
    case Q2{}:
      True{}

def kindof(q: Quan, K: Term) -> Term:
  match q:
    case Q0{}:
      T1()
    case Q1{}:
      K
    case Q2{}:
      T2()

def qmin_lab_r(b: Term, +k: U32) -> Term:
  match b:
    case TLab{+j}:
      pick_term(U32.is_eq(j, 2), TLab{k},
        pick_term(U32.is_eq(j, 0), TLab{0},
          pick_term(Bool.and(U32.is_eq(k, 1), U32.is_eq(j, 1)), TLab{1},
            TMin{TLab{k}, TLab{j}})))
    case b2:
      TMin{TLab{k}, b2}

def qmin_other(+a: Term, b: Term) -> Term:
  match b:
    case TLab{+j}:
      pick_term(U32.is_eq(j, 2), a,
        pick_term(U32.is_eq(j, 0), TLab{0}, TMin{a, TLab{j}}))
    case b2:
      TMin{a, b2}

def qmin(a: Term, +b: Term) -> Term:
  match a:
    case TLab{+k}:
      pick_term(U32.is_eq(k, 2), b,
        pick_term(U32.is_eq(k, 0), TLab{0}, qmin_lab_r(b, k)))
    case a2:
      qmin_other(a2, b)

# ---- U32 List helpers ----

def u32_list_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          True{}
        case Con{_, _}:
          False{}
    case Con{a, as}:
      match ys:
        case Nil{}:
          False{}
        case Con{b, bs}:
          Bool.and(U32.is_eq(a, b), u32_list_eq(as, bs))

def u32_list_has(xs: List<&2, U32>, +k: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(U32.is_eq(x, k), u32_list_has(rest, k))

def u32_list_sub(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(u32_list_has(ys, x), u32_list_sub(rest, ys))

def pick_u32_list(c: Bool, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match c:
    case True{}:
      a
    case False{}:
      b

def u32_list_erase(xs: List<&2, U32>, +k: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +rest}:
      pick_u32_list(U32.is_eq(x, k), rest, Con{x, u32_list_erase(rest, k)})

# ---- Syntactic Term equality (lazy short-circuiting worklist, zero eager Bool.and blowup!) ----

type EqPair is Data:
  EqPair{a: Term, b: Term}

type EqSt is Data:
  EqWork{w: List<&2, EqPair>}
  EqDone{ok: Bool}

def eq_push_if(ok: Bool, w: List<&2, EqPair>) -> EqSt:
  match ok:
    case True{}:
      EqWork{w}
    case False{}:
      EqDone{False{}}

def eq_step_pair(a: Term, b: Term, rest: List<&2, EqPair>) -> EqSt:
  match a:
    case TVar{i}:
      match b:
        case TVar{j}:
          eq_push_if(U32.is_eq(i, j), rest)
        case _:
          EqDone{False{}}
    case TRef{k}:
      match b:
        case TRef{j}:
          eq_push_if(U32.is_eq(k, j), rest)
        case _:
          EqDone{False{}}
    case TAnn{x, T}:
      match b:
        case TAnn{y, U}:
          EqWork{Con{EqPair{x, y}, Con{EqPair{T, U}, rest}}}
        case _:
          EqDone{False{}}
    case TLet{q, v, f}:
      match b:
        case TLet{p, w, g}:
          eq_push_if(q_eq(q, p), Con{EqPair{v, w}, Con{EqPair{f, g}, rest}})
        case _:
          EqDone{False{}}
    case TTyp{q}:
      match b:
        case TTyp{p}:
          EqWork{Con{EqPair{q, p}, rest}}
        case _:
          EqDone{False{}}
    case TMin{x, y}:
      match b:
        case TMin{u, v}:
          EqWork{Con{EqPair{x, u}, Con{EqPair{y, v}, rest}}}
        case _:
          EqDone{False{}}
    case TAll{q, A, B}:
      match b:
        case TAll{p, C, D}:
          eq_push_if(q_eq(q, p), Con{EqPair{A, C}, Con{EqPair{B, D}, rest}})
        case _:
          EqDone{False{}}
    case TLam{q, f}:
      match b:
        case TLam{p, g}:
          eq_push_if(q_eq(q, p), Con{EqPair{f, g}, rest})
        case _:
          EqDone{False{}}
    case TApp{q, f, x}:
      match b:
        case TApp{p, g, y}:
          eq_push_if(q_eq(q, p), Con{EqPair{f, g}, Con{EqPair{x, y}, rest}})
        case _:
          EqDone{False{}}
    case TSig{q, A, B}:
      match b:
        case TSig{p, C, D}:
          eq_push_if(q_eq(q, p), Con{EqPair{A, C}, Con{EqPair{B, D}, rest}})
        case _:
          EqDone{False{}}
    case TTup{q, x, y}:
      match b:
        case TTup{p, u, v}:
          eq_push_if(q_eq(q, p), Con{EqPair{x, u}, Con{EqPair{y, v}, rest}})
        case _:
          EqDone{False{}}
    case TPrj{h}:
      match b:
        case TPrj{g}:
          EqWork{Con{EqPair{h, g}, rest}}
        case _:
          EqDone{False{}}
    case TEnu{ks}:
      match b:
        case TEnu{js}:
          eq_push_if(u32_list_eq(ks, js), rest)
        case _:
          EqDone{False{}}
    case TLab{k}:
      match b:
        case TLab{j}:
          eq_push_if(U32.is_eq(k, j), rest)
        case _:
          EqDone{False{}}
    case TMat{k, h, m}:
      match b:
        case TMat{j, g, n}:
          eq_push_if(U32.is_eq(k, j), Con{EqPair{h, g}, Con{EqPair{m, n}, rest}})
        case _:
          EqDone{False{}}
    case TEfq{}:
      match b:
        case TEfq{}:
          EqWork{rest}
        case _:
          EqDone{False{}}
    case TEql{x, y, T}:
      match b:
        case TEql{u, v, U}:
          EqWork{Con{EqPair{x, u}, Con{EqPair{y, v}, Con{EqPair{T, U}, rest}}}}
        case _:
          EqDone{False{}}
    case TRfl{}:
      match b:
        case TRfl{}:
          EqWork{rest}
        case _:
          EqDone{False{}}
    case TRwt{e, P, f}:
      match b:
        case TRwt{d, Q, g}:
          EqWork{Con{EqPair{e, d}, Con{EqPair{P, Q}, Con{EqPair{f, g}, rest}}}}
        case _:
          EqDone{False{}}

def eq_step(w: List<&2, EqPair>) -> EqSt:
  match w:
    case Nil{}:
      EqDone{True{}}
    case Con{EqPair{a, b}, rest}:
      eq_step_pair(a, b, rest)

def eq_go(fuel: Nat, st: EqSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+f:
      match st:
        case EqDone{ok}:
          ok
        case EqWork{w}:
          eq_go(f, eq_step(w))

def term_eq(a: Term, b: Term) -> Bool:
  eq_go(20000000n, EqWork{Con{EqPair{a, b}, Nil{}}})

# ---- Book & Ctx lookups ----

type IDef is Data:
  IDef{idx: U32, d: Def}

type BookTrie is Data:
  BTEmpty{}
  BTLeaf{xs: List<&2, IDef>}
  BTNode{l: BookTrie, r: BookTrie}

type Book is Data:
  Book{defs: List<&2, Def>, trie: BookTrie}

def pick_maybe_idef(c: Bool, a: Maybe<&2, IDef>, b: Maybe<&2, IDef>) -> Maybe<&2, IDef>:
  match c:
    case True{}:
      a
    case False{}:
      b

def idef_list_get(xs: List<&2, IDef>, +k: U32) -> Maybe<&2, IDef>:
  match xs:
    case Nil{}:
      None{}
    case Con{IDef{idx, Def{+id, T, v, opq}}, rest}:
      pick_maybe_idef(U32.is_eq(id, k), Some{IDef{idx, Def{id, T, v, opq}}}, idef_list_get(rest, k))

def bt_pick(is_zero: Bool, l: BookTrie, r: BookTrie) -> BookTrie:
  match is_zero:
    case True{}:
      l
    case False{}:
      r

def bt_get_go(depth: Nat, t: BookTrie, +k: U32, +rem: U32) -> Maybe<&2, IDef>:
  match depth:
    case 0n:
      match t:
        case BTLeaf{xs}:
          idef_list_get(xs, k)
        case _:
          None{}
    case 1n+d:
      match t:
        case BTEmpty{}:
          None{}
        case BTLeaf{xs}:
          idef_list_get(xs, k)
        case BTNode{l, r}:
          bt_get_go(d, bt_pick(U32.is_eq(U32.and(rem, 1), 0), l, r), k, U32.shr(rem))

type BTZip is Data:
  BZLeft{r: BookTrie}
  BZRight{l: BookTrie}

def bt_unzip(zs: List<&2, BTZip>, t: BookTrie) -> BookTrie:
  match zs:
    case Nil{}:
      t
    case Con{BZLeft{r}, rest}:
      bt_unzip(rest, BTNode{t, r})
    case Con{BZRight{l}, rest}:
      bt_unzip(rest, BTNode{l, t})

def idef_list_append(xs: List<&2, IDef>, v: IDef) -> List<&2, IDef>:
  match xs:
    case Nil{}:
      Con{v, Nil{}}
    case Con{x, rest}:
      Con{x, idef_list_append(rest, v)}

type BTDown is Data:
  BTDown{sub: BookTrie, z: BTZip}

def bt_down_step(is_zero: Bool, l: BookTrie, r: BookTrie) -> BTDown:
  match is_zero:
    case True{}:
      BTDown{l, BZLeft{r}}
    case False{}:
      BTDown{r, BZRight{l}}

def bt_down_sub(d: BTDown) -> BookTrie:
  match d:
    case BTDown{sub, _}:
      sub

def bt_down_z(d: BTDown) -> BTZip:
  match d:
    case BTDown{_, z}:
      z

def bt_ins_go(depth: Nat, t: BookTrie, +rem: U32, v: IDef, zs: List<&2, BTZip>) -> BookTrie:
  match depth:
    case 0n:
      match t:
        case BTLeaf{xs}:
          bt_unzip(zs, BTLeaf{idef_list_append(xs, v)})
        case _:
          bt_unzip(zs, BTLeaf{Con{v, Nil{}}})
    case 1n+d:
      match t:
        case BTNode{l, r}:
          +dn = bt_down_step(U32.is_eq(U32.and(rem, 1), 0), l, r)
          bt_ins_go(d, bt_down_sub(dn), U32.shr(rem), v, Con{bt_down_z(dn), zs})
        case _:
          +dn = bt_down_step(U32.is_eq(U32.and(rem, 1), 0), BTEmpty{}, BTEmpty{})
          bt_ins_go(d, bt_down_sub(dn), U32.shr(rem), v, Con{bt_down_z(dn), zs})

def bt_from_defs(ds: List<&2, Def>, +idx: U32, acc: BookTrie) -> BookTrie:
  match ds:
    case Nil{}:
      acc
    case Con{Def{+id, T, v, opq}, rest}:
      bt_from_defs(rest, U32.add(idx, 1), bt_ins_go(12n, acc, id, IDef{idx, Def{id, T, v, opq}}, Nil{}))

def book_nil() -> Book:
  Book{Nil{}, BTEmpty{}}

def book_of(+ds: List<&2, Def>) -> Book:
  Book{ds, bt_from_defs(ds, 0, BTEmpty{})}

def book_defs(bk: Book) -> List<&2, Def>:
  match bk:
    case Book{ds, _}:
      ds

def book_get_idef(bk: Book, +k: U32) -> Maybe<&2, IDef>:
  match bk:
    case Book{_, trie}:
      bt_get_go(12n, trie, k, k)

def book_get_snd(m: Maybe<&2, IDef>) -> Maybe<&2, Def>:
  match m:
    case None{}:
      None{}
    case Some{IDef{_, d}}:
      Some{d}

def book_get_fst(m: Maybe<&2, IDef>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{IDef{i, _}}:
      Some{i}

def book_get(bk: Book, k: U32) -> Maybe<&2, Def>:
  book_get_snd(book_get_idef(bk, k))

def book_index(bk: Book, k: U32) -> Maybe<&2, U32>:
  book_get_fst(book_get_idef(bk, k))

def env_get_nat(e: List<&2, Term>, i: Nat) -> Maybe<&2, Term>:
  match e:
    case Nil{}:
      None{}
    case Con{v, rest}:
      match i:
        case 0n:
          Some{v}
        case 1n+p:
          env_get_nat(rest, p)

def env_get(e: List<&2, Term>, i: U32) -> Maybe<&2, Term>:
  env_get_nat(e, U32.to_nat(i))

def ctx_get_nat(c: List<&2, CtxEntry>, i: Nat) -> Maybe<&2, CtxEntry>:
  match c:
    case Nil{}:
      None{}
    case Con{v, rest}:
      match i:
        case 0n:
          Some{v}
        case 1n+p:
          ctx_get_nat(rest, p)

def ctx_get(c: List<&2, CtxEntry>, i: U32) -> Maybe<&2, CtxEntry>:
  ctx_get_nat(c, U32.to_nat(i))

def ctx_empty(c: List<&2, CtxEntry>) -> Bool:
  match c:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# ---- Structural renaming & substitution ----

def term_shift_go(t: Term, +cut: U32, +delta: U32) -> Term:
  match t:
    case TVar{+i}:
      TVar{pick_u32(U32.is_ge(i, cut), U32.add(i, delta), i)}
    case TRef{k}:
      TRef{k}
    case TAnn{x, T}:
      TAnn{term_shift_go(x, cut, delta), term_shift_go(T, cut, delta)}
    case TLet{q, v, f}:
      TLet{q, term_shift_go(v, cut, delta), term_shift_go(f, U32.add(cut, 1), delta)}
    case TTyp{q}:
      TTyp{term_shift_go(q, cut, delta)}
    case TMin{a, b}:
      TMin{term_shift_go(a, cut, delta), term_shift_go(b, cut, delta)}
    case TAll{q, A, B}:
      TAll{q, term_shift_go(A, cut, delta), term_shift_go(B, U32.add(cut, 1), delta)}
    case TLam{q, f}:
      TLam{q, term_shift_go(f, U32.add(cut, 1), delta)}
    case TApp{q, f, x}:
      TApp{q, term_shift_go(f, cut, delta), term_shift_go(x, cut, delta)}
    case TSig{q, A, B}:
      TSig{q, term_shift_go(A, cut, delta), term_shift_go(B, U32.add(cut, 1), delta)}
    case TTup{q, a, b}:
      TTup{q, term_shift_go(a, cut, delta), term_shift_go(b, cut, delta)}
    case TPrj{h}:
      TPrj{term_shift_go(h, cut, delta)}
    case TEnu{ks}:
      TEnu{ks}
    case TLab{k}:
      TLab{k}
    case TMat{k, h, m}:
      TMat{k, term_shift_go(h, cut, delta), term_shift_go(m, cut, delta)}
    case TEfq{}:
      TEfq{}
    case TEql{a, b, T}:
      TEql{term_shift_go(a, cut, delta), term_shift_go(b, cut, delta), term_shift_go(T, cut, delta)}
    case TRfl{}:
      TRfl{}
    case TRwt{e, P, f}:
      TRwt{term_shift_go(e, cut, delta), term_shift_go(P, U32.add(cut, 2), delta), term_shift_go(f, cut, delta)}

def term_shift_if(z: Bool, t: Term, cut: U32, delta: U32) -> Term:
  match z:
    case True{}:
      t
    case False{}:
      term_shift_go(t, cut, delta)

def term_shift(t: Term, cut: U32, +delta: U32) -> Term:
  term_shift_if(U32.is_eq(delta, 0), t, cut, delta)

def term_pick(t: Term, +cut: U32, +pick: U32) -> Term:
  match t:
    case TVar{+i}:
      TVar{pick_u32(U32.is_lt(i, cut), i,
        pick_u32(U32.is_eq(U32.sub(i, cut), pick), cut, U32.add(i, 1)))}
    case TRef{k}:
      TRef{k}
    case TAnn{x, T}:
      TAnn{term_pick(x, cut, pick), term_pick(T, cut, pick)}
    case TLet{q, v, f}:
      TLet{q, term_pick(v, cut, pick), term_pick(f, U32.add(cut, 1), pick)}
    case TTyp{q}:
      TTyp{term_pick(q, cut, pick)}
    case TMin{a, b}:
      TMin{term_pick(a, cut, pick), term_pick(b, cut, pick)}
    case TAll{q, A, B}:
      TAll{q, term_pick(A, cut, pick), term_pick(B, U32.add(cut, 1), pick)}
    case TLam{q, f}:
      TLam{q, term_pick(f, U32.add(cut, 1), pick)}
    case TApp{q, f, x}:
      TApp{q, term_pick(f, cut, pick), term_pick(x, cut, pick)}
    case TSig{q, A, B}:
      TSig{q, term_pick(A, cut, pick), term_pick(B, U32.add(cut, 1), pick)}
    case TTup{q, a, b}:
      TTup{q, term_pick(a, cut, pick), term_pick(b, cut, pick)}
    case TPrj{h}:
      TPrj{term_pick(h, cut, pick)}
    case TEnu{ks}:
      TEnu{ks}
    case TLab{k}:
      TLab{k}
    case TMat{k, h, m}:
      TMat{k, term_pick(h, cut, pick), term_pick(m, cut, pick)}
    case TEfq{}:
      TEfq{}
    case TEql{a, b, T}:
      TEql{term_pick(a, cut, pick), term_pick(b, cut, pick), term_pick(T, cut, pick)}
    case TRfl{}:
      TRfl{}
    case TRwt{e, P, f}:
      TRwt{term_pick(e, cut, pick), term_pick(P, U32.add(cut, 2), pick), term_pick(f, cut, pick)}

def inst_var_eq(eq: Bool, i: U32, cut: U32, val: Term) -> Term:
  match eq:
    case True{}:
      term_shift(val, 0, cut)
    case False{}:
      TVar{U32.sub(i, 1)}

def inst_var_lt(lt: Bool, +i: U32, +cut: U32, val: Term) -> Term:
  match lt:
    case True{}:
      TVar{i}
    case False{}:
      inst_var_eq(U32.is_eq(i, cut), i, cut, val)

def term_inst_at(t: Term, +cut: U32, +val: Term) -> Term:
  match t:
    case TVar{+i}:
      inst_var_lt(U32.is_lt(i, cut), i, cut, val)
    case TRef{k}:
      TRef{k}
    case TAnn{x, T}:
      TAnn{term_inst_at(x, cut, val), term_inst_at(T, cut, val)}
    case TLet{q, v, f}:
      TLet{q, term_inst_at(v, cut, val), term_inst_at(f, U32.add(cut, 1), val)}
    case TTyp{q}:
      TTyp{term_inst_at(q, cut, val)}
    case TMin{a, b}:
      TMin{term_inst_at(a, cut, val), term_inst_at(b, cut, val)}
    case TAll{q, A, B}:
      TAll{q, term_inst_at(A, cut, val), term_inst_at(B, U32.add(cut, 1), val)}
    case TLam{q, f}:
      TLam{q, term_inst_at(f, U32.add(cut, 1), val)}
    case TApp{q, f, x}:
      TApp{q, term_inst_at(f, cut, val), term_inst_at(x, cut, val)}
    case TSig{q, A, B}:
      TSig{q, term_inst_at(A, cut, val), term_inst_at(B, U32.add(cut, 1), val)}
    case TTup{q, a, b}:
      TTup{q, term_inst_at(a, cut, val), term_inst_at(b, cut, val)}
    case TPrj{h}:
      TPrj{term_inst_at(h, cut, val)}
    case TEnu{ks}:
      TEnu{ks}
    case TLab{k}:
      TLab{k}
    case TMat{k, h, m}:
      TMat{k, term_inst_at(h, cut, val), term_inst_at(m, cut, val)}
    case TEfq{}:
      TEfq{}
    case TEql{a, b, T}:
      TEql{term_inst_at(a, cut, val), term_inst_at(b, cut, val), term_inst_at(T, cut, val)}
    case TRfl{}:
      TRfl{}
    case TRwt{e, P, f}:
      TRwt{term_inst_at(e, cut, val), term_inst_at(P, U32.add(cut, 2), val), term_inst_at(f, cut, val)}

def term_inst(body: Term, val: Term) -> Term:
  term_inst_at(body, 0, val)

def term_sub_tup(t: Term, +cut: U32, +r: Quan) -> Term:
  match t:
    case TVar{+i}:
      pick_term(U32.is_lt(i, cut), TVar{i},
        pick_term(U32.is_eq(i, cut), TTup{r, TVar{U32.add(cut, 1)}, TVar{cut}}, TVar{U32.add(i, 1)}))
    case TRef{k}:
      TRef{k}
    case TAnn{x, T}:
      TAnn{term_sub_tup(x, cut, r), term_sub_tup(T, cut, r)}
    case TLet{q, v, f}:
      TLet{q, term_sub_tup(v, cut, r), term_sub_tup(f, U32.add(cut, 1), r)}
    case TTyp{q}:
      TTyp{term_sub_tup(q, cut, r)}
    case TMin{a, b}:
      TMin{term_sub_tup(a, cut, r), term_sub_tup(b, cut, r)}
    case TAll{q, A, B}:
      TAll{q, term_sub_tup(A, cut, r), term_sub_tup(B, U32.add(cut, 1), r)}
    case TLam{q, f}:
      TLam{q, term_sub_tup(f, U32.add(cut, 1), r)}
    case TApp{q, f, x}:
      TApp{q, term_sub_tup(f, cut, r), term_sub_tup(x, cut, r)}
    case TSig{q, A, B}:
      TSig{q, term_sub_tup(A, cut, r), term_sub_tup(B, U32.add(cut, 1), r)}
    case TTup{q, a, b}:
      TTup{q, term_sub_tup(a, cut, r), term_sub_tup(b, cut, r)}
    case TPrj{h}:
      TPrj{term_sub_tup(h, cut, r)}
    case TEnu{ks}:
      TEnu{ks}
    case TLab{k}:
      TLab{k}
    case TMat{k, h, m}:
      TMat{k, term_sub_tup(h, cut, r), term_sub_tup(m, cut, r)}
    case TEfq{}:
      TEfq{}
    case TEql{a, b, T}:
      TEql{term_sub_tup(a, cut, r), term_sub_tup(b, cut, r), term_sub_tup(T, cut, r)}
    case TRfl{}:
      TRfl{}
    case TRwt{e, P, f}:
      TRwt{term_sub_tup(e, cut, r), term_sub_tup(P, U32.add(cut, 2), r), term_sub_tup(f, cut, r)}

def env_len(e: List<&2, Term>) -> U32:
  match e:
    case Nil{}:
      0
    case Con{_, rest}:
      U32.add(1, env_len(rest))

def env_lookup_or(m: Maybe<&2, Term>, cut: U32, j: U32, elen: U32) -> Term:
  match m:
    case Some{v}:
      term_shift(v, 0, cut)
    case None{}:
      TVar{U32.add(cut, U32.sub(j, elen))}

def sub_env_var(lt: Bool, +i: U32, +cut: U32, e: List<&2, Term>, elen: U32) -> Term:
  match lt:
    case True{}:
      TVar{i}
    case False{}:
      +j = U32.sub(i, cut)
      env_lookup_or(env_get(e, j), cut, j, elen)

def term_sub_env(t: Term, +cut: U32, +e: List<&2, Term>, +elen: U32) -> Term:
  match t:
    case TVar{+i}:
      sub_env_var(U32.is_lt(i, cut), i, cut, e, elen)
    case TRef{k}:
      TRef{k}
    case TAnn{x, T}:
      TAnn{term_sub_env(x, cut, e, elen), term_sub_env(T, cut, e, elen)}
    case TLet{q, v, f}:
      TLet{q, term_sub_env(v, cut, e, elen), term_sub_env(f, U32.add(cut, 1), e, elen)}
    case TTyp{q}:
      TTyp{term_sub_env(q, cut, e, elen)}
    case TMin{a, b}:
      TMin{term_sub_env(a, cut, e, elen), term_sub_env(b, cut, e, elen)}
    case TAll{q, A, B}:
      TAll{q, term_sub_env(A, cut, e, elen), term_sub_env(B, U32.add(cut, 1), e, elen)}
    case TLam{q, f}:
      TLam{q, term_sub_env(f, U32.add(cut, 1), e, elen)}
    case TApp{q, f, x}:
      TApp{q, term_sub_env(f, cut, e, elen), term_sub_env(x, cut, e, elen)}
    case TSig{q, A, B}:
      TSig{q, term_sub_env(A, cut, e, elen), term_sub_env(B, U32.add(cut, 1), e, elen)}
    case TTup{q, a, b}:
      TTup{q, term_sub_env(a, cut, e, elen), term_sub_env(b, cut, e, elen)}
    case TPrj{h}:
      TPrj{term_sub_env(h, cut, e, elen)}
    case TEnu{ks}:
      TEnu{ks}
    case TLab{k}:
      TLab{k}
    case TMat{k, h, m}:
      TMat{k, term_sub_env(h, cut, e, elen), term_sub_env(m, cut, e, elen)}
    case TEfq{}:
      TEfq{}
    case TEql{a, b, T}:
      TEql{term_sub_env(a, cut, e, elen), term_sub_env(b, cut, e, elen), term_sub_env(T, cut, e, elen)}
    case TRfl{}:
      TRfl{}
    case TRwt{e1, P, f}:
      TRwt{term_sub_env(e1, cut, e, elen), term_sub_env(P, U32.add(cut, 2), e, elen), term_sub_env(f, cut, e, elen)}

def env_sub_var(+e: List<&2, Term>, +v: U32) -> Term:
  env_lookup_or(env_get(e, v), 0, v, env_len(e))

def sub_env(e: List<&2, Term>, t: Term) -> Term:
  +ev = e
  term_sub_env(t, 0, ev, env_len(ev))

# On-demand O(1)-skipping zeta expansion (exact 1-to-1 match with Lean Ctx.zeta / Ctx.sub,
# never expands unused let bindings in context!)

def term_has_var(t: Term, +target: U32) -> Bool:
  match t:
    case TVar{i}:
      U32.is_eq(i, target)
    case TRef{_}:
      False{}
    case TAnn{x, T}:
      Bool.or(term_has_var(x, target), term_has_var(T, target))
    case TLet{_, v, f}:
      Bool.or(term_has_var(v, target), term_has_var(f, U32.add(target, 1)))
    case TTyp{q}:
      term_has_var(q, target)
    case TMin{a, b}:
      Bool.or(term_has_var(a, target), term_has_var(b, target))
    case TAll{_, A, B}:
      Bool.or(term_has_var(A, target), term_has_var(B, U32.add(target, 1)))
    case TLam{_, f}:
      term_has_var(f, U32.add(target, 1))
    case TApp{_, f, x}:
      Bool.or(term_has_var(f, target), term_has_var(x, target))
    case TSig{_, A, B}:
      Bool.or(term_has_var(A, target), term_has_var(B, U32.add(target, 1)))
    case TTup{_, a, b}:
      Bool.or(term_has_var(a, target), term_has_var(b, target))
    case TPrj{h}:
      term_has_var(h, target)
    case TEnu{_}:
      False{}
    case TLab{_}:
      False{}
    case TMat{_, h, m}:
      Bool.or(term_has_var(h, target), term_has_var(m, target))
    case TEfq{}:
      False{}
    case TEql{a, b, T}:
      Bool.or(term_has_var(a, target), Bool.or(term_has_var(b, target), term_has_var(T, target)))
    case TRfl{}:
      False{}
    case TRwt{e1, P, f}:
      Bool.or(term_has_var(e1, target), Bool.or(term_has_var(P, U32.add(target, 2)), term_has_var(f, target)))

def repl_var_if(eq: Bool, i: U32, cut: U32, val: Term) -> Term:
  match eq:
    case True{}:
      term_shift(val, 0, cut)
    case False{}:
      TVar{i}

def term_repl_var(t: Term, +target: U32, +cut: U32, +val: Term) -> Term:
  match t:
    case TVar{+i}:
      repl_var_if(U32.is_eq(i, U32.add(target, cut)), i, cut, val)
    case TRef{k}:
      TRef{k}
    case TAnn{x, T}:
      TAnn{term_repl_var(x, target, cut, val), term_repl_var(T, target, cut, val)}
    case TLet{q, v, f}:
      TLet{q, term_repl_var(v, target, cut, val), term_repl_var(f, target, U32.add(cut, 1), val)}
    case TTyp{q}:
      TTyp{term_repl_var(q, target, cut, val)}
    case TMin{a, b}:
      TMin{term_repl_var(a, target, cut, val), term_repl_var(b, target, cut, val)}
    case TAll{q, A, B}:
      TAll{q, term_repl_var(A, target, cut, val), term_repl_var(B, target, U32.add(cut, 1), val)}
    case TLam{q, f}:
      TLam{q, term_repl_var(f, target, U32.add(cut, 1), val)}
    case TApp{q, f, x}:
      TApp{q, term_repl_var(f, target, cut, val), term_repl_var(x, target, cut, val)}
    case TSig{q, A, B}:
      TSig{q, term_repl_var(A, target, cut, val), term_repl_var(B, target, U32.add(cut, 1), val)}
    case TTup{q, a, b}:
      TTup{q, term_repl_var(a, target, cut, val), term_repl_var(b, target, cut, val)}
    case TPrj{h}:
      TPrj{term_repl_var(h, target, cut, val)}
    case TEnu{ks}:
      TEnu{ks}
    case TLab{k}:
      TLab{k}
    case TMat{k, h, m}:
      TMat{k, term_repl_var(h, target, cut, val), term_repl_var(m, target, cut, val)}
    case TEfq{}:
      TEfq{}
    case TEql{a, b, T}:
      TEql{term_repl_var(a, target, cut, val), term_repl_var(b, target, cut, val), term_repl_var(T, target, cut, val)}
    case TRfl{}:
      TRfl{}
    case TRwt{e1, P, f}:
      TRwt{term_repl_var(e1, target, cut, val), term_repl_var(P, target, U32.add(cut, 2), val), term_repl_var(f, target, cut, val)}

def ctx_zeta_apply(has: Bool, +d: U32, v: Term, t: Term) -> Term:
  match has:
    case True{}:
      term_repl_var(t, d, 0, term_shift(v, 0, U32.add(d, 1)))
    case False{}:
      t

def ctx_zeta_go(c: List<&2, CtxEntry>, +d: U32, +t: Term) -> Term:
  match c:
    case Nil{}:
      t
    case Con{CtxEntry{_, mv}, rest}:
      match mv:
        case None{}:
          ctx_zeta_go(rest, U32.add(d, 1), t)
        case Some{v}:
          ctx_zeta_go(rest, U32.add(d, 1), ctx_zeta_apply(term_has_var(t, d), d, v, t))

def ctx_zeta(c: List<&2, CtxEntry>, t: Term) -> Term:
  ctx_zeta_go(c, 0, t)

# ---- Live uses, closedness, spine, node, takes, binds ----

def term_uses(t: Term, +i: U32) -> U32:
  match t:
    case TVar{j}:
      pick_u32(U32.is_eq(j, i), 1, 0)
    case TAnn{x, _}:
      term_uses(x, i)
    case TLet{q, v, f}:
      match q:
        case Q0{}:
          term_uses(f, U32.add(i, 1))
        case _:
          U32.add(term_uses(v, i), term_uses(f, U32.add(i, 1)))
    case TLam{_, f}:
      term_uses(f, U32.add(i, 1))
    case TApp{q, f, x}:
      match q:
        case Q0{}:
          term_uses(f, i)
        case _:
          U32.add(term_uses(f, i), term_uses(x, i))
    case TTup{q, a, b}:
      match q:
        case Q0{}:
          term_uses(b, i)
        case _:
          U32.add(term_uses(a, i), term_uses(b, i))
    case TPrj{h}:
      term_uses(h, i)
    case TMat{_, h, m}:
      U32.add(term_uses(h, i), term_uses(m, i))
    case TRwt{e, _, f}:
      U32.add(term_uses(e, i), term_uses(f, i))
    case TMin{a, b}:
      U32.add(term_uses(a, i), term_uses(b, i))
    case _:
      0

def term_closed_at(t: Term, +d: U32) -> Bool:
  match t:
    case TVar{i}:
      U32.is_lt(i, d)
    case TRef{_}:
      True{}
    case TAnn{x, T}:
      Bool.and(term_closed_at(x, d), term_closed_at(T, d))
    case TLet{_, v, f}:
      Bool.and(term_closed_at(v, d), term_closed_at(f, U32.add(d, 1)))
    case TTyp{q}:
      term_closed_at(q, d)
    case TMin{a, b}:
      Bool.and(term_closed_at(a, d), term_closed_at(b, d))
    case TAll{_, A, B}:
      Bool.and(term_closed_at(A, d), term_closed_at(B, U32.add(d, 1)))
    case TLam{_, f}:
      term_closed_at(f, U32.add(d, 1))
    case TApp{_, f, x}:
      Bool.and(term_closed_at(f, d), term_closed_at(x, d))
    case TSig{_, A, B}:
      Bool.and(term_closed_at(A, d), term_closed_at(B, U32.add(d, 1)))
    case TTup{_, a, b}:
      Bool.and(term_closed_at(a, d), term_closed_at(b, d))
    case TPrj{h}:
      term_closed_at(h, d)
    case TEnu{_}:
      True{}
    case TLab{_}:
      True{}
    case TMat{_, h, m}:
      Bool.and(term_closed_at(h, d), term_closed_at(m, d))
    case TEfq{}:
      True{}
    case TEql{a, b, T}:
      Bool.and(term_closed_at(a, d), Bool.and(term_closed_at(b, d), term_closed_at(T, d)))
    case TRfl{}:
      True{}
    case TRwt{e, P, f}:
      Bool.and(term_closed_at(e, d), Bool.and(term_closed_at(P, U32.add(d, 2)), term_closed_at(f, d)))

def term_closed(t: Term) -> Bool:
  term_closed_at(t, 0)

def term_takes(t: Term) -> Bool:
  match t:
    case TLam{_, _}:
      True{}
    case TPrj{_}:
      True{}
    case TMat{_, _, _}:
      True{}
    case TEfq{}:
      True{}
    case _:
      False{}

def term_head_takes(t: Term) -> Bool:
  match t:
    case TApp{_, f, _}:
      term_head_takes(f)
    case x:
      term_takes(x)

def term_node(t: Term) -> Bool:
  match t:
    case TLam{_, _}:
      True{}
    case TPrj{_}:
      True{}
    case TMat{_, _, _}:
      True{}
    case TEfq{}:
      True{}
    case TApp{_, f, TVar{_}}:
      term_head_takes(f)
    case _:
      False{}

def term_binds(t: Term) -> Bool:
  match t:
    case TAll{_, _, _}:
      True{}
    case TLam{_, _}:
      True{}
    case TSig{_, _, _}:
      True{}
    case _:
      False{}

def term_spine_go(xs: List<&2, Arg>, t: Term) -> Term:
  match xs:
    case Nil{}:
      t
    case Con{Arg{q, x}, rest}:
      term_spine_go(rest, TApp{q, t, x})

def term_spine(t: Term, xs: List<&2, Arg>) -> Term:
  term_spine_go(xs, t)

def term_unspine(t: Term, xs: List<&2, Arg>) -> Term & List<&2, Arg>:
  match t:
    case TApp{q, f, x}:
      term_unspine(f, Con{Arg{q, x}, xs})
    case h:
      (h, xs)

def term_arg(x: Term, T: Term) -> Term:
  match x:
    case TVar{i}:
      TVar{i}
    case TRef{k}:
      TRef{k}
    case TAnn{y, U}:
      TAnn{y, U}
    case t:
      TAnn{t, T}

# ---- .bendttb v2 Post-Order RPN Binary Decoder (Pure Bend 2, O(N), zero mutual recursion) ----

type U32Bs is Data:
  U32Bs{v: U32, bs: List<&2, U32>}

type TermBs is Data:
  TermBs{t: Term, bs: List<&2, U32>}

type DefBs is Data:
  DefBs{d: Def, bs: List<&2, U32>}

type DefsBs is Data:
  DefsBs{ds: List<&2, Def>, bs: List<&2, U32>}

def pick_quan(c: Bool, a: Quan, b: Quan) -> Quan:
  match c:
    case True{}:
      a
    case False{}:
      b

def quan_of_byte(+b: U32) -> Quan:
  pick_quan(U32.is_eq(b, 0), Q0{}, pick_quan(U32.is_eq(b, 1), Q1{}, Q2{}))

def read_u32(bs: List<&2, U32>) -> Maybe<&2, U32Bs>:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, rest}}}}:
      v = U32.or(b0, U32.or(U32.shln(b1, 8n), U32.or(U32.shln(b2, 16n), U32.shln(b3, 24n))))
      Some{U32Bs{v, rest}}
    case _:
      None{}

type RpnRes is Data:
  RCont{bs: List<&2, U32>, stk: List<&2, Term>}
  RDone{t: Term, bs: List<&2, U32>}
  RErr{}

def rpn_push_var(m: Maybe<&2, U32Bs>, stk: List<&2, Term>) -> RpnRes:
  match m:
    case None{}:
      RErr{}
    case Some{U32Bs{i, rest}}:
      RCont{rest, Con{TVar{i}, stk}}

def rpn_push_ref(m: Maybe<&2, U32Bs>, stk: List<&2, Term>) -> RpnRes:
  match m:
    case None{}:
      RErr{}
    case Some{U32Bs{k, rest}}:
      RCont{rest, Con{TRef{k}, stk}}

def rpn_push_lab(m: Maybe<&2, U32Bs>, stk: List<&2, Term>) -> RpnRes:
  match m:
    case None{}:
      RErr{}
    case Some{U32Bs{k, rest}}:
      RCont{rest, Con{TLab{k}, stk}}

def rpn_push_mat(m: Maybe<&2, U32Bs>, stk: List<&2, Term>) -> RpnRes:
  match m:
    case None{}:
      RErr{}
    case Some{U32Bs{k, rest}}:
      match stk:
        case Con{mt, Con{h, st}}:
          RCont{rest, Con{TMat{k, h, mt}, st}}
        case _:
          RErr{}

def rpn_push_enu_elem(m: Maybe<&2, U32Bs>, stk: List<&2, Term>) -> RpnRes:
  match m:
    case None{}:
      RErr{}
    case Some{U32Bs{k, rest}}:
      match stk:
        case Con{TEnu{ks}, st}:
          RCont{rest, Con{TEnu{Con{k, ks}}, st}}
        case _:
          RErr{}

def rpn_done(stk: List<&2, Term>, rest: List<&2, U32>) -> RpnRes:
  match stk:
    case Con{t, Nil{}}:
      RDone{t, rest}
    case _:
      RErr{}

def rpn_op_ann(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match stk:
    case Con{T, Con{x, st}}:
      RCont{rest, Con{TAnn{x, T}, st}}
    case _:
      RErr{}

def rpn_op_let(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match rest:
    case Con{qb, r2}:
      match stk:
        case Con{f, Con{v, st}}:
          RCont{r2, Con{TLet{quan_of_byte(qb), v, f}, st}}
        case _:
          RErr{}
    case Nil{}:
      RErr{}

def rpn_op_typ(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match stk:
    case Con{q, st}:
      RCont{rest, Con{TTyp{q}, st}}
    case _:
      RErr{}

def rpn_op_min(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match stk:
    case Con{b, Con{a, st}}:
      RCont{rest, Con{TMin{a, b}, st}}
    case _:
      RErr{}

def rpn_op_all(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match rest:
    case Con{qb, r2}:
      match stk:
        case Con{B, Con{A, st}}:
          RCont{r2, Con{TAll{quan_of_byte(qb), A, B}, st}}
        case _:
          RErr{}
    case Nil{}:
      RErr{}

def rpn_op_lam(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match rest:
    case Con{qb, r2}:
      match stk:
        case Con{f, st}:
          RCont{r2, Con{TLam{quan_of_byte(qb), f}, st}}
        case _:
          RErr{}
    case Nil{}:
      RErr{}

def rpn_op_app(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match rest:
    case Con{qb, r2}:
      match stk:
        case Con{x, Con{f, st}}:
          RCont{r2, Con{TApp{quan_of_byte(qb), f, x}, st}}
        case _:
          RErr{}
    case Nil{}:
      RErr{}

def rpn_op_sig(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match rest:
    case Con{qb, r2}:
      match stk:
        case Con{B, Con{A, st}}:
          RCont{r2, Con{TSig{quan_of_byte(qb), A, B}, st}}
        case _:
          RErr{}
    case Nil{}:
      RErr{}

def rpn_op_tup(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match rest:
    case Con{qb, r2}:
      match stk:
        case Con{b, Con{a, st}}:
          RCont{r2, Con{TTup{quan_of_byte(qb), a, b}, st}}
        case _:
          RErr{}
    case Nil{}:
      RErr{}

def rpn_op_prj(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match stk:
    case Con{h, st}:
      RCont{rest, Con{TPrj{h}, st}}
    case _:
      RErr{}

def rpn_op_eql(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match stk:
    case Con{T, Con{b, Con{a, st}}}:
      RCont{rest, Con{TEql{a, b, T}, st}}
    case _:
      RErr{}

def rpn_op_rwt(rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match stk:
    case Con{f, Con{P, Con{e, st}}}:
      RCont{rest, Con{TRwt{e, P, f}, st}}
    case _:
      RErr{}

def pick_rpn(c: Bool, a: RpnRes, b: RpnRes) -> RpnRes:
  match c:
    case True{}:
      a
    case False{}:
      b

def rpn_b01(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_push_var(read_u32(rest), stk)
    case False{}:
      rpn_push_ref(read_u32(rest), stk)

def rpn_b23(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_op_ann(rest, stk)
    case False{}:
      rpn_op_let(rest, stk)

def rpn_b03(lt2: Bool, tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match lt2:
    case True{}:
      rpn_b01(U32.is_eq(tag, 0), rest, stk)
    case False{}:
      rpn_b23(U32.is_eq(tag, 2), rest, stk)

def rpn_b45(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_op_typ(rest, stk)
    case False{}:
      rpn_op_min(rest, stk)

def rpn_b67(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_op_all(rest, stk)
    case False{}:
      rpn_op_lam(rest, stk)

def rpn_b89(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_op_app(rest, stk)
    case False{}:
      rpn_op_sig(rest, stk)

def rpn_b69(lt8: Bool, tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match lt8:
    case True{}:
      rpn_b67(U32.is_eq(tag, 6), rest, stk)
    case False{}:
      rpn_b89(U32.is_eq(tag, 8), rest, stk)

def rpn_b49(lt6: Bool, +tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match lt6:
    case True{}:
      rpn_b45(U32.is_eq(tag, 4), rest, stk)
    case False{}:
      rpn_b69(U32.is_lt(tag, 8), tag, rest, stk)

def rpn_dispatch_lo_c(lt4: Bool, +tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match lt4:
    case True{}:
      rpn_b03(U32.is_lt(tag, 2), tag, rest, stk)
    case False{}:
      rpn_b49(U32.is_lt(tag, 6), tag, rest, stk)

def rpn_dispatch_lo(+tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  rpn_dispatch_lo_c(U32.is_lt(tag, 4), tag, rest, stk)

def rpn_b1011(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_op_tup(rest, stk)
    case False{}:
      rpn_op_prj(rest, stk)

def rpn_b1213(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      RCont{rest, Con{TEnu{Nil{}}, stk}}
    case False{}:
      rpn_push_lab(read_u32(rest), stk)

def rpn_b1013(lt12: Bool, tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match lt12:
    case True{}:
      rpn_b1011(U32.is_eq(tag, 10), rest, stk)
    case False{}:
      rpn_b1213(U32.is_eq(tag, 12), rest, stk)

def rpn_b1415(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_push_mat(read_u32(rest), stk)
    case False{}:
      RCont{rest, Con{TEfq{}, stk}}

def rpn_b1617(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_op_eql(rest, stk)
    case False{}:
      RCont{rest, Con{TRfl{}, stk}}

def rpn_b1819(z: Bool, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match z:
    case True{}:
      rpn_op_rwt(rest, stk)
    case False{}:
      rpn_push_enu_elem(read_u32(rest), stk)

def rpn_b1619(lt18: Bool, tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match lt18:
    case True{}:
      rpn_b1617(U32.is_eq(tag, 16), rest, stk)
    case False{}:
      rpn_b1819(U32.is_eq(tag, 18), rest, stk)

def rpn_b1419(lt16: Bool, +tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match lt16:
    case True{}:
      rpn_b1415(U32.is_eq(tag, 14), rest, stk)
    case False{}:
      rpn_b1619(U32.is_lt(tag, 18), tag, rest, stk)

def rpn_hi_body(lt14: Bool, +tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match lt14:
    case True{}:
      rpn_b1013(U32.is_lt(tag, 12), tag, rest, stk)
    case False{}:
      rpn_b1419(U32.is_lt(tag, 16), tag, rest, stk)

def rpn_hi_done(is_end: Bool, +tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match is_end:
    case True{}:
      rpn_done(stk, rest)
    case False{}:
      rpn_hi_body(U32.is_lt(tag, 14), tag, rest, stk)

def rpn_dispatch_hi(+tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  rpn_hi_done(U32.is_eq(tag, 255), tag, rest, stk)

def rpn_step_if(is_lo: Bool, tag: U32, rest: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match is_lo:
    case True{}:
      rpn_dispatch_lo(tag, rest, stk)
    case False{}:
      rpn_dispatch_hi(tag, rest, stk)

def rpn_step(bs: List<&2, U32>, stk: List<&2, Term>) -> RpnRes:
  match bs:
    case Nil{}:
      RErr{}
    case Con{+tag, rest}:
      rpn_step_if(U32.is_lt(tag, 10), tag, rest, stk)

def dec_rpn_go(fuel: Nat, res: RpnRes) -> Maybe<&2, TermBs>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match res:
        case RDone{t, bs}:
          Some{TermBs{t, bs}}
        case RErr{}:
          None{}
        case RCont{bs, stk}:
          dec_rpn_go(f, rpn_step(bs, stk))

def byte_len_acc(bs: List<&2, U32>, acc: Nat) -> Nat:
  match bs:
    case Nil{}:
      acc
    case Con{_, rest}:
      byte_len_acc(rest, 1n+acc)

def dec_term(fuel: Nat, bs: List<&2, U32>) -> Maybe<&2, TermBs>:
  dec_rpn_go(fuel, RCont{bs, Nil{}})

def dec_def_v(id: U32, opq: Bool, T: Term, m: Maybe<&2, TermBs>) -> Maybe<&2, DefBs>:
  match m:
    case None{}:
      None{}
    case Some{TermBs{v, rest}}:
      Some{DefBs{Def{id, T, v, opq}, rest}}

def dec_def_t(id: U32, opq: Bool, fuel: Nat, m: Maybe<&2, TermBs>) -> Maybe<&2, DefBs>:
  match m:
    case None{}:
      None{}
    case Some{TermBs{T, rest}}:
      dec_def_v(id, opq, T, dec_term(fuel, rest))

def dec_def_id(+fuel: Nat, m: Maybe<&2, U32Bs>) -> Maybe<&2, DefBs>:
  match m:
    case None{}:
      None{}
    case Some{U32Bs{id, Con{ob, rest}}}:
      dec_def_t(id, U32.is_eq(ob, 1), fuel, dec_term(fuel, rest))
    case _:
      None{}

def dec_def(fuel: Nat, bs: List<&2, U32>) -> Maybe<&2, DefBs>:
  dec_def_id(fuel, read_u32(bs))

def rev_defs_acc(ds: List<&2, Def>, acc: List<&2, Def>) -> List<&2, Def>:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      rev_defs_acc(rest, Con{d, acc})

def dec_def_push(acc: List<&2, Def>, m: Maybe<&2, DefBs>) -> Maybe<&2, DefsBs>:
  match m:
    case None{}:
      None{}
    case Some{DefBs{d, rest}}:
      Some{DefsBs{Con{d, acc}, rest}}

def dec_defs_go(n: Nat, +fuel: Nat, st: Maybe<&2, DefsBs>) -> Maybe<&2, List<&2, Def>>:
  match n:
    case 0n:
      match st:
        case None{}:
          None{}
        case Some{DefsBs{acc, _}}:
          Some{rev_defs_acc(acc, Nil{})}
    case 1n+p:
      match st:
        case None{}:
          None{}
        case Some{DefsBs{acc, bs}}:
          dec_defs_go(p, fuel, dec_def_push(acc, dec_def(fuel, bs)))

def dec_book_hdr(fuel: Nat, m: Maybe<&2, U32Bs>) -> Maybe<&2, List<&2, Def>>:
  match m:
    case None{}:
      None{}
    case Some{U32Bs{n, rest}}:
      dec_defs_go(U32.to_nat(n), fuel, Some{DefsBs{Nil{}, rest}})

def dec_book_ok(ok: Bool, fuel: Nat, rest: List<&2, U32>) -> Maybe<&2, List<&2, Def>>:
  match ok:
    case True{}:
      dec_book_hdr(fuel, read_u32(rest))
    case False{}:
      None{}

def dec_book(+bs: List<&2, U32>) -> Maybe<&2, List<&2, Def>>:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{ver, rest}}}}}:
      ok = Bool.and(U32.is_eq(b0, 66), Bool.and(U32.is_eq(b1, 84), Bool.and(U32.is_eq(b2, 84), Bool.and(U32.is_eq(b3, 66), U32.is_eq(ver, 2)))))
      dec_book_ok(ok, 1n+byte_len_acc(bs, 0n), rest)
    case _:
      None{}
