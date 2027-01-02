# BendCore Bidirectional Type Checker + Book Validator (Pure Bend 2)
# Exact 1-to-1 mirror of foundations/BendCore/Checker.lean + Book.checkWith(SCT).
# Uses a single tail-recursive CEK machine (zero mutual recursion, compiles to flat C loops).
import Base
import ./BttSyntax.bend as S
import ./BttEval.bend as E
import ./BttSCT.bend as T

def FUEL_CHK() -> Nat:
  50000000n

type ChkRes is Data:
  Ok{}
  Err{msg: String}
  ErrDef{id: U32, msg: String}

type ChkVal is Data:
  CVUnit{}
  CVType{T: S.Term}

type ChkSt is Data:
  CSInfer{c: List<&2, S.CtxEntry>, t: S.Term}
  CSCheck{c: List<&2, S.CtxEntry>, t: S.Term, T: S.Term}
  CSRet{v: ChkVal}

type ChkK is Data:
  CKSeq{st: ChkSt}
  CKRetType{T: S.Term}
  CKAppInfer{c: List<&2, S.CtxEntry>, q: S.Quan, x: S.Term}
  CKLetInfer{c: List<&2, S.CtxEntry>, q: S.Quan, v: S.Term, f: S.Term, T: S.Term}
  CKRwtInfer{c: List<&2, S.CtxEntry>, e: S.Term, P: S.Term, f: S.Term, T: S.Term}
  CKElimInfer{c: List<&2, S.CtxEntry>, q: S.Quan, f: S.Term, i: U32, T: S.Term}
  CKFit{c: List<&2, S.CtxEntry>, T: S.Term}

type ChkMach is Data:
  CMRun{st: ChkSt, ks: List<&2, ChkK>}
  CMDone{r: ChkRes}

def chk_need(ok: Bool, msg: String, next: ChkMach) -> ChkMach:
  match ok:
    case True{}:
      next
    case False{}:
      CMDone{Err{msg}}

def chk_cmp(r: E.CmpOut, msg: String, ks: List<&2, ChkK>) -> ChkMach:
  match r:
    case E.CmpOut{True{}, _}:
      CMRun{CSRet{CVUnit{}}, ks}
    case E.CmpOut{False{}, False{}}:
      CMDone{Err{"out of fuel"}}
    case E.CmpOut{False{}, True{}}:
      CMDone{Err{msg}}

def chk_fit(ck: S.Book, +c: List<&2, S.CtxEntry>, U: S.Term, T: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  u1 = S.ctx_zeta(c, U)
  t1 = S.ctx_zeta(c, T)
  chk_cmp(E.rigid_fits(ck, S.ctx_empty(c), u1, t1), "type mismatch", ks)

def chk_infer_var(m: Maybe<&2, S.CtxEntry>, i: U32, ks: List<&2, ChkK>) -> ChkMach:
  match m:
    case None{}:
      CMDone{Err{"unbound variable"}}
    case Some{S.CtxEntry{A, _}}:
      CMRun{CSRet{CVType{S.term_shift(A, 0, U32.add(i, 1))}}, ks}

def chk_infer_ref(m: Maybe<&2, S.Def>, ks: List<&2, ChkK>) -> ChkMach:
  match m:
    case None{}:
      CMDone{Err{"unknown def"}}
    case Some{S.Def{_, T, _, _}}:
      CMRun{CSRet{CVType{T}}, ks}

def chk_step_infer(ck: S.Book, +c: List<&2, S.CtxEntry>, t: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match t:
    case S.TVar{+i}:
      chk_infer_var(S.ctx_get(c, i), i, ks)
    case S.TRef{k}:
      chk_infer_ref(S.book_get(ck, k), ks)
    case S.TAnn{x, +T}:
      CMRun{CSCheck{c, T, S.T1()}, Con{CKSeq{CSCheck{c, x, T}}, Con{CKRetType{T}, ks}}}
    case S.TTyp{q}:
      CMRun{CSCheck{c, q, S.TEnu{S.QS()}}, Con{CKRetType{S.T1()}, ks}}
    case S.TMin{a, b}:
      CMRun{CSCheck{c, a, S.TEnu{S.QS()}}, Con{CKSeq{CSCheck{c, b, S.TEnu{S.QS()}}}, Con{CKRetType{S.TEnu{S.QS()}}, ks}}}
    case S.TAll{q, +A, B}:
      CMRun{CSCheck{c, A, S.kindof(q, S.T1())}, Con{CKSeq{CSCheck{Con{S.CtxEntry{A, None{}}, c}, B, S.T1()}}, Con{CKRetType{S.T1()}, ks}}}
    case S.TApp{q, f, x}:
      CMRun{CSInfer{c, f}, Con{CKAppInfer{c, q, x}, ks}}
    case S.TEnu{_}:
      CMRun{CSRet{CVType{S.T2()}}, ks}
    case S.TEql{a, b, +T}:
      CMRun{CSCheck{c, T, S.T1()}, Con{CKSeq{CSCheck{c, a, T}}, Con{CKSeq{CSCheck{c, b, T}}, Con{CKRetType{S.T2()}, ks}}}}
    case _:
      CMDone{Err{"expected an annotated term"}}

def pick_mach(cond: Bool, a: ChkMach, b: ChkMach) -> ChkMach:
  match cond:
    case True{}:
      a
    case False{}:
      b

def chk_lam_ty(ck: S.Book, +c: List<&2, S.CtxEntry>, +q: S.Quan, f: S.Term, wt: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wt:
    case S.TAll{p, A, B}:
      +a1 = E.ctx_wnf(ck, c, A)
      +body_st : ChkSt = CSCheck{Con{S.CtxEntry{a1, None{}}, c}, f, B}
      +ks2 = ks
      ok_live = T.bool_eq(S.q_live(p), S.q_live(q))
      next_m = pick_mach(S.q_is2(q),
        CMRun{CSCheck{c, a1, S.T2()}, Con{CKSeq{body_st}, ks2}},
        CMRun{body_st, ks2})
      chk_need(ok_live, "a lam of its binder liveness", next_m)
    case _:
      CMDone{Err{"expected a function type"}}

def chk_sig_ty(+c: List<&2, S.CtxEntry>, q: S.Quan, +A: S.Term, B: S.Term, wt: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wt:
    case S.TTyp{+g}:
      CMRun{CSCheck{c, A, S.kindof(q, S.TTyp{g})}, Con{CKSeq{CSCheck{Con{S.CtxEntry{A, None{}}, c}, B, S.TTyp{S.term_shift(g, 0, 1)}}}, ks}}
    case _:
      CMDone{Err{"expected a kind"}}

def chk_tup_ty(+c: List<&2, S.CtxEntry>, q: S.Quan, +a: S.Term, b: S.Term, wt: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wt:
    case S.TSig{p, A, B}:
      chk_need(S.q_eq(p, q), "a field of its sigma quantity",
        CMRun{CSCheck{c, a, A}, Con{CKSeq{CSCheck{c, b, S.term_inst(B, a)}}, ks}})
    case _:
      CMDone{Err{"expected a sigma type"}}

def chk_lab_ty(k: U32, wt: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wt:
    case S.TEnu{ks_enu}:
      chk_need(S.u32_list_has(ks_enu, k), "a label of enum", CMRun{CSRet{CVUnit{}}, ks})
    case _:
      CMDone{Err{"expected an enum"}}

def chk_prj_dom(c: List<&2, S.CtxEntry>, +q: S.Quan, P: S.Term, h: S.Term, wd: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wd:
    case S.TSig{+r, A, B}:
      p2 = S.term_sub_tup(P, 0, r)
      chk_need(S.q_live(q), "a live scrutinee",
        CMRun{CSCheck{c, h, S.TAll{S.q_fld(r, q), A, S.TAll{q, B, p2}}}, ks})
    case _:
      CMDone{Err{"expected a sigma type"}}

def chk_prj_ty(ck: S.Book, +c: List<&2, S.CtxEntry>, h: S.Term, wt: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wt:
    case S.TAll{q, D, P}:
      chk_prj_dom(c, q, P, h, E.ctx_wnf(ck, c, D), ks)
    case _:
      CMDone{Err{"expected a function type"}}

def chk_mat_dom(+c: List<&2, S.CtxEntry>, +q: S.Quan, +P: S.Term, +k: U32, h: S.Term, m: S.Term, wd: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wd:
    case S.TEnu{+ks_enu}:
      ok = Bool.and(S.q_live(q), S.u32_list_has(ks_enu, k))
      chk_need(ok, "a live enum label",
        CMRun{CSCheck{c, h, S.term_inst(P, S.TLab{k})},
          Con{CKSeq{CSCheck{c, m, S.TAll{q, S.TEnu{S.u32_list_erase(ks_enu, k)}, P}}}, ks}})
    case _:
      CMDone{Err{"expected an enum"}}

def chk_mat_ty(ck: S.Book, +c: List<&2, S.CtxEntry>, k: U32, h: S.Term, m: S.Term, wt: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wt:
    case S.TAll{q, D, P}:
      chk_mat_dom(c, q, P, k, h, m, E.ctx_wnf(ck, c, D), ks)
    case _:
      CMDone{Err{"expected a function type"}}

def chk_efq_dom(q: S.Quan, wd: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wd:
    case S.TEnu{Nil{}}:
      chk_need(S.q_live(q), "a live scrutinee", CMRun{CSRet{CVUnit{}}, ks})
    case _:
      CMDone{Err{"expected an empty enum"}}

def chk_efq_ty(ck: S.Book, +c: List<&2, S.CtxEntry>, wt: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wt:
    case S.TAll{q, D, _}:
      chk_efq_dom(q, E.ctx_wnf(ck, c, D), ks)
    case _:
      CMDone{Err{"expected a function type"}}

def chk_rfl_ty(ck: S.Book, c: List<&2, S.CtxEntry>, wt: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wt:
    case S.TEql{a, b, _}:
      chk_cmp(E.rigid_conv(ck, S.ctx_empty(c), a, b), "rfl mismatch", ks)
    case _:
      CMDone{Err{"expected an equation"}}

def chk_app_elim(is_node: Bool, +c: List<&2, S.CtxEntry>, q: S.Quan, f: S.Term, +i: U32, T: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match is_node:
    case True{}:
      CMRun{CSInfer{c, S.TVar{i}}, Con{CKElimInfer{c, q, f, i, T}, ks}}
    case False{}:
      CMRun{CSInfer{c, S.TApp{q, f, S.TVar{i}}}, Con{CKFit{c, T}, ks}}

def chk_step_check(+ck: S.Book, +c: List<&2, S.CtxEntry>, t: S.Term, T: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match t:
    case S.TLet{q, +v, f}:
      CMRun{CSInfer{c, v}, Con{CKLetInfer{c, q, v, f, T}, ks}}
    case S.TLam{q, f}:
      chk_lam_ty(ck, c, q, f, E.ctx_wnf(ck, c, T), ks)
    case S.TSig{q, A, B}:
      chk_sig_ty(c, q, A, B, E.ctx_wnf(ck, c, T), ks)
    case S.TTup{q, a, b}:
      chk_tup_ty(c, q, a, b, E.ctx_wnf(ck, c, T), ks)
    case S.TLab{k}:
      chk_lab_ty(k, E.ctx_wnf(ck, c, T), ks)
    case S.TPrj{h}:
      chk_prj_ty(ck, c, h, E.ctx_wnf(ck, c, T), ks)
    case S.TMat{k, h, m}:
      chk_mat_ty(ck, c, k, h, m, E.ctx_wnf(ck, c, T), ks)
    case S.TEfq{}:
      chk_efq_ty(ck, c, E.ctx_wnf(ck, c, T), ks)
    case S.TRfl{}:
      chk_rfl_ty(ck, c, E.ctx_wnf(ck, c, T), ks)
    case S.TRwt{+e, P, f}:
      CMRun{CSInfer{c, e}, Con{CKRwtInfer{c, e, P, f, T}, ks}}
    case S.TApp{q, +f, S.TVar{i}}:
      chk_app_elim(S.term_head_takes(f), c, q, f, i, T, ks)
    case other:
      CMRun{CSInfer{c, other}, Con{CKFit{c, T}, ks}}

def chk_app_ret(c: List<&2, S.CtxEntry>, q: S.Quan, +x: S.Term, wf: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match wf:
    case S.TAll{p, +A, B}:
      chk_need(S.q_eq(p, q), "an argument of its binder quantity",
        CMRun{CSCheck{c, x, A}, Con{CKRetType{S.term_inst(B, S.term_arg(x, A))}, ks}})
    case _:
      CMDone{Err{"expected a function"}}

def chk_need_rwt(r: E.CmpOut, +c: List<&2, S.CtxEntry>, e_ty: S.Term, A: S.Term, P: S.Term, f: S.Term, p_ar: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match r:
    case E.CmpOut{True{}, _}:
      CMRun{CSCheck{Con{S.CtxEntry{e_ty, None{}}, Con{S.CtxEntry{A, None{}}, c}}, P, S.T1()},
        Con{CKSeq{CSCheck{c, f, p_ar}}, ks}}
    case E.CmpOut{False{}, False{}}:
      CMDone{Err{"out of fuel"}}
    case E.CmpOut{False{}, True{}}:
      CMDone{Err{"rwt target mismatch"}}

def chk_rwt_ret(ck: S.Book, +c: List<&2, S.CtxEntry>, e: S.Term, +P: S.Term, f: S.Term, T: S.Term, we: S.Term, ks: List<&2, ChkK>) -> ChkMach:
  match we:
    case S.TEql{+a, b, +A}:
      e_ty : S.Term = S.TEql{S.term_shift(a, 0, 1), S.TVar{0}, S.term_shift(A, 0, 1)}
      p_be = S.term_inst(S.term_inst(P, S.term_shift(e, 0, 1)), b)
      p_ar = S.term_inst(S.term_inst(P, S.TRfl{}), a)
      fit_r = E.rigid_fits(ck, S.ctx_empty(c), S.ctx_zeta(c, p_be), S.ctx_zeta(c, T))
      chk_need_rwt(fit_r, c, e_ty, A, P, f, p_ar, ks)
    case _:
      CMDone{Err{"expected an equation"}}


def chk_step_ret(ks: List<&2, ChkK>, +ck: S.Book, v: ChkVal) -> ChkMach:
  match ks:
    case Nil{}:
      CMDone{Ok{}}
    case Con{k, rest}:
      match k:
        case CKSeq{st}:
          CMRun{st, rest}
        case CKRetType{T}:
          CMRun{CSRet{CVType{T}}, rest}
        case CKAppInfer{+c, q, x}:
          match v:
            case CVType{F}:
              chk_app_ret(c, q, x, E.ctx_wnf(ck, c, F), rest)
            case _:
              CMDone{Err{"internal: expected type"}}
        case CKLetInfer{+c, +q, v_term, f, T}:
          match v:
            case CVType{V0}:
              +V = E.ctx_wnf(ck, c, V0)
              +body_st : ChkSt = CSCheck{Con{S.CtxEntry{V, Some{v_term}}, c}, f, S.term_shift(T, 0, 1)}
              +rest2 = rest
              pick_mach(S.q_is2(q),
                CMRun{CSCheck{c, V, S.T2()}, Con{CKSeq{body_st}, rest2}},
                CMRun{body_st, rest2})
            case _:
              CMDone{Err{"internal: expected type"}}
        case CKRwtInfer{c, e, P, f, T}:
          match v:
            case CVType{E0}:
              +c2 = c
              chk_rwt_ret(ck, c2, e, P, f, T, E.ctx_wnf(ck, c2, E0), rest)
            case _:
              CMDone{Err{"internal: expected type"}}
        case CKElimInfer{c, q, f, i, T}:
          match v:
            case CVType{A}:
              CMRun{CSCheck{c, f, S.TAll{q, A, S.term_pick(T, 0, i)}}, rest}
            case _:
              CMDone{Err{"internal: expected type"}}
        case CKFit{c, T}:
          match v:
            case CVType{U}:
              chk_fit(ck, c, U, T, rest)
            case _:
              CMDone{Err{"internal: expected type"}}

def chk_step(ck: S.Book, st: ChkSt, ks: List<&2, ChkK>) -> ChkMach:
  match st:
    case CSInfer{c, t}:
      chk_step_infer(ck, c, t, ks)
    case CSCheck{c, t, T}:
      chk_step_check(ck, c, t, T, ks)
    case CSRet{v}:
      chk_step_ret(ks, ck, v)

def chk_go(fuel: Nat, +ck: S.Book, mach: ChkMach) -> ChkRes:
  match fuel:
    case 0n:
      Err{"out of fuel"}
    case 1n+f:
      match mach:
        case CMDone{r}:
          r
        case CMRun{st, ks}:
          chk_go(f, ck, chk_step(ck, st, ks))

def check_term(ck: S.Book, t: S.Term, T: S.Term) -> ChkRes:
  chk_go(FUEL_CHK(), ck, CMRun{CSCheck{Nil{}, t, T}, Nil{}})

# ---- Book Validator (Book.checkWith + SCT) ----

def make_transparent(ds: List<&2, S.Def>) -> List<&2, S.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{S.Def{id, T, v, _}, rest}:
      Con{S.Def{id, T, v, False{}}, make_transparent(rest)}

def idx_is(m: Maybe<&2, U32>, i: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{j}:
      U32.is_eq(j, i)

def pick_book(c: Bool, a: S.Book, b: S.Book) -> S.Book:
  match c:
    case True{}:
      a
    case False{}:
      b

def res_then(r: ChkRes, next: ChkRes) -> ChkRes:
  match r:
    case Ok{}:
      next
    case Err{m}:
      Err{m}
    case ErrDef{id, m}:
      ErrDef{id, m}

def res_tag_def(id: U32, r: ChkRes) -> ChkRes:
  match r:
    case Ok{}:
      Ok{}
    case Err{m}:
      ErrDef{id, m}
    case ErrDef{i, m}:
      ErrDef{i, m}

def res_need(ok: Bool, msg: String, next: ChkRes) -> ChkRes:
  match ok:
    case True{}:
      next
    case False{}:
      Err{msg}

def check_def(+bk: S.Book, tb: S.Book, i: U32, d: S.Def) -> ChkRes:
  match d:
    case S.Def{+id, +ty, +v, opq}:
      +ck = pick_book(opq, tb, bk)
      res_tag_def(id,
        res_need(idx_is(S.book_index(bk, id), i), "duplicate def name",
          res_then(check_term(ck, ty, S.T1()),
            res_then(check_term(ck, v, ty),
              res_need(S.term_closed(v), "def is not closed",
                res_need(T.affine_tree(v, bk), "affine live check failed", Ok{}))))))

def check_defs_go(ds: List<&2, S.Def>, acc: ChkRes, +bk: S.Book, +tb: S.Book, +i: U32) -> ChkRes:
  match ds acc:
    case Nil{} _:
      acc
    case Con{_, _} Err{m}:
      Err{m}
    case Con{_, _} ErrDef{id, m}:
      ErrDef{id, m}
    case Con{d, rest} Ok{}:
      check_defs_go(rest, check_def(bk, tb, i, d), bk, tb, U32.add(i, 1))

type IdxDef is Data:
  IdxDef{idx: U32, d: S.Def}

type ParRes is Data:
  POk{}
  PErr{idx: U32, r: ChkRes}

def par_of(i: U32, r: ChkRes) -> ParRes:
  match r:
    case Ok{}:
      POk{}
    case Err{m}:
      PErr{i, Err{m}}
    case ErrDef{id, m}:
      PErr{i, ErrDef{id, m}}

def par_to_chk(r: ParRes) -> ChkRes:
  match r:
    case POk{}:
      Ok{}
    case PErr{_, cr}:
      cr

def pick_par(c: Bool, a: ParRes, b: ParRes) -> ParRes:
  match c:
    case True{}:
      a
    case False{}:
      b

def par_merge(a: ParRes, b: ParRes) -> ParRes:
  match a b:
    case POk{} _:
      b
    case PErr{ia, ra} POk{}:
      PErr{ia, ra}
    case PErr{+ia, ra} PErr{+ib, rb}:
      pick_par(U32.is_lt(ia, ib), PErr{ia, ra}, PErr{ib, rb})

def rev_idx_go(xs: List<&2, IdxDef>, acc: List<&2, IdxDef>) -> List<&2, IdxDef>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_idx_go(rest, Con{x, acc})

def def_count(ds: List<&2, S.Def>, +n: U32) -> U32:
  match ds:
    case Nil{}:
      n
    case Con{_, rest}:
      def_count(rest, U32.add(n, 1))

def tag_defs_go(ds: List<&2, S.Def>, +i: U32, acc: List<&2, IdxDef>) -> List<&2, IdxDef>:
  match ds:
    case Nil{}:
      rev_idx_go(acc, Nil{})
    case Con{d, rest}:
      tag_defs_go(rest, U32.add(i, 1), Con{IdxDef{i, d}, acc})

def take_even_go(xs: List<&2, IdxDef>, acc: List<&2, IdxDef>) -> List<&2, IdxDef>:
  match xs:
    case Nil{}:
      rev_idx_go(acc, Nil{})
    case Con{x, Nil{}}:
      rev_idx_go(Con{x, acc}, Nil{})
    case Con{x, Con{_, rest}}:
      take_even_go(rest, Con{x, acc})

def take_odd(xs: List<&2, IdxDef>) -> List<&2, IdxDef>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      take_even_go(rest, Nil{})

def bt_clone(+d: Nat, t: S.BookTrie) -> S.BookTrie:
  match d:
    case 0n:
      t
    case 1n+p:
      match t:
        case S.BTEmpty{}:
          S.BTEmpty{}
        case S.BTLeaf{xs}:
          S.BTLeaf{xs}
        case S.BTNode{l, r}:
          S.BTNode{bt_clone(p, l), bt_clone(p, r)}

def book_local(bk: S.Book) -> S.Book:
  match bk:
    case S.Book{_, t}:
      S.Book{Nil{}, bt_clone(4n, t)}

def book_no_defs(bk: S.Book) -> S.Book:
  match bk:
    case S.Book{_, t}:
      S.Book{Nil{}, t}

def check_defs_seq_go(xs: List<&2, IdxDef>, acc: ParRes, +bk: S.Book, +tb: S.Book) -> ParRes:
  match xs acc:
    case Nil{} _:
      acc
    case Con{_, _} PErr{i, r}:
      PErr{i, r}
    case Con{IdxDef{+i, d}, rest} POk{}:
      check_defs_seq_go(rest, par_of(i, check_def(bk, tb, i, d)), bk, tb)

def check_defs_par(+depth: Nat, +xs: List<&2, IdxDef>, +bk: S.Book, +tb: S.Book) -> ParRes:
  match depth:
    case 0n:
      check_defs_seq_go(xs, POk{}, book_local(bk), book_local(tb))
    case 1n+d:
      a b = check_defs_par(d, take_even_go(xs, Nil{}), bk, tb) check_defs_par(d, take_odd(xs), bk, tb)
      par_merge(a, b)

def pick_nat(c: Bool, a: Nat, b: Nat) -> Nat:
  match c:
    case True{}:
      a
    case False{}:
      b

def par_depth(+n: U32) -> Nat:
  pick_nat(U32.is_lt(n, 128), 0n,
    pick_nat(U32.is_lt(n, 256), 2n, 3n))

def check_defs_dispatch(d: Nat, ds: List<&2, S.Def>, bk: S.Book, tb: S.Book) -> ChkRes:
  match d:
    case 0n:
      check_defs_go(ds, Ok{}, book_no_defs(bk), book_no_defs(tb), 0)
    case 1n+p:
      par_to_chk(check_defs_par(1n+p, tag_defs_go(ds, 0, Nil{}), bk, tb))

def check_book(+ds: List<&2, S.Def>) -> ChkRes:
  +bk = S.book_of(ds)
  tb = S.book_of(make_transparent(ds))
  res_then(check_defs_dispatch(par_depth(def_count(ds, 0)), ds, bk, tb),
    res_need(T.sct_check_edges(bk), "size-change termination failed", Ok{}))
