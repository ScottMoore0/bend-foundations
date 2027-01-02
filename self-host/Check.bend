import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./CheckEval.bend as E

type LHS is Data:
  LHS{t: E.Val, n: U32, def_k: List<&2, U32>, qs: List<&2, A.Quan>, u: Bool, z: U32}

def lhs_kind(lhs: LHS, q: A.Quan) -> A.Quan:
  match lhs q:
    case LHS{_, _, _, _, True{}, _} A.QMany{}:
      A.QLone{}
    case _ q2:
      q2

def val_type() -> E.Val:
  E.VTyp{E.VQua{A.QLone{}}}

def val_data() -> E.Val:
  E.VTyp{E.VQua{A.QMany{}}}

def book_get_tld(book: E.EBook, k: List<&2, U32>) -> Maybe<&2, E.EvalTLD>:
  match book:
    case E.EBook{tlds, _, _}:
      C.nm_get(E.EvalTLD, tlds, k)

def book_set_tld(book: E.EBook, k: List<&2, U32>, tld: E.EvalTLD) -> E.EBook:
  match book:
    case E.EBook{tlds, ctrs, tmps}:
      E.EBook{C.nm_set(E.EvalTLD, tlds, k, tld), ctrs, tmps}

def book_tlds(book: E.EBook) -> C.NameMap<E.EvalTLD>:
  match book:
    case E.EBook{tlds, _, _}:
      tlds

def book_restore_tlds(book: E.EBook, tlds: C.NameMap<E.EvalTLD>) -> E.EBook:
  match book:
    case E.EBook{_, ctrs, tmps}:
      E.EBook{tlds, ctrs, tmps}

type UsesCloseRes is Data:
  UCOk{us: C.IntTrie<A.Quan>}
  UCErr{msg: String}

def uses_close_check(ok: Bool, had: Bool, us: C.IntTrie<A.Quan>, i: U32) -> UsesCloseRes:
  match ok had:
    case False{} _:
      UCErr{"quantity violation (linear/erased variable misuse)"}
    case True{} False{}:
      UCOk{us}
    case True{} True{}:
      UCOk{E.uses_set(us, i, A.QNone{})}

def uses_close_m(mo: Maybe<&2, A.Quan>, us: C.IntTrie<A.Quan>, i: U32, +q: A.Quan) -> UsesCloseRes:
  match mo:
    case None{}:
      uses_close_check(E.quan_eq(C.quant_join(A.QNone{}, q), q), False{}, us, i)
    case Some{u}:
      uses_close_check(E.quan_eq(C.quant_join(u, q), q), True{}, us, i)

def uses_close(+us: C.IntTrie<A.Quan>, +i: U32, q: A.Quan) -> UsesCloseRes:
  uses_close_m(E.uses_get(us, i), us, i, q)

type UsesCloseListSt is Data:
  UCLCont{us: C.IntTrie<A.Quan>, d: U32, qs: List<&2, A.Quan>}
  UCLDone{res: UsesCloseRes}

def ucl_next(ucr: UsesCloseRes, d: U32, rest: List<&2, A.Quan>) -> UsesCloseListSt:
  match ucr:
    case UCErr{msg}:
      UCLDone{UCErr{msg}}
    case UCOk{us2}:
      UCLCont{us2, U32.add(d, 1), rest}

def ucl_loop(fuel: Nat, st: UsesCloseListSt) -> UsesCloseRes:
  match fuel:
    case 0n:
      UCErr{"uses_close_list out of fuel"}
    case 1n+f:
      match st:
        case UCLDone{res}:
          res
        case UCLCont{us, +d, qs}:
          match qs:
            case Nil{}:
              UCOk{us}
            case Con{q, rest}:
              ucl_loop(f, ucl_next(uses_close(us, d, q), d, rest))

def uses_close_list(us: C.IntTrie<A.Quan>, d: U32, qs: List<&2, A.Quan>) -> UsesCloseRes:
  ucl_loop(100000n, UCLCont{us, d, qs})

def descent_check_cols(qs: List<&2, A.Quan>, xs: List<&2, E.Val>, cols: List<&2, E.Val>, ord: E.DescCmp, +st: E.Store) -> E.DescCmp:
  match qs xs cols ord:
    case _ _ _ E.CmpLT{}:
      E.CmpLT{}
    case _ _ _ E.CmpGT{}:
      E.CmpGT{}
    case Con{q, qr} Con{x, xr} Con{col, cr} E.CmpEQ{}:
      descent_check_cols(qr, xr, cr, E.term_descend(st, q, x, col), st)
    case _ _ _ E.CmpEQ{}:
      E.CmpEQ{}

def cmp_is_lt(c: E.DescCmp) -> Bool:
  match c:
    case E.CmpLT{}:
      True{}
    case _:
      False{}

def check_self_unapp(uo: E.UnappOut, st: E.Store, qs: List<&2, A.Quan>, xs: List<&2, E.Val>) -> Bool:
  match uo:
    case E.UnappOut{_, cols}:
      cmp_is_lt(descent_check_cols(qs, xs, cols, E.CmpEQ{}, st))

def check_self_descent(st: E.Store, lhs: LHS, xs: List<&2, E.Val>) -> Bool:
  match lhs:
    case LHS{lt, _, _, qs, _, _}:
      check_self_unapp(E.term_unapply(lt), st, qs, xs)

def extract_dom_qs(doms: List<&2, E.DomEntry>, acc: List<&2, A.Quan>) -> List<&2, A.Quan>:
  match doms:
    case Nil{}:
      C.rev_quans(acc, Nil{})
    case Con{E.DomEntry{q, _, _}, rest}:
      extract_dom_qs(rest, Con{q, acc})

def apply_val_list(xs: List<&2, E.Val>, fn: E.Val, +st: E.Store) -> E.Val:
  match xs:
    case Nil{}:
      fn
    case Con{x, rest}:
      apply_val_list(rest, E.term_apply(st, fn, x), st)

def make_tilde_name(k: List<&2, U32>, sfx: List<&2, U32>) -> List<&2, U32>:
  C.rev_u32_app(k, Con{126, sfx})

def join_key_chunk(first: Bool, acc: List<&2, U32>, bs: List<&2, U32>) -> List<&2, U32>:
  match first:
    case True{}:
      bs
    case False{}:
      C.rev_u32_app(acc, Con{10, bs})

def build_tmpl_key_go(+book: E.EBook, +st: E.Store, xs: List<&2, E.Val>, first: Bool, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{a, rest}:
      lt = E.val_lower(book, st, a, 0)
      s = C.flatten_rev_chunks(C.emit_term_chunks(lt, Nil{}), SNil{})
      bs = C.str_to_bytes(s)
      build_tmpl_key_go(book, st, rest, False{}, join_key_chunk(first, acc, bs))

type DefBindRes is Data:
  DBOk{book: E.EBook, t: E.Val, v: E.Val, T: E.Val, st: E.Store}
  DBErr{msg: String}

type DefBindSt is Data:
  DBCont{rem: U32, book: E.EBook, t: E.Val, v: E.Val, T: E.Val, st: E.Store}
  DBDone{res: DefBindRes}

def def_bind_after_clos(cr: E.ClosRes, rem: U32, book2: E.EBook, t: E.Val, v: E.Val, +rv: E.Val) -> DefBindSt:
  match cr:
    case E.ClosErr{msg}:
      DBDone{DBErr{msg}}
    case E.ClosOk{T2, +st2}:
      DBCont{U32.sub(rem, 1), book2, E.VApp{t, rv}, E.term_apply(st2, v, rv), T2, st2}

def def_bind_dup_if(exists: Bool, book: E.EBook, +o: List<&2, U32>, t: E.Val, v: E.Val, hA: E.Val, hB: E.Clos, rem: U32, st: E.Store) -> DefBindSt:
  match exists:
    case True{}:
      DBDone{DBErr{"duplicate ~ binder name"}}
    case False{}:
      +book2 = book_set_tld(book, o, E.EDef{0, 0, hA, None{}, True{}, False{}, False{}, False{}})
      +rv : E.Val = E.VRef{o, False{}}
      def_bind_after_clos(E.apply_all_clos(book2, st, hB, rv), rem, book2, t, v, rv)

def def_bind_after_head(th: E.TeleHeadRes, rem: U32, k: List<&2, U32>, +book: E.EBook, t: E.Val, v: E.Val) -> DefBindSt:
  match th:
    case E.THErr{msg}:
      DBDone{DBErr{msg}}
    case E.THOk{_, hk, _, hA, hB, st2}:
      +o = make_tilde_name(k, hk)
      exists = C.nm_has(E.EvalTLD, book_tlds(book), o)
      def_bind_dup_if(exists, book, o, t, v, hA, hB, rem, st2)

def def_bind_step(is_z: Bool, rem: U32, k: List<&2, U32>, +book: E.EBook, t: E.Val, v: E.Val, T: E.Val, st: E.Store) -> DefBindSt:
  match is_z:
    case True{}:
      DBDone{DBOk{book, t, v, T, st}}
    case False{}:
      def_bind_after_head(E.tele_head(book, st, T), rem, k, book, t, v)

def def_bind_loop(fuel: Nat, +k: List<&2, U32>, st: DefBindSt) -> DefBindRes:
  match fuel:
    case 0n:
      DBErr{"template binder loop out of fuel"}
    case 1n+f:
      match st:
        case DBDone{res}:
          res
        case DBCont{+rem, book, t, v, T, store}:
          def_bind_loop(f, k, def_bind_step(U32.is_eq(rem, 0), rem, k, book, t, v, T, store))

def bind_let_vvars(ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, vs: List<&2, E.Val>, +d: U32, env: C.IntTrie<E.Val>) -> C.IntTrie<E.Val>:
  match ks ids vs:
    case Con{k, kr} Con{bi, ir} Con{v, vr}:
      bind_let_vvars(kr, ir, vr, U32.add(d, 1), C.it_set(E.Val, env, bi, E.VLetVar{k, d, v}))
    case _ _ _:
      env

type CRes is Data:
  CRInf{ty: E.Val, us: C.IntTrie<A.Quan>, x: U32}
  CRChk{us: C.IntTrie<A.Quan>}
  CRTele{us: C.IntTrie<A.Quan>, ret: E.Val}
  CRDef{}
  CRInst{o: List<&2, U32>}

type CState is Data:
  CSInfer{lhs: LHS, tm: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, sp: List<&2, E.Val>}
  CSCheck{lhs: LHS, tm: E.Val, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CSTele{lhs: LHS, tel: E.Val, xs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, us: C.IntTrie<A.Quan>}
  CSDefCheck{k: List<&2, U32>, def_n: U32, def_x: U32, def_T: E.Val, def_v: E.Val, def_u: Bool, z: U32}
  CSDefInst{lhs: LHS, tm_k: List<&2, U32>, def_n: U32, def_x: U32, def_T: E.Val, def_v: E.Val, def_u: Bool, sp: List<&2, E.Val>, d: U32}
  CSLetStep{lhs: LHS, rem_ks: List<&2, List<&2, U32>>, rem_qs: List<&2, A.Quan>, rem_vs: List<&2, E.Val>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, f: C.CTerm, env: C.IntTrie<E.Val>, qt: A.Quan, ty: E.Val, orig_ctx: C.IntTrie<E.CtxEntry>, cur_ctx: C.IntTrie<E.CtxEntry>, orig_d: U32, cur_j: U32, us: C.IntTrie<A.Quan>}
  CSRet{res: CRes}

type CK is Data:
  CKTyp{}
  CKMinA{lhs: LHS, b: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKMinB{a_us: C.IntTrie<A.Quan>}
  CKAllA{lhs: LHS, tyB: E.Clos, q: A.Quan, k: List<&2, U32>, tyA: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKAllB{}
  CKAppF{lhs: LHS, x: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKAppX{f_us: C.IntTrie<A.Quan>, tyB: E.Clos, x: E.Val}
  CKAdtTele{}
  CKEqlT{lhs: LHS, a: E.Val, b: E.Val, T: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKEqlA{lhs: LHS, b: E.Val, T: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKEqlB{}
  CKAnnT{lhs: LHS, x: E.Val, qt: A.Quan, T: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKAnnX{T: E.Val}
  CKRefInst{lhs: LHS, sp_rem: List<&2, E.Val>, x_cnt: U32}
  CKLamKind{f_lhs: LHS, f_clos: E.Clos, k: List<&2, U32>, q: A.Quan, t_A: E.Val, t_B: E.Clos, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKLamBody{d: U32, q: A.Quan}
  CKLetVal{lhs: LHS, k_cur: List<&2, U32>, q_cur: A.Quan, rem_ks: List<&2, List<&2, U32>>, rem_qs: List<&2, A.Quan>, rem_vs: List<&2, E.Val>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, f: C.CTerm, env: C.IntTrie<E.Val>, qt: A.Quan, ty: E.Val, orig_ctx: C.IntTrie<E.CtxEntry>, cur_ctx: C.IntTrie<E.CtxEntry>, orig_d: U32, cur_j: U32, us: C.IntTrie<A.Quan>}
  CKLetKind{lhs: LHS, k_cur: List<&2, U32>, q_cur: A.Quan, v_ty: E.Val, rem_ks: List<&2, List<&2, U32>>, rem_qs: List<&2, A.Quan>, rem_vs: List<&2, E.Val>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, f: C.CTerm, env: C.IntTrie<E.Val>, qt: A.Quan, ty: E.Val, orig_ctx: C.IntTrie<E.CtxEntry>, cur_ctx: C.IntTrie<E.CtxEntry>, orig_d: U32, cur_j: U32, us: C.IntTrie<A.Quan>}
  CKLetBody{orig_d: U32, all_qs: List<&2, A.Quan>, v_us: C.IntTrie<A.Quan>}
  CKCtrTele{}
  CKMatH{lhs: LHS, m: E.Val, qt: A.Quan, m_gol: E.Val, skip_m: Bool, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKMatM{h_us: C.IntTrie<A.Quan>}
  CKRwtE{lhs: LHS, e_orig: E.Val, p: E.Val, f: E.Val, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKRwtP{lhs: LHS, e_orig: E.Val, p: E.Val, f: E.Val, ea: E.Val, eb: E.Val, e_us: C.IntTrie<A.Quan>, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32}
  CKRwtF{e_us: C.IntTrie<A.Quan>}
  CKAny{ty: E.Val, d: U32}
  CKTeleNext{lhs: LHS, tyB: E.Clos, x: E.Val, rest: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, us: C.IntTrie<A.Quan>}
  CKDefDone{restore: Maybe<&2, C.NameMap<E.EvalTLD>>}
  CKDefInstTele{lhs: LHS, tm_k: List<&2, U32>, def_n: U32, def_x: U32, def_v: E.Val, def_u: Bool, xs: List<&2, E.Val>}
  CKDefInstDone{o: List<&2, U32>, inst_n: U32, inst_T: E.Val, inst_v: E.Val, inst_u: Bool}

type CMach is Data:
  CRun{st: CState, ks: List<&2, CK>, book: E.EBook, store: E.Store}
  CDone{res: CRes, book: E.EBook, store: E.Store}
  CErr{msg: String}

def def_is_template_m(mt: Maybe<&2, E.EvalTLD>) -> Bool:
  match mt:
    case Some{E.EDef{_, x, _, _, _, _, _, _}}:
      U32.is_gt(x, 0)
    case _:
      False{}

def def_is_template(book: E.EBook, k: List<&2, U32>) -> Bool:
  def_is_template_m(book_get_tld(book, k))

def maybe_val_is_none(mv: Maybe<&2, E.Val>) -> Bool:
  match mv:
    case None{}:
      True{}
    case Some{_}:
      False{}

def infer_ref_finish_self(ok: Bool, ty: E.Val, x_cnt: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match ok:
    case True{}:
      CRun{CSRet{CRInf{ty, E.uses_nil(), x_cnt}}, ks, book, store}
    case False{}:
      CErr{"non-decreasing self-call"}

def infer_ref_check_self(need_desc: Bool, lhs: LHS, xs: List<&2, E.Val>, ty: E.Val, x_cnt: U32, ks: List<&2, CK>, book: E.EBook, +store: E.Store) -> CMach:
  match need_desc:
    case False{}:
      CRun{CSRet{CRInf{ty, E.uses_nil(), x_cnt}}, ks, book, store}
    case True{}:
      infer_ref_finish_self(check_self_descent(store, lhs, xs), ty, x_cnt, ks, book, store)

def infer_ref_adt(is_param: Bool, ty: E.Val, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match is_param:
    case True{}:
      CErr{"bare parameterized datatype family (write D<..>)"}
    case False{}:
      CRun{CSRet{CRInf{ty, E.uses_nil(), 0}}, ks, book, store}

def infer_ref_self_dispatch(lhs: LHS, k: List<&2, U32>, sp: List<&2, E.Val>, dT: E.Val, x_cnt: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match lhs:
    case LHS{lt, ln, +ldef, lqs, +lu, lz}:
      need_desc = Bool.and(C.u32_list_eq(k, ldef), Bool.not(lu))
      infer_ref_check_self(need_desc, LHS{lt, ln, ldef, lqs, lu, lz}, sp, dT, x_cnt, ks, book, store)

def infer_ref_live_def(is_bodiless_err: Bool, is_gen: Bool, mv: Maybe<&2, E.Val>, lhs: LHS, k: List<&2, U32>, dn: U32, +dx: U32, dT: E.Val, du: Bool, sp: List<&2, E.Val>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match is_bodiless_err is_gen mv:
    case True{} _ _:
      CErr{"use of bodiless or forward-referenced def"}
    case False{} True{} Some{vbody}:
      +sp2 = sp
      sp_rem = E.drop_vals(sp2, dx)
      +lhs2 = lhs
      CRun{CSDefInst{lhs2, k, dn, dx, dT, vbody, du, sp2, d}, Con{CKRefInst{lhs2, sp_rem, dx}, ks}, book, store}
    case False{} _ _:
      infer_ref_self_dispatch(lhs, k, sp, dT, 0, ks, book, store)

def infer_ref_def_qt(qt: A.Quan, lhs: LHS, +k: List<&2, U32>, dn: U32, +dx: U32, dT: E.Val, +mv: Maybe<&2, E.Val>, db: Bool, du: Bool, df: Bool, d: U32, sp: List<&2, E.Val>, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match qt:
    case A.QNone{}:
      CRun{CSRet{CRInf{dT, E.uses_nil(), 0}}, ks, book, store}
    case _:
      match lhs:
        case LHS{lt, ln, +ldef, lqs, +lu, lz}:
          +is_gen = Bool.and(U32.is_gt(dx, 0), Bool.not(def_is_template(book, ldef)))
          is_none_v = maybe_val_is_none(mv)
          not_self = Bool.not(C.u32_list_eq(k, ldef))
          not_allowed = Bool.or(Bool.and(Bool.not(db), Bool.not(lu)), is_gen)
          is_bodiless_err = Bool.and(is_none_v, Bool.and(Bool.not(df), Bool.and(not_allowed, not_self)))
          infer_ref_live_def(is_bodiless_err, is_gen, mv, LHS{lt, ln, ldef, lqs, lu, lz}, k, dn, dx, dT, du, sp, d, ks, book, store)

def infer_ref_tld(mtld: Maybe<&2, E.EvalTLD>, lhs: LHS, k: List<&2, U32>, qt: A.Quan, d: U32, sp: List<&2, E.Val>, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match mtld:
    case None{}:
      CErr{"undefined name"}
    case Some{E.EADT{n, _, T, _, _}}:
      infer_ref_adt(U32.is_gt(n, 0), T, ks, book, store)
    case Some{E.EDef{dn, dx, dT, mv, db, du, df, _}}:
      infer_ref_def_qt(qt, lhs, k, dn, dx, dT, mv, db, du, df, d, sp, ks, book, store)

def infer_var_lookup(me: Maybe<&2, E.CtxEntry>, lvl: U32, qt: A.Quan, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match me:
    case None{}:
      CErr{"unbound variable"}
    case Some{E.CtxEntry{_, _, T}}:
      CRun{CSRet{CRInf{T, E.uses_set(E.uses_nil(), lvl, qt), 0}}, ks, book, store}

def infer_adt_arity(ok: Bool, lhs: LHS, aT: E.Val, xs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match ok:
    case False{}:
      CErr{"datatype parameter count mismatch"}
    case True{}:
      CRun{CSTele{lhs, aT, xs, qt, ctx, d, E.uses_nil()}, Con{CKAdtTele{}, ks}, book, store}

def infer_adt_tld(mt: Maybe<&2, E.EvalTLD>, lhs: LHS, +xs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match mt:
    case Some{E.EADT{n, _, aT, _, _}}:
      infer_adt_arity(U32.is_eq(E.len_vals(xs), n), lhs, aT, xs, qt, ctx, d, ks, book, store)
    case _:
      CErr{"unknown datatype"}

def infer_step(lhs: LHS, tm: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, sp: List<&2, E.Val>, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match tm:
    case E.VCell{id}:
      +store2 = store
      CRun{CSInfer{lhs, E.term_force(store2, E.VCell{id}), qt, ctx, d, sp}, ks, book, store2}
    case E.VVar{_, +lvl}:
      infer_var_lookup(E.ctx_get(ctx, lvl), lvl, qt, ks, book, store)
    case E.VLetVar{_, +lvl, _}:
      infer_var_lookup(E.ctx_get(ctx, lvl), lvl, qt, ks, book, store)
    case E.VPlusVar{_}:
      CErr{"unbound variable"}
    case E.VRef{+k, _}:
      +book2 = book
      infer_ref_tld(book_get_tld(book2, k), lhs, k, qt, d, sp, ks, book2, store)
    case E.VTyp{g}:
      CRun{CSCheck{lhs, g, A.QNone{}, E.VQnt{}, ctx, d}, Con{CKTyp{}, ks}, book, store}
    case E.VQnt{}:
      CRun{CSRet{CRInf{val_type(), E.uses_nil(), 0}}, ks, book, store}
    case E.VQua{_}:
      CRun{CSRet{CRInf{E.VQnt{}, E.uses_nil(), 0}}, ks, book, store}
    case E.VMin{a, b}:
      +lhs2 = lhs
      +qt2 = qt
      +ctx2 = ctx
      +d2 = d
      CRun{CSCheck{lhs2, a, qt2, E.VQnt{}, ctx2, d2}, Con{CKMinA{lhs2, b, qt2, ctx2, d2}, ks}, book, store}
    case E.VAll{+q, k, _, +tyA, tyB}:
      +lhs2 = lhs
      +ctx2 = ctx
      +d2 = d
      kind : E.Val = E.VTyp{E.VQua{lhs_kind(lhs2, q)}}
      CRun{CSCheck{lhs2, tyA, A.QNone{}, kind, ctx2, d2}, Con{CKAllA{lhs2, tyB, q, k, tyA, ctx2, d2}, ks}, book, store}
    case E.VApp{f, +x}:
      +lhs2 = lhs
      +qt2 = qt
      +ctx2 = ctx
      +d2 = d
      CRun{CSInfer{lhs2, f, qt2, ctx2, d2, Con{x, sp}}, Con{CKAppF{lhs2, x, qt2, ctx2, d2}, ks}, book, store}
    case E.VADT{k, xs, _}:
      +book2 = book
      infer_adt_tld(book_get_tld(book2, k), lhs, xs, qt, ctx, d, ks, book2, store)
    case E.VEql{a, b, +T}:
      +lhs2 = lhs
      +ctx2 = ctx
      +d2 = d
      CRun{CSCheck{lhs2, T, A.QNone{}, val_type(), ctx2, d2}, Con{CKEqlT{lhs2, a, b, T, ctx2, d2}, ks}, book, store}
    case E.VAnn{x, +T}:
      +lhs2 = lhs
      +ctx2 = ctx
      +d2 = d
      CRun{CSCheck{lhs2, T, A.QNone{}, val_type(), ctx2, d2}, Con{CKAnnT{lhs2, x, qt, T, ctx2, d2}, ks}, book, store}
    case _:
      CErr{"cannot infer type of non-annotated term"}

def check_lam_lhs_step(pos: Bool, lt: E.Val, ln: U32, ldef: List<&2, U32>, lqs: List<&2, A.Quan>, lu: Bool, lz: U32, x: E.Val, store: E.Store) -> LHS:
  match pos:
    case True{}:
      LHS{E.term_apply(store, lt, x), U32.sub(ln, 1), ldef, lqs, lu, lz}
    case False{}:
      LHS{lt, ln, ldef, lqs, lu, lz}

def check_lam_lhs_advance(lhs: LHS, x: E.Val, store: E.Store) -> LHS:
  match lhs:
    case LHS{lt, +ln, ldef, lqs, lu, lz}:
      check_lam_lhs_step(U32.is_gt(ln, 0), lt, ln, ldef, lqs, lu, lz, x, store)

def check_lam_after_clos(cr: E.ClosRes, f_lhs: LHS, f_val: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, +d: U32, +q: A.Quan, k: List<&2, U32>, t_A: E.Val, ks: List<&2, CK>, book: E.EBook) -> CMach:
  match cr:
    case E.ClosErr{msg}:
      CErr{msg}
    case E.ClosOk{b_val, store2}:
      f_ctx = E.ctx_bind(ctx, d, q, k, t_A)
      CRun{CSCheck{f_lhs, f_val, qt, b_val, f_ctx, U32.add(d, 1)}, Con{CKLamBody{d, q}, ks}, book, store2}

def check_lam_body(f_lhs: LHS, f_clos: E.Clos, +k: List<&2, U32>, q: A.Quan, t_A: E.Val, t_B: E.Clos, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, +d: U32, ks: List<&2, CK>, +book: E.EBook, +store: E.Store) -> CMach:
  +x : E.Val = E.VVar{k, d}
  f_val = E.apply_lam_clos(store, f_clos, x)
  check_lam_after_clos(E.apply_all_clos(book, store, t_B, x), f_lhs, f_val, qt, ctx, d, q, k, t_A, ks, book)

def check_lam_quant(lq: A.Quan, aq: A.Quan, +lhs: LHS, f_lhs: LHS, f_clos: E.Clos, lk: List<&2, U32>, +t_A: E.Val, t_B: E.Clos, qt: A.Quan, +ctx: C.IntTrie<E.CtxEntry>, +d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match lq aq:
    case A.QMany{} A.QLone{}:
      kind : E.Val = E.VTyp{E.VQua{lhs_kind(lhs, A.QMany{})}}
      CRun{CSCheck{lhs, t_A, A.QNone{}, kind, ctx, d}, Con{CKLamKind{f_lhs, f_clos, lk, A.QMany{}, t_A, t_B, qt, ctx, d}, ks}, book, store}
    case _ aq2:
      check_lam_body(f_lhs, f_clos, lk, aq2, t_A, t_B, qt, ctx, d, ks, book, store)

def check_lam_after_wnf(wo: E.WnfOut, +lhs: LHS, +lk: List<&2, U32>, lq: A.Quan, f_clos: E.Clos, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, +d: U32, ks: List<&2, CK>, book: E.EBook) -> CMach:
  match wo:
    case E.WnfOut{E.VAll{aq, _, _, t_A, t_B}, +store2}:
      f_lhs = check_lam_lhs_advance(lhs, E.VVar{lk, d}, store2)
      check_lam_quant(lq, aq, lhs, f_lhs, f_clos, lk, t_A, t_B, qt, ctx, d, ks, book, store2)
    case E.WnfOut{_, _}:
      CErr{"lambda checked against non-function type"}

def check_lam_step(lhs: LHS, lk: List<&2, U32>, lq: A.Quan, f_clos: E.Clos, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  check_lam_after_wnf(E.term_wnf(book, store, ty), lhs, lk, lq, f_clos, qt, ctx, d, ks, book)

def check_ctr_after_fill(cr: E.ClosRes, lhs: LHS, ctr_xs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook) -> CMach:
  match cr:
    case E.ClosErr{msg}:
      CErr{msg}
    case E.ClosOk{tel, store2}:
      CRun{CSTele{lhs, tel, ctr_xs, qt, ctx, d, E.uses_nil()}, Con{CKCtrTele{}, ks}, book, store2}

def check_ctr_arity(ok: Bool, lhs: LHS, cT: E.Val, adt_xs: List<&2, E.Val>, ctr_xs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match ok:
    case False{}:
      CErr{"constructor field count mismatch"}
    case True{}:
      check_ctr_after_fill(E.tele_fill(book, store, cT, adt_xs), lhs, ctr_xs, qt, ctx, d, ks, book)

def check_ctr_found(mc: Maybe<&2, E.EvalCtr>, lhs: LHS, adt_xs: List<&2, E.Val>, +cxs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match mc:
    case None{}:
      CErr{"constructor not in datatype (or already eliminated)"}
    case Some{E.EvalCtr{_, cn, cT, _}}:
      check_ctr_arity(U32.is_eq(E.len_vals(cxs), cn), lhs, cT, adt_xs, cxs, qt, ctx, d, ks, book, store)

def check_ctr_tld(mt: Maybe<&2, E.EvalTLD>, ar: List<&2, List<&2, U32>>, ck: List<&2, U32>, lhs: LHS, adt_xs: List<&2, E.Val>, cxs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match mt:
    case Some{E.EADT{_, _, _, ctrs, _}}:
      check_ctr_found(E.find_ectr(E.filter_ectrs(ctrs, ar), ck), lhs, adt_xs, cxs, qt, ctx, d, ks, book, store)
    case _:
      CErr{"unknown datatype"}

def check_ctr_after_wnf(wo: E.WnfOut, lhs: LHS, ck: List<&2, U32>, cxs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook) -> CMach:
  match wo:
    case E.WnfOut{E.VADT{ak, adt_xs, ar}, store2}:
      check_ctr_tld(book_get_tld(book, ak), ar, ck, lhs, adt_xs, cxs, qt, ctx, d, ks, book, store2)
    case E.WnfOut{_, _}:
      CErr{"constructor checked against non-datatype"}

def check_ctr_step(lhs: LHS, ck: List<&2, U32>, cxs: List<&2, E.Val>, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  check_ctr_after_wnf(E.term_wnf(book, store, ty), lhs, ck, cxs, qt, ctx, d, ks, book)

def check_lit_step_val(ms: Maybe<&2, E.Val>, lhs: LHS, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match ms:
    case Some{sv}:
      CRun{CSCheck{lhs, sv, qt, ty, ctx, d}, ks, book, store}
    case None{}:
      CErr{"invalid literal"}

def check_lit_fast(is_fast: Bool, lhs: LHS, lit_v: E.Val, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match is_fast:
    case True{}:
      CRun{CSRet{CRChk{E.uses_nil()}}, ks, book, store}
    case False{}:
      check_lit_step_val(E.lit_step_val(lit_v), lhs, qt, ty, ctx, d, ks, book, store)

def adt_is_base_m(mt: Maybe<&2, E.EvalTLD>) -> Bool:
  match mt:
    case Some{E.EADT{_, _, _, _, is_b}}:
      is_b
    case _:
      False{}

def adt_is_base(book: E.EBook, k: List<&2, U32>) -> Bool:
  adt_is_base_m(book_get_tld(book, k))

def check_lit_after_wnf(wo: E.WnfOut, lhs: LHS, lit_v: E.Val, +lk: List<&2, U32>, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook) -> CMach:
  match wo:
    case E.WnfOut{E.VADT{ak, _, Nil{}}, store2}:
      fast = Bool.and(C.u32_list_eq(ak, lk), adt_is_base(book, lk))
      check_lit_fast(fast, lhs, lit_v, qt, ty, ctx, d, ks, book, store2)
    case E.WnfOut{_, store2}:
      check_lit_fast(False{}, lhs, lit_v, qt, ty, ctx, d, ks, book, store2)

def check_lit_step(lhs: LHS, lit_v: E.Val, lk: List<&2, U32>, qt: A.Quan, +ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  check_lit_after_wnf(E.term_wnf(book, store, ty), lhs, lit_v, lk, qt, ty, ctx, d, ks, book)

def check_efq_dead_out(co: E.CmpOut, ks: List<&2, CK>, book: E.EBook) -> CMach:
  match co:
    case E.CmpOut{True{}, store3}:
      CRun{CSRet{CRChk{E.uses_nil()}}, ks, book, store3}
    case E.CmpOut{False{}, _}:
      CErr{"non-exhaustive match"}

def check_mat_lhs_ext(pos: Bool, lt: E.Val, ln: U32, ldef: List<&2, U32>, lqs: List<&2, A.Quan>, lu: Bool, lz: U32, mk: List<&2, U32>, +cn: U32, store: E.Store) -> LHS:
  match pos:
    case True{}:
      LHS{E.lhs_ext_val(store, lt, mk, cn), U32.add(U32.sub(ln, 1), cn), ldef, lqs, lu, lz}
    case False{}:
      LHS{lt, ln, ldef, lqs, lu, lz}

def check_mat_lhs_advance(lhs: LHS, mk: List<&2, U32>, cn: U32, store: E.Store) -> LHS:
  match lhs:
    case LHS{lt, +ln, ldef, lqs, lu, lz}:
      check_mat_lhs_ext(U32.is_gt(ln, 0), lt, ln, ldef, lqs, lu, lz, mk, cn, store)

def val_is_mat(v: E.Val) -> Bool:
  match v:
    case E.VMat{_, _, _}:
      True{}
    case _:
      False{}

def check_mat_after_goal(cr: E.ClosRes, +lhs: LHS, mk: List<&2, U32>, mh: E.Val, +mm: E.Val, cn: U32, ck: List<&2, U32>, aq: A.Quan, tk: List<&2, U32>, ti: U32, ak: List<&2, U32>, axs: List<&2, E.Val>, ar: List<&2, List<&2, U32>>, t_B: E.Clos, rem_len: U32, +qt: A.Quan, +ctx: C.IntTrie<E.CtxEntry>, +d: U32, ks: List<&2, CK>, book: E.EBook) -> CMach:
  match cr:
    case E.ClosErr{msg}:
      CErr{msg}
    case E.ClosOk{h_gol, +store4}:
      h_lhs = check_mat_lhs_advance(lhs, mk, cn, store4)
      m_gol : E.Val = E.VAll{aq, tk, ti, E.VADT{ak, axs, Con{ck, ar}}, t_B}
      skip_m = Bool.and(U32.is_eq(rem_len, 1), Bool.not(val_is_mat(mm)))
      CRun{CSCheck{h_lhs, mh, qt, h_gol, ctx, d}, Con{CKMatH{lhs, mm, qt, m_gol, skip_m, ctx, d}, ks}, book, store4}

def check_mat_after_fill(cr: E.ClosRes, lhs: LHS, +mk: List<&2, U32>, mh: E.Val, mm: E.Val, +cn: U32, ck: List<&2, U32>, +aq: A.Quan, tk: List<&2, U32>, ti: U32, ak: List<&2, U32>, axs: List<&2, E.Val>, ar: List<&2, List<&2, U32>>, +t_B: E.Clos, rem_len: U32, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook) -> CMach:
  match cr:
    case E.ClosErr{msg}:
      CErr{msg}
    case E.ClosOk{tel, store3}:
      check_mat_after_goal(E.make_mat_goal(book, store3, tel, cn, aq, t_B, mk), lhs, mk, mh, mm, cn, ck, aq, tk, ti, ak, axs, ar, t_B, rem_len, qt, ctx, d, ks, book)

def check_mat_found_ctr(mc: Maybe<&2, E.EvalCtr>, lhs: LHS, mk: List<&2, U32>, mh: E.Val, mm: E.Val, aq: A.Quan, tk: List<&2, U32>, ti: U32, ak: List<&2, U32>, +axs: List<&2, E.Val>, ar: List<&2, List<&2, U32>>, t_B: E.Clos, rem_len: U32, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook, store2: E.Store) -> CMach:
  match mc:
    case None{}:
      CErr{"constructor not in datatype (missing or already matched)"}
    case Some{E.EvalCtr{ck, cn, cT, _}}:
      check_mat_after_fill(E.tele_fill(book, store2, cT, axs), lhs, mk, mh, mm, cn, ck, aq, tk, ti, ak, axs, ar, t_B, rem_len, qt, ctx, d, ks, book)

def check_mat_rem_dispatch(is_efq: Bool, rem: List<&2, E.EvalCtr>, mk: List<&2, U32>, mh: E.Val, mm: E.Val, lhs: LHS, aq: A.Quan, tk: List<&2, U32>, ti: U32, ak: List<&2, U32>, axs: List<&2, E.Val>, ar: List<&2, List<&2, U32>>, t_B: E.Clos, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook, store2: E.Store) -> CMach:
  match is_efq:
    case True{}:
      match rem:
        case Nil{}:
          CRun{CSRet{CRChk{E.uses_nil()}}, ks, book, store2}
        case _:
          check_efq_dead_out(E.ctx_dead(book, store2, ctx), ks, book)
    case False{}:
      +rem2 = rem
      +mk2 = mk
      check_mat_found_ctr(E.find_ectr(rem2, mk2), lhs, mk2, mh, mm, aq, tk, ti, ak, axs, ar, t_B, E.len_ectrs(rem2), qt, ctx, d, ks, book, store2)

def check_mat_adt_tld(mt: Maybe<&2, E.EvalTLD>, is_efq: Bool, mk: List<&2, U32>, mh: E.Val, mm: E.Val, lhs: LHS, aq: A.Quan, tk: List<&2, U32>, ti: U32, ak: List<&2, U32>, axs: List<&2, E.Val>, +ar: List<&2, List<&2, U32>>, t_B: E.Clos, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook, store2: E.Store) -> CMach:
  match mt:
    case Some{E.EADT{_, _, _, ctrs, _}}:
      check_mat_rem_dispatch(is_efq, E.filter_ectrs(ctrs, ar), mk, mh, mm, lhs, aq, tk, ti, ak, axs, ar, t_B, qt, ctx, d, ks, book, store2)
    case _:
      CErr{"unknown datatype in match"}

def check_mat_after_scrut(wo2: E.WnfOut, is_efq: Bool, mk: List<&2, U32>, mh: E.Val, mm: E.Val, lhs: LHS, aq: A.Quan, tk: List<&2, U32>, ti: U32, t_B: E.Clos, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook) -> CMach:
  match wo2:
    case E.WnfOut{E.VADT{+ak, axs, ar}, store2}:
      check_mat_adt_tld(book_get_tld(book, ak), is_efq, mk, mh, mm, lhs, aq, tk, ti, ak, axs, ar, t_B, qt, ctx, d, ks, book, store2)
    case E.WnfOut{_, _}:
      CErr{"match scrutinee is not a datatype"}

def check_mat_erased_if(erased_live: Bool, is_efq: Bool, mk: List<&2, U32>, mh: E.Val, mm: E.Val, lhs: LHS, aq: A.Quan, tk: List<&2, U32>, ti: U32, t_A: E.Val, t_B: E.Clos, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook, store1: E.Store) -> CMach:
  match erased_live:
    case True{}:
      CErr{"cannot match on erased scrutinee in live region"}
    case False{}:
      check_mat_after_scrut(E.term_wnf(book, store1, t_A), is_efq, mk, mh, mm, lhs, aq, tk, ti, t_B, qt, ctx, d, ks, book)

def check_mat_after_wnf(wo1: E.WnfOut, is_efq: Bool, mk: List<&2, U32>, mh: E.Val, mm: E.Val, lhs: LHS, +qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook) -> CMach:
  match wo1:
    case E.WnfOut{E.VAll{+aq, tk, ti, t_A, t_B}, store1}:
      erased_live = Bool.and(Bool.not(E.quan_is_none(qt)), E.quan_is_none(aq))
      check_mat_erased_if(erased_live, is_efq, mk, mh, mm, lhs, aq, tk, ti, t_A, t_B, qt, ctx, d, ks, book, store1)
    case E.WnfOut{_, _}:
      CErr{"match checked against non-function type"}

def check_mat_or_efq(is_efq: Bool, mk: List<&2, U32>, mh: E.Val, mm: E.Val, lhs: LHS, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  check_mat_after_wnf(E.term_wnf(book, store, ty), is_efq, mk, mh, mm, lhs, qt, ctx, d, ks, book)

def check_rfl_after_cmp(co: E.CmpOut, ks: List<&2, CK>, book: E.EBook) -> CMach:
  match co:
    case E.CmpOut{True{}, store3}:
      CRun{CSRet{CRChk{E.uses_nil()}}, ks, book, store3}
    case E.CmpOut{False{}, _}:
      CErr{"equality sides are not convertible"}

def check_rfl_after_wnf(wo: E.WnfOut, d: U32, ks: List<&2, CK>, +book: E.EBook) -> CMach:
  match wo:
    case E.WnfOut{E.VEql{a, b, _}, store2}:
      check_rfl_after_cmp(E.term_compare(E.MEQ{}, book, store2, a, b, d), ks, book)
    case E.WnfOut{_, _}:
      CErr{"{==} checked against non-equality type"}

def check_rfl_step(ty: E.Val, d: U32, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  check_rfl_after_wnf(E.term_wnf(book, store, ty), d, ks, book)

def check_hol_if(is_todo: Bool, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match is_todo:
    case True{}:
      CRun{CSRet{CRChk{E.uses_nil()}}, ks, book, store}
    case False{}:
      CErr{"unfilled named hole"}

def check_step(lhs: LHS, tm: E.Val, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match tm:
    case E.VCell{id}:
      +store2 = store
      CRun{CSCheck{lhs, E.term_force(store2, E.VCell{id}), qt, ty, ctx, d}, ks, book, store2}
    case E.VLam{lk, _, lq, f_clos}:
      check_lam_step(lhs, lk, lq, f_clos, qt, ty, ctx, d, ks, book, store)
    case E.VLet{+lks, lids, +lqs, +lvs, lf, lenv}:
      +ctx2 = ctx
      CRun{CSLetStep{lhs, lks, lqs, lvs, lks, lids, lqs, lvs, lf, lenv, qt, ty, ctx2, ctx2, d, 0, E.uses_nil()}, ks, book, store}
    case E.VCtr{ck, cxs}:
      check_ctr_step(lhs, ck, cxs, qt, ty, ctx, d, ks, book, store)
    case E.VLitNat{n}:
      check_lit_step(lhs, E.VLitNat{n}, C.str_to_bytes("Nat"), qt, ty, ctx, d, ks, book, store)
    case E.VLitU32{n}:
      check_lit_step(lhs, E.VLitU32{n}, C.str_to_bytes("U32"), qt, ty, ctx, d, ks, book, store)
    case E.VLitF32{b}:
      check_lit_step(lhs, E.VLitF32{b}, C.str_to_bytes("F32"), qt, ty, ctx, d, ks, book, store)
    case E.VLitStr{cs}:
      check_lit_step(lhs, E.VLitStr{cs}, C.str_to_bytes("String"), qt, ty, ctx, d, ks, book, store)
    case E.VMat{mk, mh, mm}:
      check_mat_or_efq(False{}, mk, mh, mm, lhs, qt, ty, ctx, d, ks, book, store)
    case E.VEfq{}:
      check_mat_or_efq(True{}, Nil{}, E.VEfq{}, E.VEfq{}, lhs, qt, ty, ctx, d, ks, book, store)
    case E.VRfl{}:
      check_rfl_step(ty, d, ks, book, store)
    case E.VHol{hk}:
      check_hol_if(E.bytes_eq_str(hk, "TODO"), ks, book, store)
    case E.VRwt{+e, p, f}:
      +lhs2 = lhs
      +qt2 = qt
      +ctx2 = ctx
      +d2 = d
      CRun{CSInfer{lhs2, e, qt2, ctx2, d2, Nil{}}, Con{CKRwtE{lhs2, e, p, f, qt2, ty, ctx2, d2}, ks}, book, store}
    case other:
      o2 : E.Val = other
      +d2 = d
      CRun{CSInfer{lhs, o2, qt, ctx, d2, Nil{}}, Con{CKAny{ty, d2}, ks}, book, store}

def tele_after_head(th: E.TeleHeadRes, +lhs: LHS, +x: E.Val, rest: List<&2, E.Val>, +qt: A.Quan, +ctx: C.IntTrie<E.CtxEntry>, +d: U32, us: C.IntTrie<A.Quan>, ks: List<&2, CK>, book: E.EBook) -> CMach:
  match th:
    case E.THErr{msg}:
      CErr{msg}
    case E.THOk{tq, _, _, tyA, tyB, store2}:
      CRun{CSCheck{lhs, x, C.quant_dem(tq, qt), tyA, ctx, d}, Con{CKTeleNext{lhs, tyB, x, rest, qt, ctx, d, us}, ks}, book, store2}

def tele_step(lhs: LHS, tel: E.Val, xs: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, us: C.IntTrie<A.Quan>, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match xs:
    case Nil{}:
      CRun{CSRet{CRTele{us, tel}}, ks, book, store}
    case Con{x, rest}:
      tele_after_head(E.tele_head(book, store, tel), lhs, x, rest, qt, ctx, d, us, ks, book)

def def_check_after_bind(dbr: DefBindRes, k: List<&2, U32>, def_n: U32, def_x: U32, qs: List<&2, A.Quan>, def_u: Bool, z: U32, restore: Maybe<&2, C.NameMap<E.EvalTLD>>, ks: List<&2, CK>) -> CMach:
  match dbr:
    case DBErr{msg}:
      CErr{msg}
    case DBOk{book2, t2, v2, T2, store3}:
      lhs : LHS = LHS{t2, U32.sub(def_n, def_x), k, qs, def_u, z}
      CRun{CSCheck{lhs, v2, A.QLone{}, T2, E.ctx_nil(), 0}, Con{CKDefDone{restore}, ks}, book2, store3}

def pick_restore(has_x: Bool, book: E.EBook) -> Maybe<&2, C.NameMap<E.EvalTLD>>:
  match has_x:
    case True{}:
      Some{book_tlds(book)}
    case False{}:
      None{}

def def_check_after_unbind(uo: E.UnbindOut, +k: List<&2, U32>, def_n: U32, +def_x: U32, def_T: E.Val, def_v: E.Val, def_u: Bool, z: U32, ks: List<&2, CK>, +book: E.EBook) -> CMach:
  match uo:
    case E.UnbindErr{msg}:
      CErr{msg}
    case E.UnbindOk{doms, _, store2}:
      qs = extract_dom_qs(doms, Nil{})
      restore = pick_restore(U32.is_gt(def_x, 0), book)
      def_check_after_bind(def_bind_loop(10000n, k, DBCont{def_x, book, E.VRef{k, False{}}, def_v, def_T, store2}), k, def_n, def_x, qs, def_u, z, restore, ks)

def def_check_step(k: List<&2, U32>, def_n: U32, def_x: U32, +def_T: E.Val, def_v: E.Val, def_u: Bool, z: U32, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  def_check_after_unbind(E.tele_unbind(book, store, def_T), k, def_n, def_x, def_T, def_v, def_u, z, ks, book)

def def_inst_len_if(ok: Bool, +lhs: LHS, tm_k: List<&2, U32>, def_n: U32, def_x: U32, def_T: E.Val, def_v: E.Val, def_u: Bool, +xs: List<&2, E.Val>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match ok:
    case False{}:
      CErr{"template applied to too few ~ arguments"}
    case True{}:
      CRun{CSTele{lhs, def_T, xs, A.QNone{}, E.ctx_nil(), d, E.uses_nil()}, Con{CKDefInstTele{lhs, tm_k, def_n, def_x, def_v, def_u, xs}, ks}, book, store}

def def_inst_step(lhs: LHS, tm_k: List<&2, U32>, def_n: U32, +def_x: U32, def_T: E.Val, def_v: E.Val, def_u: Bool, sp: List<&2, E.Val>, d: U32, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  +xs = E.take_vals(sp, def_x)
  def_inst_len_if(U32.is_ge(E.len_vals(xs), def_x), lhs, tm_k, def_n, def_x, def_T, def_v, def_u, xs, d, ks, book, store)

def def_inst_existing_cycle_if(is_cyc: Bool, o: List<&2, U32>, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match is_cyc:
    case True{}:
      CErr{"template instantiation cycle"}
    case False{}:
      CRun{CSRet{CRInst{o}}, ks, book, store}

def lhs_def_k(lhs: LHS) -> List<&2, U32>:
  match lhs:
    case LHS{_, _, ldef, _, _, _}:
      ldef

def lhs_z(lhs: LHS) -> U32:
  match lhs:
    case LHS{_, _, _, _, _, lz}:
      lz

def def_inst_existing_m(mt: Maybe<&2, E.EvalTLD>, +o: List<&2, U32>, lhs: LHS, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match mt:
    case Some{E.EDef{_, _, _, None{}, _, _, _, _}}:
      def_inst_existing_cycle_if(Bool.not(C.u32_list_eq(o, lhs_def_k(lhs))), o, ks, book, store)
    case _:
      CRun{CSRet{CRInst{o}}, ks, book, store}

def def_inst_existing(+o: List<&2, U32>, lhs: LHS, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  def_inst_existing_m(book_get_tld(book, o), o, lhs, ks, book, store)

def book_insert_inst(book: E.EBook, o: List<&2, U32>, tld: E.EvalTLD, tm_k: List<&2, U32>, tmap2: E.TmplMap) -> E.EBook:
  match book:
    case E.EBook{tlds, ctrs, tmps}:
      E.EBook{C.nm_set(E.EvalTLD, tlds, o, tld), ctrs, C.nm_set(E.TmplMap, tmps, tm_k, tmap2)}

def def_inst_new_depth(too_deep: Bool, +tm_k: List<&2, U32>, key: List<&2, U32>, tm_insts: C.NameMap<List<&2, U32>>, +tm_size: U32, def_n: U32, def_x: U32, +T_ret: E.Val, def_v: E.Val, +def_u: Bool, xs: List<&2, E.Val>, z: U32, ks: List<&2, CK>, book: E.EBook, +store: E.Store) -> CMach:
  match too_deep:
    case True{}:
      CErr{"template instantiation depth limit (64) exceeded"}
    case False{}:
      +o = make_tilde_name(tm_k, C.str_to_bytes(C.u32_show(tm_size)))
      tmap2 : E.TmplMap = E.TmplMap{C.nm_set(List<&2, U32>, tm_insts, key, o), U32.add(tm_size, 1)}
      +inst_n = U32.sub(def_n, def_x)
      +inst_v = apply_val_list(xs, def_v, store)
      book2 = book_insert_inst(book, o, E.EDef{inst_n, 0, T_ret, None{}, False{}, def_u, False{}, False{}}, tm_k, tmap2)
      CRun{CSDefCheck{o, inst_n, 0, T_ret, inst_v, def_u, z}, Con{CKDefInstDone{o, inst_n, T_ret, inst_v, def_u}, ks}, book2, store}

def def_inst_key_found(mo: Maybe<&2, List<&2, U32>>, lhs: LHS, tm_k: List<&2, U32>, key: List<&2, U32>, insts: C.NameMap<List<&2, U32>>, sz: U32, def_n: U32, def_x: U32, T_ret: E.Val, def_v: E.Val, def_u: Bool, xs: List<&2, E.Val>, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match mo:
    case Some{o}:
      def_inst_existing(o, lhs, ks, book, store)
    case None{}:
      +z = U32.add(lhs_z(lhs), 1)
      def_inst_new_depth(U32.is_gt(z, 64), tm_k, key, insts, sz, def_n, def_x, T_ret, def_v, def_u, xs, z, ks, book, store)

def book_get_tmap_m(mt: Maybe<&2, E.TmplMap>) -> E.TmplMap:
  match mt:
    case Some{tm}:
      tm
    case None{}:
      E.TmplMap{C.nm_emp(List<&2, U32>), 0}

def book_get_tmap(book: E.EBook, k: List<&2, U32>) -> E.TmplMap:
  match book:
    case E.EBook{_, _, tmps}:
      book_get_tmap_m(C.nm_get(E.TmplMap, tmps, k))

def def_inst_tmap(tmap: E.TmplMap, lhs: LHS, tm_k: List<&2, U32>, +key: List<&2, U32>, def_n: U32, def_x: U32, T_ret: E.Val, def_v: E.Val, def_u: Bool, xs: List<&2, E.Val>, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match tmap:
    case E.TmplMap{+insts, sz}:
      def_inst_key_found(C.nm_get(List<&2, U32>, insts, key), lhs, tm_k, key, insts, sz, def_n, def_x, T_ret, def_v, def_u, xs, ks, book, store)

def def_inst_lookup_key(too_long: Bool, lhs: LHS, +tm_k: List<&2, U32>, key: List<&2, U32>, def_n: U32, def_x: U32, T_ret: E.Val, def_v: E.Val, def_u: Bool, xs: List<&2, E.Val>, ks: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match too_long:
    case True{}:
      CErr{"template ~ argument key exceeded 32768 bytes"}
    case False{}:
      def_inst_tmap(book_get_tmap(book, tm_k), lhs, tm_k, key, def_n, def_x, T_ret, def_v, def_u, xs, ks, book, store)

def let_step(lhs: LHS, rem_ks: List<&2, List<&2, U32>>, rem_qs: List<&2, A.Quan>, rem_vs: List<&2, E.Val>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, f: C.CTerm, env: C.IntTrie<E.Val>, qt: A.Quan, ty: E.Val, orig_ctx: C.IntTrie<E.CtxEntry>, cur_ctx: C.IntTrie<E.CtxEntry>, orig_d: U32, cur_j: U32, us: C.IntTrie<A.Quan>, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match rem_ks rem_qs rem_vs:
    case Con{kc, kr} Con{+qc, qr} Con{vc, vr}:
      +lhs2 = lhs
      +qt2 = qt
      +octx2 = orig_ctx
      +od2 = orig_d
      CRun{CSInfer{lhs2, vc, C.quant_dem(qc, qt2), octx2, od2, Nil{}}, Con{CKLetVal{lhs2, kc, qc, kr, qr, vr, all_ks, all_ids, all_qs, all_vs, f, env, qt2, ty, octx2, cur_ctx, od2, cur_j, us}, ks}, book, store}
    case _ _ _:
      +od2 = orig_d
      +store2 = store
      env2 = bind_let_vvars(all_ks, all_ids, all_vs, od2, env)
      f_val = E.higher(store2, f, env2)
      CRun{CSCheck{lhs, f_val, qt, ty, cur_ctx, U32.add(od2, cur_j)}, Con{CKLetBody{od2, all_qs, us}, ks}, book, store2}

# ---- Continuation Return Helpers (each isolated for clean Bend 2 matching) ----

def ret_min_a(res: CRes, lhs: LHS, b: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{a_us}:
      CRun{CSCheck{lhs, b, qt, E.VQnt{}, ctx, d}, Con{CKMinB{a_us}, rest}, book, store}
    case _:
      CErr{"internal checker error: CKMinA"}

def ret_min_b(res: CRes, a_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{b_us}:
      CRun{CSRet{CRInf{E.VQnt{}, E.uses_add(a_us, b_us), 0}}, rest, book, store}
    case _:
      CErr{"internal checker error: CKMinB"}

def ret_all_a_clos(cr: E.ClosRes, lhs: LHS, q: A.Quan, nm: List<&2, U32>, tyA: E.Val, ctx: C.IntTrie<E.CtxEntry>, +d: U32, rest: List<&2, CK>, book: E.EBook) -> CMach:
  match cr:
    case E.ClosErr{msg}:
      CErr{msg}
    case E.ClosOk{b_val, store2}:
      b_ctx = E.ctx_bind(ctx, d, q, nm, tyA)
      CRun{CSCheck{lhs, b_val, A.QNone{}, val_type(), b_ctx, U32.add(d, 1)}, Con{CKAllB{}, rest}, book, store2}

def ret_app_f_wnf(wo: E.WnfOut, lhs: LHS, +x: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, f_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook) -> CMach:
  match wo:
    case E.WnfOut{E.VAll{aq, _, _, tyA, tyB}, store2}:
      CRun{CSCheck{lhs, x, C.quant_dem(aq, qt), tyA, ctx, d}, Con{CKAppX{f_us, tyB, x}, rest}, book, store2}
    case E.WnfOut{_, _}:
      CErr{"application of non-function"}

def ret_app_f_x(has_x: Bool, f_ty: E.Val, f_us: C.IntTrie<A.Quan>, f_x: U32, lhs: LHS, x: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, rest: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match has_x:
    case True{}:
      CRun{CSRet{CRInf{f_ty, f_us, U32.sub(f_x, 1)}}, rest, book, store}
    case False{}:
      ret_app_f_wnf(E.term_wnf(book, store, f_ty), lhs, x, qt, ctx, d, f_us, rest, book)

def ret_app_f(res: CRes, lhs: LHS, x: E.Val, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRInf{f_ty, f_us, +f_x}:
      ret_app_f_x(U32.is_gt(f_x, 0), f_ty, f_us, f_x, lhs, x, qt, ctx, d, rest, book, store)
    case _:
      CErr{"internal checker error: CKAppF"}

def ret_app_x_clos(cr: E.ClosRes, f_us: C.IntTrie<A.Quan>, x_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook) -> CMach:
  match cr:
    case E.ClosErr{msg}:
      CErr{msg}
    case E.ClosOk{ret_ty, store2}:
      CRun{CSRet{CRInf{ret_ty, E.uses_add(f_us, x_us), 0}}, rest, book, store2}

def ret_app_x(res: CRes, f_us: C.IntTrie<A.Quan>, tyB: E.Clos, x: E.Val, rest: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{x_us}:
      ret_app_x_clos(E.apply_all_clos(book, store, tyB, x), f_us, x_us, rest, book)
    case _:
      CErr{"internal checker error: CKAppX"}

def ret_adt_tele(res: CRes, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRTele{us, ret}:
      CRun{CSRet{CRInf{ret, us, 0}}, rest, book, store}
    case _:
      CErr{"internal checker error: CKAdtTele"}

def ret_ann_x(res: CRes, T: E.Val, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{us}:
      CRun{CSRet{CRInf{T, us, 0}}, rest, book, store}
    case _:
      CErr{"internal checker error: CKAnnX"}

def ret_ref_inst_tld(mt: Maybe<&2, E.EvalTLD>, o: List<&2, U32>, lhs: LHS, sp_rem: List<&2, E.Val>, x_cnt: U32, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match mt:
    case Some{E.EDef{_, _, oT, _, _, _, _, _}}:
      infer_ref_self_dispatch(lhs, o, sp_rem, oT, x_cnt, rest, book, store)
    case _:
      CErr{"internal checker error: missing template instance"}

def ret_ref_inst(res: CRes, lhs: LHS, sp_rem: List<&2, E.Val>, x_cnt: U32, rest: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRInst{+o}:
      ret_ref_inst_tld(book_get_tld(book, o), o, lhs, sp_rem, x_cnt, rest, book, store)
    case _:
      CErr{"internal checker error: CKRefInst"}

def ret_lam_body_uc(ucr: UsesCloseRes, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match ucr:
    case UCErr{msg}:
      CErr{msg}
    case UCOk{us2}:
      CRun{CSRet{CRChk{us2}}, rest, book, store}

def ret_lam_body(res: CRes, d: U32, q: A.Quan, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{f_us}:
      ret_lam_body_uc(uses_close(f_us, d, q), rest, book, store)
    case _:
      CErr{"internal checker error: CKLamBody"}

def ret_let_val_kind(lk: A.Quan, lhs: LHS, kc: List<&2, U32>, qc: A.Quan, +v_ty: E.Val, kr: List<&2, List<&2, U32>>, qr: List<&2, A.Quan>, vr: List<&2, E.Val>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, f: C.CTerm, env: C.IntTrie<E.Val>, qt: A.Quan, ty: E.Val, +octx: C.IntTrie<E.CtxEntry>, cctx: C.IntTrie<E.CtxEntry>, +od: U32, +cj: U32, us2: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match lk:
    case A.QMany{}:
      +lhs2 = lhs
      CRun{CSCheck{lhs2, v_ty, A.QNone{}, val_data(), octx, od}, Con{CKLetKind{lhs2, kc, qc, v_ty, kr, qr, vr, all_ks, all_ids, all_qs, all_vs, f, env, qt, ty, octx, cctx, od, cj, us2}, rest}, book, store}
    case _:
      cctx2 = E.ctx_bind(cctx, U32.add(od, cj), qc, kc, v_ty)
      CRun{CSLetStep{lhs, kr, qr, vr, all_ks, all_ids, all_qs, all_vs, f, env, qt, ty, octx, cctx2, od, U32.add(cj, 1), us2}, rest, book, store}

def ret_let_val(res: CRes, +lhs: LHS, kc: List<&2, U32>, +qc: A.Quan, kr: List<&2, List<&2, U32>>, qr: List<&2, A.Quan>, vr: List<&2, E.Val>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, f: C.CTerm, env: C.IntTrie<E.Val>, qt: A.Quan, ty: E.Val, octx: C.IntTrie<E.CtxEntry>, cctx: C.IntTrie<E.CtxEntry>, od: U32, cj: U32, us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRInf{v_ty, v_us, _}:
      ret_let_val_kind(lhs_kind(lhs, qc), lhs, kc, qc, v_ty, kr, qr, vr, all_ks, all_ids, all_qs, all_vs, f, env, qt, ty, octx, cctx, od, cj, E.uses_add(us, v_us), rest, book, store)
    case _:
      CErr{"internal checker error: CKLetVal"}

def ret_let_body_uc(ucr: UsesCloseRes, v_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match ucr:
    case UCErr{msg}:
      CErr{msg}
    case UCOk{fu2}:
      CRun{CSRet{CRChk{E.uses_add(v_us, fu2)}}, rest, book, store}

def ret_let_body(res: CRes, od: U32, all_qs: List<&2, A.Quan>, v_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{f_us}:
      ret_let_body_uc(uses_close_list(f_us, od, all_qs), v_us, rest, book, store)
    case _:
      CErr{"internal checker error: CKLetBody"}

def ret_ctr_tele(res: CRes, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRTele{us, _}:
      CRun{CSRet{CRChk{us}}, rest, book, store}
    case _:
      CErr{"internal checker error: CKCtrTele"}

def ret_mat_h_skip(skip_m: Bool, h_us: C.IntTrie<A.Quan>, lhs: LHS, m: E.Val, qt: A.Quan, m_gol: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match skip_m:
    case True{}:
      CRun{CSRet{CRChk{h_us}}, rest, book, store}
    case False{}:
      CRun{CSCheck{lhs, m, qt, m_gol, ctx, d}, Con{CKMatM{h_us}, rest}, book, store}

def ret_mat_h(res: CRes, lhs: LHS, m: E.Val, qt: A.Quan, m_gol: E.Val, skip_m: Bool, ctx: C.IntTrie<E.CtxEntry>, d: U32, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{h_us}:
      ret_mat_h_skip(skip_m, h_us, lhs, m, qt, m_gol, ctx, d, rest, book, store)
    case _:
      CErr{"internal checker error: CKMatH"}

def ret_mat_m(res: CRes, h_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{m_us}:
      CRun{CSRet{CRChk{E.uses_join(h_us, m_us)}}, rest, book, store}
    case _:
      CErr{"internal checker error: CKMatM"}

def ret_rwt_e_wnf(wo: E.WnfOut, +lhs: LHS, e_orig: E.Val, +p: E.Val, f: E.Val, e_us: C.IntTrie<A.Quan>, qt: A.Quan, ty: E.Val, +ctx: C.IntTrie<E.CtxEntry>, +d: U32, rest: List<&2, CK>, book: E.EBook) -> CMach:
  match wo:
    case E.WnfOut{E.VEql{+ea, eb, +eT}, store2}:
      p_typ : E.Val = E.VAll{A.QLone{}, C.str_to_bytes("_"), 0, eT, E.CRwtOuter{ea, eT}}
      CRun{CSCheck{lhs, p, A.QNone{}, p_typ, ctx, d}, Con{CKRwtP{lhs, e_orig, p, f, ea, eb, e_us, qt, ty, ctx, d}, rest}, book, store2}
    case E.WnfOut{_, _}:
      CErr{"rewrite evidence is not an equality"}

def ret_rwt_e(res: CRes, lhs: LHS, e_orig: E.Val, p: E.Val, f: E.Val, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32, rest: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRInf{e_ty, e_us, _}:
      ret_rwt_e_wnf(E.term_wnf(book, store, e_ty), lhs, e_orig, p, f, e_us, qt, ty, ctx, d, rest, book)
    case _:
      CErr{"internal checker error: CKRwtE"}

def ret_rwt_p_cmp(co: E.CmpOut, lhs: LHS, p: E.Val, f: E.Val, ea: E.Val, e_us: C.IntTrie<A.Quan>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, rest: List<&2, CK>, book: E.EBook) -> CMach:
  match co:
    case E.CmpOut{False{}, _}:
      CErr{"rewrite motive does not match goal"}
    case E.CmpOut{True{}, +store2}:
      a_gol = E.term_apply(store2, E.term_apply(store2, p, ea), E.VRfl{})
      CRun{CSCheck{lhs, f, qt, a_gol, ctx, d}, Con{CKRwtF{e_us}, rest}, book, store2}

def ret_rwt_f(res: CRes, e_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{f_us}:
      CRun{CSRet{CRChk{E.uses_add(e_us, f_us)}}, rest, book, store}
    case _:
      CErr{"internal checker error: CKRwtF"}

def ret_any_cmp(co: E.CmpOut, x_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook) -> CMach:
  match co:
    case E.CmpOut{True{}, store2}:
      CRun{CSRet{CRChk{x_us}}, rest, book, store2}
    case E.CmpOut{False{}, _}:
      CErr{"type mismatch"}

def ret_any(res: CRes, ty: E.Val, d: U32, rest: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRInf{x_ty, x_us, _}:
      ret_any_cmp(E.term_compare(E.MLE{}, book, store, x_ty, ty, d), x_us, rest, book)
    case _:
      CErr{"internal checker error: CKAny"}

def ret_tele_next_clos(cr: E.ClosRes, lhs: LHS, xs_rest: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, us: C.IntTrie<A.Quan>, x_us: C.IntTrie<A.Quan>, rest: List<&2, CK>, book: E.EBook) -> CMach:
  match cr:
    case E.ClosErr{msg}:
      CErr{msg}
    case E.ClosOk{tel2, store2}:
      CRun{CSTele{lhs, tel2, xs_rest, qt, ctx, d, E.uses_add(us, x_us)}, rest, book, store2}

def ret_tele_next(res: CRes, lhs: LHS, tyB: E.Clos, x: E.Val, xs_rest: List<&2, E.Val>, qt: A.Quan, ctx: C.IntTrie<E.CtxEntry>, d: U32, us: C.IntTrie<A.Quan>, rest: List<&2, CK>, +book: E.EBook, store: E.Store) -> CMach:
  match res:
    case CRChk{x_us}:
      ret_tele_next_clos(E.apply_all_clos(book, store, tyB, x), lhs, xs_rest, qt, ctx, d, us, x_us, rest, book)
    case _:
      CErr{"internal checker error: CKTeleNext"}

def ret_def_done_restore(restore: Maybe<&2, C.NameMap<E.EvalTLD>>, book: E.EBook) -> E.EBook:
  match restore:
    case None{}:
      book
    case Some{orig_tlds}:
      book_restore_tlds(book, orig_tlds)

def ret_def_inst_tele(res: CRes, lhs: LHS, tm_k: List<&2, U32>, def_n: U32, def_x: U32, def_v: E.Val, def_u: Bool, +xs: List<&2, E.Val>, rest: List<&2, CK>, +book: E.EBook, +store: E.Store) -> CMach:
  match res:
    case CRTele{_, T_ret}:
      +key = build_tmpl_key_go(book, store, xs, True{}, Nil{})
      def_inst_lookup_key(U32.is_gt(C.len_u32(key), 32768), lhs, tm_k, key, def_n, def_x, T_ret, def_v, def_u, xs, rest, book, store)
    case _:
      CErr{"internal checker error: CKDefInstTele"}

def ret_step(ks: List<&2, CK>, res: CRes, +book: E.EBook, +store: E.Store) -> CMach:
  match ks:
    case Nil{}:
      CDone{res, book, store}
    case Con{k, rest}:
      match k:
        case CKTyp{}:
          CRun{CSRet{CRInf{val_type(), E.uses_nil(), 0}}, rest, book, store}
        case CKMinA{lhs, b, qt, ctx, d}:
          ret_min_a(res, lhs, b, qt, ctx, d, rest, book, store)
        case CKMinB{a_us}:
          ret_min_b(res, a_us, rest, book, store)
        case CKAllA{lhs, tyB, q, +nm, tyA, ctx, +d}:
          ret_all_a_clos(E.apply_all_clos(book, store, tyB, E.VVar{nm, d}), lhs, q, nm, tyA, ctx, d, rest, book)
        case CKAllB{}:
          CRun{CSRet{CRInf{val_type(), E.uses_nil(), 0}}, rest, book, store}
        case CKAppF{lhs, x, qt, ctx, d}:
          ret_app_f(res, lhs, x, qt, ctx, d, rest, book, store)
        case CKAppX{f_us, tyB, x}:
          ret_app_x(res, f_us, tyB, x, rest, book, store)
        case CKAdtTele{}:
          ret_adt_tele(res, rest, book, store)
        case CKEqlT{+lhs, a, b, +T, +ctx, +d}:
          CRun{CSCheck{lhs, a, A.QNone{}, T, ctx, d}, Con{CKEqlA{lhs, b, T, ctx, d}, rest}, book, store}
        case CKEqlA{lhs, b, T, ctx, d}:
          CRun{CSCheck{lhs, b, A.QNone{}, T, ctx, d}, Con{CKEqlB{}, rest}, book, store}
        case CKEqlB{}:
          CRun{CSRet{CRInf{val_data(), E.uses_nil(), 0}}, rest, book, store}
        case CKAnnT{lhs, x, qt, +T, ctx, d}:
          CRun{CSCheck{lhs, x, qt, T, ctx, d}, Con{CKAnnX{T}, rest}, book, store}
        case CKAnnX{T}:
          ret_ann_x(res, T, rest, book, store)
        case CKRefInst{lhs, sp_rem, x_cnt}:
          ret_ref_inst(res, lhs, sp_rem, x_cnt, rest, book, store)
        case CKLamKind{f_lhs, f_clos, nm, q, t_A, t_B, qt, ctx, d}:
          check_lam_body(f_lhs, f_clos, nm, q, t_A, t_B, qt, ctx, d, rest, book, store)
        case CKLamBody{d, q}:
          ret_lam_body(res, d, q, rest, book, store)
        case CKLetVal{lhs, kc, qc, kr, qr, vr, all_ks, all_ids, all_qs, all_vs, f, env, qt, ty, octx, cctx, od, cj, us}:
          ret_let_val(res, lhs, kc, qc, kr, qr, vr, all_ks, all_ids, all_qs, all_vs, f, env, qt, ty, octx, cctx, od, cj, us, rest, book, store)
        case CKLetKind{lhs, kc, qc, v_ty, kr, qr, vr, all_ks, all_ids, all_qs, all_vs, f, env, qt, ty, octx, cctx, +od, +cj, us}:
          cctx2 = E.ctx_bind(cctx, U32.add(od, cj), qc, kc, v_ty)
          CRun{CSLetStep{lhs, kr, qr, vr, all_ks, all_ids, all_qs, all_vs, f, env, qt, ty, octx, cctx2, od, U32.add(cj, 1), us}, rest, book, store}
        case CKLetBody{od, all_qs, v_us}:
          ret_let_body(res, od, all_qs, v_us, rest, book, store)
        case CKCtrTele{}:
          ret_ctr_tele(res, rest, book, store)
        case CKMatH{lhs, m, qt, m_gol, skip_m, ctx, d}:
          ret_mat_h(res, lhs, m, qt, m_gol, skip_m, ctx, d, rest, book, store)
        case CKMatM{h_us}:
          ret_mat_m(res, h_us, rest, book, store)
        case CKRwtE{lhs, e_orig, p, f, qt, ty, ctx, d}:
          ret_rwt_e(res, lhs, e_orig, p, f, qt, ty, ctx, d, rest, book, store)
        case CKRwtP{lhs, e_orig, +p, f, ea, eb, e_us, qt, ty, ctx, +d}:
          b_gol = E.term_apply(store, E.term_apply(store, p, eb), e_orig)
          ret_rwt_p_cmp(E.term_compare(E.MLE{}, book, store, b_gol, ty, d), lhs, p, f, ea, e_us, qt, ctx, d, rest, book)
        case CKRwtF{e_us}:
          ret_rwt_f(res, e_us, rest, book, store)
        case CKAny{ty, d}:
          ret_any(res, ty, d, rest, book, store)
        case CKTeleNext{lhs, tyB, x, xs_rest, qt, ctx, d, us}:
          ret_tele_next(res, lhs, tyB, x, xs_rest, qt, ctx, d, us, rest, book, store)
        case CKDefDone{restore}:
          CRun{CSRet{CRDef{}}, rest, ret_def_done_restore(restore, book), store}
        case CKDefInstTele{lhs, tm_k, def_n, def_x, def_v, def_u, xs}:
          ret_def_inst_tele(res, lhs, tm_k, def_n, def_x, def_v, def_u, xs, rest, book, store)
        case CKDefInstDone{+o, inst_n, inst_T, inst_v, inst_u}:
          book2 = book_set_tld(book, o, E.EDef{inst_n, 0, inst_T, Some{inst_v}, False{}, inst_u, False{}, False{}})
          CRun{CSRet{CRInst{o}}, rest, book2, store}

def c_step(st: CState, ks: List<&2, CK>, book: E.EBook, store: E.Store) -> CMach:
  match st:
    case CSInfer{lhs, tm, qt, ctx, d, sp}:
      infer_step(lhs, tm, qt, ctx, d, sp, ks, book, store)
    case CSCheck{lhs, tm, qt, ty, ctx, d}:
      check_step(lhs, tm, qt, ty, ctx, d, ks, book, store)
    case CSTele{lhs, tel, xs, qt, ctx, d, us}:
      tele_step(lhs, tel, xs, qt, ctx, d, us, ks, book, store)
    case CSDefCheck{k, dn, dx, dT, dv, du, z}:
      def_check_step(k, dn, dx, dT, dv, du, z, ks, book, store)
    case CSDefInst{lhs, tm_k, dn, dx, dT, dv, du, sp, d}:
      def_inst_step(lhs, tm_k, dn, dx, dT, dv, du, sp, d, ks, book, store)
    case CSLetStep{lhs, rks, rqs, rvs, aks, aids, aqs, avs, f, env, qt, ty, octx, cctx, od, cj, us}:
      let_step(lhs, rks, rqs, rvs, aks, aids, aqs, avs, f, env, qt, ty, octx, cctx, od, cj, us, ks, book, store)
    case CSRet{res}:
      ret_step(ks, res, book, store)

type ChkRunRes is Data:
  CROk{book: E.EBook, store: E.Store}
  CRErr{msg: String}

def c_loop(fuel: Nat, m: CMach) -> ChkRunRes:
  match fuel:
    case 0n:
      CRErr{"typechecker out of fuel"}
    case 1n+f:
      match m:
        case CDone{_, book, store}:
          CROk{book, store}
        case CErr{msg}:
          CRErr{msg}
        case CRun{st, ks, book, store}:
          c_loop(f, c_step(st, ks, book, store))

def run_check(book: E.EBook, store: E.Store, lhs: LHS, tm: E.Val, qt: A.Quan, ty: E.Val, ctx: C.IntTrie<E.CtxEntry>, d: U32) -> ChkRunRes:
  c_loop(50000000n, CRun{CSCheck{lhs, tm, qt, ty, ctx, d}, Nil{}, book, store})

def run_def_check(book: E.EBook, store: E.Store, k: List<&2, U32>, dn: U32, dx: U32, dT: E.Val, dv: E.Val, du: Bool) -> ChkRunRes:
  c_loop(50000000n, CRun{CSDefCheck{k, dn, dx, dT, dv, du, 0}, Nil{}, book, store})

# ---- CBook -> EBook Conversion ----

def convert_ctrs_go(cs: List<&2, C.CCtrInfo>, acc: List<&2, E.EvalCtr>) -> List<&2, E.EvalCtr>:
  match cs:
    case Nil{}:
      E.rev_ectrs(acc, Nil{})
    case Con{C.CCtrInfo{ck, cn, cT, cf}, rest}:
      convert_ctrs_go(rest, Con{E.EvalCtr{ck, cn, E.higher_closed(cT), cf}, acc})

def convert_opt_val(mv: Maybe<&2, C.CTerm>) -> Maybe<&2, E.Val>:
  match mv:
    case None{}:
      None{}
    case Some{v}:
      Some{E.higher_closed(v)}

def has_foreign_flag(mf: Maybe<&2, List<&2, List<&2, U32>>>) -> Bool:
  match mf:
    case None{}:
      False{}
    case Some{_}:
      True{}

def convert_tld(tld: C.CTLD) -> E.EvalTLD:
  match tld:
    case C.CADTDecl{n, g, T, ctrs, is_b}:
      E.EADT{n, g, E.higher_closed(T), convert_ctrs_go(ctrs, Nil{}), is_b}
    case C.CDefDecl{n, x, T, mv, is_b, is_u, mf, _, is_l}:
      E.EDef{n, x, E.higher_closed(T), convert_opt_val(mv), is_b, is_u, has_foreign_flag(mf), is_l}

def strip_def_body(et: E.EvalTLD) -> E.EvalTLD:
  match et:
    case E.EADT{n, g, T, cs, b}:
      E.EADT{n, g, T, cs, b}
    case E.EDef{n, x, T, _, b, u, f, l}:
      E.EDef{n, x, T, None{}, b, u, f, l}

def build_last_map_go(ks: List<&2, List<&2, U32>>, +idx: U32, acc: C.NameMap<U32>) -> C.NameMap<U32>:
  match ks:
    case Nil{}:
      acc
    case Con{k, rest}:
      build_last_map_go(rest, U32.add(idx, 1), C.nm_set(U32, acc, k, idx))

type InitBooks is Data:
  InitBooks{orig: C.NameMap<E.EvalTLD>, work: C.NameMap<E.EvalTLD>}

def init_etlds_one(mt: Maybe<&2, C.CTLD>, +k: List<&2, U32>, orig: C.NameMap<E.EvalTLD>, work: C.NameMap<E.EvalTLD>) -> InitBooks:
  match mt:
    case None{}:
      InitBooks{orig, work}
    case Some{ctld}:
      +et = convert_tld(ctld)
      InitBooks{C.nm_set(E.EvalTLD, orig, k, et), C.nm_set(E.EvalTLD, work, k, strip_def_body(et))}

def init_etlds_if(has: Bool, +k: List<&2, U32>, ctlds: C.NameMap<C.CTLD>, orig: C.NameMap<E.EvalTLD>, work: C.NameMap<E.EvalTLD>) -> InitBooks:
  match has:
    case True{}:
      InitBooks{orig, work}
    case False{}:
      init_etlds_one(C.nm_get(C.CTLD, ctlds, k), k, orig, work)

def init_etlds_go(ks: List<&2, List<&2, U32>>, +ctlds: C.NameMap<C.CTLD>, ib: InitBooks) -> InitBooks:
  match ks:
    case Nil{}:
      ib
    case Con{+k, rest}:
      match ib:
        case InitBooks{+orig, work}:
          init_etlds_go(rest, ctlds, init_etlds_if(C.nm_has(E.EvalTLD, orig, k), k, ctlds, orig, work))

# ---- ?TODO Counter & book_promises Check ----

def inc_if_todo(is_t: Bool, acc: U32) -> U32:
  match is_t:
    case True{}:
      U32.add(acc, 1)
    case False{}:
      acc

def count_todo_loop(fuel: Nat, stk: List<&2, C.CTerm>, acc: U32) -> U32:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      match stk:
        case Nil{}:
          acc
        case Con{t, rest}:
          match t:
            case C.CHol{hk}:
              count_todo_loop(f, rest, inc_if_todo(E.bytes_eq_str(hk, "TODO"), acc))
            case C.CSub{_, _, body}:
              count_todo_loop(f, Con{body, rest}, acc)
            case C.CLet{_, _, _, vs, body}:
              count_todo_loop(f, C.app_cterms(vs, Con{body, rest}), acc)
            case C.CTyp{g}:
              count_todo_loop(f, Con{g, rest}, acc)
            case C.CMin{a, b}:
              count_todo_loop(f, Con{a, Con{b, rest}}, acc)
            case C.CAll{_, _, _, a, b}:
              count_todo_loop(f, Con{a, Con{b, rest}}, acc)
            case C.CLam{_, _, _, body}:
              count_todo_loop(f, Con{body, rest}, acc)
            case C.CApp{fn, x}:
              count_todo_loop(f, Con{fn, Con{x, rest}}, acc)
            case C.CADT{_, xs, _}:
              count_todo_loop(f, C.app_cterms(xs, rest), acc)
            case C.CCtr{_, xs}:
              count_todo_loop(f, C.app_cterms(xs, rest), acc)
            case C.CMat{_, h, m}:
              count_todo_loop(f, Con{h, Con{m, rest}}, acc)
            case C.CEql{a, b, T}:
              count_todo_loop(f, Con{a, Con{b, Con{T, rest}}}, acc)
            case C.CRwt{e, p, body}:
              count_todo_loop(f, Con{e, Con{p, Con{body, rest}}}, acc)
            case C.CAnn{x, T}:
              count_todo_loop(f, Con{x, Con{T, rest}}, acc)
            case _:
              count_todo_loop(f, rest, acc)

def collect_ctr_terms(cs: List<&2, C.CCtrInfo>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match cs:
    case Nil{}:
      acc
    case Con{C.CCtrInfo{_, _, cT, _}, rest}:
      collect_ctr_terms(rest, Con{cT, acc})

def collect_tld_terms(tld: C.CTLD, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match tld:
    case C.CADTDecl{_, _, T, cs, _}:
      collect_ctr_terms(cs, Con{T, acc})
    case C.CDefDecl{_, _, T, mv, _, _, _, _, _}:
      match mv:
        case None{}:
          Con{T, acc}
        case Some{v}:
          Con{T, Con{v, acc}}

def count_tld_todos_m(mt: Maybe<&2, C.CTLD>, acc: U32) -> U32:
  match mt:
    case None{}:
      acc
    case Some{tld}:
      count_todo_loop(20000000n, collect_tld_terms(tld, Nil{}), acc)

type TodoAcc is Data:
  TodoAcc{seen: C.NameMap<U32>, acc: U32}

def count_todo_one(seen_it: Bool, +k: List<&2, U32>, ctlds: C.NameMap<C.CTLD>, seen: C.NameMap<U32>, acc: U32) -> TodoAcc:
  match seen_it:
    case True{}:
      TodoAcc{seen, acc}
    case False{}:
      TodoAcc{C.nm_set(U32, seen, k, 1), count_tld_todos_m(C.nm_get(C.CTLD, ctlds, k), acc)}

def count_book_todos_go(ks: List<&2, List<&2, U32>>, +ctlds: C.NameMap<C.CTLD>, ta: TodoAcc) -> U32:
  match ks:
    case Nil{}:
      match ta:
        case TodoAcc{_, acc}:
          acc
    case Con{+k, rest}:
      match ta:
        case TodoAcc{+seen, acc}:
          count_book_todos_go(rest, ctlds, count_todo_one(C.nm_has(U32, seen, k), k, ctlds, seen, acc))

def collect_term_refs_loop(fuel: Nat, stk: List<&2, C.CTerm>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      match stk:
        case Nil{}:
          acc
        case Con{t, rest}:
          match t:
            case C.CRef{k, _}:
              collect_term_refs_loop(f, rest, Con{k, acc})
            case C.CADT{k, xs, _}:
              collect_term_refs_loop(f, C.app_cterms(xs, rest), Con{k, acc})
            case C.CSub{_, _, body}:
              collect_term_refs_loop(f, Con{body, rest}, acc)
            case C.CLet{_, _, _, vs, body}:
              collect_term_refs_loop(f, C.app_cterms(vs, Con{body, rest}), acc)
            case C.CTyp{g}:
              collect_term_refs_loop(f, Con{g, rest}, acc)
            case C.CMin{a, b}:
              collect_term_refs_loop(f, Con{a, Con{b, rest}}, acc)
            case C.CAll{_, _, _, a, b}:
              collect_term_refs_loop(f, Con{a, Con{b, rest}}, acc)
            case C.CLam{_, _, _, body}:
              collect_term_refs_loop(f, Con{body, rest}, acc)
            case C.CApp{fn, x}:
              collect_term_refs_loop(f, Con{fn, Con{x, rest}}, acc)
            case C.CCtr{_, xs}:
              collect_term_refs_loop(f, C.app_cterms(xs, rest), acc)
            case C.CMat{_, h, m}:
              collect_term_refs_loop(f, Con{h, Con{m, rest}}, acc)
            case C.CEql{a, b, T}:
              collect_term_refs_loop(f, Con{a, Con{b, Con{T, rest}}}, acc)
            case C.CRwt{e, p, body}:
              collect_term_refs_loop(f, Con{e, Con{p, Con{body, rest}}}, acc)
            case C.CAnn{x, T}:
              collect_term_refs_loop(f, Con{x, Con{T, rest}}, acc)
            case _:
              collect_term_refs_loop(f, rest, acc)

type PromiseInit is Data:
  PromiseInit{seen: C.NameMap<U32>, bad: C.NameMap<U32>, has_bad: Bool, own: List<&2, List<&2, U32>>}

def tld_is_promise(tld: C.CTLD) -> Bool:
  match tld:
    case C.CADTDecl{_, _, _, _, _}:
      False{}
    case C.CDefDecl{_, _, _, _, is_b, is_u, mf, _, _}:
      Bool.or(is_u, Bool.and(has_foreign_flag(mf), Bool.not(is_b)))

def tld_is_base(tld: C.CTLD) -> Bool:
  match tld:
    case C.CADTDecl{_, _, _, _, is_b}:
      is_b
    case C.CDefDecl{_, _, _, _, is_b, _, _, _, _}:
      is_b

def promise_add_own(is_b: Bool, k: List<&2, U32>, own: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match is_b:
    case True{}:
      own
    case False{}:
      Con{k, own}

def promise_add_bad(is_p: Bool, k: List<&2, U32>, seen: C.NameMap<U32>, bad: C.NameMap<U32>, has_bad: Bool, own: List<&2, List<&2, U32>>) -> PromiseInit:
  match is_p:
    case True{}:
      PromiseInit{seen, C.nm_set(U32, bad, k, 1), True{}, own}
    case False{}:
      PromiseInit{seen, bad, has_bad, own}

def promise_init_tld(mt: Maybe<&2, C.CTLD>, +k: List<&2, U32>, seen: C.NameMap<U32>, bad: C.NameMap<U32>, has_bad: Bool, own: List<&2, List<&2, U32>>) -> PromiseInit:
  match mt:
    case None{}:
      PromiseInit{seen, bad, has_bad, own}
    case Some{+tld}:
      own2 = promise_add_own(tld_is_base(tld), k, own)
      promise_add_bad(tld_is_promise(tld), k, seen, bad, has_bad, own2)

def promise_init_one(seen_it: Bool, +k: List<&2, U32>, ctlds: C.NameMap<C.CTLD>, seen: C.NameMap<U32>, bad: C.NameMap<U32>, has_bad: Bool, own: List<&2, List<&2, U32>>) -> PromiseInit:
  match seen_it:
    case True{}:
      PromiseInit{seen, bad, has_bad, own}
    case False{}:
      promise_init_tld(C.nm_get(C.CTLD, ctlds, k), k, C.nm_set(U32, seen, k, 1), bad, has_bad, own)

def promise_init_go(ks: List<&2, List<&2, U32>>, +ctlds: C.NameMap<C.CTLD>, pi: PromiseInit) -> PromiseInit:
  match ks:
    case Nil{}:
      pi
    case Con{+k, rest}:
      match pi:
        case PromiseInit{+seen, bad, has_bad, own}:
          promise_init_go(rest, ctlds, promise_init_one(C.nm_has(U32, seen, k), k, ctlds, seen, bad, has_bad, own))

type PromiseDfsSt is Data:
  PDCont{seen: C.NameMap<U32>, work: List<&2, List<&2, U32>>}
  PDDone{found: Bool}

def collect_refs_m(mt: Maybe<&2, C.CTLD>, rest: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match mt:
    case None{}:
      rest
    case Some{tld}:
      collect_term_refs_loop(20000000n, collect_tld_terms(tld, Nil{}), rest)

def promise_dfs_seen(seen_it: Bool, +k: List<&2, U32>, ctlds: C.NameMap<C.CTLD>, seen: C.NameMap<U32>, rest: List<&2, List<&2, U32>>) -> PromiseDfsSt:
  match seen_it:
    case True{}:
      PDCont{seen, rest}
    case False{}:
      PDCont{C.nm_set(U32, seen, k, 1), collect_refs_m(C.nm_get(C.CTLD, ctlds, k), rest)}

def promise_dfs_bad(is_bad: Bool, +k: List<&2, U32>, ctlds: C.NameMap<C.CTLD>, +seen: C.NameMap<U32>, rest: List<&2, List<&2, U32>>) -> PromiseDfsSt:
  match is_bad:
    case True{}:
      PDDone{True{}}
    case False{}:
      promise_dfs_seen(C.nm_has(U32, seen, k), k, ctlds, seen, rest)

def promise_dfs_loop(fuel: Nat, +ctlds: C.NameMap<C.CTLD>, +bad: C.NameMap<U32>, st: PromiseDfsSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+f:
      match st:
        case PDDone{found}:
          found
        case PDCont{seen, work}:
          match work:
            case Nil{}:
              False{}
            case Con{+k, rest}:
              promise_dfs_loop(f, ctlds, bad, promise_dfs_bad(C.nm_has(U32, bad, k), k, ctlds, seen, rest))

def promise_run_dfs(pi: PromiseInit, ctlds: C.NameMap<C.CTLD>) -> Bool:
  match pi:
    case PromiseInit{_, bad, False{}, _}:
      False{}
    case PromiseInit{_, bad, True{}, own}:
      promise_dfs_loop(10000000n, ctlds, bad, PDCont{C.nm_emp(U32), own})

def has_unsafe_or_foreign_promise(fwd_order: List<&2, List<&2, U32>>, +ctlds: C.NameMap<C.CTLD>) -> Bool:
  promise_run_dfs(promise_init_go(fwd_order, ctlds, PromiseInit{C.nm_emp(U32), C.nm_emp(U32), False{}, Nil{}}), ctlds)

# ---- Book Validation (exact mirror of bend2/bend.ts lines 3952-4021) ----

type CheckRes is Data:
  CheckOk{}
  CheckErr{msg: String}

type TipCheckSt is Data:
  TCCont{xs: List<&2, E.Val>, d: U32, st: E.Store}
  TCDone{ok: Bool, st: E.Store}

def check_tip_var_ok(v: E.Val, d: U32) -> Bool:
  match v:
    case E.VVar{_, vi}:
      U32.is_eq(vi, d)
    case _:
      False{}

def tip_var_next(ok: Bool, rest: List<&2, E.Val>, d: U32, store2: E.Store) -> TipCheckSt:
  match ok:
    case True{}:
      TCCont{rest, U32.add(d, 1), store2}
    case False{}:
      TCDone{False{}, store2}

def tip_var_wnf(wo: E.WnfOut, rest: List<&2, E.Val>, +d: U32) -> TipCheckSt:
  match wo:
    case E.WnfOut{vx, store2}:
      tip_var_next(check_tip_var_ok(vx, d), rest, d, store2)

def check_tip_vars_loop(fuel: Nat, +book: E.EBook, st: TipCheckSt) -> E.CmpOut:
  match fuel:
    case 0n:
      E.CmpOut{False{}, E.store_nil()}
    case 1n+f:
      match st:
        case TCDone{ok, store}:
          E.CmpOut{ok, store}
        case TCCont{xs, d, store}:
          match xs:
            case Nil{}:
              E.CmpOut{True{}, store}
            case Con{x, rest}:
              check_tip_vars_loop(f, book, tip_var_wnf(E.term_wnf(book, store, x), rest, d))

type CtrTeleSt is Data:
  CTRCont{d: U32, total: U32, tel: E.Val, ctx: C.IntTrie<E.CtxEntry>, book: E.EBook, st: E.Store}
  CTRDone{res: ChkRunRes}

def ctr_goal_pick(is_field: Bool, q: A.Quan, kind: E.Val) -> E.Val:
  match is_field q:
    case True{} A.QLone{}:
      kind
    case _ q2:
      E.VTyp{E.VQua{q2}}

def check_ctr_tip_vars(co: E.CmpOut, book2: E.EBook) -> ChkRunRes:
  match co:
    case E.CmpOut{True{}, store3}:
      CROk{book2, store3}
    case E.CmpOut{False{}, _}:
      CRErr{"constructor return type parameters must match declared parameters in order"}

def check_ctr_tip_head(ok: Bool, txs: List<&2, E.Val>, +book2: E.EBook, store2: E.Store) -> ChkRunRes:
  match ok:
    case False{}:
      CRErr{"constructor return type must be its own datatype applied to its parameters"}
    case True{}:
      check_ctr_tip_vars(check_tip_vars_loop(100000n, book2, TCCont{txs, 0, store2}), book2)

def check_ctr_tip_wnf(wo: E.WnfOut, adt_k: List<&2, U32>, adt_n: U32, book2: E.EBook) -> ChkRunRes:
  match wo:
    case E.WnfOut{E.VADT{tk, +txs, Nil{}}, store2}:
      check_ctr_tip_head(Bool.and(C.u32_list_eq(tk, adt_k), U32.is_eq(E.len_vals(txs), adt_n)), txs, book2, store2)
    case E.WnfOut{_, _}:
      CRErr{"constructor return type must be its own datatype"}

def check_ctr_tip(+book: E.EBook, st: E.Store, tel: E.Val, adt_k: List<&2, U32>, adt_n: U32) -> ChkRunRes:
  check_ctr_tip_wnf(E.term_wnf(book, st, tel), adt_k, adt_n, book)

def ctr_tele_after_clos(cr: E.ClosRes, +d: U32, total: U32, ctx: C.IntTrie<E.CtxEntry>, tq: A.Quan, tk: List<&2, U32>, tA: E.Val, book2: E.EBook) -> CtrTeleSt:
  match cr:
    case E.ClosErr{msg}:
      CTRDone{CRErr{msg}}
    case E.ClosOk{tel2, store4}:
      ctx3 = E.ctx_bind(ctx, d, tq, tk, tA)
      CTRCont{U32.add(d, 1), total, tel2, ctx3, book2, store4}

def ctr_tele_after_chk(crr: ChkRunRes, +d: U32, total: U32, ctx: C.IntTrie<E.CtxEntry>, tq: A.Quan, +tk: List<&2, U32>, tA: E.Val, tB: E.Clos) -> CtrTeleSt:
  match crr:
    case CRErr{msg}:
      CTRDone{CRErr{msg}}
    case CROk{+book2, store3}:
      ctr_tele_after_clos(E.apply_all_clos(book2, store3, tB, E.VVar{tk, d}), d, total, ctx, tq, tk, tA, book2)

def ctr_tele_after_head(th: E.TeleHeadRes, +d: U32, total: U32, +ctx: C.IntTrie<E.CtxEntry>, book: E.EBook, adt_n: U32, +ctr_k: List<&2, U32>, kind: E.Val) -> CtrTeleSt:
  match th:
    case E.THErr{msg}:
      CTRDone{CRErr{msg}}
    case E.THOk{+tq, tk, _, +tA, tB, store2}:
      goal = ctr_goal_pick(U32.is_ge(d, adt_n), tq, kind)
      lhs : LHS = LHS{E.VRef{ctr_k, False{}}, 0, ctr_k, Nil{}, False{}, 0}
      ctr_tele_after_chk(run_check(book, store2, lhs, tA, A.QNone{}, goal, ctx, d), d, total, ctx, tq, tk, tA, tB)

def check_ctr_tele_step(done: Bool, d: U32, total: U32, tel: E.Val, ctx: C.IntTrie<E.CtxEntry>, +book: E.EBook, st: E.Store, adt_k: List<&2, U32>, adt_n: U32, ctr_k: List<&2, U32>, kind: E.Val) -> CtrTeleSt:
  match done:
    case True{}:
      CTRDone{check_ctr_tip(book, st, tel, adt_k, adt_n)}
    case False{}:
      ctr_tele_after_head(E.tele_head(book, st, tel), d, total, ctx, book, adt_n, ctr_k, kind)

def check_ctr_tele_loop(fuel: Nat, st: CtrTeleSt, +adt_k: List<&2, U32>, +adt_n: U32, +ctr_k: List<&2, U32>, +kind: E.Val) -> ChkRunRes:
  match fuel:
    case 0n:
      CRErr{"constructor check out of fuel"}
    case 1n+f:
      match st:
        case CTRDone{res}:
          res
        case CTRCont{+d, +total, tel, ctx, book, store}:
          check_ctr_tele_loop(f, check_ctr_tele_step(U32.is_ge(d, total), d, total, tel, ctx, book, store, adt_k, adt_n, ctr_k, kind), adt_k, adt_n, ctr_k, kind)

type AdtCtrsSt is Data:
  ACCont{cs: List<&2, E.EvalCtr>, book: E.EBook, st: E.Store}
  ACDone{res: ChkRunRes}

def adt_ctrs_after(crr: ChkRunRes, rest: List<&2, E.EvalCtr>) -> AdtCtrsSt:
  match crr:
    case CRErr{msg}:
      ACDone{CRErr{msg}}
    case CROk{book2, st2}:
      ACCont{rest, book2, st2}

def check_adt_ctrs_loop(fuel: Nat, st: AdtCtrsSt, +adt_k: List<&2, U32>, +adt_n: U32, +kind: E.Val) -> ChkRunRes:
  match fuel:
    case 0n:
      CRErr{"adt constructors check out of fuel"}
    case 1n+f:
      match st:
        case ACDone{res}:
          res
        case ACCont{cs, book, store}:
          match cs:
            case Nil{}:
              CROk{book, store}
            case Con{E.EvalCtr{ck, cn, cT, _}, rest}:
              check_adt_ctrs_loop(f, adt_ctrs_after(check_ctr_tele_loop(100000n, CTRCont{0, U32.add(adt_n, cn), cT, E.ctx_nil(), book, store}, adt_k, adt_n, ck, kind), rest), adt_k, adt_n, kind)

type ForeignIOSt is Data:
  FIOCont{tel: E.Val, d: U32, st: E.Store}
  FIODone{ok: Bool}

def foreign_io_tld_is_base(mt: Maybe<&2, E.EvalTLD>) -> Bool:
  match mt:
    case Some{E.EDef{_, _, _, _, True{}, _, _, _}}:
      True{}
    case _:
      False{}

def foreign_io_check_name(is_io: Bool, book: E.EBook) -> Bool:
  match is_io:
    case False{}:
      False{}
    case True{}:
      foreign_io_tld_is_base(book_get_tld(book, C.str_to_bytes("IO")))

def foreign_io_unapp(uo: E.UnappOut, book: E.EBook) -> Bool:
  match uo:
    case E.UnappOut{E.VRef{hk, _}, _}:
      foreign_io_check_name(E.bytes_eq_str(hk, "IO"), book)
    case _:
      False{}

def foreign_io_after_clos(cr: E.ClosRes, d: U32) -> ForeignIOSt:
  match cr:
    case E.ClosErr{_}:
      FIODone{False{}}
    case E.ClosOk{tel2, st3}:
      FIOCont{tel2, U32.add(d, 1), st3}

def foreign_io_stripped(v: E.Val, book: E.EBook, st: E.Store, +d: U32) -> ForeignIOSt:
  match v:
    case E.VAll{_, tk, _, _, tB}:
      foreign_io_after_clos(E.apply_all_clos(book, st, tB, E.VVar{tk, d}), d)
    case other:
      o2 : E.Val = other
      FIODone{foreign_io_unapp(E.term_unapply(o2), book)}

def check_foreign_io_loop(fuel: Nat, +book: E.EBook, st: ForeignIOSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+f:
      match st:
        case FIODone{ok}:
          ok
        case FIOCont{tel, d, +store}:
          check_foreign_io_loop(f, book, foreign_io_stripped(E.term_strip(store, tel), book, store, d))

type ValidLoopOut is Data:
  VLOk{hols: U32}
  VLErr{msg: String}

def valid_def_after_check(crr: ChkRunRes, k: List<&2, U32>, full_tld: E.EvalTLD) -> ChkRunRes:
  match crr:
    case CRErr{msg}:
      CRErr{msg}
    case CROk{book2, st2}:
      CROk{book_set_tld(book2, k, full_tld), st2}

def valid_def_fin(fin: Bool, +k: List<&2, U32>, dn: U32, dx: U32, dT: E.Val, mv: Maybe<&2, E.Val>, du: Bool, full_tld: E.EvalTLD, book: E.EBook, st: E.Store) -> ChkRunRes:
  match fin mv:
    case False{} _:
      CROk{book, st}
    case True{} None{}:
      CROk{book_set_tld(book, k, full_tld), st}
    case True{} Some{vbody}:
      valid_def_after_check(run_def_check(book, st, k, dn, dx, dT, vbody, du), k, full_tld)

def valid_def_foreign_res(ok: Bool, fin: Bool, k: List<&2, U32>, dn: U32, dx: U32, dT: E.Val, mv: Maybe<&2, E.Val>, du: Bool, full_tld: E.EvalTLD, book: E.EBook, st: E.Store) -> ChkRunRes:
  match ok:
    case False{}:
      CRErr{"foreign definition must return base IO(...) directly"}
    case True{}:
      valid_def_fin(fin, k, dn, dx, dT, mv, du, full_tld, book, st)

def valid_def_foreign(has_for: Bool, fin: Bool, k: List<&2, U32>, dn: U32, dx: U32, +dT: E.Val, mv: Maybe<&2, E.Val>, du: Bool, full_tld: E.EvalTLD, +book: E.EBook, +st: E.Store) -> ChkRunRes:
  match has_for:
    case False{}:
      valid_def_fin(fin, k, dn, dx, dT, mv, du, full_tld, book, st)
    case True{}:
      valid_def_foreign_res(check_foreign_io_loop(100000n, book, FIOCont{dT, 0, st}), fin, k, dn, dx, dT, mv, du, full_tld, book, st)

def valid_adt_kind(uo: E.UnbindOut, k: List<&2, U32>, n: U32, ctrs: List<&2, E.EvalCtr>, book2: E.EBook) -> ChkRunRes:
  match uo:
    case E.UnbindErr{msg}:
      CRErr{msg}
    case E.UnbindOk{_, kind, st3}:
      match kind:
        case E.VTyp{g}:
          check_adt_ctrs_loop(100000n, ACCont{ctrs, book2, st3}, k, n, E.VTyp{g})
        case _:
          CRErr{"datatype declaration must return a kind"}

def valid_adt_after_T(crr: ChkRunRes, k: List<&2, U32>, n: U32, T: E.Val, ctrs: List<&2, E.EvalCtr>) -> ChkRunRes:
  match crr:
    case CRErr{msg}:
      CRErr{msg}
    case CROk{+book2, st2}:
      valid_adt_kind(E.tele_unbind(book2, st2, T), k, n, ctrs, book2)

def valid_def_after_T(crr: ChkRunRes, df: Bool, fin: Bool, k: List<&2, U32>, dn: U32, dx: U32, dT: E.Val, mv: Maybe<&2, E.Val>, du: Bool, full_tld: E.EvalTLD) -> ChkRunRes:
  match crr:
    case CRErr{msg}:
      CRErr{msg}
    case CROk{book2, st2}:
      valid_def_foreign(df, fin, k, dn, dx, dT, mv, du, full_tld, book2, st2)

def valid_event_one(mtld: Maybe<&2, E.EvalTLD>, +k: List<&2, U32>, fin: Bool, book: E.EBook, st: E.Store) -> ChkRunRes:
  match mtld:
    case None{}:
      CROk{book, st}
    case Some{E.EADT{n, _, +T, ctrs, _}}:
      lhs : LHS = LHS{E.VRef{k, False{}}, 0, k, Nil{}, False{}, 0}
      valid_adt_after_T(run_check(book, st, lhs, T, A.QNone{}, val_type(), E.ctx_nil(), 0), k, n, T, ctrs)
    case Some{E.EDef{+dn, +dx, +dT, +mv, db, +du, +df, dl}}:
      full_tld : E.EvalTLD = E.EDef{dn, dx, dT, mv, db, du, df, dl}
      lhs : LHS = LHS{E.VRef{k, False{}}, 0, k, Nil{}, du, 0}
      valid_def_after_T(run_check(book, st, lhs, dT, A.QNone{}, val_type(), E.ctx_nil(), 0), df, fin, k, dn, dx, dT, mv, du, full_tld)

def event_adds_hole(mtld: Maybe<&2, E.EvalTLD>, fin: Bool) -> Bool:
  match mtld fin:
    case Some{E.EDef{_, _, _, None{}, False{}, _, False{}, _}} True{}:
      True{}
    case _ _:
      False{}

def add_hole_if(b: Bool, hols: U32) -> U32:
  match b:
    case True{}:
      U32.add(hols, 1)
    case False{}:
      hols

def is_last_idx(ml: Maybe<&2, U32>, idx: U32) -> Bool:
  match ml:
    case Some{li}:
      U32.is_eq(li, idx)
    case None{}:
      False{}

type ValidOrdSt is Data:
  VOCont{ks: List<&2, List<&2, U32>>, idx: U32, book: E.EBook, st: E.Store, hols: U32}
  VODone{out: ValidLoopOut}

def valid_order_next(crr: ChkRunRes, rest: List<&2, List<&2, U32>>, idx: U32, hols2: U32) -> ValidOrdSt:
  match crr:
    case CRErr{msg}:
      VODone{VLErr{msg}}
    case CROk{book2, st2}:
      VOCont{rest, U32.add(idx, 1), book2, st2, hols2}

def valid_order_loop(fuel: Nat, +last: C.NameMap<U32>, +orig: C.NameMap<E.EvalTLD>, st: ValidOrdSt) -> ValidLoopOut:
  match fuel:
    case 0n:
      VLErr{"book validation out of fuel"}
    case 1n+f:
      match st:
        case VODone{out}:
          out
        case VOCont{ks, +idx, book, store, hols}:
          match ks:
            case Nil{}:
              VLOk{hols}
            case Con{+k, rest}:
              +fin = is_last_idx(C.nm_get(U32, last, k), idx)
              +mtld = C.nm_get(E.EvalTLD, orig, k)
              hols2 = add_hole_if(event_adds_hole(mtld, fin), hols)
              valid_order_loop(f, last, orig, valid_order_next(valid_event_one(mtld, k, fin, book, store), rest, idx, hols2))

def check_promise_res(has_p: Bool) -> CheckRes:
  match has_p:
    case True{}:
      CheckErr{"defs rely on unsafe or foreign code"}
    case False{}:
      CheckOk{}

def check_after_hols(has_hols: Bool, fwd_order: List<&2, List<&2, U32>>, ctlds: C.NameMap<C.CTLD>) -> CheckRes:
  match has_hols:
    case True{}:
      CheckErr{"TODO(s) found: proof is incomplete"}
    case False{}:
      check_promise_res(has_unsafe_or_foreign_promise(fwd_order, ctlds))

def check_after_valid(vo: ValidLoopOut, fwd_order: List<&2, List<&2, U32>>, ctlds: C.NameMap<C.CTLD>) -> CheckRes:
  match vo:
    case VLErr{msg}:
      CheckErr{msg}
    case VLOk{total_hols}:
      check_after_hols(U32.is_gt(total_hols, 0), fwd_order, ctlds)

def check_book_with_init(ib: InitBooks, +fwd: List<&2, List<&2, U32>>, ctlds: C.NameMap<C.CTLD>, cctrs: C.NameMap<C.CCtrInfo>, last: C.NameMap<U32>, todo_hols: U32) -> CheckRes:
  match ib:
    case InitBooks{orig, work}:
      eb : E.EBook = E.EBook{work, cctrs, C.nm_emp(E.TmplMap)}
      check_after_valid(valid_order_loop(1000000n, last, orig, VOCont{fwd, 0, eb, E.store_nil(), todo_hols}), fwd, ctlds)

def check_book(cb: C.CBook) -> CheckRes:
  match cb:
    case C.CBook{+ctlds, cctrs, order, _}:
      +fwd = C.rev_names(order, Nil{})
      todo_hols = count_book_todos_go(fwd, ctlds, TodoAcc{C.nm_emp(U32), 0})
      last = build_last_map_go(fwd, 0, C.nm_emp(U32))
      ib = init_etlds_go(fwd, ctlds, InitBooks{C.nm_emp(E.EvalTLD), C.nm_emp(E.EvalTLD)})
      check_book_with_init(ib, fwd, ctlds, cctrs, last, todo_hols)

# ---- Surface AST ?TODO Scanner (catches ?TODO dropped inside group annotations) ----

def bytes_has_todo(bs: List<&2, U32>) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{63, Con{84, Con{79, Con{68, Con{79, _}}}}}:
      True{}
    case Con{_, rest}:
      bytes_has_todo(rest)

type SItem is Data:
  SITerm{t: A.Term}
  SIBody{b: A.Body}
  SIBind{b: A.Bind}
  SICtr{c: A.CtrDecl}
  SILaw{c: A.LawClause}
  SIArm{a: A.MatArm}
  SIDo{s: A.DoStmt}
  SIRow{r: A.CaseRow}
  SITld{d: A.Tld}

def push_sterms(xs: List<&2, A.Term>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      push_sterms(rest, Con{SITerm{x}, stk})

def push_sbinds(xs: List<&2, A.Bind>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      push_sbinds(rest, Con{SIBind{x}, stk})

def push_sctrs(xs: List<&2, A.CtrDecl>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      push_sctrs(rest, Con{SICtr{x}, stk})

def push_slaws(xs: List<&2, A.LawClause>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      push_slaws(rest, Con{SILaw{x}, stk})

def push_sarms(xs: List<&2, A.MatArm>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      push_sarms(rest, Con{SIArm{x}, stk})

def push_sdos(xs: List<&2, A.DoStmt>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      push_sdos(rest, Con{SIDo{x}, stk})

def push_srows(xs: List<&2, A.CaseRow>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      push_srows(rest, Con{SIRow{x}, stk})

def push_stlds(xs: List<&2, A.Tld>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match xs:
    case Nil{}:
      stk
    case Con{x, rest}:
      push_stlds(rest, Con{SITld{x}, stk})

def push_opt_sterm(mt: Maybe<&2, A.Term>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match mt:
    case None{}:
      stk
    case Some{t}:
      Con{SITerm{t}, stk}

def push_opt_sbody(mb: Maybe<&2, A.Body>, stk: List<&2, SItem>) -> List<&2, SItem>:
  match mb:
    case None{}:
      stk
    case Some{b}:
      Con{SIBody{b}, stk}

type STodoSt is Data:
  STCont{stk: List<&2, SItem>}
  STDone{found: Bool}

def stodo_hol_if(is_t: Bool, rest: List<&2, SItem>) -> STodoSt:
  match is_t:
    case True{}:
      STDone{True{}}
    case False{}:
      STCont{rest}

def stodo_term(t: A.Term, rest: List<&2, SItem>) -> STodoSt:
  match t:
    case A.THol{nm}:
      stodo_hol_if(E.bytes_eq_str(nm, "TODO"), rest)
    case A.TTyp{g}:
      STCont{Con{SITerm{g}, rest}}
    case A.TAll{_, _, tyA, tyB}:
      STCont{Con{SITerm{tyA}, Con{SITerm{tyB}, rest}}}
    case A.TExi{_, tyA, tyB}:
      STCont{Con{SITerm{tyA}, Con{SITerm{tyB}, rest}}}
    case A.TLam{_, _, b}:
      STCont{Con{SIBody{b}, rest}}
    case A.TApp{f, x}:
      STCont{Con{SITerm{f}, Con{SITerm{x}, rest}}}
    case A.TOffload{f}:
      STCont{Con{SITerm{f}, rest}}
    case A.TTmplArg{x}:
      STCont{Con{SITerm{x}, rest}}
    case A.TAdt{_, xs}:
      STCont{push_sterms(xs, rest)}
    case A.TCtr{_, xs}:
      STCont{push_sterms(xs, rest)}
    case A.TMat{arms, tl}:
      STCont{push_sarms(arms, Con{SITerm{tl}, rest})}
    case A.TAnn{x, T}:
      STCont{Con{SITerm{x}, Con{SITerm{T}, rest}}}
    case A.TEql{a, b, T, _}:
      STCont{Con{SITerm{a}, Con{SITerm{b}, Con{SITerm{T}, rest}}}}
    case A.TRwt{_, e, P, f}:
      STCont{Con{SITerm{e}, Con{SITerm{P}, Con{SIBody{f}, rest}}}}
    case A.TList{xs}:
      STCont{push_sterms(xs, rest)}
    case A.TArrNew{v, ty, _, n}:
      STCont{Con{SITerm{v}, Con{SITerm{ty}, Con{SITerm{n}, rest}}}}
    case A.TIdxGet{x, i}:
      STCont{Con{SITerm{x}, Con{SITerm{i}, rest}}}
    case A.TIdxSet{x, i, v}:
      STCont{Con{SITerm{x}, Con{SITerm{i}, Con{SITerm{v}, rest}}}}
    case A.TTup{a, b}:
      STCont{Con{SITerm{a}, Con{SITerm{b}, rest}}}
    case A.TGrp{b}:
      STCont{Con{SIBody{b}, rest}}
    case A.TOpAnn{b, T}:
      STCont{Con{SIBody{b}, Con{SITerm{T}, rest}}}
    case A.TPlus{x}:
      STCont{Con{SITerm{x}, rest}}
    case A.TDo{_, xs, ss}:
      STCont{push_sterms(xs, push_sdos(ss, rest))}
    case A.TBin{_, a, b}:
      STCont{Con{SITerm{a}, Con{SITerm{b}, rest}}}
    case A.TNatSucc{_, r}:
      STCont{Con{SITerm{r}, rest}}
    case _:
      STCont{rest}

def stodo_tdef_ret(has_ret: Bool, ret: A.Term, s1: List<&2, SItem>) -> STodoSt:
  match has_ret:
    case True{}:
      STCont{Con{SITerm{ret}, s1}}
    case False{}:
      STCont{s1}

def stodo_step(it: SItem, rest: List<&2, SItem>) -> STodoSt:
  match it:
    case SITerm{t}:
      stodo_term(t, rest)
    case SIBody{b}:
      match b:
        case A.BMatch{ss, rs}:
          STCont{push_sterms(ss, push_srows(rs, rest))}
        case A.BLocal{_, lhs, mty, rhs, nxt}:
          STCont{push_sterms(lhs, push_opt_sterm(mty, push_sterms(rhs, Con{SIBody{nxt}, rest})))}
        case A.BReply{t}:
          STCont{Con{SITerm{t}, rest}}
    case SIBind{A.Bind{_, _, _, has_ty, ty}}:
      match has_ty:
        case True{}:
          STCont{Con{SITerm{ty}, rest}}
        case False{}:
          STCont{rest}
    case SICtr{A.CtrDecl{_, fs}}:
      STCont{push_sbinds(fs, rest)}
    case SILaw{A.LawClause{_, _, _, _, ty, wh}}:
      STCont{Con{SITerm{ty}, push_opt_sterm(wh, rest)}}
    case SIArm{A.MatArm{_, rhs}}:
      STCont{Con{SITerm{rhs}, rest}}
    case SIDo{s}:
      match s:
        case A.DoReturn{e}:
          STCont{Con{SITerm{e}, rest}}
        case A.DoFinal{e}:
          STCont{Con{SITerm{e}, rest}}
        case A.DoLet{_, _, ty, val}:
          STCont{Con{SITerm{ty}, Con{SITerm{val}, rest}}}
        case A.DoBind{_, _, ty, val}:
          STCont{Con{SITerm{ty}, Con{SITerm{val}, rest}}}
        case A.DoExec{ty, val}:
          STCont{Con{SITerm{ty}, Con{SITerm{val}, rest}}}
        case A.DoStep{val}:
          STCont{Con{SITerm{val}, rest}}
    case SIRow{A.CaseRow{ps, body}}:
      STCont{push_sterms(ps, Con{SIBody{body}, rest})}
    case SITld{d}:
      match d:
        case A.TType{_, ps, kd, cs}:
          STCont{push_sbinds(ps, Con{SITerm{kd}, push_sctrs(cs, rest)})}
        case A.TLaw{_, cs, _, b}:
          STCont{push_slaws(cs, Con{SIBody{b}, rest})}
        case A.TDef{_, ps, _, has_ret, ret, _, _, mb, _}:
          stodo_tdef_ret(has_ret, ret, push_sbinds(ps, push_opt_sbody(mb, rest)))

def stodo_loop(fuel: Nat, st: STodoSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+f:
      match st:
        case STDone{found}:
          found
        case STCont{stk}:
          match stk:
            case Nil{}:
              False{}
            case Con{it, rest}:
              stodo_loop(f, stodo_step(it, rest))

def surf_has_todo(sb: A.SurfBook) -> Bool:
  match sb:
    case A.SurfBook{_, tlds}:
      stodo_loop(20000000n, STCont{push_stlds(tlds, Nil{})})
