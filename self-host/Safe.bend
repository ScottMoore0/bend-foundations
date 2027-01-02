# Pure Bend 2 Core Elaborator CEK Machine & Multi-Pass Driver (port of bend2/safe.ts)
# Zero @unsafe, zero mutual recursion, fuel-indexed tail-recursive CEK machine.
import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./Flatten.bend as F
import ./SafeEval.bend as E
import ./SafeO.bend as S

# ---- Elaborator CEK Types ----

type ElabErr is Data:
  EEScope{msg: String}
  EEOpen{msg: String}
  EERegroup{key: List<&2, U32>, groups: C.NameMap<S.Group>, gc: U32, grew: Bool}
  EEReroute{groups: C.NameMap<S.Group>, gc: U32, grew: Bool}

type ArgEntry is Data:
  ArgEntry{q: U32, x: E.Val, A: E.Val, v: Maybe<&2, E.Val>}

def rev_arg_entries(xs: List<&2, ArgEntry>, acc: List<&2, ArgEntry>) -> List<&2, ArgEntry>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_arg_entries(rest, Con{x, acc})

type ArgSplit is Data:
  ArgSplit{pfx: List<&2, ArgEntry>, sfx: List<&2, ArgEntry>}

type ASSt is Data:
  ASCont{xs: List<&2, ArgEntry>, n: U32, acc: List<&2, ArgEntry>}
  ASDone{sp: ArgSplit}

def as_step(is_z: Bool, xs: List<&2, ArgEntry>, n: U32, acc: List<&2, ArgEntry>) -> ASSt:
  match is_z xs:
    case True{} _:
      ASDone{ArgSplit{rev_arg_entries(acc, Nil{}), xs}}
    case False{} Nil{}:
      ASDone{ArgSplit{rev_arg_entries(acc, Nil{}), Nil{}}}
    case False{} Con{x, rest}:
      ASCont{rest, U32.sub(n, 1), Con{x, acc}}

def split_args_loop(fuel: Nat, st: ASSt) -> ArgSplit:
  match fuel:
    case 0n:
      ArgSplit{Nil{}, Nil{}}
    case 1n+fl:
      match st:
        case ASDone{sp}:
          sp
        case ASCont{xs, +n, acc}:
          split_args_loop(fl, as_step(U32.is_eq(n, 0), xs, n, acc))

def split_args(xs: List<&2, ArgEntry>, n: U32) -> ArgSplit:
  split_args_loop(10000n, ASCont{xs, n, Nil{}})

def len_arg_entries_go(xs: List<&2, ArgEntry>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_arg_entries_go(rest, U32.add(acc, 1))

def args_any_spec(xs: List<&2, ArgEntry>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{ArgEntry{_, _, _, Some{_}}, _}:
      True{}
    case Con{ArgEntry{_, _, _, None{}}, rest}:
      args_any_spec(rest)

def args_to_cols(xs: List<&2, ArgEntry>, acc: List<&2, Maybe<&2, E.Val>>) -> List<&2, Maybe<&2, E.Val>>:
  match xs:
    case Nil{}:
      S.rev_cols(acc, Nil{})
    case Con{ArgEntry{_, _, _, mv}, rest}:
      args_to_cols(rest, Con{mv, acc})

type LetEntry is Data:
  LetEntry{q: U32, l: U32, v: S.O, j: U32}

type RootGState is Data:
  RGUnset{}
  RGNone{}
  RGSome{G: S.O, ps: List<&2, S.OBinder>}

type ConvoyCont is Data:
  CCUnitTree{t: E.Val, goal: Maybe<&2, E.Val>, fs_rest: List<&2, S.Chain>}
  CCEfqEmpty{}
  CCDefaultArm{t_body: E.Val, goal: Maybe<&2, E.Val>, fs: List<&2, S.Chain>}
  CCGroupArm{m: List<&2, U32>, lead: List<&2, E.Val>}

type EState is Data:
  ESRootEmit{k: List<&2, U32>}
  ESRootGo{k: List<&2, U32>, tld: C.CTLD, T: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>}
  ESRootFinite{k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, A: E.Val, is_adt: Bool, ctrs: List<&2, C.CCtrInfo>, vs: List<&2, E.Val>, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, hs_rev: List<&2, S.O>}
  ESRootAnnCols{ps: List<&2, S.OBinder>, cs: List<&2, Maybe<&2, E.Val>>, acc_rev: List<&2, S.QArg>}
  ESItemTry{k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>}
  ESItemRef{k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, live: Bool}
  ESItemEmit{k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, n: List<&2, U32>}
  ESTeleOpen{sc: S.Scope, T: E.Val, cols: List<&2, Maybe<&2, E.Val>>, rem: U32, ps_rev: List<&2, S.OBinder>, xs_rev: List<&2, E.Val>}
  ESAdtCtrs{sc: S.Scope, ps: List<&2, S.OBinder>, xs: List<&2, E.Val>, G: S.O, n: List<&2, U32>, am: List<&2, U32>, ctrs: List<&2, C.CCtrInfo>, ks_rev: List<&2, List<&2, U32>>, fs_rev: List<&2, S.O>, is_empty: Bool}
  ESGroupModes{g: S.Group, ms: List<&2, List<&2, U32>>, s0: S.Scope, lead: List<&2, E.Val>, acc_rev: List<&2, S.O>}
  ESGroupBodies{g: S.Group, ms: List<&2, List<&2, U32>>, s0: S.Scope, ks_cv: List<&2, U32>, lead: List<&2, E.Val>, acc_rev: List<&2, S.O>}
  ESGroupVs{sc: S.Scope, xs: List<&2, E.Val>, qs: List<&2, U32>, j: U32, nx: U32, acc_rev: List<&2, S.QArg>}
  ESArm{sc: S.Scope, k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, vs: List<&2, S.QArg>}
  ESTree{sc: S.Scope, t: E.Val, goal: Maybe<&2, E.Val>, fs: List<&2, S.Chain>}
  ESConvoy{sc: S.Scope, cv: List<&2, U32>, cont: ConvoyCont}
  ESSwi{sc: S.Scope, t: E.Val, goal: Maybe<&2, E.Val>, fs: List<&2, S.Chain>, cv: List<&2, U32>}
  ESTerm{sc: S.Scope, t: E.Val, goal: Maybe<&2, E.Val>, live: Bool}
  ESArgs{sc: S.Scope, is_ref: Bool, head_k: List<&2, U32>, head_o: S.O, T: Maybe<&2, E.Val>, xs: List<&2, E.Val>, live: Bool}
  ESPass{sc: S.Scope, n_opt: Maybe<&2, List<&2, U32>>, ps: List<&2, ArgEntry>, qs: List<&2, U32>, live: Bool, acc_rev: List<&2, S.QArg>}
  ESArgTerm{sc: S.Scope, x: E.Val, A: E.Val, live: Bool}
  ESCtrFields{sc: S.Scope, F: E.Val, xs: List<&2, E.Val>, live: Bool, acc_rev: List<&2, S.QArg>}
  ESLet{sc_orig: S.Scope, sc_cur: S.Scope, ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, E.Val>, f_body: C.CTerm, f_env: C.IntTrie<E.Val>, goal: Maybe<&2, E.Val>, live: Bool, inl: C.IntTrie<U32>, j: U32, ls_rev: List<&2, LetEntry>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>}
  ESAnn{sc: S.Scope, o: S.O, mT: Maybe<&2, E.Val>, why: String}
  ESRetO{o: S.O}
  ESRetName{n: List<&2, U32>}
  ESRetTele{sc: S.Scope, ps: List<&2, S.OBinder>, xs: List<&2, E.Val>, T: E.Val}
  ESRetPass{args: List<&2, S.QArg>}
  ESRetRoot{ns: List<&2, List<&2, U32>>, top: Maybe<&2, List<&2, U32>>}
  ESRetRootGo{o: S.O, rg: RootGState, ns_rev: List<&2, List<&2, U32>>}
  ESThrow{err: ElabErr}

type EK is Data:
  EKRootCatch{k: List<&2, U32>, saved: S.SafeState}
  EKRootTopFinish{k: List<&2, U32>}
  EKRootGTele{saved: S.SafeState, k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, A: E.Val, is_adt: Bool, ctrs: List<&2, C.CCtrInfo>, vs: List<&2, E.Val>, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>}
  EKRootGTerm{saved: S.SafeState, ps: List<&2, S.OBinder>, k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, A: E.Val, is_adt: Bool, ctrs: List<&2, C.CCtrInfo>, vs: List<&2, E.Val>, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>}
  EKRootLeafRef{rg: RootGState, cs: List<&2, Maybe<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>}
  EKRootLeafAnn{n: List<&2, U32>, rg: RootGState, ns_rev: List<&2, List<&2, U32>>}
  EKRootAnnColItem{q: U32, ps_rest: List<&2, S.OBinder>, cs_rest: List<&2, Maybe<&2, E.Val>>, acc_rev: List<&2, S.QArg>}
  EKRootFiniteArm{k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, A: E.Val, is_adt: Bool, ctrs: List<&2, C.CCtrInfo>, vs_rest: List<&2, E.Val>, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, chosen: Maybe<&2, List<&2, E.Val>>, hs_rev: List<&2, S.O>}
  EKRootFiniteType{M: S.O, d: U32, rg: RootGState, ns_rev: List<&2, List<&2, U32>>}
  EKItemTryCatch{k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>}
  EKItemEmitCleanup{key: List<&2, U32>, n: List<&2, U32>, saved: S.SafeState}
  EKTeleDom{sc: S.Scope, q: U32, fB: E.VClos, fk: List<&2, U32>, fA: E.Val, cols_rest: List<&2, Maybe<&2, E.Val>>, rem_next: U32, ps_rev: List<&2, S.OBinder>, xs_rev: List<&2, E.Val>}
  EKDefTele{k: List<&2, U32>, n: List<&2, U32>, tld: C.CTLD}
  EKDefType{sc: S.Scope, k: List<&2, U32>, n: List<&2, U32>, xs: List<&2, E.Val>, mt: Maybe<&2, E.Val>}
  EKDefBody{n: List<&2, U32>, To: S.O, is_opq: Bool}
  EKAdtTele{n: List<&2, U32>, ctrs: List<&2, C.CCtrInfo>}
  EKAdtKind{sc: S.Scope, ps: List<&2, S.OBinder>, xs: List<&2, E.Val>, n: List<&2, U32>, ctrs: List<&2, C.CCtrInfo>}
  EKAdtCtrTele{sc: S.Scope, ps: List<&2, S.OBinder>, xs: List<&2, E.Val>, G: S.O, n: List<&2, U32>, am: List<&2, U32>, ck: List<&2, U32>, rest_ctrs: List<&2, C.CCtrInfo>, ks_rev: List<&2, List<&2, U32>>, fs_rev: List<&2, S.O>, is_empty: Bool}
  EKGroupLeadTele{g: S.Group, n: List<&2, U32>}
  EKGroupModeTele{g: S.Group, ms_rest: List<&2, List<&2, U32>>, s0: S.Scope, lead: List<&2, E.Val>, acc_rev: List<&2, S.O>}
  EKGroupModeRet{g: S.Group, ms_rest: List<&2, List<&2, U32>>, s0: S.Scope, lead: List<&2, E.Val>, ps: List<&2, S.OBinder>, acc_rev: List<&2, S.O>}
  EKGroupAfterModes{g: S.Group, n: List<&2, U32>, s_lead: S.Scope, ls: List<&2, S.OBinder>, lead: List<&2, E.Val>, l0: U32, s0: S.Scope}
  EKGroupBodyRest{m: List<&2, U32>, lead: List<&2, E.Val>}
  EKGroupBodyVs{sc: S.Scope, m: List<&2, U32>, ps: List<&2, S.OBinder>, cs: List<&2, Maybe<&2, E.Val>>}
  EKGroupBodyArm{ps: List<&2, S.OBinder>}
  EKGroupBodyItem{g: S.Group, ms_rest: List<&2, List<&2, U32>>, s0: S.Scope, ks_cv: List<&2, U32>, lead: List<&2, E.Val>, acc_rev: List<&2, S.O>}
  EKGroupAfterBodies{n: List<&2, U32>, ls: List<&2, S.OBinder>, l0: U32, ks_cv: List<&2, U32>, To: S.O}
  EKGroupVsItem{q: U32, sc: S.Scope, xs_rest: List<&2, E.Val>, qs_rest: List<&2, U32>, j_next: U32, nx: U32, acc_rev: List<&2, S.QArg>}
  EKArmApps{vs_rem: List<&2, S.QArg>}
  EKConvoyLam{q: U32, l: U32}
  EKTreeUnit{}
  EKTreeLam{sc: S.Scope, s1: S.Scope, x_f: E.VClos, all_q: A.Quan, all_k: List<&2, U32>, all_A: E.Val, all_B: E.VClos, fs: List<&2, S.Chain>, q: U32, l: U32, wrap_prj: Bool}
  EKTreeMatDry{sc: S.Scope, s1: S.Scope, x: E.Val, goal: Maybe<&2, E.Val>, fs2: List<&2, S.Chain>, wrap_prj: Bool, q: U32}
  EKTreeMatWrap{wrap_prj: Bool, has_cv: Bool, q: U32, l: U32, cv_args: List<&2, S.QArg>}
  EKSwiMatH{sc: S.Scope, ck_tt: List<&2, U32>, x_m: E.Val, mT: Maybe<&2, E.Val>, fs: List<&2, S.Chain>, cv: List<&2, U32>}
  EKSwiMatM{ck_tt: List<&2, U32>, h_o: S.O}
  EKSwiDefLam{q: U32, l: U32}
  EKTermTyp{}
  EKTermMin1{sc: S.Scope, b: E.Val, live: Bool}
  EKTermMin2{a_o: S.O}
  EKTermAll1{sc: S.Scope, q: U32, l: U32, x_k: List<&2, U32>, x_A: E.Val, x_B: E.VClos}
  EKTermAll2{q: U32, l: U32, a_o: S.O}
  EKTermEql1{sc: S.Scope, b: E.Val, T: E.Val}
  EKTermEql2{sc: S.Scope, a_o: S.O, T: E.Val}
  EKTermEql3{a_o: S.O, b_o: S.O}
  EKTermSpineNonRef{sc: S.Scope, U: Maybe<&2, E.Val>, xs: List<&2, E.Val>, live: Bool}
  EKTermSpineAnn{sc: S.Scope, U: Maybe<&2, E.Val>, xs: List<&2, E.Val>, live: Bool}
  EKArgsCatch{sc: S.Scope, is_ref: Bool, head_k: List<&2, U32>, head_o: S.O, T: Maybe<&2, E.Val>, xs: List<&2, E.Val>, live: Bool}
  EKArgsRefDone{sc: S.Scope, ps: List<&2, ArgEntry>, live: Bool}
  EKArgsApply{head_o: S.O}
  EKGroupCallRef{sc: S.Scope, g: S.Group, m: List<&2, U32>, pfx: List<&2, ArgEntry>, sfx: List<&2, ArgEntry>, R: E.Val, live: Bool}
  EKGroupCallPfx{sc: S.Scope, g: S.Group, m: List<&2, U32>, k_n: List<&2, U32>, sfx: List<&2, ArgEntry>, R: E.Val, live: Bool}
  EKGroupCallSfx{sc: S.Scope, g: S.Group, m: List<&2, U32>, k_n: List<&2, U32>, pfx_os: List<&2, S.QArg>, R: E.Val}
  EKGroupCallAnn{x_o: S.O}
  EKPassItem{sc: S.Scope, n_opt: Maybe<&2, List<&2, U32>>, q: U32, ps_rest: List<&2, ArgEntry>, qs_rest: List<&2, U32>, live: Bool, acc_rev: List<&2, S.QArg>}
  EKCtrField{sc: S.Scope, F_next: E.Val, q: U32, xs_rest: List<&2, E.Val>, live: Bool, acc_rev: List<&2, S.QArg>}
  EKWordRefEmit{k: List<&2, U32>, fam: List<&2, U32>, w: U32}
  EKWordRefFam{k: List<&2, U32>, v: S.O}
  EKLetVal{sc_orig: S.Scope, sc_cur: S.Scope, at: S.Scope, q: U32, V: Maybe<&2, E.Val>, vj: E.Val, ks_rest: List<&2, List<&2, U32>>, ids_rest: List<&2, U32>, qs_rest: List<&2, A.Quan>, vs_rest: List<&2, E.Val>, f_body: C.CTerm, f_env: C.IntTrie<E.Val>, goal: Maybe<&2, E.Val>, live: Bool, inl: C.IntTrie<U32>, j: U32, ls_rev: List<&2, LetEntry>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>}
  EKLetAnn{sc_orig: S.Scope, sc_cur: S.Scope, q: U32, V: Maybe<&2, E.Val>, vj: E.Val, ks_rest: List<&2, List<&2, U32>>, ids_rest: List<&2, U32>, qs_rest: List<&2, A.Quan>, vs_rest: List<&2, E.Val>, f_body: C.CTerm, f_env: C.IntTrie<E.Val>, goal: Maybe<&2, E.Val>, live: Bool, inl: C.IntTrie<U32>, j: U32, ls_rev: List<&2, LetEntry>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>}
  EKLetBody{sc_orig: S.Scope, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, f_body: C.CTerm, f_env: C.IntTrie<E.Val>, goal: Maybe<&2, E.Val>, live: Bool, inl: C.IntTrie<U32>, ls_rev: List<&2, LetEntry>}
  EKRwtEv{sc: S.Scope, E0: Maybe<&2, E.Val>, p_val: E.Val, f_val: E.Val, goal: Maybe<&2, E.Val>, live: Bool}
  EKRwtEvAnn{sc: S.Scope, E0: Maybe<&2, E.Val>, p_val: E.Val, f_val: E.Val, goal: Maybe<&2, E.Val>, live: Bool}
  EKRwtP{sc: S.Scope, ev: S.O, f_val: E.Val, f_goal: Maybe<&2, E.Val>, live: Bool}
  EKRwtF{ev: S.O, l: U32, P: S.O}
  EKAnnWrap{x: S.O}

type EMach is Data:
  EMRun{st: EState, ks: List<&2, EK>, ss: S.SafeState}
  EMDoneO{o: S.O, ss: S.SafeState}
  EMDoneName{n: List<&2, U32>, ss: S.SafeState}
  EMDoneRoot{ns: List<&2, List<&2, U32>>, top: Maybe<&2, List<&2, U32>>, ss: S.SafeState}
  EMDoneErr{err: ElabErr, ss: S.SafeState}

# ---- Pure Helpers (Zero Computed Match, Zero = match) ----

def make_mats_rev(ks_rev: List<&2, List<&2, U32>>, hs_rev: List<&2, S.O>, acc: S.O) -> S.O:
  match ks_rev hs_rev:
    case Con{k, kr} Con{h, hr}:
      make_mats_rev(kr, hr, S.OMat{k, h, acc})
    case _ _:
      acc

def make_mats(ks: List<&2, List<&2, U32>>, hs: List<&2, S.O>) -> S.O:
  make_mats_rev(C.rev_names(ks, Nil{}), S.rev_os(hs, Nil{}), S.OEfq{})

def wrap_units_go(hs: List<&2, S.O>, acc: List<&2, S.O>) -> List<&2, S.O>:
  match hs:
    case Nil{}:
      S.rev_os(acc, Nil{})
    case Con{h, rest}:
      wrap_units_go(rest, Con{S.o_unit(h), acc})

def ctrs_tt_names(ctrs: List<&2, C.CCtrInfo>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ctrs:
    case Nil{}:
      C.rev_names(acc, Nil{})
    case Con{C.CCtrInfo{ck, _, _, _}, rest}:
      ctrs_tt_names(rest, Con{S.name_tt(ck), acc})

def is_val_not_all(v: E.Val) -> Bool:
  match v:
    case E.VAll{_, _, _, _}:
      False{}
    case _:
      True{}

def ctrs_all_nullary_go(ctrs: List<&2, C.CCtrInfo>, ok: Bool, +bk: C.CBook) -> Bool:
  match ctrs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{C.CCtrInfo{_, _, cT, _}, rest} True{}:
      ctrs_all_nullary_go(rest, is_val_not_all(E.wnf(bk, E.VThunk{cT, C.ITEmp{}})), bk)

def ctrs_to_vals(ctrs: List<&2, C.CCtrInfo>, acc: List<&2, E.Val>) -> List<&2, E.Val>:
  match ctrs:
    case Nil{}:
      E.rev_vals(acc, Nil{})
    case Con{C.CCtrInfo{ck, _, _, _}, rest}:
      ctrs_to_vals(rest, Con{E.VCtr{ck, Nil{}}, acc})

def qua_vals() -> List<&2, E.Val>:
  Con{E.VQua{A.QNone{}}, Con{E.VQua{A.QLone{}}, Con{E.VQua{A.QMany{}}, Nil{}}}}

type ACNSt is Data:
  ACNCont{cand: List<&2, U32>}
  ACNDone{cand: List<&2, U32>}

def acn_step(mt: Maybe<&2, C.CTLD>, cand: List<&2, U32>) -> ACNSt:
  match mt:
    case None{}:
      ACNDone{cand}
    case Some{_}:
      ACNCont{C.rev_u32_app(cand, C.str_to_bytes("~"))}

def add_const_name_loop(fuel: Nat, +bk: C.CBook, st: ACNSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      match st:
        case ACNDone{c}:
          c
        case ACNCont{c}:
          c
    case 1n+fl:
      match st:
        case ACNDone{c}:
          c
        case ACNCont{+cand}:
          add_const_name_loop(fl, bk, acn_step(E.tld_get(bk, cand), cand))

def cbook_add_def(bk: C.CBook, k: List<&2, U32>, T: C.CTerm, mv: Maybe<&2, C.CTerm>) -> C.CBook:
  match bk:
    case C.CBook{tlds, ctrs, order, olen}:
      def_d : C.CTLD = C.CDefDecl{0, 0, T, mv, False{}, False{}, None{}, Nil{}, False{}}
      C.CBook{C.nm_set(C.CTLD, tlds, k, def_d), ctrs, order, olen}

def opt_nth_cand(chosen: Maybe<&2, List<&2, E.Val>>, j: U32) -> Maybe<&2, E.Val>:
  match chosen:
    case Some{cxs}:
      S.nth_val(cxs, j)
    case None{}:
      None{}

def opt_model_or(mf: Maybe<&2, E.Val>, bk: C.CBook, mb: C.CBook, fA: E.Val) -> Maybe<&2, E.Val>:
  match mf:
    case Some{fv}:
      Some{fv}
    case None{}:
      E.find_model(bk, mb, fA)

def opt_quote_model(mm: Maybe<&2, E.Val>, mb: C.CBook) -> Maybe<&2, C.CTerm>:
  match mm:
    case Some{mv}:
      Some{E.quote_val(mb, mv, 0)}
    case None{}:
      None{}

type RootConstRes is Data:
  RCOk{v: E.Val, ss: S.SafeState}
  RCErr{msg: String}

def rc_lookup(mk: Maybe<&2, List<&2, U32>>, ss: S.SafeState, k: List<&2, U32>, f_k: List<&2, U32>, +fA: E.Val, mf: Maybe<&2, E.Val>, key: List<&2, U32>) -> RootConstRes:
  match mk:
    case Some{kept}:
      RCOk{E.VRef{kept, False{}}, ss}
    case None{}:
      match ss:
        case S.SafeState{+book, +mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}:
          base_c = C.rev_u32_app(k, Con{126, f_k})
          +c_nm = add_const_name_loop(1000n, book, ACNCont{base_c})
          mm = opt_model_or(mf, book, mb, fA)
          +fA_ct = E.quote_val(book, fA, 0)
          mm_ct = opt_quote_model(mm, mb)
          book2 = cbook_add_def(book, c_nm, fA_ct, None{})
          mb2 = cbook_add_def(mb, c_nm, fA_ct, mm_ct)
          consts2 = C.nm_set(List<&2, U32>, consts, key, c_nm)
          ss2 : S.SafeState = S.SafeState{book2, mb2, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts2, fin, order_idx, inst_cands}
          RCOk{E.VRef{c_nm, False{}}, ss2}

def root_pick_const(+ss: S.SafeState, k: List<&2, U32>, f_k: List<&2, U32>, +fA: E.Val, +j: U32, chosen: Maybe<&2, List<&2, E.Val>>) -> RootConstRes:
  match ss:
    case S.SafeState{book, _, _, _, _, _, _, _, _, _, _, _, _, _, _, consts, _, _, _}:
      +mf = opt_nth_cand(chosen, j)
      +key = S.item_key(book, C.str_to_bytes(C.u32_show(j)), Con{Some{fA}, Con{mf, Nil{}}})
      rc_lookup(C.nm_get(List<&2, U32>, consts, key), ss, k, f_k, fA, mf, key)

def binders_to_qvars(ps: List<&2, S.OBinder>, acc: List<&2, S.QArg>) -> List<&2, S.QArg>:
  match ps:
    case Nil{}:
      S.rev_qargs(acc, Nil{})
    case Con{S.OBinder{q, l, _}, rest}:
      binders_to_qvars(rest, Con{S.QArg{q, S.OVar{l}}, acc})

def push_if_q1(is1: Bool, l: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match is1:
    case True{}:
      Con{l, acc}
    case False{}:
      acc

def binders_live1_ls(ps: List<&2, S.OBinder>, acc: List<&2, U32>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{S.OBinder{q, l, _}, rest}:
      binders_live1_ls(rest, push_if_q1(U32.is_eq(q, 1), l, acc))

def ls_to_qargs(ls: List<&2, U32>, +kq: C.IntTrie<U32>, acc: List<&2, S.QArg>) -> List<&2, S.QArg>:
  match ls:
    case Nil{}:
      S.rev_qargs(acc, Nil{})
    case Con{+l, rest}:
      ls_to_qargs(rest, kq, Con{S.QArg{S.kq_get(kq, l), S.OVar{l}}, acc})

def ls_to_q1args(ls: List<&2, U32>, acc: List<&2, S.QArg>) -> List<&2, S.QArg>:
  match ls:
    case Nil{}:
      S.rev_qargs(acc, Nil{})
    case Con{l, rest}:
      ls_to_q1args(rest, Con{S.QArg{1, S.OVar{l}}, acc})

def doms_to_qu32s(doms: List<&2, E.DomEntry>, acc: List<&2, U32>) -> List<&2, U32>:
  match doms:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{E.DomEntry{q, _, _}, rest}:
      doms_to_qu32s(rest, Con{E.quant_u32(q), acc})

def build_group_sel_rest(tags: List<&2, List<&2, U32>>, arms: List<&2, S.O>, +gk_tt: List<&2, U32>) -> S.O:
  match tags arms:
    case Con{t, tr} Con{a, ar}:
      arm_o : S.O = S.OPrj{S.OPrj{S.OMat{gk_tt, S.o_unit(S.o_unit(a)), S.OEfq{}}}}
      S.OMat{t, arm_o, build_group_sel_rest(tr, ar, gk_tt)}
    case _ _:
      S.OEfq{}

def build_group_sel_mat(tags: List<&2, List<&2, U32>>, gk_tt: List<&2, U32>, arms: List<&2, S.O>) -> S.O:
  match tags arms:
    case Con{t0, tr} Con{a0, ar}:
      tail = build_group_sel_rest(tr, ar, gk_tt)
      S.OPrj{S.OMat{t0, S.o_unit(a0), tail}}
    case _ _:
      S.OPrj{S.OEfq{}}

def build_sel_type_arms(tags: List<&2, List<&2, U32>>, first: Bool, +help: S.O) -> S.O:
  match tags first:
    case Nil{} _:
      S.OEfq{}
    case Con{t, rest} True{}:
      S.OMat{t, S.o_ut(), build_sel_type_arms(rest, False{}, help)}
    case Con{t, rest} False{}:
      S.OMat{t, help, build_sel_type_arms(rest, False{}, help)}

def build_group_sel_type(+tags: List<&2, List<&2, U32>>, gk_tt: List<&2, U32>, +l0: U32) -> S.O:
  +l1 = U32.add(l0, 1)
  inner_sig : S.O = S.OSig{1, l1, S.OEnu{Con{gk_tt, Nil{}}}, S.o_ut()}
  help : S.O = S.OSig{1, l1, inner_sig, S.o_ut()}
  mat = build_sel_type_arms(tags, True{}, help)
  S.OSig{1, l0, S.OEnu{tags}, S.OApp{1, mat, S.OVar{l0}}}

def names_to_tt(xs: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      C.rev_names(acc, Nil{})
    case Con{x, rest}:
      names_to_tt(rest, Con{S.name_tt(x), acc})

type MDSt is Data:
  MDCont{n: U32, acc: List<&2, E.Val>}
  MDDone{acc: List<&2, E.Val>}

def md_step(is_z: Bool, n: U32, acc: List<&2, E.Val>) -> MDSt:
  match is_z:
    case True{}:
      MDDone{acc}
    case False{}:
      MDCont{U32.sub(n, 1), Con{E.VPlusVar{C.str_to_bytes("_")}, acc}}

def make_dummy_loop(fuel: Nat, st: MDSt) -> List<&2, E.Val>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+fl:
      match st:
        case MDDone{acc}:
          acc
        case MDCont{+n, acc}:
          make_dummy_loop(fl, md_step(U32.is_eq(n, 0), n, acc))

def make_dummy_params(n: U32) -> List<&2, E.Val>:
  make_dummy_loop(1000n, MDCont{n, Nil{}})

def opt_first(a: Maybe<&2, E.Val>, b: Maybe<&2, E.Val>) -> Maybe<&2, E.Val>:
  match a:
    case Some{v}:
      Some{v}
    case None{}:
      b

def all_of_wnf(w: E.Val) -> Maybe<&2, E.Val>:
  match w:
    case E.VAll{q, k, A, B}:
      Some{E.VAll{q, k, A, B}}
    case _:
      None{}

def all_of_opt(bk: C.CBook, let_env: C.IntTrie<E.Val>, mT: Maybe<&2, E.Val>) -> Maybe<&2, E.Val>:
  match mT:
    case None{}:
      None{}
    case Some{T}:
      all_of_wnf(E.wnf_env(bk, let_env, T))

def lam_typed_if_lam(hv: E.Val, bk: C.CBook, v: E.Val, fA: E.Val) -> E.Val:
  match hv:
    case E.VLam{_, _, _}:
      E.make_lam_typed(bk, v, fA)
    case _:
      E.typed_val(v, Some{fA})

# ---- Root Emit Steps ----

def root_chosen_if(pos: Bool, ic: C.NameMap<List<&2, List<&2, E.Val>>>, k: List<&2, U32>) -> Maybe<&2, List<&2, E.Val>>:
  match pos:
    case True{}:
      S.first_cand_for(ic, k)
    case False{}:
      None{}

def root_emit_tld(mt: Maybe<&2, C.CTLD>, +k: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match mt ss:
    case None{} _:
      EMRun{ESThrow{EEScope{"an unknown root name"}}, ks, ss}
    case Some{+tld} S.SafeState{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ic}:
      chosen = root_chosen_if(U32.is_gt(S.tld_x(tld), 0), ic, k)
      T0 : E.Val = E.VThunk{E.tld_type(tld), C.ITEmp{}}
      ks2 : List<&2, EK> = Con{EKRootTopFinish{k}, Con{EKRootCatch{k, ss}, ks}}
      EMRun{ESRootGo{k, tld, T0, Nil{}, 0, 2, RGUnset{}, chosen, Nil{}}, ks2, ss}

def step_root_emit(+k: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  root_emit_tld(E.tld_get(S.ss_book(ss), k), k, ks, ss)

def root_arg_val(mv: Maybe<&2, E.Val>, fk: List<&2, U32>, j: U32) -> E.Val:
  match mv:
    case Some{v}:
      v
    case None{}:
      E.VVar{fk, j}

def root_go_at(k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, fk: List<&2, U32>, cs_rev: List<&2, Maybe<&2, E.Val>>, +j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, +mv: Maybe<&2, E.Val>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  T2 = E.apply_clos(S.ss_book(ss), fB, root_arg_val(mv, fk, j))
  EMRun{ESRootGo{k, tld, T2, Con{mv, cs_rev}, U32.add(j, 1), d, rg, chosen, ns_rev}, ks, ss}

def root_go_finite_start(k: List<&2, U32>, +tld: C.CTLD, fB: E.VClos, A: E.Val, is_adt: Bool, ctrs: List<&2, C.CCtrInfo>, vs: List<&2, E.Val>, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match rg:
    case RGUnset{}:
      nx = S.tld_x(tld)
      T0 : E.Val = E.VThunk{E.tld_type(tld), C.ITEmp{}}
      kf : EK = EKRootGTele{ss, k, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, chosen, ns_rev}
      EMRun{ESTeleOpen{S.scope_nil(Nil{}), T0, Nil{}, nx, Nil{}, Nil{}}, Con{kf, ks}, ss}
    case other_rg:
      EMRun{ESRootFinite{k, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, other_rg, chosen, ns_rev, Nil{}}, ks, ss}

def root_go_rc(rcr: RootConstRes, k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, fk: List<&2, U32>, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, ss_orig: S.SafeState) -> EMach:
  match rcr:
    case RCErr{msg}:
      EMRun{ESThrow{EEScope{msg}}, ks, ss_orig}
    case RCOk{v, ss2}:
      root_go_at(k, tld, fB, fk, cs_rev, j, d, rg, chosen, ns_rev, Some{v}, ks, ss2)

def root_go_nf_ment(ment: Bool, +k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, +fk: List<&2, U32>, fA: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, +j: U32, d: U32, rg: RootGState, +chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match ment:
    case True{}:
      EMRun{ESThrow{EEScope{"a specialized parameter whose type names a parameter"}}, ks, ss}
    case False{}:
      root_go_rc(root_pick_const(ss, k, fk, fA, j, chosen), k, tld, fB, fk, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)

def root_go_nonfinite(k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, fk: List<&2, U32>, +fA: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, +j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  ment = E.mentions_lt(E.quote_val(S.ss_book(ss), fA, j), j)
  root_go_nf_ment(ment, k, tld, fB, fk, fA, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)

def root_go_adt_null(is_null: Bool, +ctrs: List<&2, C.CCtrInfo>, k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, fk: List<&2, U32>, fA: E.Val, wA: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match is_null:
    case True{}:
      root_go_finite_start(k, tld, fB, wA, True{}, ctrs, ctrs_to_vals(ctrs, Nil{}), cs_rev, j, d, rg, chosen, ns_rev, ks, ss)
    case False{}:
      root_go_nonfinite(k, tld, fB, fk, fA, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)

def root_go_adt_m(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, fk: List<&2, U32>, fA: E.Val, wA: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match mt:
    case Some{C.CADTDecl{_, _, _, +ctrs, _}}:
      root_go_adt_null(ctrs_all_nullary_go(ctrs, True{}, S.ss_book(ss)), ctrs, k, tld, fB, fk, fA, wA, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)
    case _:
      root_go_nonfinite(k, tld, fB, fk, fA, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)

def root_go_spec_A(wA: E.Val, k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, fk: List<&2, U32>, fA: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match wA:
    case E.VQnt{}:
      root_go_finite_start(k, tld, fB, E.VQnt{}, False{}, Nil{}, qua_vals(), cs_rev, j, d, rg, chosen, ns_rev, ks, ss)
    case E.VADT{+ak, Nil{}, ar}:
      root_go_adt_m(E.tld_get(S.ss_book(ss), ak), k, tld, fB, fk, fA, E.VADT{ak, Nil{}, ar}, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)
    case _:
      root_go_nonfinite(k, tld, fB, fk, fA, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)

def root_go_all_spec(is_spec: Bool, k: List<&2, U32>, tld: C.CTLD, fB: E.VClos, fk: List<&2, U32>, +fA: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match is_spec:
    case False{}:
      root_go_at(k, tld, fB, fk, cs_rev, j, d, rg, chosen, ns_rev, None{}, ks, ss)
    case True{}:
      root_go_spec_A(E.wnf(S.ss_book(ss), fA), k, tld, fB, fk, fA, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)

def root_go_wnf(wF: E.Val, k: List<&2, U32>, +tld: C.CTLD, cs_rev: List<&2, Maybe<&2, E.Val>>, +j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match wF:
    case E.VAll{_, fk, fA, fB}:
      root_go_all_spec(U32.is_lt(j, S.tld_x(tld)), k, tld, fB, fk, fA, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)
    case _:
      +cs = S.rev_cols(cs_rev, Nil{})
      EMRun{ESItemTry{k, cs}, Con{EKRootLeafRef{rg, cs, ns_rev}, ks}, ss}

def step_root_go_if(at_end: Bool, k: List<&2, U32>, tld: C.CTLD, T: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match at_end:
    case True{}:
      +cs = S.rev_cols(cs_rev, Nil{})
      EMRun{ESItemTry{k, cs}, Con{EKRootLeafRef{rg, cs, ns_rev}, ks}, ss}
    case False{}:
      root_go_wnf(E.wnf(S.ss_book(ss), T), k, tld, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)

def step_root_go(k: List<&2, U32>, +tld: C.CTLD, T: E.Val, cs_rev: List<&2, Maybe<&2, E.Val>>, +j: U32, d: U32, rg: RootGState, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  step_root_go_if(U32.is_eq(j, E.tld_arity(tld)), k, tld, T, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)

def root_finite_mat(is_adt: Bool, ctrs: List<&2, C.CCtrInfo>, hs: List<&2, S.O>) -> S.O:
  match is_adt:
    case False{}:
      make_mats(S.o_qs(), hs)
    case True{}:
      S.OPrj{make_mats(ctrs_tt_names(ctrs, Nil{}), wrap_units_go(hs, Nil{}))}

def step_root_finite(+k: List<&2, U32>, +tld: C.CTLD, +fB: E.VClos, A: E.Val, is_adt: Bool, ctrs: List<&2, C.CCtrInfo>, vs: List<&2, E.Val>, +cs_rev: List<&2, Maybe<&2, E.Val>>, +j: U32, +d: U32, rg: RootGState, +chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, hs_rev: List<&2, S.O>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match vs:
    case Nil{}:
      M = root_finite_mat(is_adt, ctrs, S.rev_os(hs_rev, Nil{}))
      EMRun{ESTerm{S.scope_nil(Nil{}), A, None{}, False{}}, Con{EKRootFiniteType{M, d, rg, ns_rev}, ks}, ss}
    case Con{+v, vs_rest}:
      T2 = E.apply_clos(S.ss_book(ss), fB, v)
      kf : EK = EKRootFiniteArm{k, tld, fB, A, is_adt, ctrs, vs_rest, cs_rev, j, d, chosen, hs_rev}
      EMRun{ESRootGo{k, tld, T2, Con{Some{v}, cs_rev}, U32.add(j, 1), U32.add(d, 1), rg, chosen, ns_rev}, Con{kf, ks}, ss}

# ---- item_ref & item_emit ----

def ir_cycle_rg(rgo: S.RegroupOut, key: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match rgo:
    case S.RGErr{msg}:
      EMRun{ESThrow{EEScope{msg}}, ks, ss}
    case S.RGOk{groups2, gc2, grew2}:
      EMRun{ESThrow{EERegroup{key, groups2, gc2, grew2}}, ks, ss}

def ir_cycle_if(is_cyc: Bool, n: List<&2, U32>, +key: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match is_cyc:
    case False{}:
      EMRun{ESRetName{n}, ks, ss}
    case True{}:
      ir_cycle_rg(S.do_regroup(ss, key), key, ks, ss)

def ir_dispatch_emit(need_emit: Bool, live: Bool, +n: List<&2, U32>, k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, +key: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match need_emit ss:
    case True{} S.SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}:
      ss2 : S.SafeState = S.SafeState{book, mb, out_rev, names, name_keys, C.nm_set(U32, seen, key, 1), todo, taken, taken_list, fail, groups, gc, Con{key, stack}, C.nm_set(U32, going, key, 1), grew, consts, fin, order_idx, inst_cands}
      EMRun{ESItemEmit{k, cols, n}, Con{EKItemEmitCleanup{key, n, ss}, ks}, ss2}
    case False{} S.SafeState{_, _, _, _, _, _, _, _, _, _, _, _, stack, going, _, _, _, _, _}:
      is_cyc = Bool.and(live, Bool.and(S.going_has(going, key), Bool.not(S.stack_top_eq(stack, key))))
      ir_cycle_if(is_cyc, n, key, ks, ss)

def ir_fail_m(mw: Maybe<&2, String>, n: List<&2, U32>, need_emit: Bool, live: Bool, k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, key: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mw live:
    case Some{why} True{}:
      EMRun{ESThrow{EEScope{why}}, ks, ss}
    case _ _:
      ir_dispatch_emit(need_emit, live, n, k, cols, key, ks, ss)

def ir_check_fail(+n: List<&2, U32>, need_emit: Bool, live: Bool, k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, key: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match ss:
    case S.SafeState{_, _, _, _, _, _, _, _, _, fail, _, _, _, _, _, _, _, _, _}:
      ir_fail_m(C.nm_get(String, fail, n), n, need_emit, live, k, cols, key, ks, ss)

def ir_after_fresh(fr: S.FreshRes, need_emit: Bool, live: Bool, +k: List<&2, U32>, +cols: List<&2, Maybe<&2, E.Val>>, +key: List<&2, U32>, ks: List<&2, EK>) -> EMach:
  match fr:
    case S.FreshRes{+n, S.SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}}:
      ss2 : S.SafeState = S.SafeState{book, mb, out_rev, C.nm_set(List<&2, U32>, names, key, n), Con{key, name_keys}, seen, Con{S.TodoItem{k, cols}, todo}, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}
      ir_check_fail(n, need_emit, live, k, cols, key, ks, ss2)

def ir_with_name(mn: Maybe<&2, List<&2, U32>>, need_emit: Bool, live: Bool, +k: List<&2, U32>, +cols: List<&2, Maybe<&2, E.Val>>, +key: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mn:
    case Some{n}:
      ir_check_fail(n, need_emit, live, k, cols, key, ks, ss)
    case None{}:
      ir_after_fresh(S.st_fresh(ss, S.item_base_name(k, cols)), need_emit, live, k, cols, key, ks)

def step_item_ref(+k: List<&2, U32>, +cols: List<&2, Maybe<&2, E.Val>>, +live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match ss:
    case S.SafeState{book, _, _, names, _, seen, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      +key = S.item_key(book, k, cols)
      need_emit = Bool.and(live, Bool.not(C.nm_has(U32, seen, key)))
      ir_with_name(C.nm_get(List<&2, U32>, names, key), need_emit, live, k, cols, key, ks, ss)

def ie_group_tld(mt: Maybe<&2, C.CTLD>, g: S.Group, cols: List<&2, Maybe<&2, E.Val>>, +n: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mt g:
    case Some{tld} S.Group{gk, ms, +qs}:
      T0 : E.Val = E.VThunk{E.tld_type(tld), C.ITEmp{}}
      EMRun{ESTeleOpen{S.scope_nil(n), T0, cols, C.len_u32(qs), Nil{}, Nil{}}, Con{EKGroupLeadTele{S.Group{gk, ms, qs}, n}, ks}, ss}
    case None{} _:
      EMRun{ESThrow{EEScope{"missing group lead tld"}}, ks, ss}

def ie_group_m(mg: Maybe<&2, S.Group>, cols: List<&2, Maybe<&2, E.Val>>, n: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match mg:
    case None{}:
      EMRun{ESThrow{EEScope{"missing group"}}, ks, ss}
    case Some{S.Group{+gk, ms, qs}}:
      ie_group_tld(E.tld_get(S.ss_book(ss), gk), S.Group{gk, ms, qs}, cols, n, ks, ss)

def ie_tld_m(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, +n: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mt:
    case None{}:
      EMRun{ESThrow{EEScope{"an unknown name"}}, ks, ss}
    case Some{C.CADTDecl{arity, _, T, ctrs, _}}:
      EMRun{ESTeleOpen{S.scope_nil(Nil{}), E.VThunk{T, C.ITEmp{}}, cols, arity, Nil{}, Nil{}}, Con{EKAdtTele{n, ctrs}, ks}, ss}
    case Some{C.CDefDecl{_, _, _, _, _, True{}, _, _, _}}:
      EMRun{ESThrow{EEScope{"uses an @unsafe def"}}, ks, ss}
    case Some{C.CDefDecl{arity, +x, +T, mv, is_b, False{}, mf, ns, is_l}}:
      tld : C.CTLD = C.CDefDecl{arity, x, T, mv, is_b, False{}, mf, ns, is_l}
      EMRun{ESTeleOpen{S.scope_nil(n), E.VThunk{T, C.ITEmp{}}, cols, x, Nil{}, Nil{}}, Con{EKDefTele{k, n, tld}, ks}, ss}

def ie_tab_if(is_tab: Bool, g_k: List<&2, U32>, +k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, n: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match is_tab ss:
    case True{} S.SafeState{_, _, _, _, _, _, _, _, _, _, groups, _, _, _, _, _, _, _, _}:
      ie_group_m(C.nm_get(S.Group, groups, g_k), cols, n, ks, ss)
    case False{} _:
      ie_tld_m(E.tld_get(S.ss_book(ss), k), k, cols, n, ks, ss)

def step_item_emit(k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, n: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match k:
    case Con{+b, +g_k}:
      ie_tab_if(U32.is_eq(b, 9), g_k, Con{b, g_k}, cols, n, ks, ss)
    case Nil{}:
      ie_tld_m(E.tld_get(S.ss_book(ss), Nil{}), Nil{}, cols, n, ks, ss)

# ---- tele_open ----

def tele_open_wnf(wF: E.Val, +sc: S.Scope, T_orig: E.Val, cols: List<&2, Maybe<&2, E.Val>>, rem: U32, ps_rev: List<&2, S.OBinder>, xs_rev: List<&2, E.Val>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match wF cols:
    case E.VAll{_, _, +fA, fB} Con{Some{+v}, cols_rest}:
      +bk = S.ss_book(ss)
      x_val = E.typed_val(v, Some{fA})
      arg_B = lam_typed_if_lam(E.force_head(v), bk, v, fA)
      T2 = E.apply_clos(bk, fB, arg_B)
      EMRun{ESTeleOpen{sc, T2, cols_rest, U32.sub(rem, 1), ps_rev, Con{x_val, xs_rev}}, ks, ss}
    case E.VAll{fq, fk, +fA, fB} Con{None{}, cols_rest}:
      EMRun{ESTerm{sc, fA, None{}, False{}}, Con{EKTeleDom{sc, E.quant_u32(fq), fB, fk, fA, cols_rest, U32.sub(rem, 1), ps_rev, xs_rev}, ks}, ss}
    case E.VAll{fq, fk, +fA, fB} Nil{}:
      EMRun{ESTerm{sc, fA, None{}, False{}}, Con{EKTeleDom{sc, E.quant_u32(fq), fB, fk, fA, Nil{}, U32.sub(rem, 1), ps_rev, xs_rev}, ks}, ss}
    case _ _:
      EMRun{ESRetTele{sc, S.rev_obinders(ps_rev, Nil{}), E.rev_vals(xs_rev, Nil{}), T_orig}, ks, ss}

def tele_open_rem(is_z: Bool, sc: S.Scope, +T: E.Val, cols: List<&2, Maybe<&2, E.Val>>, rem: U32, ps_rev: List<&2, S.OBinder>, xs_rev: List<&2, E.Val>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match is_z:
    case True{}:
      EMRun{ESRetTele{sc, S.rev_obinders(ps_rev, Nil{}), E.rev_vals(xs_rev, Nil{}), T}, ks, ss}
    case False{}:
      tele_open_wnf(E.wnf(S.ss_book(ss), T), sc, T, cols, rem, ps_rev, xs_rev, ks, ss)

def step_tele_open(sc: S.Scope, T: E.Val, cols: List<&2, Maybe<&2, E.Val>>, +rem: U32, ps_rev: List<&2, S.OBinder>, xs_rev: List<&2, E.Val>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  tele_open_rem(U32.is_eq(rem, 0), sc, T, cols, rem, ps_rev, xs_rev, ks, ss)

# ---- arm ----

type ArmStep is Data:
  ArmCont{sc: S.Scope, t: E.Val, goal: E.Val, vs: List<&2, S.QArg>}
  ArmDone{sc: S.Scope, t: E.Val, goal: E.Val, vs: List<&2, S.QArg>}

def arm_lam_wnf(wF: E.Val, +bk: C.CBook, +sc: S.Scope, lk: List<&2, U32>, lcl: E.VClos, t_orig: E.Val, goal: E.Val, vs: List<&2, S.QArg>) -> ArmStep:
  match wF sc:
    case E.VAll{_, _, +fA, fB} S.Scope{_, _, _, _, +d, _, cols, _, _, _, _, _, _, _}:
      match cols vs:
        case Con{Some{+v}, cols_rest} _:
          sc1 = S.scope_bind(S.scope_set_cols(sc, cols_rest), S.OEfq{}, Some{fA}, Some{v}, Some{v})
          t2 = E.apply_clos(bk, lcl, E.VVar{lk, d})
          g2 = E.apply_clos(bk, fB, lam_typed_if_lam(E.force_head(v), bk, v, fA))
          ArmCont{sc1, t2, g2, vs}
        case Con{None{}, cols_rest} Con{S.QArg{_, vo}, vs_rest}:
          sc1 = S.scope_bind(S.scope_set_cols(sc, cols_rest), vo, Some{fA}, None{}, None{})
          +yv : E.Val = E.VVar{lk, d}
          ArmCont{sc1, E.apply_clos(bk, lcl, yv), E.apply_clos(bk, fB, yv), vs_rest}
        case Nil{} Con{S.QArg{_, vo}, vs_rest}:
          sc1 = S.scope_bind(sc, vo, Some{fA}, None{}, None{})
          +yv : E.Val = E.VVar{lk, d}
          ArmCont{sc1, E.apply_clos(bk, lcl, yv), E.apply_clos(bk, fB, yv), vs_rest}
        case _ Nil{}:
          ArmDone{sc, t_orig, goal, Nil{}}
    case _ _:
      ArmDone{sc, t_orig, goal, vs}

def arm_open_step(or: E.OpenRes, +bk: C.CBook, sc: S.Scope, t_orig: E.Val, goal: E.Val, vs: List<&2, S.QArg>) -> ArmStep:
  match or:
    case E.OpenRes{E.VLam{lk, _, lcl}, mT}:
      +g0 = E.opt_val_or(mT, goal)
      arm_lam_wnf(E.wnf(bk, g0), bk, sc, lk, lcl, t_orig, g0, vs)
    case E.OpenRes{_, _}:
      ArmDone{sc, t_orig, goal, vs}

def arm_peel_loop(fuel: Nat, +bk: C.CBook, st: ArmStep) -> ArmStep:
  match fuel:
    case 0n:
      st
    case 1n+fl:
      match st:
        case ArmDone{sc, t, g, vs}:
          ArmDone{sc, t, g, vs}
        case ArmCont{sc, +t, g, vs}:
          arm_peel_loop(fl, bk, arm_open_step(E.open_val(t), bk, sc, t, g, vs))

def arm_after_peel(as_res: ArmStep, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match as_res:
    case ArmDone{sc2, t2, g2, vs_rem}:
      EMRun{ESTree{sc2, t2, Some{g2}, Nil{}}, Con{EKArmApps{vs_rem}, ks}, ss}
    case ArmCont{sc2, t2, g2, vs_rem}:
      EMRun{ESTree{sc2, t2, Some{g2}, Nil{}}, Con{EKArmApps{vs_rem}, ks}, ss}

def step_arm_tld(mt: Maybe<&2, C.CTLD>, sc: S.Scope, cols: List<&2, Maybe<&2, E.Val>>, vs: List<&2, S.QArg>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match mt:
    case Some{C.CDefDecl{_, _, T, Some{body}, _, _, _, _, _}}:
      si = S.scope_reset_local(sc, cols)
      arm_after_peel(arm_peel_loop(1000n, S.ss_book(ss), ArmCont{si, E.VThunk{body, C.ITEmp{}}, E.VThunk{T, C.ITEmp{}}, vs}), ks, ss)
    case _:
      EMRun{ESThrow{EEScope{"missing def body in arm"}}, ks, ss}

def step_arm(sc: S.Scope, k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>, vs: List<&2, S.QArg>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  step_arm_tld(E.tld_get(S.ss_book(ss), k), sc, cols, vs, ks, ss)

# ---- Tree & Swi ----

def pg_ctr_goal(mc: Maybe<&2, C.CCtrInfo>, wA: E.Val, +bk: C.CBook, +let_env: C.IntTrie<E.Val>, aB: E.VClos) -> Maybe<&2, E.Val>:
  match mc wA:
    case Some{C.CCtrInfo{ck, _, cT, _}} E.VADT{_, axs, _}:
      u = E.tele_fill_env(axs, bk, let_env, E.VThunk{cT, C.ITEmp{}})
      Some{E.make_goal(bk, let_env, ck, u, aB)}
    case _ _:
      None{}

def pg_adt_rem(wA: E.Val, mk: List<&2, U32>) -> E.Val:
  match wA:
    case E.VADT{dk, dxs, dr}:
      E.VADT{dk, dxs, Con{mk, dr}}
    case other:
      other

type PGSt is Data:
  PGCont{m: E.Val, aA: E.Val}
  PGDone{r: Maybe<&2, E.Val>}

def pg_eq_step(eq: Bool, +bk: C.CBook, +let_env: C.IntTrie<E.Val>, mk: List<&2, U32>, mm: E.Val, ck: List<&2, U32>, aA: E.Val, aB: E.VClos) -> PGSt:
  match eq:
    case True{}:
      PGDone{pg_ctr_goal(E.ctr_get(bk, ck), E.wnf_env(bk, let_env, aA), bk, let_env, aB)}
    case False{}:
      PGCont{mm, pg_adt_rem(E.wnf_env(bk, let_env, aA), mk)}

def pg_walk_step(sm: E.Val, bk: C.CBook, let_env: C.IntTrie<E.Val>, +ck: List<&2, U32>, aq: A.Quan, ak: List<&2, U32>, aA: E.Val, aB: E.VClos) -> PGSt:
  match sm:
    case E.VMat{+mk, _, mm}:
      pg_eq_step(C.u32_list_eq(mk, ck), bk, let_env, mk, mm, ck, aA, aB)
    case E.VEfq{}:
      PGDone{None{}}
    case _:
      PGDone{Some{E.VAll{aq, ak, aA, aB}}}

def pg_walk_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<E.Val>, +ck: List<&2, U32>, +aq: A.Quan, +ak: List<&2, U32>, +aB: E.VClos, st: PGSt) -> Maybe<&2, E.Val>:
  match fuel:
    case 0n:
      None{}
    case 1n+fl:
      match st:
        case PGDone{r}:
          r
        case PGCont{m, aA}:
          pg_walk_loop(fl, bk, let_env, ck, aq, ak, aB, pg_walk_step(E.strip_val(m), bk, let_env, ck, aq, ak, aA, aB))

def pick_goal_ctr(c: E.Val, bk: C.CBook, let_env: C.IntTrie<E.Val>, aq: A.Quan, ak: List<&2, U32>, aA: E.Val, aB: E.VClos, t: E.Val) -> Maybe<&2, E.Val>:
  match c:
    case E.VCtr{ck, _}:
      pg_walk_loop(1000n, bk, let_env, ck, aq, ak, aB, PGCont{t, aA})
    case _:
      None{}

def pick_goal_for_mat(+bk: C.CBook, let_env: C.IntTrie<E.Val>, mAll: Maybe<&2, E.Val>, t: E.Val, v: E.Val) -> Maybe<&2, E.Val>:
  match mAll:
    case Some{E.VAll{aq, ak, aA, aB}}:
      +w = E.wnf(bk, v)
      pick_goal_ctr(E.opt_val_or(E.lit_step_val(w), w), bk, let_env, aq, ak, aA, aB, t)
    case _:
      None{}

def tree_restore_fs(in_chain: Bool, fs2: List<&2, S.Chain>) -> List<&2, S.Chain>:
  match in_chain fs2:
    case True{} Con{S.Chain{n, cv}, rest}:
      Con{S.Chain{U32.add(n, 1), cv}, rest}
    case _ other:
      other

def tree_leaf_ef_res(efr: E.EFRes, aq: A.Quan, ak: List<&2, U32>, aA: E.Val, aB: E.VClos, T_opt: Maybe<&2, E.Val>, sc: S.Scope, t: E.Val, in_chain: Bool, fs2: List<&2, S.Chain>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match efr:
    case E.EFRes{True{}, fin2}:
      EMRun{ESTree{sc, E.make_eta(t, aq, ak, aA, aB), T_opt, tree_restore_fs(in_chain, fs2)}, ks, S.ss_set_fin(ss, fin2)}
    case E.EFRes{False{}, fin2}:
      EMRun{ESTerm{sc, t, T_opt, True{}}, ks, S.ss_set_fin(ss, fin2)}

def tree_leaf_eta_check(force_eta: Bool, aq: A.Quan, ak: List<&2, U32>, aA: E.Val, aB: E.VClos, +T_opt: Maybe<&2, E.Val>, +sc: S.Scope, t: E.Val, +in_chain: Bool, fs2: List<&2, S.Chain>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match force_eta T_opt sc ss:
    case True{} _ _ _:
      EMRun{ESTree{sc, E.make_eta(t, aq, ak, aA, aB), T_opt, tree_restore_fs(in_chain, fs2)}, ks, ss}
    case False{} Some{+T_val} S.Scope{_, _, _, le, d, _, _, _, _, _, _, _, _, _} S.SafeState{bk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fin, _, _}:
      tree_leaf_ef_res(E.eta_finite(bk, le, fin, T_val, d), aq, ak, aA, aB, Some{T_val}, sc, t, in_chain, fs2, ks, ss)
    case False{} None{} _ _:
      EMRun{ESTerm{sc, t, None{}, True{}}, ks, ss}

def tree_leaf(all_opt: Maybe<&2, E.Val>, v_opt: Maybe<&2, E.Val>, T_opt: Maybe<&2, E.Val>, sc: S.Scope, t: E.Val, +in_chain: Bool, fs2: List<&2, S.Chain>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match all_opt:
    case Some{E.VAll{aq, ak, aA, aB}}:
      force_eta = Bool.or(in_chain, C.maybe_is_some(E.Val, v_opt))
      tree_leaf_eta_check(force_eta, aq, ak, aA, aB, T_opt, sc, t, in_chain, fs2, ks, ss)
    case _:
      match in_chain:
        case True{}:
          EMRun{ESThrow{EEScope{"a match arm with no known type"}}, ks, ss}
        case False{}:
          EMRun{ESTerm{sc, t, T_opt, True{}}, ks, ss}

def tree_empty_if(ok: Bool, l: U32, emp: List<&2, S.O>) -> List<&2, S.O>:
  match ok:
    case True{}:
      Con{S.OApp{1, S.OPrj{S.OEfq{}}, S.OVar{l}}, emp}
    case False{}:
      emp

def opt_all_A(all_opt: Maybe<&2, E.Val>) -> Maybe<&2, E.Val>:
  match all_opt:
    case Some{E.VAll{_, _, aA, _}}:
      Some{aA}
    case _:
      None{}

def opt_all_q(all_opt: Maybe<&2, E.Val>) -> U32:
  match all_opt:
    case Some{E.VAll{aq, _, _, _}}:
      E.quant_u32(aq)
    case _:
      1

def opt_all_emp(all_opt: Maybe<&2, E.Val>, bk: C.CBook, le: C.IntTrie<E.Val>, q: U32, l: U32, emp: List<&2, S.O>) -> List<&2, S.O>:
  match all_opt:
    case Some{E.VAll{_, _, aA, _}}:
      tree_empty_if(Bool.and(U32.is_gt(q, 0), E.no_ctr_left(bk, le, aA)), l, emp)
    case _:
      emp

def opt_all_B_apply(all_opt: Maybe<&2, E.Val>, bk: C.CBook, le: C.IntTrie<E.Val>, yv: E.Val) -> Maybe<&2, E.Val>:
  match all_opt:
    case Some{E.VAll{_, _, _, aB}}:
      Some{E.apply_clos_env(bk, le, aB, yv)}
    case _:
      None{}

def opt_all_lam_ek(all_opt: Maybe<&2, E.Val>, sc: S.Scope, s1: S.Scope, lcl: E.VClos, fs_orig: List<&2, S.Chain>, q: U32, l: U32, wrap_prj: Bool) -> EK:
  match all_opt:
    case Some{E.VAll{aq, ak, aA, aB}}:
      EKTreeLam{sc, s1, lcl, aq, ak, aA, aB, fs_orig, q, l, wrap_prj}
    case _:
      EKTreeLam{sc, s1, lcl, A.QLone{}, C.str_to_bytes("_"), E.VEfq{}, E.CLTerm{0, C.CEfq{}, C.ITEmp{}}, fs_orig, q, l, wrap_prj}

def tree_node_body(+x: E.Val, +all_opt: Maybe<&2, E.Val>, +T_opt: Maybe<&2, E.Val>, +sc: S.Scope, +s1: S.Scope, +q: U32, +wrap_prj: Bool, +fs2: List<&2, S.Chain>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match x sc:
    case E.VLam{lk, _, +lcl} S.Scope{_, _, _, +le, d, +l, _, _, emp, _, _, _, _, _}:
      +bk = S.ss_book(ss)
      emp2 = opt_all_emp(all_opt, bk, le, q, l, emp)
      s2 = S.scope_var(S.scope_set_empty(s1, emp2), opt_all_A(all_opt), True{}, q)
      +yv : E.Val = E.VVar{lk, d}
      g2 = opt_all_B_apply(all_opt, bk, le, yv)
      body = E.apply_clos_env(bk, le, lcl, yv)
      kf = opt_all_lam_ek(all_opt, sc, s1, lcl, tree_restore_fs(wrap_prj, fs2), q, l, wrap_prj)
      EMRun{ESTree{s2, body, g2, fs2}, Con{kf, ks}, ss}
    case other_mat S.Scope{_, _, _, _, _, _, _, _, _, _, _, _, dry, again}:
      dry1 = Bool.or(dry, again)
      kf : EK = EKTreeMatDry{sc, s1, other_mat, T_opt, fs2, wrap_prj, q}
      EMRun{ESSwi{S.scope_set_dry(s1, dry1), other_mat, T_opt, fs2, Nil{}}, Con{kf, ks}, ss}

def tree_s1(in_chain: Bool, +sc: S.Scope) -> S.Scope:
  match in_chain:
    case True{}:
      sc
    case False{}:
      S.scope_set_cols(sc, S.sc_cols_tail(sc))

def tree_node_check(is_nd: Bool, v_opt: Maybe<&2, E.Val>, x: E.Val, T_opt: Maybe<&2, E.Val>, +all_opt: Maybe<&2, E.Val>, +sc: S.Scope, t: E.Val, +in_chain: Bool, fs2: List<&2, S.Chain>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match is_nd:
    case False{}:
      tree_leaf(all_opt, v_opt, T_opt, sc, t, in_chain, fs2, ks, ss)
    case True{}:
      tree_node_body(x, all_opt, T_opt, sc, tree_s1(in_chain, sc), opt_all_q(all_opt), in_chain, fs2, ks, ss)

def tree_pick_res(pr: E.PickRes, h_goal: Maybe<&2, E.Val>, +sc: S.Scope, fs2: List<&2, S.Chain>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match pr:
    case E.PickErr{}:
      EMRun{ESThrow{EEScope{"a specialized argument that is not a constructor"}}, ks, ss}
    case E.PickOk{h, vs}:
      cols2 = S.app_cols(S.vals_to_some_cols(vs, Nil{}), S.sc_cols_tail(sc))
      EMRun{ESTree{S.scope_set_cols(sc, cols2), h, h_goal, fs2}, ks, ss}

def tree_spec_lam_goal(all_opt: Maybe<&2, E.Val>, +bk: C.CBook, le: C.IntTrie<E.Val>, +v: E.Val) -> Maybe<&2, E.Val>:
  match all_opt:
    case Some{E.VAll{_, _, +aA, aB}}:
      Some{E.apply_clos_env(bk, le, aB, lam_typed_if_lam(E.force_head(v), bk, v, aA))}
    case _:
      None{}

def tree_spec_check(v_opt: Maybe<&2, E.Val>, +x: E.Val, T_opt: Maybe<&2, E.Val>, +all_opt: Maybe<&2, E.Val>, +sc: S.Scope, t: E.Val, in_chain: Bool, fs2: List<&2, S.Chain>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match v_opt x:
    case Some{+v} E.VLam{lk, _, lcl}:
      +bk = S.ss_book(ss)
      +le = S.sc_let_env(sc)
      sc2 = S.scope_bind(S.scope_set_cols(sc, S.sc_cols_tail(sc)), S.OEfq{}, opt_all_A(all_opt), Some{v}, Some{v})
      g2 = tree_spec_lam_goal(all_opt, bk, le, v)
      EMRun{ESTree{sc2, E.apply_clos_env(bk, le, lcl, E.VVar{lk, S.sc_d(sc)}), g2, fs2}, ks, ss}
    case Some{+v} E.VMat{mk, mh, mm}:
      +bk = S.ss_book(ss)
      +xm : E.Val = E.VMat{mk, mh, mm}
      tree_pick_res(E.pick_arm(bk, xm, v), pick_goal_for_mat(bk, S.sc_let_env(sc), all_opt, xm, v), sc, fs2, ks, ss)
    case Some{+v} E.VEfq{}:
      tree_pick_res(E.pick_arm(S.ss_book(ss), E.VEfq{}, v), None{}, sc, fs2, ks, ss)
    case _ _:
      tree_node_check(E.is_node_val(x), v_opt, x, T_opt, all_opt, sc, t, in_chain, fs2, ks, ss)

def tree_v_opt(in_chain: Bool, sc: S.Scope) -> Maybe<&2, E.Val>:
  match in_chain:
    case True{}:
      None{}
    case False{}:
      S.sc_cols_head(sc)

def tree_open_dispatch(or: E.OpenRes, +sc: S.Scope, t: E.Val, goal: Maybe<&2, E.Val>, +in_chain: Bool, fs2: List<&2, S.Chain>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match or:
    case E.OpenRes{x, mT}:
      +T_opt = opt_first(mT, goal)
      all_opt = all_of_opt(S.ss_book(ss), S.sc_let_env(sc), T_opt)
      tree_spec_check(tree_v_opt(in_chain, sc), x, T_opt, all_opt, sc, t, in_chain, fs2, ks, ss)

def tree_chain_if(is_z: Bool, sc: S.Scope, +t: E.Val, goal: Maybe<&2, E.Val>, n: U32, cv: List<&2, U32>, fs_rest: List<&2, S.Chain>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match is_z:
    case True{}:
      EMRun{ESConvoy{sc, cv, CCUnitTree{t, goal, fs_rest}}, Con{EKTreeUnit{}, ks}, ss}
    case False{}:
      fs2 : List<&2, S.Chain> = Con{S.Chain{U32.sub(n, 1), cv}, fs_rest}
      tree_open_dispatch(E.open_val(t), sc, t, goal, True{}, fs2, ks, ss)

def step_tree(sc: S.Scope, +t: E.Val, goal: Maybe<&2, E.Val>, fs: List<&2, S.Chain>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match fs:
    case Con{S.Chain{+n, cv}, fs_rest}:
      tree_chain_if(U32.is_eq(n, 0), sc, t, goal, n, cv, fs_rest, ks, ss)
    case Nil{}:
      tree_open_dispatch(E.open_val(t), sc, t, goal, False{}, Nil{}, ks, ss)

# ---- Convoy Bind ----

def gbr_tld(mt: Maybe<&2, C.CTLD>, s2: S.Scope, m: List<&2, U32>, +lead: List<&2, E.Val>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mt:
    case None{}:
      EMRun{ESThrow{EEScope{"missing group member in body"}}, ks, ss}
    case Some{+tld}:
      n_open = E.u32_max(E.tld_arity(tld), E.len_vals(lead))
      T0 : E.Val = E.VThunk{E.tld_type(tld), C.ITEmp{}}
      cols = S.vals_to_some_cols(lead, Nil{})
      EMRun{ESTeleOpen{s2, T0, cols, n_open, Nil{}, Nil{}}, Con{EKGroupBodyRest{m, lead}, ks}, ss}

def step_group_body_rest(s2: S.Scope, +m: List<&2, U32>, lead: List<&2, E.Val>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  gbr_tld(E.tld_get(S.ss_book(ss), m), s2, m, lead, ks, ss)

def convoy_done_cont(cont: ConvoyCont, sc: S.Scope, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match cont sc:
    case CCUnitTree{t, goal, fs_rest} _:
      EMRun{ESTree{sc, t, goal, fs_rest}, ks, ss}
    case CCEfqEmpty{} S.Scope{_, _, _, _, _, _, _, _, Con{e0, _}, _, _, _, _, _}:
      EMRun{ESRetO{e0}, ks, ss}
    case CCEfqEmpty{} _:
      EMRun{ESRetO{S.OEfq{}}, ks, ss}
    case CCDefaultArm{t_body, goal, fs} _:
      EMRun{ESTree{sc, t_body, goal, fs}, ks, ss}
    case CCGroupArm{m, lead} _:
      step_group_body_rest(sc, m, lead, ks, ss)

def step_convoy(+sc: S.Scope, cv: List<&2, U32>, cont: ConvoyCont, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match sc cv:
    case _ Nil{}:
      convoy_done_cont(cont, sc, ks, ss)
    case S.Scope{_, _, _, _, _, +l, _, _, _, _, kq, _, _, _} Con{+c0, cv_rest}:
      +q = S.kq_get(kq, c0)
      sc2 = S.scope_move(S.scope_hide(sc, True{}, q), c0, l)
      EMRun{ESConvoy{sc2, cv_rest, cont}, Con{EKConvoyLam{q, l}, ks}, ss}

# ---- Swi ----

type SwiGoals is Data:
  SwiGoals{hT: Maybe<&2, E.Val>, mT: Maybe<&2, E.Val>}

def swi_goals_wnf(wA: E.Val, +bk: C.CBook, +let_env: C.IntTrie<E.Val>, aq: A.Quan, ak: List<&2, U32>, +aB: E.VClos, +ck: List<&2, U32>, cT: C.CTerm) -> SwiGoals:
  match wA:
    case E.VADT{dk, +dxs, dr}:
      u = E.tele_fill_env(dxs, bk, let_env, E.VThunk{cT, C.ITEmp{}})
      hT = E.make_goal(bk, let_env, ck, u, aB)
      mT : E.Val = E.VAll{aq, ak, E.VADT{dk, dxs, Con{ck, dr}}, aB}
      SwiGoals{Some{hT}, Some{mT}}
    case _:
      SwiGoals{None{}, None{}}

def swi_goals(+bk: C.CBook, +let_env: C.IntTrie<E.Val>, all_opt: Maybe<&2, E.Val>, ck: List<&2, U32>, cT: C.CTerm) -> SwiGoals:
  match all_opt:
    case Some{E.VAll{aq, ak, aA, aB}}:
      swi_goals_wnf(E.wnf_env(bk, let_env, aA), bk, let_env, aq, ak, aB, ck, cT)
    case _:
      SwiGoals{None{}, None{}}

def swi_dead_mm(hmm: E.Val, bk: C.CBook, let_env: C.IntTrie<E.Val>, mA: E.Val) -> Bool:
  match hmm:
    case E.VMat{_, _, _}:
      False{}
    case _:
      E.no_ctr_left(bk, let_env, mA)

def swi_is_dead(bk: C.CBook, let_env: C.IntTrie<E.Val>, mT: Maybe<&2, E.Val>, mm: E.Val) -> Bool:
  match mT:
    case Some{E.VAll{_, _, mA, _}}:
      swi_dead_mm(E.force_head(mm), bk, let_env, mA)
    case _:
      False{}

def swi_pick_mm(dead: Bool, mm: E.Val) -> E.Val:
  match dead:
    case True{}:
      E.VEfq{}
    case False{}:
      mm

def swi_mat_after_goals(sg: SwiGoals, bk: C.CBook, le: C.IntTrie<E.Val>, mk: List<&2, U32>, cn: U32, mh: E.Val, +mm: E.Val, +sc: S.Scope, +fs: List<&2, S.Chain>, +cv: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match sg:
    case SwiGoals{hT, +mT}:
      xm2 = swi_pick_mm(swi_is_dead(bk, le, mT, mm), mm)
      kf : EK = EKSwiMatH{sc, S.name_tt(mk), xm2, mT, fs, cv}
      EMRun{ESTree{sc, mh, hT, Con{S.Chain{cn, cv}, fs}}, Con{kf, ks}, ss}

def swi_mat_ctr(mc: Maybe<&2, C.CCtrInfo>, mk: List<&2, U32>, mh: E.Val, mm: E.Val, all_opt: Maybe<&2, E.Val>, +sc: S.Scope, fs: List<&2, S.Chain>, cv: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match mc:
    case None{}:
      EMRun{ESThrow{EEScope{"an unknown constructor"}}, ks, ss}
    case Some{C.CCtrInfo{ck, cn, cT, _}}:
      +bk = S.ss_book(ss)
      +le = S.sc_let_env(sc)
      swi_mat_after_goals(swi_goals(bk, le, all_opt, ck, cT), bk, le, mk, cn, mh, mm, sc, fs, cv, ks, ss)

def swi_efq_check(use_efq: Bool, q: U32, +sc: S.Scope, cv: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match use_efq:
    case True{}:
      EMRun{ESRetO{S.OEfq{}}, ks, ss}
    case False{}:
      sc2 = S.scope_hide(S.scope_hide(sc, False{}, 0), False{}, 0)
      EMRun{ESConvoy{sc2, cv, CCEfqEmpty{}}, Con{EKSwiDefLam{q, S.sc_D(sc)}, ks}, ss}

def swi_empty_is_nil(emp: List<&2, S.O>) -> Bool:
  match emp:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def swi_def_empty_if(ok: Bool, l: U32, emp: List<&2, S.O>) -> List<&2, S.O>:
  match ok:
    case True{}:
      Con{S.OApp{1, S.OEfq{}, S.OVar{l}}, emp}
    case False{}:
      emp

def swi_dispatch(x: E.Val, all_opt: Maybe<&2, E.Val>, +sc: S.Scope, t: E.Val, fs: List<&2, S.Chain>, cv: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match x all_opt sc:
    case E.VEfq{} Some{E.VAll{aq, _, aA, _}} S.Scope{_, _, _, le, _, _, _, _, emp, _, _, _, _, _}:
      use_efq = Bool.or(E.no_ctr_left(S.ss_book(ss), le, aA), swi_empty_is_nil(emp))
      swi_efq_check(use_efq, E.quant_u32(aq), sc, cv, ks, ss)
    case E.VEfq{} _ _:
      EMRun{ESRetO{S.OEfq{}}, ks, ss}
    case E.VMat{+mk, mh, mm} _ _:
      swi_mat_ctr(E.ctr_get(S.ss_book(ss), mk), mk, mh, mm, all_opt, sc, fs, cv, ks, ss)
    case E.VLam{fk, _, fcl} Some{E.VAll{aq, _, +aA, aB}} S.Scope{_, _, _, +le, d, +l, _, _, emp, _, _, _, _, _}:
      +bk = S.ss_book(ss)
      +q = E.quant_u32(aq)
      emp2 = swi_def_empty_if(Bool.and(U32.is_gt(q, 0), E.no_ctr_left(bk, le, aA)), l, emp)
      s2 = S.scope_add_tag(S.scope_set_empty(S.scope_hide(S.scope_hide(sc, True{}, q), True{}, q), emp2), l)
      s3 = S.scope_bind(s2, S.OTup{1, S.OVar{l}, S.OVar{U32.add(l, 1)}}, Some{aA}, None{}, None{})
      +yv : E.Val = E.VVar{fk, d}
      EMRun{ESConvoy{s3, cv, CCDefaultArm{E.apply_clos_env(bk, le, fcl, yv), Some{E.apply_clos_env(bk, le, aB, yv)}, fs}}, Con{EKSwiDefLam{q, l}, ks}, ss}
    case _ Some{E.VAll{+aq, +ak, +aA, +aB}} S.Scope{_, _, _, +le, d, +l, _, _, emp, _, _, _, _, _}:
      +bk = S.ss_book(ss)
      +q = E.quant_u32(aq)
      emp2 = swi_def_empty_if(Bool.and(U32.is_gt(q, 0), E.no_ctr_left(bk, le, aA)), l, emp)
      s2 = S.scope_add_tag(S.scope_set_empty(S.scope_hide(S.scope_hide(sc, True{}, q), True{}, q), emp2), l)
      s3 = S.scope_bind(s2, S.OTup{1, S.OVar{l}, S.OVar{U32.add(l, 1)}}, Some{aA}, None{}, None{})
      +yv : E.Val = E.VVar{ak, d}
      t_ann : E.Val = E.typed_val(t, Some{E.VAll{aq, ak, aA, aB}})
      EMRun{ESConvoy{s3, cv, CCDefaultArm{E.VApp{t_ann, yv}, Some{E.apply_clos_env(bk, le, aB, yv)}, fs}}, Con{EKSwiDefLam{q, l}, ks}, ss}
    case _ _ _:
      EMRun{ESThrow{EEScope{"a default arm with no known type"}}, ks, ss}

def swi_open(or: E.OpenRes, +sc: S.Scope, t: E.Val, goal: Maybe<&2, E.Val>, fs: List<&2, S.Chain>, cv: List<&2, U32>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match or:
    case E.OpenRes{x, mU}:
      all_opt = all_of_opt(S.ss_book(ss), S.sc_let_env(sc), opt_first(mU, goal))
      swi_dispatch(x, all_opt, sc, t, fs, cv, ks, ss)

def step_swi(sc: S.Scope, +t: E.Val, goal: Maybe<&2, E.Val>, fs: List<&2, S.Chain>, cv: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  swi_open(E.open_val(t), sc, t, goal, fs, cv, ks, ss)

# ---- Term, Spine, Ctr, Word, Rwt ----

def is_ctr_or_lit(x: E.Val) -> Bool:
  match x:
    case E.VCtr{_, _}:
      True{}
    case E.VLitNat{_}:
      True{}
    case E.VLitU32{_}:
      True{}
    case E.VLitF32{_}:
      True{}
    case E.VLitStr{_}:
      True{}
    case _:
      False{}

def sc_keep_sub_if(keep: Bool, sc0: S.Scope) -> S.Scope:
  match keep:
    case True{}:
      sc0
    case False{}:
      S.scope_set_sub(sc0, False{})

def term_var_m(mb: Maybe<&2, S.Bind>, sc0: S.Scope, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mb:
    case None{}:
      EMRun{ESThrow{EEScope{"a free variable"}}, ks, ss}
    case Some{S.Bind{bo, bT, bv}}:
      match bv:
        case Some{val}:
          EMRun{ESTerm{sc0, val, bT, live}, ks, ss}
        case None{}:
          EMRun{ESRetO{bo}, ks, ss}

def term_adt_m(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, xs: List<&2, E.Val>, sc: S.Scope, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mt:
    case Some{C.CADTDecl{_, _, T, _, _}}:
      EMRun{ESArgs{sc, True{}, k, S.OEfq{}, Some{E.VThunk{T, C.ITEmp{}}}, xs, live}, ks, ss}
    case _:
      EMRun{ESThrow{EEScope{"an unknown datatype"}}, ks, ss}

def tld_is_base_adt(mt: Maybe<&2, C.CTLD>) -> Bool:
  match mt:
    case Some{C.CADTDecl{_, _, _, _, True{}}}:
      True{}
    case _:
      False{}

def nat_is_base(bk: C.CBook) -> Bool:
  tld_is_base_adt(E.tld_get(bk, C.str_to_bytes("Nat")))

def term_lit_step(mv: Maybe<&2, E.Val>, sc: S.Scope, T_opt: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mv:
    case Some{v}:
      EMRun{ESTerm{sc, v, T_opt, live}, ks, ss}
    case None{}:
      EMRun{ESThrow{EEScope{"invalid literal"}}, ks, ss}

def term_nat_big(is_big: Bool, +n: U32, sc: S.Scope, T_opt: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match is_big:
    case True{}:
      q = U32.div(n, 4096)
      r = U32.mod(n, 4096)
      mul : E.Val = E.VApp{E.VApp{E.VRef{C.str_to_bytes("Nat.mul"), False{}}, E.VLitNat{q}}, E.VLitNat{4096}}
      add : E.Val = E.VApp{E.VApp{E.VRef{C.str_to_bytes("Nat.add"), False{}}, mul}, E.VLitNat{r}}
      EMRun{ESTerm{sc, add, T_opt, live}, ks, ss}
    case False{}:
      term_lit_step(E.lit_step_val(E.VLitNat{n}), sc, T_opt, live, ks, ss)

def term_spine_x_if(short: Bool, sc: S.Scope, k: List<&2, U32>, T: C.CTerm, xs: List<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match short:
    case True{}:
      EMRun{ESThrow{EEScope{"a template short of its ~ arguments"}}, ks, ss}
    case False{}:
      EMRun{ESArgs{sc, True{}, k, S.OEfq{}, Some{E.VThunk{T, C.ITEmp{}}}, xs, live}, ks, ss}

def term_spine_ref(mt: Maybe<&2, C.CTLD>, sc: S.Scope, k: List<&2, U32>, +xs: List<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mt:
    case None{}:
      EMRun{ESThrow{EEScope{"an unknown name"}}, ks, ss}
    case Some{C.CDefDecl{_, x, T, _, _, _, _, _, _}}:
      term_spine_x_if(U32.is_lt(E.len_vals(xs), x), sc, k, T, xs, live, ks, ss)
    case Some{C.CADTDecl{_, _, T, _, _}}:
      EMRun{ESArgs{sc, True{}, k, S.OEfq{}, Some{E.VThunk{T, C.ITEmp{}}}, xs, live}, ks, ss}

def term_spine_head(or: E.OpenRes, +sc: S.Scope, +h: E.Val, xs: List<&2, E.Val>, +live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match or:
    case E.OpenRes{E.VRef{+rk, _}, _}:
      term_spine_ref(E.tld_get(S.ss_book(ss), rk), sc, rk, xs, live, ks, ss)
    case E.OpenRes{E.VVar{_, lvl}, _}:
      +U = C.it_get(E.Val, S.sc_ty_env(sc), lvl)
      EMRun{ESTerm{sc, h, U, live}, Con{EKTermSpineNonRef{sc, U, xs, live}, ks}, ss}
    case E.OpenRes{_, mT}:
      +U = opt_first(mT, E.synth_val(S.ss_book(ss), S.sc_let_env(sc), S.sc_ty_env(sc), h))
      EMRun{ESTerm{sc, h, U, live}, Con{EKTermSpineNonRef{sc, U, xs, live}, ks}, ss}

def term_spine_ua(ua: E.UnappRes, sc: S.Scope, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ua:
    case E.UnappRes{+h, xs}:
      term_spine_head(E.open_val(h), sc, h, xs, live, ks, ss)

def term_word_after_fresh(fr: S.FreshRes, +key: List<&2, U32>, ck: List<&2, U32>, cf: List<&2, U32>, +w: U32, ks: List<&2, EK>) -> EMach:
  match fr:
    case S.FreshRes{+k, S.SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}}:
      ss2 : S.SafeState = S.SafeState{book, mb, out_rev, C.nm_set(List<&2, U32>, names, key, k), Con{key, name_keys}, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}
      wt : E.Val = E.VCtr{ck, Con{E.VThunk{F.word_to_term(w), C.ITEmp{}}, Nil{}}}
      EMRun{ESTerm{S.scope_set_sub(S.scope_nil(Nil{}), True{}), wt, None{}, True{}}, Con{EKWordRefEmit{k, cf, w}, ks}, ss2}

def term_word_cached(mk: Maybe<&2, List<&2, U32>>, key: List<&2, U32>, +ck: List<&2, U32>, cf: List<&2, U32>, +w: U32, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mk:
    case Some{k}:
      EMRun{ESRetO{S.ORef{k}}, ks, ss}
    case None{}:
      base = C.rev_u32_app(ck, C.rev_u32_app(C.str_to_bytes(".lit"), C.str_to_bytes(C.u32_show(w))))
      term_word_after_fresh(S.st_fresh(ss, base), key, ck, cf, w, ks)

def term_word_arity_if(is_z: Bool, +ck: List<&2, U32>, cf: List<&2, U32>, +w: U32, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match is_z ss:
    case False{} _:
      EMRun{ESThrow{EEScope{"a word literal of a parameterized datatype"}}, ks, ss}
    case True{} S.SafeState{_, _, _, names, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      +key = C.rev_u32_app(C.str_to_bytes("\tword "), C.rev_u32_app(ck, Con{32, C.str_to_bytes(C.u32_show(w))}))
      term_word_cached(C.nm_get(List<&2, U32>, names, key), key, ck, cf, w, ks, ss)

def ctr_params_wnf(wT: E.Val, fam_n: U32) -> List<&2, E.Val>:
  match wT:
    case E.VADT{_, txs, _}:
      txs
    case _:
      make_dummy_params(fam_n)

def ctr_params_of(is_z: Bool, T_opt: Maybe<&2, E.Val>, bk: C.CBook, le: C.IntTrie<E.Val>, fam_n: U32) -> List<&2, E.Val>:
  match is_z T_opt:
    case True{} _:
      Nil{}
    case False{} Some{T}:
      ctr_params_wnf(E.wnf_env(bk, le, T), fam_n)
    case False{} None{}:
      make_dummy_params(fam_n)

def term_ctr_fields_start(+fam_n: U32, +sc: S.Scope, ck: List<&2, U32>, cT: C.CTerm, xs: List<&2, E.Val>, T_opt: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  +bk = S.ss_book(ss)
  +le = S.sc_let_env(sc)
  ps = ctr_params_of(U32.is_eq(fam_n, 0), T_opt, bk, le, fam_n)
  F0 = E.tele_fill_env(ps, bk, le, E.VThunk{cT, C.ITEmp{}})
  EMRun{ESCtrFields{sc, F0, xs, live, Con{S.QArg{1, S.OLab{S.name_tt(ck)}}, Nil{}}}, ks, ss}

def term_ctr_word(sub: Bool, mw: Maybe<&2, U32>, +fam_n: U32, sc: S.Scope, +ck: List<&2, U32>, cT: C.CTerm, cf: List<&2, U32>, xs: List<&2, E.Val>, T_opt: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match sub mw:
    case False{} Some{w}:
      term_word_arity_if(U32.is_eq(fam_n, 0), ck, cf, w, ks, ss)
    case _ _:
      term_ctr_fields_start(fam_n, sc, ck, cT, xs, T_opt, live, ks, ss)

def term_ctr_fam(mt: Maybe<&2, C.CTLD>, +sc: S.Scope, +ck: List<&2, U32>, cT: C.CTerm, cf: List<&2, U32>, +xs: List<&2, E.Val>, T_opt: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mt:
    case Some{C.CADTDecl{fam_n, _, _, _, _}}:
      term_ctr_word(S.sc_sub(sc), E.word_from_val(E.VCtr{ck, xs}), fam_n, sc, ck, cT, cf, xs, T_opt, live, ks, ss)
    case _:
      EMRun{ESThrow{EEScope{"an unknown constructor family"}}, ks, ss}

def term_ctr_info(mc: Maybe<&2, C.CCtrInfo>, sc: S.Scope, ck: List<&2, U32>, xs: List<&2, E.Val>, T_opt: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match mc:
    case None{}:
      EMRun{ESThrow{EEScope{"an unknown constructor"}}, ks, ss}
    case Some{C.CCtrInfo{_, _, cT, +cf}}:
      term_ctr_fam(E.tld_get(S.ss_book(ss), cf), sc, ck, cT, cf, xs, T_opt, live, ks, ss)

def open_type_or_synth(or: E.OpenRes, bk: C.CBook, +sc: S.Scope, v: E.Val) -> Maybe<&2, E.Val>:
  match or:
    case E.OpenRes{_, Some{T}}:
      Some{T}
    case E.OpenRes{_, None{}}:
      E.synth_val(bk, S.sc_let_env(sc), S.sc_ty_env(sc), v)

def term_app_after_bh(or: E.OpenRes, sc: S.Scope, t2: E.Val, T_opt: Maybe<&2, E.Val>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match or:
    case E.OpenRes{E.VApp{_, _}, _}:
      term_spine_ua(E.unapply_val(t2), sc, False{}, ks, ss)
    case _:
      EMRun{ESTerm{sc, t2, T_opt, False{}}, ks, ss}

def term_app_step(live: Bool, +sc: S.Scope, +t: E.Val, T_opt: Maybe<&2, E.Val>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match live:
    case True{}:
      term_spine_ua(E.unapply_val(t), sc, True{}, ks, ss)
    case False{}:
      +t2 = E.beta_head_val(S.ss_book(ss), S.sc_let_env(sc), t)
      term_app_after_bh(E.open_val(t2), sc, t2, T_opt, ks, ss)

def term_dispatch(x: E.Val, T_opt: Maybe<&2, E.Val>, +sc0: S.Scope, +sc: S.Scope, t: E.Val, +live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match x sc:
    case E.VVar{_, lvl} S.Scope{c, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      term_var_m(C.it_get(S.Bind, c, lvl), sc0, live, ks, ss)
    case E.VRef{_, _} _:
      term_spine_ua(E.unapply_val(t), sc, live, ks, ss)
    case E.VApp{_, _} _:
      term_app_step(live, sc, t, T_opt, ks, ss)
    case E.VADT{+k, xs, _} _:
      term_adt_m(E.tld_get(S.ss_book(ss), k), k, xs, sc, live, ks, ss)
    case E.VTyp{g} _:
      EMRun{ESTerm{sc, g, None{}, False{}}, Con{EKTermTyp{}, ks}, ss}
    case E.VAll{aq, ak, +aA, aB} _:
      EMRun{ESTerm{sc, aA, None{}, False{}}, Con{EKTermAll1{sc, E.quant_u32(aq), S.sc_D(sc), ak, aA, aB}, ks}, ss}
    case E.VLam{_, _, _} _:
      EMRun{ESTree{S.scope_set_cols(sc, Nil{}), t, T_opt, Nil{}}, ks, ss}
    case E.VMat{_, _, _} _:
      EMRun{ESTree{S.scope_set_cols(sc, Nil{}), t, T_opt, Nil{}}, ks, ss}
    case E.VEfq{} _:
      EMRun{ESTree{S.scope_set_cols(sc, Nil{}), t, T_opt, Nil{}}, ks, ss}
    case E.VLet{+lks, +lids, +lqs, +vs, f_body, f_env} _:
      EMRun{ESLet{sc, sc, lks, lids, lqs, vs, f_body, f_env, T_opt, live, C.ITEmp{}, 0, Nil{}, lks, lids, lqs, vs}, ks, ss}
    case E.VCtr{+ck, xs} _:
      term_ctr_info(E.ctr_get(S.ss_book(ss), ck), sc, ck, xs, T_opt, live, ks, ss)
    case E.VLitNat{+n} _:
      term_nat_big(Bool.and(U32.is_gt(n, 4096), nat_is_base(S.ss_book(ss))), n, sc, T_opt, live, ks, ss)
    case E.VLitU32{n} _:
      term_lit_step(E.lit_step_val(E.VLitU32{n}), sc, T_opt, live, ks, ss)
    case E.VLitF32{bits} _:
      term_lit_step(E.lit_step_val(E.VLitF32{bits}), sc, T_opt, live, ks, ss)
    case E.VLitStr{cs} _:
      term_lit_step(E.lit_step_val(E.VLitStr{cs}), sc, T_opt, live, ks, ss)
    case E.VEql{a, b, +T} _:
      EMRun{ESArgTerm{sc, a, T, False{}}, Con{EKTermEql1{sc, b, T}, ks}, ss}
    case E.VRfl{} _:
      EMRun{ESRetO{S.ORfl{}}, ks, ss}
    case E.VRwt{+e_v, p_v, f_v} _:
      +E0 = open_type_or_synth(E.open_val(e_v), S.ss_book(ss), sc, e_v)
      EMRun{ESTerm{sc, e_v, E0, live}, Con{EKRwtEv{sc, E0, p_v, f_v, T_opt, live}, ks}, ss}
    case E.VQnt{} _:
      EMRun{ESRetO{S.OEnu{S.o_qs()}}, ks, ss}
    case E.VQua{q} _:
      EMRun{ESRetO{S.OLab{S.q_lab_str(E.quant_u32(q))}}, ks, ss}
    case E.VMin{a, b} _:
      EMRun{ESTerm{sc, a, None{}, live}, Con{EKTermMin1{sc, b, live}, ks}, ss}
    case E.VHol{_} _:
      EMRun{ESThrow{EEScope{"a hole"}}, ks, ss}
    case _ _:
      EMRun{ESThrow{EEScope{"an unsupported term"}}, ks, ss}

def term_open(or: E.OpenRes, +sc0: S.Scope, t: E.Val, goal: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match or:
    case E.OpenRes{+x, mT}:
      term_dispatch(x, opt_first(mT, goal), sc0, sc_keep_sub_if(is_ctr_or_lit(x), sc0), t, live, ks, ss)

def step_term(sc0: S.Scope, +t: E.Val, goal: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  term_open(E.open_val(t), sc0, t, goal, live, ks, ss)

# ---- ESArgs, ESPass, ESArgTerm, ESCtrFields, ESLet, ESAnn ----

type ArgsTeleRes is Data:
  ATOk{ps: List<&2, ArgEntry>, U: Maybe<&2, E.Val>}
  ATErr{err: ElabErr}

type ATSt is Data:
  ATCont{xs: List<&2, E.Val>, j: U32, mU: Maybe<&2, E.Val>, acc: List<&2, ArgEntry>}
  ATDone{res: ArgsTeleRes}

def at_closed_m(mv: Maybe<&2, E.Val>, q: U32, +fA: E.Val, fB: E.VClos, x: E.Val, rest: List<&2, E.Val>, +bk: C.CBook, sc: S.Scope, j: U32, acc: List<&2, ArgEntry>) -> ATSt:
  match mv:
    case None{}:
      ATDone{ATErr{EEOpen{"a template argument that depends on a run-time value"}}}
    case Some{+v}:
      +v_ann : E.Val = lam_typed_if_lam(E.force_head(v), bk, v, fA)
      U2 = E.apply_clos_env(bk, S.sc_let_env(sc), fB, v_ann)
      ATCont{rest, U32.add(j, 1), Some{U2}, Con{ArgEntry{q, x, fA, Some{v_ann}}, acc}}

def at_spec_if(is_spec: Bool, q: U32, fA: E.Val, fB: E.VClos, +x: E.Val, rest: List<&2, E.Val>, +bk: C.CBook, +sc: S.Scope, j: U32, acc: List<&2, ArgEntry>) -> ATSt:
  match is_spec sc:
    case False{} _:
      U2 = E.apply_clos_env(bk, S.sc_let_env(sc), fB, x)
      ATCont{rest, U32.add(j, 1), Some{U2}, Con{ArgEntry{q, x, fA, None{}}, acc}}
    case True{} S.Scope{_, _, spec_env, le, d, _, _, _, _, _, _, _, _, _}:
      at_closed_m(E.closed_val_env(bk, le, spec_env, d, x), q, fA, fB, x, rest, bk, sc, j, acc)

def at_wnf_m(wF: E.Val, x: E.Val, rest: List<&2, E.Val>, bk: C.CBook, sc: S.Scope, nx: U32, +j: U32, acc: List<&2, ArgEntry>) -> ATSt:
  match wF:
    case E.VAll{fq, _, fA, fB}:
      at_spec_if(U32.is_lt(j, nx), E.quant_u32(fq), fA, fB, x, rest, bk, sc, j, acc)
    case _:
      ATDone{ATErr{EEScope{"an application past its head's known type"}}}

def args_tele_loop(fuel: Nat, +bk: C.CBook, +sc: S.Scope, +nx: U32, st: ATSt) -> ArgsTeleRes:
  match fuel:
    case 0n:
      ATErr{EEScope{"args telescope out of fuel"}}
    case 1n+fl:
      match st:
        case ATDone{r}:
          r
        case ATCont{xs, j, mU, acc}:
          match xs mU:
            case Nil{} _:
              ATOk{rev_arg_entries(acc, Nil{}), mU}
            case Con{_, _} None{}:
              ATErr{EEScope{"an application past its head's known type"}}
            case Con{x, rest} Some{U}:
              args_tele_loop(fl, bk, sc, nx, at_wnf_m(E.wnf_env(bk, S.sc_let_env(sc), U), x, rest, bk, sc, nx, j, acc))

def group_call_check(bad: Bool, sc: S.Scope, g: S.Group, m: List<&2, U32>, +pfx: List<&2, ArgEntry>, sfx: List<&2, ArgEntry>, U_ret: Maybe<&2, E.Val>, +live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match bad g U_ret:
    case True{} _ _:
      EMRun{ESThrow{EEScope{"a partial or specialized call to a mutually recursive def"}}, ks, ss}
    case False{} _ None{}:
      EMRun{ESThrow{EEScope{"group call with no return type"}}, ks, ss}
    case False{} S.Group{+gk, ms, gqs} Some{R}:
      cols = args_to_cols(pfx, Nil{})
      EMRun{ESItemRef{Con{9, gk}, cols, live}, Con{EKGroupCallRef{sc, S.Group{gk, ms, gqs}, m, pfx, sfx, R, live}, ks}, ss}

def args_group_split(sp: ArgSplit, sc: S.Scope, g: S.Group, head_k: List<&2, U32>, ps_len: U32, need: U32, U_ret: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match sp:
    case ArgSplit{pfx, +sfx}:
      bad = Bool.or(U32.is_lt(ps_len, need), args_any_spec(sfx))
      group_call_check(bad, sc, g, head_k, pfx, sfx, U_ret, live, ks, ss)

def args_ref_group(mg: Maybe<&2, S.Group>, sc: S.Scope, +head_k: List<&2, U32>, +ps: List<&2, ArgEntry>, U_ret: Maybe<&2, E.Val>, +live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match mg:
    case None{}:
      EMRun{ESItemRef{head_k, args_to_cols(ps, Nil{}), live}, Con{EKArgsRefDone{sc, ps, live}, ks}, ss}
    case Some{S.Group{gk, ms, +gqs}}:
      +n = C.len_u32(gqs)
      need = E.u32_max(E.ref_arity_in(S.ss_book(ss), head_k), n)
      args_group_split(split_args(ps, n), sc, S.Group{gk, ms, gqs}, head_k, len_arg_entries_go(ps, 0), need, U_ret, live, ks, ss)

def args_after_tele(atr: ArgsTeleRes, +sc: S.Scope, is_ref: Bool, +head_k: List<&2, U32>, head_o: S.O, mT: Maybe<&2, E.Val>, xs: List<&2, E.Val>, +live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match atr is_ref ss:
    case ATErr{err} _ _:
      EMRun{ESThrow{err}, ks, ss}
    case ATOk{ps, _} False{} _:
      EMRun{ESPass{sc, None{}, ps, Nil{}, live, Nil{}}, Con{EKArgsApply{head_o}, ks}, ss}
    case ATOk{ps, U_ret} True{} S.SafeState{_, _, _, _, _, _, _, _, _, _, groups, _, _, _, _, _, _, _, _}:
      kf : EK = EKArgsCatch{sc, True{}, head_k, head_o, mT, xs, live}
      args_ref_group(C.nm_get(S.Group, groups, head_k), sc, head_k, ps, U_ret, live, Con{kf, ks}, ss)

def opt_tld_x(mt: Maybe<&2, C.CTLD>) -> U32:
  match mt:
    case Some{tld}:
      S.tld_x(tld)
    case None{}:
      0

def ref_x_if(is_ref: Bool, bk: C.CBook, k: List<&2, U32>) -> U32:
  match is_ref:
    case False{}:
      0
    case True{}:
      opt_tld_x(E.tld_get(bk, k))

def step_args(+sc: S.Scope, +is_ref: Bool, +head_k: List<&2, U32>, head_o: S.O, +mT: Maybe<&2, E.Val>, +xs: List<&2, E.Val>, live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  +bk = S.ss_book(ss)
  nx = ref_x_if(is_ref, bk, head_k)
  args_after_tele(args_tele_loop(10000n, bk, sc, nx, ATCont{xs, 0, mT, Nil{}}), sc, is_ref, head_k, head_o, mT, xs, live, ks, ss)

def pass_pick_q(qs: List<&2, U32>, p_q: U32) -> U32:
  match qs:
    case Con{q0, _}:
      q0
    case Nil{}:
      p_q

def pass_tail_q(qs: List<&2, U32>) -> List<&2, U32>:
  match qs:
    case Con{_, qr}:
      qr
    case Nil{}:
      Nil{}

def pass_is_self(live: Bool, n_opt: Maybe<&2, List<&2, U32>>, sc: S.Scope) -> Bool:
  match live n_opt sc:
    case True{} Some{kn} S.Scope{_, _, _, _, _, _, _, sk, _, _, _, _, _, _}:
      C.u32_list_eq(kn, sk)
    case _ _ _:
      False{}

def step_pass(+sc: S.Scope, +n_opt: Maybe<&2, List<&2, U32>>, ps: List<&2, ArgEntry>, +qs: List<&2, U32>, +live: Bool, acc_rev: List<&2, S.QArg>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ps:
    case Nil{}:
      EMRun{ESRetPass{S.rev_qargs(acc_rev, Nil{})}, ks, ss}
    case Con{ArgEntry{p_q, x, A, mv}, ps_rest}:
      match mv:
        case Some{_}:
          EMRun{ESPass{sc, n_opt, ps_rest, pass_tail_q(qs), live, acc_rev}, ks, ss}
        case None{}:
          +q = pass_pick_q(qs, p_q)
          a_sc = S.scope_set_sub(sc, pass_is_self(live, n_opt, sc))
          kf : EK = EKPassItem{sc, n_opt, q, ps_rest, pass_tail_q(qs), live, acc_rev}
          EMRun{ESArgTerm{a_sc, x, A, Bool.and(live, U32.is_gt(q, 0))}, Con{kf, ks}, ss}

def is_bare_arg(y: E.Val) -> Bool:
  match y:
    case E.VLam{_, _, _}:
      True{}
    case E.VMat{_, _, _}:
      True{}
    case E.VEfq{}:
      True{}
    case E.VCtr{_, _}:
      True{}
    case _:
      False{}

def arg_term_plain(bare: Bool, mT: Maybe<&2, E.Val>, sc: S.Scope, x: E.Val, A: E.Val, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match bare mT:
    case True{} None{}:
      EMRun{ESTerm{sc, x, Some{A}, live}, ks, ss}
    case _ _:
      EMRun{ESTerm{sc, x, mT, live}, ks, ss}

def arg_term_eta_if(do_eta: Bool, aq: A.Quan, ak: List<&2, U32>, aA: E.Val, aB: E.VClos, bare: Bool, mT: Maybe<&2, E.Val>, sc: S.Scope, x: E.Val, A: E.Val, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match do_eta:
    case True{}:
      EMRun{ESTerm{sc, E.make_eta(x, aq, ak, aA, aB), Some{A}, live}, ks, ss}
    case False{}:
      arg_term_plain(bare, mT, sc, x, A, live, ks, ss)

def arg_qdiff_m(mT: Maybe<&2, E.Val>, bk: C.CBook, le: C.IntTrie<E.Val>, A: E.Val, d: U32) -> Bool:
  match mT:
    case Some{Tv}:
      Bool.not(E.qsig_eq(bk, le, Tv, A, d))
    case None{}:
      False{}

def arg_term_ef_res(efr: E.EFRes, aq: A.Quan, ak: List<&2, U32>, aA: E.Val, aB: E.VClos, bare: Bool, +mT: Maybe<&2, E.Val>, +sc: S.Scope, +x: E.Val, +A: E.Val, +live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match efr sc:
    case E.EFRes{ef_ok, fin2} S.Scope{_, ty_env, _, +le, +d, _, _, _, _, sub, _, _, _, _}:
      +bk = S.ss_book(ss)
      T_eff = opt_first(mT, E.synth_val(bk, le, ty_env, x))
      q_diff = arg_qdiff_m(T_eff, bk, le, A, d)
      do_eta = Bool.and(ef_ok, Bool.or(Bool.not(Bool.and(live, sub)), q_diff))
      arg_term_eta_if(do_eta, aq, ak, aA, aB, bare, mT, sc, x, A, live, ks, S.ss_set_fin(ss, fin2))

def arg_term_all(all_opt: Maybe<&2, E.Val>, bare: Bool, mT: Maybe<&2, E.Val>, +sc: S.Scope, x: E.Val, +A: E.Val, live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match all_opt sc ss:
    case Some{E.VAll{aq, ak, aA, aB}} S.Scope{_, _, _, le, d, _, _, _, _, _, _, _, _, _} S.SafeState{bk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fin, _, _}:
      arg_term_ef_res(E.eta_finite(bk, le, fin, A, d), aq, ak, aA, aB, bare, mT, sc, x, A, live, ks, ss)
    case _ _ _:
      arg_term_plain(bare, mT, sc, x, A, live, ks, ss)

def arg_all_if(bare: Bool, bk: C.CBook, le: C.IntTrie<E.Val>, A: E.Val) -> Maybe<&2, E.Val>:
  match bare:
    case True{}:
      None{}
    case False{}:
      all_of_opt(bk, le, Some{A})

def arg_term_open(or: E.OpenRes, +sc: S.Scope, x: E.Val, +A: E.Val, live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match or:
    case E.OpenRes{y, mT}:
      +bare = is_bare_arg(y)
      arg_term_all(arg_all_if(bare, S.ss_book(ss), S.sc_let_env(sc), A), bare, mT, sc, x, A, live, ks, ss)

def step_arg_term(sc: S.Scope, +x: E.Val, A: E.Val, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  arg_term_open(E.open_val(x), sc, x, A, live, ks, ss)

def ctr_next_F(rest: List<&2, E.Val>, bk: C.CBook, le: C.IntTrie<E.Val>, aB: E.VClos, a: E.Val) -> E.Val:
  match rest:
    case Nil{}:
      E.VEfq{}
    case Con{_, _}:
      E.apply_clos_env(bk, le, aB, a)

def ctr_field_wnf(wA: E.Val, +sc: S.Scope, +a: E.Val, +rest: List<&2, E.Val>, +live: Bool, acc_rev: List<&2, S.QArg>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match wA:
    case E.VAll{aq, _, aA, aB}:
      +q = E.quant_u32(aq)
      F_next = ctr_next_F(rest, S.ss_book(ss), S.sc_let_env(sc), aB, a)
      kf : EK = EKCtrField{sc, F_next, q, rest, live, acc_rev}
      EMRun{ESArgTerm{sc, a, aA, Bool.and(live, U32.is_gt(q, 0))}, Con{kf, ks}, ss}
    case _:
      EMRun{ESThrow{EEScope{"a constructor past its fields"}}, ks, ss}

def step_ctr_fields(+sc: S.Scope, F: E.Val, xs: List<&2, E.Val>, live: Bool, acc_rev: List<&2, S.QArg>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match xs:
    case Nil{}:
      EMRun{ESRetO{S.o_tup(S.rev_qargs(acc_rev, Nil{}))}, ks, ss}
    case Con{a, rest}:
      ctr_field_wnf(E.wnf_env(S.ss_book(ss), S.sc_let_env(sc), F), sc, a, rest, live, acc_rev, ks, ss)

def extend_let_f_env(ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, d: U32, env: C.IntTrie<E.Val>) -> C.IntTrie<E.Val>:
  match ks ids:
    case Con{k, kr} Con{bi, ir}:
      +d2 = d
      extend_let_f_env(kr, ir, U32.add(d2, 1), C.it_set(E.Val, env, bi, E.VVar{k, d2}))
    case _ _:
      env

def let_inl_m(mi: Maybe<&2, U32>, +sc_orig: S.Scope, +sc_cur: S.Scope, +q: U32, +V: Maybe<&2, E.Val>, +vj: E.Val, kr: List<&2, List<&2, U32>>, ir: List<&2, U32>, qr: List<&2, A.Quan>, vr: List<&2, E.Val>, f_body: C.CTerm, f_env: C.IntTrie<E.Val>, goal: Maybe<&2, E.Val>, +live: Bool, inl: C.IntTrie<U32>, j: U32, ls_rev: List<&2, LetEntry>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mi sc_cur:
    case Some{_} _:
      sc_next = S.scope_bind(sc_cur, S.OEfq{}, V, Some{vj}, Some{vj})
      EMRun{ESLet{sc_orig, sc_next, kr, ir, qr, vr, f_body, f_env, goal, live, inl, U32.add(j, 1), ls_rev, all_ks, all_ids, all_qs, all_vs}, ks, ss}
    case None{} S.Scope{_, _, _, _, _, D2, _, _, _, _, kq2, _, _, _}:
      +at = S.scope_with_D_kq(sc_orig, D2, kq2)
      kf : EK = EKLetVal{sc_orig, sc_cur, at, q, V, vj, kr, ir, qr, vr, f_body, f_env, goal, live, inl, j, ls_rev, all_ks, all_ids, all_qs, all_vs}
      EMRun{ESTerm{at, vj, V, Bool.and(live, U32.is_gt(q, 0))}, Con{kf, ks}, ss}

def step_let(+sc_orig: S.Scope, sc_cur: S.Scope, ks_l: List<&2, List<&2, U32>>, ids_l: List<&2, U32>, qs_l: List<&2, A.Quan>, vs_l: List<&2, E.Val>, +f_body: C.CTerm, +f_env: C.IntTrie<E.Val>, +goal: Maybe<&2, E.Val>, +live: Bool, +inl: C.IntTrie<U32>, +j: U32, ls_rev: List<&2, LetEntry>, +all_ks: List<&2, List<&2, U32>>, +all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match ks_l ids_l qs_l vs_l:
    case Con{_, kr} Con{_, ir} Con{qj, qr} Con{+vj, vr}:
      V = open_type_or_synth(E.open_val(vj), S.ss_book(ss), sc_orig, vj)
      let_inl_m(C.it_get(U32, inl, j), sc_orig, sc_cur, E.quant_u32(qj), V, vj, kr, ir, qr, vr, f_body, f_env, goal, live, inl, j, ls_rev, all_ks, all_ids, all_qs, all_vs, ks, ss)
    case _ _ _ _:
      env2 = extend_let_f_env(all_ks, all_ids, S.sc_d(sc_orig), f_env)
      kf : EK = EKLetBody{sc_orig, all_ks, all_ids, all_qs, all_vs, f_body, f_env, goal, live, inl, ls_rev}
      EMRun{ESTerm{sc_cur, E.VThunk{f_body, env2}, goal, live}, Con{kf, ks}, ss}

def ann_inf_if(inf: Bool, sc: S.Scope, o: S.O, mT: Maybe<&2, E.Val>, why: String, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match inf mT:
    case True{} _:
      EMRun{ESRetO{o}, ks, ss}
    case False{} Some{T}:
      EMRun{ESTerm{sc, T, None{}, False{}}, Con{EKAnnWrap{o}, ks}, ss}
    case False{} None{}:
      EMRun{ESThrow{EEScope{why}}, ks, ss}

def step_ann(sc: S.Scope, +o: S.O, mT: Maybe<&2, E.Val>, why: String, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  ann_inf_if(S.o_inferable(o), sc, o, mT, why, ks, ss)

# ---- Group Emit Steps ----

def gm_tld(mt: Maybe<&2, C.CTLD>, g: S.Group, ms_rest: List<&2, List<&2, U32>>, +s0: S.Scope, +lead: List<&2, E.Val>, acc_rev: List<&2, S.O>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mt:
    case None{}:
      EMRun{ESThrow{EEScope{"missing group member"}}, ks, ss}
    case Some{+tld}:
      n_open = E.u32_max(E.tld_arity(tld), E.len_vals(lead))
      T0 : E.Val = E.VThunk{E.tld_type(tld), C.ITEmp{}}
      cols = S.vals_to_some_cols(lead, Nil{})
      EMRun{ESTeleOpen{s0, T0, cols, n_open, Nil{}, Nil{}}, Con{EKGroupModeTele{g, ms_rest, s0, lead, acc_rev}, ks}, ss}

def step_group_modes(g: S.Group, ms: List<&2, List<&2, U32>>, s0: S.Scope, lead: List<&2, E.Val>, acc_rev: List<&2, S.O>, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match g ms:
    case S.Group{gk, gms, _} Nil{}:
      tags = names_to_tt(gms, Nil{})
      EMRun{ESRetO{build_group_sel_mat(tags, S.name_tt(gk), S.rev_os(acc_rev, Nil{}))}, ks, ss}
    case g2 Con{m, ms_rest}:
      gm_tld(E.tld_get(S.ss_book(ss), m), g2, ms_rest, s0, lead, acc_rev, ks, ss)

def step_group_bodies(g: S.Group, ms: List<&2, List<&2, U32>>, +s0: S.Scope, +ks_cv: List<&2, U32>, +lead: List<&2, E.Val>, acc_rev: List<&2, S.O>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match g ms:
    case S.Group{gk, gms, _} Nil{}:
      tags = names_to_tt(gms, Nil{})
      EMRun{ESRetO{build_group_sel_mat(tags, S.name_tt(gk), S.rev_os(acc_rev, Nil{}))}, ks, ss}
    case g2 Con{m, ms_rest}:
      kf : EK = EKGroupBodyItem{g2, ms_rest, s0, ks_cv, lead, acc_rev}
      EMRun{ESConvoy{s0, ks_cv, CCGroupArm{m, lead}}, Con{kf, ks}, ss}

def gvs_if(skip: Bool, +sc: S.Scope, x: E.Val, xr: List<&2, E.Val>, q: U32, qr: List<&2, U32>, j: U32, nx: U32, acc_rev: List<&2, S.QArg>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match skip:
    case True{}:
      EMRun{ESGroupVs{sc, xr, qr, U32.add(j, 1), nx, acc_rev}, ks, ss}
    case False{}:
      kf : EK = EKGroupVsItem{q, sc, xr, qr, U32.add(j, 1), nx, acc_rev}
      EMRun{ESTerm{sc, x, None{}, False{}}, Con{kf, ks}, ss}

def step_group_vs(sc: S.Scope, xs: List<&2, E.Val>, qs: List<&2, U32>, +j: U32, +nx: U32, acc_rev: List<&2, S.QArg>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match xs qs:
    case Con{x, xr} Con{q, qr}:
      gvs_if(U32.is_lt(j, nx), sc, x, xr, q, qr, j, nx, acc_rev, ks, ss)
    case _ _:
      EMRun{ESRetPass{S.rev_qargs(acc_rev, Nil{})}, ks, ss}

# ---- Return Continuations ----

type LetMoreRes is Data:
  LetMoreRes{changed: Bool, inl2: C.IntTrie<U32>}

def is_o_app_or_ref(v: S.O) -> Bool:
  match v:
    case S.OApp{_, _, _}:
      True{}
    case S.ORef{_}:
      True{}
    case _:
      False{}

def check_let_hit(live: Bool, is_ar: Bool, f: S.O, self_k: List<&2, U32>, l: U32) -> Bool:
  match live is_ar:
    case True{} False{}:
      S.o_self_arg(f, self_k, l)
    case _ _:
      False{}

def let_more_set(hit: Bool, j: U32, inl: C.IntTrie<U32>) -> C.IntTrie<U32>:
  match hit:
    case True{}:
      C.it_set(U32, inl, j, 1)
    case False{}:
      inl

def check_let_more(ls: List<&2, LetEntry>, +f: S.O, +self_k: List<&2, U32>, +live: Bool, inl: C.IntTrie<U32>, changed: Bool) -> LetMoreRes:
  match ls:
    case Nil{}:
      LetMoreRes{changed, inl}
    case Con{LetEntry{_, l, v, j}, rest}:
      +hit = check_let_hit(live, is_o_app_or_ref(v), f, self_k, l)
      check_let_more(rest, f, self_k, live, let_more_set(hit, j, inl), Bool.or(changed, hit))

def wrap_lets_rev(ls_rev: List<&2, LetEntry>, acc: S.O) -> S.O:
  match ls_rev:
    case Nil{}:
      acc
    case Con{LetEntry{q, +l, v, _}, rest}:
      +acc2 = acc
      q2 = S.o_copies(q, acc2, l, False{}, 0)
      wrap_lets_rev(rest, S.OLet{q2, l, v, acc2})

def ret_let_body(lmr: LetMoreRes, +sc_orig: S.Scope, +all_ks: List<&2, List<&2, U32>>, +all_ids: List<&2, U32>, +all_qs: List<&2, A.Quan>, +all_vs: List<&2, E.Val>, f_body: C.CTerm, f_env: C.IntTrie<E.Val>, goal: Maybe<&2, E.Val>, live: Bool, ls_rev: List<&2, LetEntry>, f: S.O, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match lmr:
    case LetMoreRes{True{}, inl2}:
      EMRun{ESLet{sc_orig, sc_orig, all_ks, all_ids, all_qs, all_vs, f_body, f_env, goal, live, inl2, 0, Nil{}, all_ks, all_ids, all_qs, all_vs}, ks, ss}
    case LetMoreRes{False{}, _}:
      EMRun{ESRetO{wrap_lets_rev(ls_rev, f)}, ks, ss}

def wrap_prj_if(wp: Bool, o: S.O) -> S.O:
  match wp:
    case True{}:
      S.OPrj{o}
    case False{}:
      o

def is_val_eql(w: E.Val) -> Bool:
  match w:
    case E.VEql{_, _, _}:
      True{}
    case _:
      False{}

def is_kind_1(mk: Maybe<&2, U32>) -> Bool:
  match mk:
    case Some{k}:
      U32.is_eq(k, 1)
    case None{}:
      False{}

def is_not_efq(v: E.Val) -> Bool:
  match v:
    case E.VEfq{}:
      False{}
    case _:
      True{}

def tree_lam_rb_m(mr: Maybe<&2, E.Val>, sc: S.Scope, fs: List<&2, S.Chain>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mr:
    case Some{rebuilt}:
      EMRun{ESTree{sc, rebuilt, None{}, fs}, ks, ss}
    case None{}:
      EMRun{ESThrow{EEScope{"a λ that uses a variable twice, of a type whose fields are not Data"}}, ks, ss}

def tree_lam_do_rebuild(skip: Bool, +sc: S.Scope, x_f: E.VClos, all_q: A.Quan, all_k: List<&2, U32>, all_A: E.Val, all_B: E.VClos, fs: List<&2, S.Chain>, q: U32, l: U32, wrap_prj: Bool, f: S.O, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match skip sc:
    case True{} _:
      EMRun{ESRetO{wrap_prj_if(wrap_prj, S.o_lams(Con{S.QBinder{q, l}, Nil{}}, f))}, ks, ss}
    case False{} S.Scope{_, _, spec_env, le, d, _, _, _, _, _, _, _, _, _}:
      tree_lam_rb_m(E.rebuild_lam(S.ss_book(ss), le, spec_env, d, x_f, all_q, all_k, all_A, all_B), sc, fs, ks, ss)

def tree_lam_check_rebuild(need: Bool, +sc: S.Scope, x_f: E.VClos, all_q: A.Quan, all_k: List<&2, U32>, +all_A: E.Val, all_B: E.VClos, fs: List<&2, S.Chain>, q: U32, l: U32, wrap_prj: Bool, f: S.O, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match need sc:
    case False{} _:
      EMRun{ESRetO{wrap_prj_if(wrap_prj, S.o_lams(Con{S.QBinder{q, l}, Nil{}}, f))}, ks, ss}
    case True{} S.Scope{_, _, spec_env, +le, d, _, _, _, _, _, _, _, _, _}:
      +bk = S.ss_book(ss)
      +wA = E.wnf_env(bk, le, all_A)
      skip = Bool.or(is_val_eql(wA), S.is_kind_2(E.kind_of(bk, le, spec_env, d, wA)))
      tree_lam_do_rebuild(skip, sc, x_f, all_q, all_k, all_A, all_B, fs, q, l, wrap_prj, f, ks, ss)

def ret_tree_lam_chk2(used_twice: Bool, sc: S.Scope, all_A: E.Val, bk: C.CBook) -> Bool:
  match used_twice sc:
    case False{} _:
      False{}
    case True{} S.Scope{_, _, spec_env, le, d, _, _, _, _, _, _, _, _, _}:
      is_kind_1(E.kind_of(bk, le, spec_env, d, all_A))

def ret_tree_lam_chk(q_is_1: Bool, f: S.O, l: U32, sc: S.Scope, all_A: E.Val, bk: C.CBook) -> Bool:
  match q_is_1:
    case False{}:
      False{}
    case True{}:
      ret_tree_lam_chk2(U32.is_eq(S.o_copies(1, f, l, False{}, 0), 2), sc, all_A, bk)

def ret_tree_lam(+f: S.O, +sc: S.Scope, x_f: E.VClos, all_q: A.Quan, all_k: List<&2, U32>, +all_A: E.Val, all_B: E.VClos, fs: List<&2, S.Chain>, +q: U32, +l: U32, wrap_prj: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  q_is_1 = Bool.and(U32.is_eq(q, 1), is_not_efq(all_A))
  need = ret_tree_lam_chk(q_is_1, f, l, sc, all_A, S.ss_book(ss))
  tree_lam_check_rebuild(need, sc, x_f, all_q, all_k, all_A, all_B, fs, q, l, wrap_prj, f, ks, ss)

def ret_tree_mat_after(cv: List<&2, U32>, sc: S.Scope, s1: S.Scope, x: E.Val, goal: Maybe<&2, E.Val>, fs2: List<&2, S.Chain>, wrap_prj: Bool, +q: U32, o: S.O, us: C.IntTrie<U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match cv sc:
    case _ S.Scope{_, _, _, _, _, D, _, _, _, _, _, _, True{}, _}:
      EMRun{ESRetO{S.o_apps(S.dry_summary_loop(10000n, D, us, S.DryCont{0, Nil{}}), S.OEfq{})}, ks, ss}
    case Nil{} S.Scope{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      EMRun{ESRetO{o}, ks, ss}
    case Nil{} S.Scope{_, _, _, _, _, D, _, _, _, _, _, _, False{}, True{}}:
      kf : EK = EKTreeMatWrap{wrap_prj, False{}, q, D, Nil{}}
      EMRun{ESSwi{S.scope_set_dry(s1, False{}), x, goal, fs2, Nil{}}, Con{kf, ks}, ss}
    case Con{c0, cr} S.Scope{_, _, _, _, _, D, _, _, _, _, kq, _, False{}, _}:
      +cv2 : List<&2, U32> = Con{c0, cr}
      cv_args = ls_to_qargs(cv2, kq, Nil{})
      kf : EK = EKTreeMatWrap{wrap_prj, True{}, q, D, cv_args}
      EMRun{ESSwi{S.scope_hide(S.scope_set_dry_again(s1, False{}, True{}), True{}, q), x, goal, fs2, cv2}, Con{kf, ks}, ss}

def ret_tree_mat_dry(sw_o: S.O, +sc: S.Scope, s1: S.Scope, x: E.Val, goal: Maybe<&2, E.Val>, fs2: List<&2, S.Chain>, +wrap_prj: Bool, q: U32, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  +o = wrap_prj_if(wrap_prj, S.OPrj{sw_o})
  +us = S.o_uses(o)
  ret_tree_mat_after(S.compute_cv(S.ss_book(ss), sc, us), sc, s1, x, goal, fs2, wrap_prj, q, o, us, ks, ss)

def rwt_eql_wnf(wE: E.Val) -> Maybe<&2, E.Val>:
  match wE:
    case E.VEql{qa, qb, qT}:
      Some{E.VEql{qa, qb, qT}}
    case _:
      None{}

def rwt_eql_opt(E0: Maybe<&2, E.Val>, bk: C.CBook, le: C.IntTrie<E.Val>) -> Maybe<&2, E.Val>:
  match E0:
    case None{}:
      None{}
    case Some{e0v}:
      rwt_eql_wnf(E.wnf_env(bk, le, e0v))

def rwt_qT_opt(q_opt: Maybe<&2, E.Val>) -> Maybe<&2, E.Val>:
  match q_opt:
    case Some{E.VEql{_, _, qT}}:
      Some{qT}
    case _:
      None{}

def rwt_eql2_opt(q_opt: Maybe<&2, E.Val>, yv1: E.Val) -> Maybe<&2, E.Val>:
  match q_opt:
    case Some{E.VEql{qa, _, qT}}:
      Some{E.VEql{qa, yv1, qT}}
    case _:
      None{}

def rwt_fgoal_opt(q_opt: Maybe<&2, E.Val>, p_val: E.Val, goal: Maybe<&2, E.Val>) -> Maybe<&2, E.Val>:
  match q_opt:
    case Some{E.VEql{qa, _, _}}:
      Some{E.VApp{E.VApp{p_val, qa}, E.VRfl{}}}
    case _:
      goal

def rwt_p2_step(p2: E.Val, bk: C.CBook, le: C.IntTrie<E.Val>, sc: S.Scope, +s2: S.Scope, +q_opt: Maybe<&2, E.Val>, yv1: E.Val, ev: S.O, p_val: E.Val, f_val: E.Val, goal: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match p2:
    case E.VLam{p2k, _, p2cl}:
      s3 = S.scope_var(s2, rwt_eql2_opt(q_opt, yv1), False{}, 1)
      P_val = E.apply_clos_env(bk, le, p2cl, E.VVar{p2k, S.sc_d(s2)})
      f_goal = rwt_fgoal_opt(q_opt, p_val, goal)
      EMRun{ESTerm{s3, P_val, None{}, False{}}, Con{EKRwtP{sc, ev, f_val, f_goal, live}, ks}, ss}
    case _:
      EMRun{ESThrow{EEScope{"a rewrite motive that is not a λ over its evidence"}}, ks, ss}

def rwt_p1_step(p1: E.Val, +bk: C.CBook, +le: C.IntTrie<E.Val>, +sc: S.Scope, E0: Maybe<&2, E.Val>, ev: S.O, p_val: E.Val, f_val: E.Val, goal: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match p1:
    case E.VLam{pk, _, pcl}:
      +q_opt = rwt_eql_opt(E0, bk, le)
      s2 = S.scope_var(sc, rwt_qT_opt(q_opt), False{}, 1)
      +yv1 : E.Val = E.VVar{pk, S.sc_d(sc)}
      p2 = E.strip_val(E.apply_clos_env(bk, le, pcl, yv1))
      rwt_p2_step(p2, bk, le, sc, s2, q_opt, yv1, ev, p_val, f_val, goal, live, ks, ss)
    case _:
      EMRun{ESThrow{EEScope{"a rewrite motive that is not a λ"}}, ks, ss}

def ret_rwt_ev_ann(ev: S.O, +sc: S.Scope, E0: Maybe<&2, E.Val>, +p_val: E.Val, f_val: E.Val, goal: Maybe<&2, E.Val>, live: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  rwt_p1_step(E.strip_val(p_val), S.ss_book(ss), S.sc_let_env(sc), sc, E0, ev, p_val, f_val, goal, live, ks, ss)

def ret_adt_kind_fresh(fr: S.FreshRes, sc: S.Scope, ps: List<&2, S.OBinder>, xs: List<&2, E.Val>, G: S.O, n: List<&2, U32>, ctrs: List<&2, C.CCtrInfo>, rest: List<&2, EK>) -> EMach:
  match fr ctrs:
    case S.FreshRes{am, ss2} Nil{}:
      EMRun{ESAdtCtrs{sc, ps, xs, G, n, am, Nil{}, Nil{}, Nil{}, True{}}, rest, ss2}
    case S.FreshRes{am, ss2} Con{c0, cr}:
      EMRun{ESAdtCtrs{sc, ps, xs, G, n, am, Con{c0, cr}, Nil{}, Nil{}, False{}}, rest, ss2}

def ret_mat_wrap_core(has_cv: Bool, +q: U32, +l: U32, cv_args: List<&2, S.QArg>, o: S.O) -> S.O:
  match has_cv:
    case False{}:
      S.OPrj{o}
    case True{}:
      S.OLam{q, l, S.o_apps(Con{S.QArg{q, S.OVar{l}}, cv_args}, S.OPrj{o})}

def ret_let_val_o(o: S.O, sc_orig: S.Scope, sc_cur: S.Scope, at: S.Scope, q: U32, +V: Maybe<&2, E.Val>, +vj: E.Val, kr: List<&2, List<&2, U32>>, ir: List<&2, U32>, qr: List<&2, A.Quan>, vr: List<&2, E.Val>, f_body: C.CTerm, f_env: C.IntTrie<E.Val>, goal: Maybe<&2, E.Val>, live: Bool, inl: C.IntTrie<U32>, j: U32, ls_rev: List<&2, LetEntry>, all_ks: List<&2, List<&2, U32>>, all_ids: List<&2, U32>, all_qs: List<&2, A.Quan>, all_vs: List<&2, E.Val>, rest: List<&2, EK>, ss: S.SafeState) -> EMach:
  match o:
    case S.OVar{vl}:
      sc_next = S.scope_bind(sc_cur, S.OVar{vl}, V, None{}, Some{vj})
      EMRun{ESLet{sc_orig, sc_next, kr, ir, qr, vr, f_body, f_env, goal, live, inl, U32.add(j, 1), ls_rev, all_ks, all_ids, all_qs, all_vs}, rest, ss}
    case other_v:
      kf : EK = EKLetAnn{sc_orig, sc_cur, q, V, vj, kr, ir, qr, vr, f_body, f_env, goal, live, inl, j, ls_rev, all_ks, all_ids, all_qs, all_vs}
      EMRun{ESAnn{at, other_v, V, "a let with no known type"}, Con{kf, rest}, ss}

def step_ret_o(o: S.O, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match ks:
    case Nil{}:
      EMDoneO{o, ss}
    case Con{k, rest}:
      match k:
        case EKRootGTerm{_, +ps, rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, chosen, ns_rev}:
          G : S.O = S.OAnn{S.o_lams(S.obinders_to_qbinders(ps, Nil{}), o), S.o_alls(ps, S.OTyp{S.OLab{C.str_to_bytes("Q1")}}, False{})}
          EMRun{ESRootFinite{rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, RGSome{G, ps}, chosen, ns_rev, Nil{}}, rest, ss}
        case EKRootAnnColItem{q, ps_rest, cs_rest, acc_rev}:
          EMRun{ESRootAnnCols{ps_rest, cs_rest, Con{S.QArg{q, o}, acc_rev}}, rest, ss}
        case EKRootFiniteType{M, d, rg, ns_rev}:
          EMRun{ESRetRootGo{S.OAnn{M, S.OAll{1, d, o, S.o_ut()}}, rg, ns_rev}, rest, ss}
        case EKTeleDom{+sc, +q, fB, fk, fA, cols_rest, rem_next, ps_rev, xs_rev}:
          l = S.sc_D(sc)
          d_prev = S.sc_d(sc)
          sc2 = S.scope_var(sc, Some{fA}, True{}, q)
          +xv : E.Val = E.VVar{fk, d_prev}
          T2 = E.apply_clos(S.ss_book(ss), fB, xv)
          EMRun{ESTeleOpen{sc2, T2, cols_rest, rem_next, Con{S.OBinder{q, l, o}, ps_rev}, Con{xv, xs_rev}}, rest, ss}
        case EKDefType{sc, def_k, n, xs, mt}:
          match mt:
            case None{}:
              EMRun{ESArm{sc, def_k, S.vals_to_some_cols(xs, Nil{}), Nil{}}, Con{EKDefBody{n, o, False{}}, rest}, ss}
            case Some{m_val}:
              EMRun{ESTree{sc, m_val, None{}, Nil{}}, Con{EKDefBody{n, o, True{}}, rest}, ss}
        case EKDefBody{+n, To, is_opq}:
          EMRun{ESRetName{n}, rest, S.ss_push_out(ss, S.OutDef{n, To, o, is_opq})}
        case EKAdtKind{sc, ps, xs, +n, ctrs}:
          ret_adt_kind_fresh(S.st_fresh(ss, C.rev_u32_app(n, C.str_to_bytes(".arms"))), sc, ps, xs, o, n, ctrs, rest)
        case EKGroupModeRet{g, ms_rest, s0, lead, ps, acc_rev}:
          EMRun{ESGroupModes{g, ms_rest, s0, lead, Con{S.o_alls(ps, o, False{}), acc_rev}}, rest, ss}
        case EKGroupAfterModes{S.Group{+gk, +gms, gqs}, n, _, +ls, lead, +l0, s0}:
          tags = names_to_tt(gms, Nil{})
          Sel = build_group_sel_type(tags, S.name_tt(gk), l0)
          To = S.o_alls(S.app_obinders(ls, Con{S.OBinder{1, l0, Sel}, Nil{}}), S.OApp{1, o, S.OVar{l0}}, False{})
          +ks_cv = binders_live1_ls(ls, Nil{})
          kf : EK = EKGroupAfterBodies{n, ls, l0, ks_cv, To}
          EMRun{ESGroupBodies{S.Group{gk, gms, gqs}, gms, s0, ks_cv, lead, Nil{}}, Con{kf, rest}, ss}
        case EKGroupBodyArm{ps}:
          EMRun{ESRetO{S.o_lams(S.obinders_to_qbinders(ps, Nil{}), o)}, rest, ss}
        case EKGroupBodyItem{g, ms_rest, s0, ks_cv, lead, acc_rev}:
          EMRun{ESGroupBodies{g, ms_rest, s0, ks_cv, lead, Con{o, acc_rev}}, rest, ss}
        case EKGroupAfterBodies{+n, ls, +l0, ks_cv, To}:
          v = S.o_apps(ls_to_q1args(Con{l0, ks_cv}, Nil{}), o)
          bs = S.app_obinders(ls, Con{S.OBinder{1, l0, S.o_ut()}, Nil{}})
          body_lam = S.o_lams(S.obinders_to_qbinders(bs, Nil{}), v)
          EMRun{ESRetName{n}, rest, S.ss_push_out(ss, S.OutDef{n, To, body_lam, False{}})}
        case EKGroupVsItem{q, sc, xs_rest, qs_rest, j_next, nx, acc_rev}:
          EMRun{ESGroupVs{sc, xs_rest, qs_rest, j_next, nx, Con{S.QArg{q, o}, acc_rev}}, rest, ss}
        case EKArmApps{vs_rem}:
          EMRun{ESRetO{S.o_apps(vs_rem, o)}, rest, ss}
        case EKConvoyLam{q, l}:
          EMRun{ESRetO{S.o_lams(Con{S.QBinder{q, l}, Nil{}}, o)}, rest, ss}
        case EKTreeUnit{}:
          EMRun{ESRetO{S.o_unit(o)}, rest, ss}
        case EKTreeLam{sc, _, x_f, all_q, all_k, all_A, all_B, fs, q, l, wrap_prj}:
          ret_tree_lam(o, sc, x_f, all_q, all_k, all_A, all_B, fs, q, l, wrap_prj, rest, ss)
        case EKTreeMatDry{sc, s1, x, goal, fs2, wrap_prj, q}:
          ret_tree_mat_dry(o, sc, s1, x, goal, fs2, wrap_prj, q, rest, ss)
        case EKTreeMatWrap{wrap_prj, has_cv, q, l, cv_args}:
          EMRun{ESRetO{wrap_prj_if(wrap_prj, ret_mat_wrap_core(has_cv, q, l, cv_args, o))}, rest, ss}
        case EKSwiMatH{sc, ck_tt, x_m, mT, fs, cv}:
          EMRun{ESSwi{sc, x_m, mT, fs, cv}, Con{EKSwiMatM{ck_tt, o}, rest}, ss}
        case EKSwiMatM{ck_tt, h_o}:
          EMRun{ESRetO{S.OMat{ck_tt, h_o, o}}, rest, ss}
        case EKSwiDefLam{q, +l}:
          +o2 = o
          q2 = S.o_copies(q, o2, l, True{}, U32.add(l, 1))
          EMRun{ESRetO{S.o_lams2(q2, l, o2)}, rest, ss}
        case EKTermTyp{}:
          EMRun{ESRetO{S.OTyp{o}}, rest, ss}
        case EKTermMin1{sc, b, live}:
          EMRun{ESTerm{sc, b, None{}, live}, Con{EKTermMin2{o}, rest}, ss}
        case EKTermMin2{a_o}:
          EMRun{ESRetO{S.OMin{a_o, o}}, rest, ss}
        case EKTermAll1{+sc, q, l, x_k, x_A, x_B}:
          sc2 = S.scope_var(sc, Some{x_A}, False{}, 1)
          body = E.apply_clos_env(S.ss_book(ss), S.sc_let_env(sc), x_B, E.VVar{x_k, S.sc_d(sc)})
          EMRun{ESTerm{sc2, body, None{}, False{}}, Con{EKTermAll2{q, l, o}, rest}, ss}
        case EKTermAll2{q, l, a_o}:
          EMRun{ESRetO{S.OAll{q, l, a_o, o}}, rest, ss}
        case EKTermEql1{+sc, b, +T}:
          EMRun{ESArgTerm{sc, b, T, False{}}, Con{EKTermEql2{sc, o, T}, rest}, ss}
        case EKTermEql2{sc, a_o, T}:
          EMRun{ESTerm{sc, T, None{}, False{}}, Con{EKTermEql3{a_o, o}, rest}, ss}
        case EKTermEql3{a_o, b_o}:
          EMRun{ESRetO{S.OEql{a_o, b_o, o}}, rest, ss}
        case EKTermSpineNonRef{+sc, +U, xs, live}:
          EMRun{ESAnn{sc, o, U, "an application with no known head type"}, Con{EKTermSpineAnn{sc, U, xs, live}, rest}, ss}
        case EKTermSpineAnn{sc, U, xs, live}:
          EMRun{ESArgs{sc, False{}, Nil{}, o, U, xs, live}, rest, ss}
        case EKGroupCallAnn{x_o}:
          EMRun{ESRetO{S.OAnn{x_o, o}}, rest, ss}
        case EKPassItem{sc, n_opt, q, ps_rest, qs_rest, live, acc_rev}:
          EMRun{ESPass{sc, n_opt, ps_rest, qs_rest, live, Con{S.QArg{q, o}, acc_rev}}, rest, ss}
        case EKCtrField{sc, F_next, q, xs_rest, live, acc_rev}:
          EMRun{ESCtrFields{sc, F_next, xs_rest, live, Con{S.QArg{q, o}, acc_rev}}, rest, ss}
        case EKWordRefEmit{wk, fam, _}:
          EMRun{ESItemRef{fam, Nil{}, False{}}, Con{EKWordRefFam{wk, o}, rest}, ss}
        case EKLetVal{sc_orig, sc_cur, at, q, V, vj, kr, ir, qr, vr, f_body, f_env, goal, live, inl, j, ls_rev, all_ks, all_ids, all_qs, all_vs}:
          ret_let_val_o(o, sc_orig, sc_cur, at, q, V, vj, kr, ir, qr, vr, f_body, f_env, goal, live, inl, j, ls_rev, all_ks, all_ids, all_qs, all_vs, rest, ss)
        case EKLetAnn{sc_orig, +sc_cur, +q, V, vj, kr, ir, qr, vr, f_body, f_env, goal, live, inl, +j, ls_rev, all_ks, all_ids, all_qs, all_vs}:
          l = S.sc_D(sc_cur)
          sc_next = S.scope_var_let(sc_cur, V, q, vj)
          ls_rev2 : List<&2, LetEntry> = Con{LetEntry{q, l, o, j}, ls_rev}
          EMRun{ESLet{sc_orig, sc_next, kr, ir, qr, vr, f_body, f_env, goal, live, inl, U32.add(j, 1), ls_rev2, all_ks, all_ids, all_qs, all_vs}, rest, ss}
        case EKLetBody{+sc_orig, all_ks, all_ids, all_qs, all_vs, f_body, f_env, goal, +live, inl, +ls_rev}:
          +f_o = o
          lmr = check_let_more(ls_rev, f_o, S.sc_self_k(sc_orig), live, inl, False{})
          ret_let_body(lmr, sc_orig, all_ks, all_ids, all_qs, all_vs, f_body, f_env, goal, live, ls_rev, f_o, rest, ss)
        case EKRwtEv{+sc, +E0, p_val, f_val, goal, live}:
          EMRun{ESAnn{sc, o, E0, "a rewrite's evidence with no known type"}, Con{EKRwtEvAnn{sc, E0, p_val, f_val, goal, live}, rest}, ss}
        case EKRwtEvAnn{sc, E0, p_val, f_val, goal, live}:
          ret_rwt_ev_ann(o, sc, E0, p_val, f_val, goal, live, rest, ss)
        case EKRwtP{+sc, ev, f_val, f_goal, live}:
          EMRun{ESTerm{sc, f_val, f_goal, live}, Con{EKRwtF{ev, S.sc_D(sc), o}, rest}, ss}
        case EKRwtF{ev, l, P}:
          EMRun{ESRetO{S.ORwt{ev, l, P, o}}, rest, ss}
        case EKAnnWrap{x}:
          EMRun{ESRetO{S.OAnn{x, o}}, rest, ss}
        case EKArgsCatch{_, _, _, _, _, _, _}:
          EMRun{ESRetO{o}, rest, ss}
        case _:
          EMDoneO{o, ss}

def step_ret_name(+n: List<&2, U32>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ks:
    case Nil{}:
      EMDoneName{n, ss}
    case Con{k, rest}:
      match k:
        case EKItemTryCatch{_, _}:
          EMRun{ESRetName{n}, rest, ss}
        case EKItemEmitCleanup{key, _, _}:
          EMRun{ESRetName{n}, rest, S.ss_pop_stack(ss, key)}
        case EKArgsCatch{_, _, _, _, _, _, _}:
          EMRun{ESRetName{n}, rest, ss}
        case EKRootLeafRef{rg, cs, ns_rev}:
          match rg:
            case RGSome{G, +ps}:
              EMRun{ESRootAnnCols{ps, cs, Nil{}}, Con{EKRootLeafAnn{n, RGSome{G, ps}, Con{n, ns_rev}}, rest}, ss}
            case other_rg:
              EMRun{ESRetRootGo{S.ORef{n}, other_rg, Con{n, ns_rev}}, rest, ss}
        case EKArgsRefDone{sc, ps, live}:
          EMRun{ESPass{sc, Some{n}, ps, Nil{}, live, Nil{}}, Con{EKArgsApply{S.ORef{n}}, rest}, ss}
        case EKGroupCallRef{+sc, S.Group{gk, ms, +gqs}, m, pfx, sfx, R, +live}:
          kf : EK = EKGroupCallPfx{sc, S.Group{gk, ms, gqs}, m, n, sfx, R, live}
          EMRun{ESPass{sc, Some{n}, pfx, gqs, live, Nil{}}, Con{kf, rest}, ss}
        case EKWordRefFam{+wk, v}:
          EMRun{ESRetO{S.ORef{wk}}, rest, S.ss_push_out(ss, S.OutDef{wk, S.ORef{n}, v, False{}})}
        case _:
          EMDoneName{n, ss}

def def_tele_mb_model(mt: Maybe<&2, C.CTLD>, bk: C.CBook, mb: C.CBook, T: E.Val) -> Maybe<&2, E.Val>:
  match mt:
    case Some{C.CDefDecl{_, _, _, Some{mv}, _, _, _, _, _}}:
      Some{E.VThunk{mv, C.ITEmp{}}}
    case _:
      E.find_model(bk, mb, T)

def def_tele_opaque(mm: Maybe<&2, E.Val>, +sc: S.Scope, def_k: List<&2, U32>, n: List<&2, U32>, xs: List<&2, E.Val>, +T: E.Val, rest: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mm:
    case None{}:
      EMRun{ESThrow{EEScope{"no model for opaque def"}}, rest, ss}
    case Some{m_val}:
      EMRun{ESTerm{sc, T, None{}, False{}}, Con{EKDefType{sc, def_k, n, xs, Some{E.typed_val(m_val, Some{T})}}, rest}, ss}

def adt_tele_wnf(wK: E.Val, +sc: S.Scope, ps: List<&2, S.OBinder>, xs: List<&2, E.Val>, n: List<&2, U32>, ctrs: List<&2, C.CCtrInfo>, rest: List<&2, EK>, ss: S.SafeState) -> EMach:
  match wK:
    case E.VTyp{g}:
      EMRun{ESTerm{sc, E.VTyp{g}, None{}, False{}}, Con{EKAdtKind{sc, ps, xs, n, ctrs}, rest}, ss}
    case _:
      EMRun{ESThrow{EEScope{"a datatype kind"}}, rest, ss}

def tu_dom_qs(tu: E.TeleUnbindRes) -> List<&2, U32>:
  match tu:
    case E.TeleUnbindRes{doms, _}:
      doms_to_qu32s(doms, Nil{})

def gbr_ret_tld(mt: Maybe<&2, C.CTLD>, bk: C.CBook, +sc: S.Scope, ps: List<&2, S.OBinder>, +xs: List<&2, E.Val>, m: List<&2, U32>, rest: List<&2, EK>, ss: S.SafeState) -> EMach:
  match mt:
    case None{}:
      EMRun{ESThrow{EEScope{"missing group member"}}, rest, ss}
    case Some{+tld}:
      +nx = S.tld_x(tld)
      qs = tu_dom_qs(E.tele_unbind(bk, E.VThunk{E.tld_type(tld), C.ITEmp{}}))
      cs = S.vals_to_group_cols(xs, 0, nx, Nil{})
      EMRun{ESGroupVs{sc, xs, qs, 0, nx, Nil{}}, Con{EKGroupBodyVs{sc, m, ps, cs}, rest}, ss}

def step_ret_tele(+sc: S.Scope, ps: List<&2, S.OBinder>, xs: List<&2, E.Val>, +T: E.Val, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match ks:
    case Nil{}:
      EMRun{ESThrow{EEScope{"empty stack for ESRetTele"}}, Nil{}, ss}
    case Con{k, rest}:
      match k:
        case EKRootGTele{saved, rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, chosen, ns_rev}:
          kf : EK = EKRootGTerm{saved, ps, rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, chosen, ns_rev}
          EMRun{ESTerm{sc, T, None{}, False{}}, Con{kf, rest}, ss}
        case EKDefTele{+def_k, n, tld}:
          match tld:
            case C.CDefDecl{_, _, _, Some{_}, _, _, _, _, _}:
              EMRun{ESTerm{sc, T, None{}, False{}}, Con{EKDefType{sc, def_k, n, xs, None{}}, rest}, ss}
            case C.CDefDecl{_, _, _, None{}, _, _, _, _, _}:
              +mb = S.ss_mb(ss)
              mm = def_tele_mb_model(E.tld_get(mb, def_k), S.ss_book(ss), mb, T)
              def_tele_opaque(mm, sc, def_k, n, xs, T, rest, ss)
            case _:
              EMRun{ESThrow{EEScope{"unexpected ADT in EKDefTele"}}, rest, ss}
        case EKAdtTele{n, ctrs}:
          adt_tele_wnf(E.wnf(S.ss_book(ss), T), sc, ps, xs, n, ctrs, rest, ss)
        case EKAdtCtrTele{sc0, ps0, xs0, G, n, am, ck, rest_ctrs, ks_rev, fs_rev, is_empty}:
          f_sig = S.o_alls(ps, S.o_ut(), True{})
          EMRun{ESAdtCtrs{sc0, ps0, xs0, G, n, am, rest_ctrs, Con{S.name_tt(ck), ks_rev}, Con{f_sig, fs_rev}, is_empty}, rest, ss}
        case EKGroupLeadTele{S.Group{+gk, +gms, +gqs}, n}:
          l0 = S.sc_D(sc)
          +s0 = S.scope_hide(sc, True{}, 1)
          +lead = xs
          kf : EK = EKGroupAfterModes{S.Group{gk, gms, gqs}, n, sc, ps, lead, l0, s0}
          EMRun{ESGroupModes{S.Group{gk, gms, gqs}, gms, s0, lead, Nil{}}, Con{kf, rest}, ss}
        case EKGroupModeTele{g, ms_rest, s0, lead, acc_rev}:
          EMRun{ESTerm{sc, T, None{}, False{}}, Con{EKGroupModeRet{g, ms_rest, s0, lead, ps, acc_rev}, rest}, ss}
        case EKGroupBodyRest{+m, _}:
          +bk = S.ss_book(ss)
          gbr_ret_tld(E.tld_get(bk, m), bk, sc, ps, xs, m, rest, ss)
        case _:
          EMRun{ESThrow{EEScope{"unexpected EK for ESRetTele"}}, rest, ss}

def group_sel_arg_if(eq: Bool, +sel: S.O, m: List<&2, U32>) -> S.O:
  match eq:
    case True{}:
      sel
    case False{}:
      S.o_tup(Con{S.QArg{1, S.OLab{S.name_tt(m)}}, Con{S.QArg{1, sel}, Nil{}}})

def step_ret_pass(args: List<&2, S.QArg>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ks:
    case Nil{}:
      EMRun{ESThrow{EEScope{"empty stack for ESRetPass"}}, Nil{}, ss}
    case Con{k, rest}:
      match k:
        case EKRootLeafAnn{n, rg, ns_rev}:
          EMRun{ESRetRootGo{S.OAnn{S.ORef{n}, S.o_apps(args, S.OVar{0})}, rg, ns_rev}, rest, ss}
        case EKArgsApply{head_o}:
          EMRun{ESRetO{S.o_apps(args, head_o)}, rest, ss}
        case EKGroupCallPfx{+sc, g, m, +k_n, sfx, R, live}:
          kf : EK = EKGroupCallSfx{sc, g, m, k_n, args, R}
          EMRun{ESPass{sc, Some{k_n}, sfx, Nil{}, live, Nil{}}, Con{kf, rest}, ss}
        case EKGroupCallSfx{sc, S.Group{+gk, _, _}, +m, k_n, pfx_os, R}:
          sel = S.o_tup(Con{S.QArg{1, S.OLab{S.name_tt(gk)}}, Nil{}})
          sel_arg = group_sel_arg_if(C.u32_list_eq(m, gk), sel, m)
          x_o = S.o_apps(S.app_qargs(pfx_os, Con{S.QArg{1, sel_arg}, args}), S.ORef{k_n})
          EMRun{ESTerm{sc, R, None{}, False{}}, Con{EKGroupCallAnn{x_o}, rest}, ss}
        case EKGroupBodyVs{sc, m, ps, cs}:
          EMRun{ESArm{sc, m, cs, args}, Con{EKGroupBodyArm{ps}, rest}, ss}
        case _:
          EMRun{ESThrow{EEScope{"unexpected EK for ESRetPass"}}, rest, ss}

def root_top_after_fresh(fr: S.FreshRes, ns: List<&2, List<&2, U32>>, v: S.O, rest: List<&2, EK>) -> EMach:
  match fr:
    case S.FreshRes{+n, ss2}:
      EMRun{ESRetRoot{ns, Some{n}}, rest, S.ss_push_out(ss2, S.OutDef{n, S.o_ut(), v, False{}})}

def ret_root_top_rg(rg: RootGState, rk: List<&2, U32>, o: S.O, ns: List<&2, List<&2, U32>>, rest: List<&2, EK>, ss: S.SafeState) -> EMach:
  match rg:
    case RGUnset{}:
      EMRun{ESRetRoot{ns, None{}}, rest, ss}
    case RGNone{}:
      root_top_after_fresh(S.st_fresh(ss, S.name_tt(rk)), ns, S.OLet{0, 1, o, S.o_uv()}, rest)
    case RGSome{G, _}:
      root_top_after_fresh(S.st_fresh(ss, S.name_tt(rk)), ns, S.OLet{0, 0, G, S.OLet{0, 1, o, S.o_uv()}}, rest)

def step_ret_root_go(o: S.O, rg: RootGState, ns_rev: List<&2, List<&2, U32>>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ks:
    case Nil{}:
      EMRun{ESThrow{EEScope{"empty stack for ESRetRootGo"}}, Nil{}, ss}
    case Con{k, rest}:
      match k:
        case EKRootTopFinish{rk}:
          ret_root_top_rg(rg, rk, o, C.rev_names(ns_rev, Nil{}), rest, ss)
        case EKRootFiniteArm{rk, tld, fB, A, is_adt, ctrs, vs_rest, cs_rev, j, +d, chosen, hs_rev}:
          h : S.O = S.OLet{0, d, o, S.o_uv()}
          EMRun{ESRootFinite{rk, tld, fB, A, is_adt, ctrs, vs_rest, cs_rev, j, d, rg, chosen, ns_rev, Con{h, hs_rev}}, rest, ss}
        case _:
          EMRun{ESThrow{EEScope{"unexpected EK for ESRetRootGo"}}, rest, ss}

def step_ret_root(ns: List<&2, List<&2, U32>>, top: Maybe<&2, List<&2, U32>>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ks:
    case Nil{}:
      EMDoneRoot{ns, top, ss}
    case Con{EKRootCatch{_, _}, rest}:
      EMRun{ESRetRoot{ns, top}, rest, ss}
    case Con{_, _}:
      EMDoneRoot{ns, top, ss}

def throw_regroup_if(eq: Bool, rkey: List<&2, U32>, +groups2: C.NameMap<S.Group>, +gc2: U32, +grew2: Bool, saved: S.SafeState, rest: List<&2, EK>, ss1: S.SafeState) -> EMach:
  match eq:
    case True{}:
      EMRun{ESThrow{EEReroute{groups2, gc2, grew2}}, rest, S.st_restore_undo(saved, groups2, gc2, grew2)}
    case False{}:
      EMRun{ESThrow{EERegroup{rkey, groups2, gc2, grew2}}, rest, ss1}

def throw_root_fresh(fr: S.FreshRes, msg: String, rest: List<&2, EK>) -> EMach:
  match fr:
    case S.FreshRes{+n, ss2}:
      EMRun{ESRetRoot{Con{n, Nil{}}, None{}}, rest, S.ss_set_fail(ss2, n, msg)}

def throw_root_catch(rk: List<&2, U32>, saved: S.SafeState, msg: String, rest: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ss:
    case S.SafeState{_, _, _, _, _, _, _, _, _, _, groups, gc, _, _, grew, _, _, _, _}:
      throw_root_fresh(S.st_fresh(S.st_restore_undo(saved, groups, gc, grew), S.name_tt(rk)), msg, rest)

def throw_root_g_open(saved: S.SafeState, rk: List<&2, U32>, tld: C.CTLD, fB: E.VClos, A: E.Val, is_adt: Bool, ctrs: List<&2, C.CCtrInfo>, vs: List<&2, E.Val>, cs_rev: List<&2, Maybe<&2, E.Val>>, j: U32, d: U32, chosen: Maybe<&2, List<&2, E.Val>>, ns_rev: List<&2, List<&2, U32>>, rest: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ss:
    case S.SafeState{_, _, _, _, _, _, _, _, _, _, groups, gc, _, _, grew, _, _, _, _}:
      ss2 = S.st_restore_undo(saved, groups, gc, grew)
      EMRun{ESRootFinite{rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, RGNone{}, chosen, ns_rev, Nil{}}, rest, ss2}

def step_throw_one(k: EK, err: ElabErr, rest: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match k err:
    case EKItemTryCatch{ik, cols} EEReroute{groups2, gc2, grew2}:
      EMRun{ESItemTry{ik, cols}, rest, S.ss_set_groups(ss, groups2, gc2, grew2)}
    case EKItemTryCatch{ik, cols} EEScope{_}:
      EMRun{ESRetName{S.ss_names_get(ss, S.item_key(S.ss_book(ss), ik, cols))}, rest, ss}
    case EKItemTryCatch{ik, cols} EEOpen{_}:
      EMRun{ESRetName{S.ss_names_get(ss, S.item_key(S.ss_book(ss), ik, cols))}, rest, ss}
    case EKItemTryCatch{_, _} EERegroup{rkey, groups2, gc2, grew2}:
      EMRun{ESThrow{EERegroup{rkey, groups2, gc2, grew2}}, rest, ss}
    case EKItemEmitCleanup{+key, n, _} EEScope{+msg}:
      EMRun{ESThrow{EEScope{msg}}, rest, S.ss_set_fail(S.ss_pop_stack(ss, key), n, msg)}
    case EKItemEmitCleanup{+key, n, _} EEOpen{+msg}:
      EMRun{ESThrow{EEOpen{msg}}, rest, S.ss_set_fail(S.ss_pop_stack(ss, key), n, msg)}
    case EKItemEmitCleanup{+key, _, saved} EERegroup{+rkey, groups2, gc2, grew2}:
      throw_regroup_if(C.u32_list_eq(rkey, key), rkey, groups2, gc2, grew2, saved, rest, S.ss_pop_stack(ss, key))
    case EKItemEmitCleanup{+key, _, _} EEReroute{groups2, gc2, grew2}:
      EMRun{ESThrow{EEReroute{groups2, gc2, grew2}}, rest, S.ss_pop_stack(ss, key)}
    case EKArgsCatch{sc, is_ref, head_k, head_o, mT, xs, live} EEReroute{groups2, gc2, grew2}:
      EMRun{ESArgs{sc, is_ref, head_k, head_o, mT, xs, live}, rest, S.ss_set_groups(ss, groups2, gc2, grew2)}
    case EKArgsCatch{_, _, _, _, _, _, _} other_err:
      EMRun{ESThrow{other_err}, rest, ss}
    case EKRootGTele{saved, rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, chosen, ns_rev} EEOpen{_}:
      throw_root_g_open(saved, rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, chosen, ns_rev, rest, ss)
    case EKRootGTerm{saved, _, rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, chosen, ns_rev} EEOpen{_}:
      throw_root_g_open(saved, rk, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, chosen, ns_rev, rest, ss)
    case EKRootCatch{rk, saved} EEScope{msg}:
      throw_root_catch(rk, saved, msg, rest, ss)
    case EKRootCatch{rk, saved} EEOpen{msg}:
      throw_root_catch(rk, saved, msg, rest, ss)
    case _ other_err:
      EMRun{ESThrow{other_err}, rest, ss}

def step_throw(err: ElabErr, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ks:
    case Nil{}:
      EMDoneErr{err, ss}
    case Con{k, rest}:
      step_throw_one(k, err, rest, ss)

# ---- AdtCtrs & RootAnnCols ----

def adt_efq_fresh(fr: S.FreshRes, ps: List<&2, S.OBinder>, ps_q: List<&2, S.QBinder>, ps_v: List<&2, S.QArg>, t: U32, +n: List<&2, U32>, ks: List<&2, EK>) -> EMach:
  match fr:
    case S.FreshRes{efq_n, ss2}:
      at_n = S.o_apps(ps_v, S.ORef{n})
      d_efq : S.OutDef = S.OutDef{efq_n, S.o_alls(ps, S.OAll{1, t, at_n, S.OEnu{Nil{}}}, False{}), S.o_lams(ps_q, S.OPrj{S.OEfq{}}), False{}}
      EMRun{ESRetName{n}, ks, S.ss_push_out(ss2, d_efq)}

def adt_finish_empty(is_empty: Bool, ps: List<&2, S.OBinder>, ps_q: List<&2, S.QBinder>, ps_v: List<&2, S.QArg>, t: U32, +n: List<&2, U32>, ks: List<&2, EK>, ss1: S.SafeState) -> EMach:
  match is_empty:
    case False{}:
      EMRun{ESRetName{n}, ks, ss1}
    case True{}:
      adt_efq_fresh(S.st_fresh(ss1, C.rev_u32_app(n, C.str_to_bytes(".efq"))), ps, ps_q, ps_v, t, n, ks)

def step_adt_ctrs(+sc: S.Scope, +ps: List<&2, S.OBinder>, +xs: List<&2, E.Val>, +G: S.O, +n: List<&2, U32>, +am: List<&2, U32>, ctrs: List<&2, C.CCtrInfo>, ks_rev: List<&2, List<&2, U32>>, fs_rev: List<&2, S.O>, is_empty: Bool, ks: List<&2, EK>, +ss: S.SafeState) -> EMach:
  match ctrs:
    case Nil{}:
      +c_ks = C.rev_names(ks_rev, Nil{})
      c_fs = S.rev_os(fs_rev, Nil{})
      +t = S.sc_D(sc)
      +enu : S.O = S.OEnu{c_ks}
      +ps_q = S.obinders_to_qbinders(ps, Nil{})
      +ps_v = binders_to_qvars(ps, Nil{})
      d_arms : S.OutDef = S.OutDef{am, S.o_alls(ps, S.OAll{1, t, enu, G}, False{}), S.o_lams(ps_q, make_mats(c_ks, c_fs)), False{}}
      at_am = S.o_apps(ps_v, S.ORef{am})
      d_adt : S.OutDef = S.OutDef{n, S.o_alls(ps, G, False{}), S.o_lams(ps_q, S.OSig{1, t, enu, S.OApp{1, at_am, S.OVar{t}}}), False{}}
      ss1 = S.ss_push_out(S.ss_push_out(ss, d_arms), d_adt)
      adt_finish_empty(is_empty, ps, ps_q, ps_v, t, n, ks, ss1)
    case Con{C.CCtrInfo{ck, _, cT, _}, rest_ctrs}:
      filled = E.tele_fill(S.ss_book(ss), E.VThunk{cT, C.ITEmp{}}, xs)
      kf : EK = EKAdtCtrTele{sc, ps, xs, G, n, am, ck, rest_ctrs, ks_rev, fs_rev, is_empty}
      EMRun{ESTeleOpen{sc, filled, Nil{}, 100000, Nil{}, Nil{}}, Con{kf, ks}, ss}

def step_root_ann_cols(ps: List<&2, S.OBinder>, cs: List<&2, Maybe<&2, E.Val>>, acc_rev: List<&2, S.QArg>, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match ps cs:
    case Con{S.OBinder{q, _, _}, ps_rest} Con{Some{v}, cs_rest}:
      EMRun{ESTerm{S.scope_nil(Nil{}), v, None{}, False{}}, Con{EKRootAnnColItem{q, ps_rest, cs_rest, acc_rev}, ks}, ss}
    case _ _:
      EMRun{ESRetPass{S.rev_qargs(acc_rev, Nil{})}, ks, ss}

# ---- Main Elaborator CEK Step & Loop ----

def elab_step(st: EState, ks: List<&2, EK>, ss: S.SafeState) -> EMach:
  match st:
    case ESRootEmit{k}:
      step_root_emit(k, ks, ss)
    case ESRootGo{k, tld, T, cs_rev, j, d, rg, chosen, ns_rev}:
      step_root_go(k, tld, T, cs_rev, j, d, rg, chosen, ns_rev, ks, ss)
    case ESRootFinite{k, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, rg, chosen, ns_rev, hs_rev}:
      step_root_finite(k, tld, fB, A, is_adt, ctrs, vs, cs_rev, j, d, rg, chosen, ns_rev, hs_rev, ks, ss)
    case ESRootAnnCols{ps, cs, acc_rev}:
      step_root_ann_cols(ps, cs, acc_rev, ks, ss)
    case ESItemTry{+k, +cols}:
      EMRun{ESItemRef{k, cols, True{}}, Con{EKItemTryCatch{k, cols}, ks}, ss}
    case ESItemRef{k, cols, live}:
      step_item_ref(k, cols, live, ks, ss)
    case ESItemEmit{k, cols, n}:
      step_item_emit(k, cols, n, ks, ss)
    case ESTeleOpen{sc, T, cols, rem, ps_rev, xs_rev}:
      step_tele_open(sc, T, cols, rem, ps_rev, xs_rev, ks, ss)
    case ESAdtCtrs{sc, ps, xs, G, n, am, ctrs, ks_rev, fs_rev, is_empty}:
      step_adt_ctrs(sc, ps, xs, G, n, am, ctrs, ks_rev, fs_rev, is_empty, ks, ss)
    case ESGroupModes{g, ms, s0, lead, acc_rev}:
      step_group_modes(g, ms, s0, lead, acc_rev, ks, ss)
    case ESGroupBodies{g, ms, s0, ks_cv, lead, acc_rev}:
      step_group_bodies(g, ms, s0, ks_cv, lead, acc_rev, ks, ss)
    case ESGroupVs{sc, xs, qs, j, nx, acc_rev}:
      step_group_vs(sc, xs, qs, j, nx, acc_rev, ks, ss)
    case ESArm{sc, k, cols, vs}:
      step_arm(sc, k, cols, vs, ks, ss)
    case ESTree{sc, t, goal, fs}:
      step_tree(sc, t, goal, fs, ks, ss)
    case ESConvoy{sc, cv, cont}:
      step_convoy(sc, cv, cont, ks, ss)
    case ESSwi{sc, t, goal, fs, cv}:
      step_swi(sc, t, goal, fs, cv, ks, ss)
    case ESTerm{sc, t, goal, live}:
      step_term(sc, t, goal, live, ks, ss)
    case ESArgs{sc, is_ref, head_k, head_o, T, xs, live}:
      step_args(sc, is_ref, head_k, head_o, T, xs, live, ks, ss)
    case ESPass{sc, n_opt, ps, qs, live, acc_rev}:
      step_pass(sc, n_opt, ps, qs, live, acc_rev, ks, ss)
    case ESArgTerm{sc, x, A, live}:
      step_arg_term(sc, x, A, live, ks, ss)
    case ESCtrFields{sc, F, xs, live, acc_rev}:
      step_ctr_fields(sc, F, xs, live, acc_rev, ks, ss)
    case ESLet{sc_orig, sc_cur, lks, lids, lqs, vs, f_body, f_env, goal, live, inl, j, ls_rev, all_ks, all_ids, all_qs, all_vs}:
      step_let(sc_orig, sc_cur, lks, lids, lqs, vs, f_body, f_env, goal, live, inl, j, ls_rev, all_ks, all_ids, all_qs, all_vs, ks, ss)
    case ESAnn{sc, o, mT, why}:
      step_ann(sc, o, mT, why, ks, ss)
    case ESRetO{o}:
      step_ret_o(o, ks, ss)
    case ESRetName{n}:
      step_ret_name(n, ks, ss)
    case ESRetTele{sc, ps, xs, T}:
      step_ret_tele(sc, ps, xs, T, ks, ss)
    case ESRetPass{args}:
      step_ret_pass(args, ks, ss)
    case ESRetRoot{ns, top}:
      step_ret_root(ns, top, ks, ss)
    case ESRetRootGo{o, rg, ns_rev}:
      step_ret_root_go(o, rg, ns_rev, ks, ss)
    case ESThrow{err}:
      step_throw(err, ks, ss)

def elab_loop(fuel: Nat, m: EMach) -> EMach:
  match fuel:
    case 0n:
      m
    case 1n+fl:
      match m:
        case EMRun{st, ks, ss}:
          elab_loop(fl, elab_step(st, ks, ss))
        case done:
          done

# ---- Multi-Pass Driver: safe_pass & safe_emit_book ----

type RootEntry is Data:
  RootEntry{k: List<&2, U32>, ns: List<&2, List<&2, U32>>, top: Maybe<&2, List<&2, U32>>}

def rev_roots(xs: List<&2, RootEntry>, acc: List<&2, RootEntry>) -> List<&2, RootEntry>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_roots(rest, Con{x, acc})

type RootsAcc is Data:
  RootsAcc{seen: C.NameMap<U32>, acc: List<&2, List<&2, U32>>}

def collect_roots_push(seen_ok: Bool, is_base: Bool, +k: List<&2, U32>, seen: C.NameMap<U32>, acc: List<&2, List<&2, U32>>) -> RootsAcc:
  match seen_ok is_base:
    case False{} False{}:
      RootsAcc{C.nm_set(U32, seen, k, 1), Con{k, acc}}
    case False{} True{}:
      RootsAcc{C.nm_set(U32, seen, k, 1), acc}
    case True{} _:
      RootsAcc{seen, acc}

def tld_is_base(mt: Maybe<&2, C.CTLD>) -> Bool:
  match mt:
    case Some{C.CADTDecl{_, _, _, _, b}}:
      b
    case Some{C.CDefDecl{_, _, _, _, b, _, _, _, _}}:
      b
    case None{}:
      True{}

def collect_roots_go(order_rev: List<&2, List<&2, U32>>, +bk: C.CBook, ra: RootsAcc) -> List<&2, List<&2, U32>>:
  match order_rev ra:
    case Nil{} RootsAcc{_, acc}:
      acc
    case Con{+k, rest} RootsAcc{+seen, acc}:
      ra2 = collect_roots_push(C.nm_has(U32, seen, k), tld_is_base(E.tld_get(bk, k)), k, seen, acc)
      collect_roots_go(rest, bk, ra2)

def build_order_idx_go(ks: List<&2, List<&2, U32>>, idx: U32, map: C.NameMap<U32>) -> C.NameMap<U32>:
  match ks:
    case Nil{}:
      map
    case Con{k, rest}:
      +i2 = idx
      build_order_idx_go(rest, U32.add(i2, 1), C.nm_set(U32, map, k, i2))

type RootsLoopRes is Data:
  RootsLoopRes{roots: List<&2, RootEntry>, ss: S.SafeState}

def run_root_res(em: EMach, k: List<&2, U32>, acc: List<&2, RootEntry>, ss_orig: S.SafeState) -> RootsLoopRes:
  match em:
    case EMDoneRoot{ns, top, ss2}:
      RootsLoopRes{Con{RootEntry{k, ns, top}, acc}, ss2}
    case EMDoneErr{_, ss2}:
      RootsLoopRes{acc, ss2}
    case EMRun{_, _, _}:
      RootsLoopRes{acc, ss_orig}
    case EMDoneO{_, ss2}:
      RootsLoopRes{acc, ss2}
    case EMDoneName{_, ss2}:
      RootsLoopRes{acc, ss2}

def run_roots_go(ks: List<&2, List<&2, U32>>, rlr: RootsLoopRes) -> RootsLoopRes:
  match ks rlr:
    case Nil{} RootsLoopRes{acc, ss}:
      RootsLoopRes{rev_roots(acc, Nil{}), ss}
    case Con{+k, rest} RootsLoopRes{acc, +ss}:
      run_roots_go(rest, run_root_res(elab_loop(50000000n, EMRun{ESRootEmit{k}, Nil{}, ss}), k, acc, ss))

def em_extract_ss(em: EMach) -> S.SafeState:
  match em:
    case EMDoneName{_, ss2}:
      ss2
    case EMDoneO{_, ss2}:
      ss2
    case EMDoneRoot{_, _, ss2}:
      ss2
    case EMDoneErr{_, ss2}:
      ss2
    case EMRun{_, _, ss2}:
      ss2

def drain_todo_loop(fuel: Nat, ss: S.SafeState) -> S.SafeState:
  match fuel:
    case 0n:
      ss
    case 1n+fl:
      match ss:
        case S.SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}:
          match todo:
            case Nil{}:
              S.SafeState{book, mb, out_rev, names, name_keys, seen, Nil{}, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}
            case Con{S.TodoItem{tk, tcols}, todo_rest}:
              ss1 : S.SafeState = S.SafeState{book, mb, out_rev, names, name_keys, seen, todo_rest, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}
              drain_todo_loop(fl, em_extract_ss(elab_loop(50000000n, EMRun{ESItemTry{tk, tcols}, Nil{}, ss1})))

def ng_key_in_groups(is_tab: Bool, key: List<&2, U32>, groups: C.NameMap<S.Group>) -> Bool:
  match is_tab:
    case True{}:
      False{}
    case False{}:
      C.nm_has(S.Group, groups, S.key_head(key))

def any_nongroup_in_groups(keys: List<&2, List<&2, U32>>, hit: Bool, +groups: C.NameMap<S.Group>) -> Bool:
  match keys hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{+key, rest} False{}:
      any_nongroup_in_groups(rest, ng_key_in_groups(S.is_tab_key(key), key, groups), groups)

# Bad-ref fixed point propagation
type DefRefs is Data:
  DefRefs{k: List<&2, U32>, refs: List<&2, List<&2, U32>>}

def build_def_refs(defs: List<&2, S.OutDef>, acc: List<&2, DefRefs>) -> List<&2, DefRefs>:
  match defs:
    case Nil{}:
      acc
    case Con{S.OutDef{k, T, v, _}, rest}:
      build_def_refs(rest, Con{DefRefs{k, S.o_refs_two(T, v)}, acc})

def find_bad_ref_go(refs: List<&2, List<&2, U32>>, found: Maybe<&2, String>, +bad: C.NameMap<String>) -> Maybe<&2, String>:
  match refs found:
    case _ Some{why}:
      Some{why}
    case Nil{} None{}:
      None{}
    case Con{r, rest} None{}:
      find_bad_ref_go(rest, C.nm_get(String, bad, r), bad)

type BadPassRes is Data:
  BadPassRes{more: Bool, bad: C.NameMap<String>}

def bad_pass_m(mw: Maybe<&2, String>, k: List<&2, U32>, bad: C.NameMap<String>, more: Bool) -> BadPassRes:
  match mw:
    case None{}:
      BadPassRes{more, bad}
    case Some{why}:
      BadPassRes{True{}, C.nm_set(String, bad, k, why)}

def bad_pass_apply(already: Bool, k: List<&2, U32>, refs: List<&2, List<&2, U32>>, +bad: C.NameMap<String>, more: Bool) -> BadPassRes:
  match already:
    case True{}:
      BadPassRes{more, bad}
    case False{}:
      bad_pass_m(find_bad_ref_go(refs, None{}, bad), k, bad, more)

def bad_pass_one(drs: List<&2, DefRefs>, bpr: BadPassRes) -> BadPassRes:
  match drs bpr:
    case Nil{} r:
      r
    case Con{DefRefs{+k, refs}, rest} BadPassRes{more, +bad}:
      bad_pass_one(rest, bad_pass_apply(C.nm_has(String, bad, k), k, refs, bad, more))

def bad_fix_loop(fuel: Nat, +drs: List<&2, DefRefs>, bpr: BadPassRes) -> C.NameMap<String>:
  match fuel bpr:
    case 0n BadPassRes{_, bad}:
      bad
    case 1n+fl BadPassRes{False{}, bad}:
      bad
    case 1n+fl BadPassRes{True{}, bad}:
      bad_fix_loop(fl, drs, bad_pass_one(drs, BadPassRes{False{}, bad}))

def fob_if(is_bad: Bool, d: S.OutDef, acc: List<&2, S.OutDef>) -> List<&2, S.OutDef>:
  match is_bad:
    case True{}:
      acc
    case False{}:
      Con{d, acc}

def filter_out_bad(defs: List<&2, S.OutDef>, +bad: C.NameMap<String>, acc: List<&2, S.OutDef>) -> List<&2, S.OutDef>:
  match defs:
    case Nil{}:
      S.rev_outdefs(acc, Nil{})
    case Con{S.OutDef{+k, T, v, opq}, rest}:
      filter_out_bad(rest, bad, fob_if(C.nm_has(String, bad, k), S.OutDef{k, T, v, opq}, acc))

def first_bad_in_ns(ns: List<&2, List<&2, U32>>, found: Maybe<&2, String>, +bad: C.NameMap<String>) -> Maybe<&2, String>:
  match ns found:
    case _ Some{why}:
      Some{why}
    case Nil{} None{}:
      None{}
    case Con{n, rest} None{}:
      first_bad_in_ns(rest, C.nm_get(String, bad, n), bad)

def root_oos_after_ns(m_ns: Maybe<&2, String>, ns: List<&2, List<&2, U32>>, top: Maybe<&2, List<&2, U32>>, bad: C.NameMap<String>) -> Maybe<&2, String>:
  match m_ns ns top:
    case Some{why} _ _:
      Some{why}
    case None{} _ Some{tn}:
      C.nm_get(String, bad, tn)
    case None{} Nil{} None{}:
      Some{"no kernel def"}
    case None{} Con{_, _} None{}:
      None{}

def root_oos_reason(r: RootEntry, +bad: C.NameMap<String>) -> Maybe<&2, String>:
  match r:
    case RootEntry{_, +ns, top}:
      root_oos_after_ns(first_bad_in_ns(ns, None{}, bad), ns, top, bad)

def any_root_oos_go(roots: List<&2, RootEntry>, found: Maybe<&2, String>, +bad: C.NameMap<String>) -> Maybe<&2, String>:
  match roots found:
    case _ Some{why}:
      Some{why}
    case Nil{} None{}:
      None{}
    case Con{r, rest} None{}:
      any_root_oos_go(rest, root_oos_reason(r, bad), bad)

type SafeEmitRes is Data:
  SafeOk{text: String}
  SafeSkip{reason: String}

type PassRes is Data:
  PassDone{res: SafeEmitRes}
  PassRetry{groups: C.NameMap<S.Group>, gc: U32}

def pass_emit_or_skip(moos: Maybe<&2, String>, out_fwd: List<&2, S.OutDef>, bad: C.NameMap<String>, taken_list: List<&2, List<&2, U32>>) -> PassRes:
  match moos:
    case Some{why}:
      PassDone{SafeSkip{why}}
    case None{}:
      PassDone{SafeOk{S.book_show(filter_out_bad(out_fwd, bad, Nil{}), taken_list)}}

def safe_pass_finish(stale: Bool, roots: List<&2, RootEntry>, ss: S.SafeState) -> PassRes:
  match stale ss:
    case True{} S.SafeState{_, _, _, _, _, _, _, _, _, _, groups, gc, _, _, _, _, _, _, _}:
      PassRetry{groups, gc}
    case False{} S.SafeState{_, _, out_rev, _, _, _, _, _, taken_list, fail, _, _, _, _, _, _, _, _, _}:
      +out_fwd = S.rev_outdefs(out_rev, Nil{})
      drs = build_def_refs(out_fwd, Nil{})
      +bad = bad_fix_loop(1000n, drs, BadPassRes{True{}, fail})
      pass_emit_or_skip(any_root_oos_go(roots, None{}, bad), out_fwd, bad, taken_list)

def safe_pass_after_drain(roots: List<&2, RootEntry>, +ss2: S.SafeState, g0: U32) -> PassRes:
  match ss2:
    case S.SafeState{_, _, _, _, name_keys, _, _, _, _, _, groups2, gc2, _, _, grew, _, _, _, _}:
      stale = Bool.or(grew, Bool.and(U32.is_gt(gc2, g0), any_nongroup_in_groups(name_keys, False{}, groups2)))
      safe_pass_finish(stale, roots, ss2)

def safe_pass_after_roots(rlr: RootsLoopRes, g0: U32) -> PassRes:
  match rlr:
    case RootsLoopRes{roots, ss1}:
      safe_pass_after_drain(roots, drain_todo_loop(100000n, ss1), g0)

def safe_pass(+bk: C.CBook, order_idx: C.NameMap<U32>, inst_cands: C.NameMap<List<&2, List<&2, E.Val>>>, root_ks: List<&2, List<&2, U32>>, groups: C.NameMap<S.Group>, +g0: U32) -> PassRes:
  ss0 : S.SafeState = S.SafeState{bk, bk, Nil{}, C.nm_emp(List<&2, U32>), Nil{}, C.nm_emp(U32), Nil{}, C.nm_emp(U32), Nil{}, C.nm_emp(String), groups, g0, Nil{}, C.nm_emp(U32), False{}, C.nm_emp(List<&2, U32>), C.nm_emp(Bool), order_idx, inst_cands}
  safe_pass_after_roots(run_roots_go(root_ks, RootsLoopRes{Nil{}, ss0}), g0)

def safe_book_loop(fuel: Nat, +bk: C.CBook, +order_idx: C.NameMap<U32>, +inst_cands: C.NameMap<List<&2, List<&2, E.Val>>>, +root_ks: List<&2, List<&2, U32>>, pr: PassRes) -> SafeEmitRes:
  match fuel pr:
    case 0n _:
      SafeSkip{"pass limit exceeded"}
    case 1n+_ PassDone{res}:
      res
    case 1n+fl PassRetry{groups2, gc2}:
      safe_book_loop(fl, bk, order_idx, inst_cands, root_ks, safe_pass(bk, order_idx, inst_cands, root_ks, groups2, gc2))

def safe_emit_book(+bk: C.CBook) -> SafeEmitRes:
  match bk:
    case C.CBook{_, _, +order_rev, _}:
      +order_fwd = C.rev_names(order_rev, Nil{})
      order_idx = build_order_idx_go(order_fwd, 0, C.nm_emp(U32))
      inst_cands = S.collect_cands_book(order_fwd, bk)
      root_ks = collect_roots_go(order_rev, bk, RootsAcc{C.nm_emp(U32), Nil{}})
      safe_book_loop(16n, bk, order_idx, inst_cands, root_ks, PassRetry{C.nm_emp(S.Group), 0})
