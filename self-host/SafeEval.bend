# Pure Bend 2 Evaluator, Normalizer, Conversion, Synthesizer & Model Search for Safe.bend
import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./Flatten.bend as F

# ---- Core Value & Defunctionalized Closures ----

type VClos is Data:
  CLTerm{i: U32, body: C.CTerm, env: C.IntTrie<Val>}
  CLEta{t: Val, tyB: VClos}
  CLGoal{c_k: List<&2, U32>, tyB: VClos, xs_rev: List<&2, Val>, all_B: VClos}
  CLRebuild{c_k: List<&2, U32>, f_adt: Val, tyB: VClos, xs_rev: List<&2, Val>, x_f: VClos}
  CLLamTyped{v_f: VClos, g_B: VClos}
  CLLhsExt{parent: Val, ck: List<&2, U32>, rem: U32, xs_rev: List<&2, Val>}

type Val is Data:
  VVar{k: List<&2, U32>, lvl: U32}
  VPlusVar{k: List<&2, U32>}
  VRef{k: List<&2, U32>, offload: Bool}
  VLam{k: List<&2, U32>, q: A.Quan, cl: VClos}
  VAll{q: A.Quan, k: List<&2, U32>, tyA: Val, tyB: VClos}
  VLet{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, Val>, f: C.CTerm, env: C.IntTrie<Val>}
  VTyp{g: Val}
  VQnt{}
  VQua{q: A.Quan}
  VMin{a: Val, b: Val}
  VApp{f: Val, x: Val}
  VADT{k: List<&2, U32>, xs: List<&2, Val>, r: List<&2, List<&2, U32>>}
  VCtr{k: List<&2, U32>, xs: List<&2, Val>}
  VLitNat{v: U32}
  VLitU32{v: U32}
  VLitF32{bits: U32}
  VLitStr{cs: List<&2, U32>}
  VMat{k: List<&2, U32>, h: Val, m: Val}
  VEfq{}
  VEql{a: Val, b: Val, T: Val}
  VRfl{}
  VRwt{e: Val, p: Val, f: Val}
  VHol{k: List<&2, U32>}
  VAnn{x: Val, T: Val}
  VThunk{t: C.CTerm, env: C.IntTrie<Val>}

# ---- Basic Helpers on Val, Lists, Quan ----

def quant_u32(q: A.Quan) -> U32:
  match q:
    case A.QNone{}:
      0
    case A.QLone{}:
      1
    case A.QMany{}:
      2

def quant_eq(a: A.Quan, b: A.Quan) -> Bool:
  U32.is_eq(quant_u32(a), quant_u32(b))

def rev_vals(xs: List<&2, Val>, acc: List<&2, Val>) -> List<&2, Val>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_vals(rest, Con{x, acc})

def app_vals(xs: List<&2, Val>, ys: List<&2, Val>) -> List<&2, Val>:
  rev_vals(rev_vals(xs, Nil{}), ys)

def len_vals_go(xs: List<&2, Val>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_vals_go(rest, U32.add(acc, 1))

def len_vals(xs: List<&2, Val>) -> U32:
  len_vals_go(xs, 0)

def map_thunks_go(ts: List<&2, C.CTerm>, +env: C.IntTrie<Val>, acc: List<&2, Val>) -> List<&2, Val>:
  match ts:
    case Nil{}:
      rev_vals(acc, Nil{})
    case Con{t, rest}:
      map_thunks_go(rest, env, Con{VThunk{t, env}, acc})

def extend_env_vals(ids: List<&2, U32>, vs: List<&2, Val>, env: C.IntTrie<Val>) -> C.IntTrie<Val>:
  match ids vs:
    case Con{i, ir} Con{v, vr}:
      extend_env_vals(ir, vr, C.it_set(Val, env, i, v))
    case _ _:
      env

def name_in_list_step(rest: List<&2, List<&2, U32>>, eq: Bool, k: List<&2, U32>) -> Bool:
  match rest eq:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{x, more} False{}:
      +k2 = k
      name_in_list_step(more, C.u32_list_eq(x, k2), k2)

def name_in_list(xs: List<&2, List<&2, U32>>, k: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      +k2 = k
      name_in_list_step(rest, C.u32_list_eq(x, k2), k2)

def names_subset_go(sub: List<&2, List<&2, U32>>, ok: Bool, +sup: List<&2, List<&2, U32>>) -> Bool:
  match sub ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{x, rest} True{}:
      names_subset_go(rest, name_in_list(sup, x), sup)

def names_subset(sub: List<&2, List<&2, U32>>, sup: List<&2, List<&2, U32>>) -> Bool:
  names_subset_go(sub, True{}, sup)

def len_names_go(xs: List<&2, List<&2, U32>>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_names_go(rest, U32.add(acc, 1))

def len_names(xs: List<&2, List<&2, U32>>) -> U32:
  len_names_go(xs, 0)

def lit_nat_val_if(is_z: Bool, n: U32) -> Maybe<&2, Val>:
  match is_z:
    case True{}:
      Some{VCtr{C.str_to_bytes("Zero"), Nil{}}}
    case False{}:
      Some{VCtr{C.str_to_bytes("Succ"), Con{VLitNat{U32.sub(n, 1)}, Nil{}}}}

def lit_step_val(v: Val) -> Maybe<&2, Val>:
  match v:
    case VLitStr{cs}:
      match cs:
        case Nil{}:
          Some{VCtr{C.str_to_bytes("SNil"), Nil{}}}
        case Con{c, rest}:
          ch : Val = VCtr{C.str_to_bytes("Chr"), Con{VLitU32{c}, Nil{}}}
          Some{VCtr{C.str_to_bytes("SCon"), Con{ch, Con{VLitStr{rest}, Nil{}}}}}
    case VLitU32{n}:
      Some{VCtr{C.str_to_bytes("U32"), Con{VThunk{F.word_to_term(n), C.ITEmp{}}, Nil{}}}}
    case VLitF32{bits}:
      Some{VCtr{C.str_to_bytes("F32"), Con{VThunk{F.word_to_term(bits), C.ITEmp{}}, Nil{}}}}
    case VLitNat{+n}:
      lit_nat_val_if(U32.is_eq(n, 0), n)
    case _:
      None{}

def tld_get(bk: C.CBook, k: List<&2, U32>) -> Maybe<&2, C.CTLD>:
  match bk:
    case C.CBook{tlds, _, _, _}:
      C.nm_get(C.CTLD, tlds, k)

def ctr_get(bk: C.CBook, k: List<&2, U32>) -> Maybe<&2, C.CCtrInfo>:
  match bk:
    case C.CBook{_, ctrs, _, _}:
      C.nm_get(C.CCtrInfo, ctrs, k)

def tld_type(tld: C.CTLD) -> C.CTerm:
  match tld:
    case C.CADTDecl{_, _, T, _, _}:
      T
    case C.CDefDecl{_, _, T, _, _, _, _, _, _}:
      T

def tld_arity(tld: C.CTLD) -> U32:
  match tld:
    case C.CADTDecl{n, _, _, _, _}:
      n
    case C.CDefDecl{n, _, _, _, _, _, _, _, _}:
      n

# ---- Head Force, Open, Strip, Unapply (No Def Unfolding) ----

type FHSt is Data:
  FHGo{v: Val}
  FHDone{v: Val}

def fh_var_lookup(mv: Maybe<&2, Val>, k: List<&2, U32>, i: U32) -> FHSt:
  match mv:
    case Some{v}:
      FHGo{v}
    case None{}:
      FHDone{VVar{k, i}}

def fh_thunk(t: C.CTerm, +env: C.IntTrie<Val>) -> FHSt:
  match t:
    case C.CVar{k, +i, is_plus, ref_v}:
      match is_plus:
        case True{}:
          FHDone{VPlusVar{k}}
        case False{}:
          match ref_v:
            case Some{rv}:
              FHGo{VThunk{rv, env}}
            case None{}:
              fh_var_lookup(C.it_get(Val, env, i), k, i)
    case C.CRef{k, off}:
      FHDone{VRef{k, off}}
    case C.CSub{i, p, f}:
      FHGo{VThunk{f, C.it_set(Val, env, i, VThunk{F.patt_term(p), env})}}
    case C.CLet{ks, ids, qs, vs, f}:
      FHDone{VLet{ks, ids, qs, map_thunks_go(vs, env, Nil{}), f, env}}
    case C.CTyp{g}:
      FHDone{VTyp{VThunk{g, env}}}
    case C.CQnt{}:
      FHDone{VQnt{}}
    case C.CQua{q}:
      FHDone{VQua{q}}
    case C.CMin{a, b}:
      FHDone{VMin{VThunk{a, env}, VThunk{b, env}}}
    case C.CAll{q, k, i, tyA, tyB}:
      FHDone{VAll{q, k, VThunk{tyA, env}, CLTerm{i, tyB, env}}}
    case C.CLam{k, i, q, f}:
      FHDone{VLam{k, q, CLTerm{i, f, env}}}
    case C.CApp{f, x}:
      FHDone{VApp{VThunk{f, env}, VThunk{x, env}}}
    case C.CADT{k, xs, r}:
      FHDone{VADT{k, map_thunks_go(xs, env, Nil{}), r}}
    case C.CCtr{k, xs}:
      FHDone{VCtr{k, map_thunks_go(xs, env, Nil{})}}
    case C.CLitNat{v}:
      FHDone{VLitNat{v}}
    case C.CLitU32{v}:
      FHDone{VLitU32{v}}
    case C.CLitF32{bits}:
      FHDone{VLitF32{bits}}
    case C.CLitStr{cs}:
      FHDone{VLitStr{cs}}
    case C.CMat{k, h, m}:
      FHDone{VMat{k, VThunk{h, env}, VThunk{m, env}}}
    case C.CEfq{}:
      FHDone{VEfq{}}
    case C.CEql{a, b, T}:
      FHDone{VEql{VThunk{a, env}, VThunk{b, env}, VThunk{T, env}}}
    case C.CRfl{}:
      FHDone{VRfl{}}
    case C.CRwt{e, p, f}:
      FHDone{VRwt{VThunk{e, env}, VThunk{p, env}, VThunk{f, env}}}
    case C.CHol{k}:
      FHDone{VHol{k}}
    case C.CAnn{x, T}:
      FHDone{VAnn{VThunk{x, env}, VThunk{T, env}}}

def force_head_loop(fuel: Nat, st: FHSt) -> Val:
  match fuel:
    case 0n:
      match st:
        case FHDone{v}:
          v
        case FHGo{v}:
          v
    case 1n+f:
      match st:
        case FHDone{v}:
          v
        case FHGo{v}:
          match v:
            case VThunk{t, env}:
              force_head_loop(f, fh_thunk(t, env))
            case other:
              other

def force_head(v: Val) -> Val:
  force_head_loop(10000n, FHGo{v})

type OpenRes is Data:
  OpenRes{x: Val, T: Maybe<&2, Val>}

type OpenSt is Data:
  OSCont{v: Val, mT: Maybe<&2, Val>}
  OSDone{res: OpenRes}

def open_step_val(fv: Val, mT: Maybe<&2, Val>) -> OpenSt:
  match fv mT:
    case VAnn{x, T} None{}:
      OSCont{x, Some{force_head(T)}}
    case VAnn{x, _} Some{t0}:
      OSCont{x, Some{t0}}
    case other _:
      OSDone{OpenRes{other, mT}}

def open_loop(fuel: Nat, st: OpenSt) -> OpenRes:
  match fuel:
    case 0n:
      match st:
        case OSDone{r}:
          r
        case OSCont{v, mT}:
          OpenRes{v, mT}
    case 1n+f:
      match st:
        case OSDone{r}:
          r
        case OSCont{v, mT}:
          open_loop(f, open_step_val(force_head(v), mT))

def open_val(v: Val) -> OpenRes:
  open_loop(1000n, OSCont{v, None{}})

def open_res_x(or: OpenRes) -> Val:
  match or:
    case OpenRes{x, _}:
      x

def strip_val(v: Val) -> Val:
  open_res_x(open_val(v))

def typed_val_check(or: OpenRes, v: Val, T: Val) -> Val:
  match or:
    case OpenRes{_, None{}}:
      VAnn{v, T}
    case OpenRes{_, Some{_}}:
      v

def typed_val(v: Val, mT: Maybe<&2, Val>) -> Val:
  match mT:
    case None{}:
      v
    case Some{T}:
      +v2 = v
      typed_val_check(open_val(v2), v2, T)

type UnappRes is Data:
  UnappRes{h: Val, xs: List<&2, Val>}

type UnappSt is Data:
  UACont{h: Val, acc: List<&2, Val>}
  UADone{res: UnappRes}

def unapp_step_val(sv: Val, orig_h: Val, acc: List<&2, Val>) -> UnappSt:
  match sv:
    case VApp{fn, x}:
      UACont{fn, Con{x, acc}}
    case _:
      UADone{UnappRes{orig_h, acc}}

def unapply_go(fuel: Nat, st: UnappSt) -> UnappRes:
  match fuel:
    case 0n:
      match st:
        case UADone{r}:
          r
        case UACont{h, acc}:
          UnappRes{h, acc}
    case 1n+fl:
      match st:
        case UADone{r}:
          r
        case UACont{+h, acc}:
          unapply_go(fl, unapp_step_val(strip_val(h), h, acc))

def unapply_val(v: Val) -> UnappRes:
  unapply_go(10000n, UACont{v, Nil{}})

def is_node_val(v: Val) -> Bool:
  match v:
    case VLam{_, _, _}:
      True{}
    case VMat{_, _, _}:
      True{}
    case VEfq{}:
      True{}
    case _:
      False{}

# ---- Unified WNF + Closure Application CEK Machine ----

type WLhs is Data:
  WLNone{}
  WLSome{t: Val, n: U32}

type WFrame is Data:
  WFApp{x: Val}
  WFMnA{b: Val}
  WFMnB{a: Val}
  WFMat{mat_t: Val, e: Val, lhs: WLhs}
  WFRwt{orig_e: Val, p: Val, f: Val}
  WFGoalNext{c_k: List<&2, U32>, xs_rev: List<&2, Val>, all_B: VClos}
  WFRebuildNext{c_k: List<&2, U32>, f_adt: Val, xs_rev: List<&2, Val>, x_f: VClos}
  WFLamTyped{v_orig: Val, v_head: Val}

type WPhase is Data:
  WFocus{tm: Val, lhs: WLhs}
  WBack{tm: Val}
  WApplyClos{cl: VClos, arg: Val, lhs: WLhs}

type WMach is Data:
  WRun{ph: WPhase, frs: List<&2, WFrame>}
  WDone{v: Val}

def count_wapps_go(frs: List<&2, WFrame>, acc: U32) -> U32:
  match frs:
    case Con{WFApp{_}, rest}:
      count_wapps_go(rest, U32.add(acc, 1))
    case _:
      acc

def push_cxs_wapps_rev(cxs_rev: List<&2, Val>, frs: List<&2, WFrame>) -> List<&2, WFrame>:
  match cxs_rev:
    case Nil{}:
      frs
    case Con{x, rest}:
      push_cxs_wapps_rev(rest, Con{WFApp{x}, frs})

def push_cxs_wapps(cxs: List<&2, Val>, frs: List<&2, WFrame>) -> List<&2, WFrame>:
  push_cxs_wapps_rev(rev_vals(cxs, Nil{}), frs)

def lhs_step_if(is_z: Bool, t: Val, n: U32, x: Val) -> WLhs:
  match is_z:
    case True{}:
      WLNone{}
    case False{}:
      WLSome{VApp{t, x}, U32.sub(n, 1)}

def lhs_step_app(lhs: WLhs, x: Val) -> WLhs:
  match lhs:
    case WLNone{}:
      WLNone{}
    case WLSome{t, +n}:
      lhs_step_if(U32.is_eq(n, 0), t, n, x)

def lhs_ext_val_if(is_z: Bool, parent: Val, ck: List<&2, U32>, ar: U32) -> Val:
  match is_z:
    case True{}:
      VApp{parent, VCtr{ck, Nil{}}}
    case False{}:
      VLam{C.str_to_bytes("_"), A.QLone{}, CLLhsExt{parent, ck, U32.sub(ar, 1), Nil{}}}

def lhs_ext_val(parent: Val, ck: List<&2, U32>, +ar: U32) -> Val:
  lhs_ext_val_if(U32.is_eq(ar, 0), parent, ck, ar)

def lhs_ext_if(is_z: Bool, t: Val, n: U32, ck: List<&2, U32>, +ar: U32) -> WLhs:
  match is_z:
    case True{}:
      WLNone{}
    case False{}:
      WLSome{lhs_ext_val(t, ck, ar), U32.add(U32.sub(n, 1), ar)}

def lhs_ext(lhs: WLhs, ck: List<&2, U32>, ar: U32) -> WLhs:
  match lhs:
    case WLNone{}:
      WLNone{}
    case WLSome{t, +n}:
      lhs_ext_if(U32.is_eq(n, 0), t, n, ck, ar)

def wlhs_or(lhs: WLhs, fallback: Val) -> Val:
  match lhs:
    case WLNone{}:
      fallback
    case WLSome{t, _}:
      t

type MatWalkRes is Data:
  MWFound{h: Val}
  MWDefault{t: Val}
  MWStuck{}

type MWSt is Data:
  MWCont{t: Val}
  MWDone{res: MatWalkRes}

def mw_eq(eq: Bool, mh: Val, mm: Val) -> MWSt:
  match eq:
    case True{}:
      MWDone{MWFound{mh}}
    case False{}:
      MWCont{mm}

def mw_step(sv: Val, ck: List<&2, U32>) -> MWSt:
  match sv:
    case VMat{mk, mh, mm}:
      mw_eq(C.u32_list_eq(mk, ck), mh, mm)
    case VEfq{}:
      MWDone{MWStuck{}}
    case other:
      MWDone{MWDefault{other}}

def mat_walk_loop(fuel: Nat, st: MWSt, +ck: List<&2, U32>) -> MatWalkRes:
  match fuel:
    case 0n:
      MWStuck{}
    case 1n+f:
      match st:
        case MWDone{r}:
          r
        case MWCont{t}:
          mat_walk_loop(f, mw_step(strip_val(t), ck), ck)

def w_mat_walk_res(mwr: MatWalkRes, ck: List<&2, U32>, +cxs: List<&2, Val>, mt: Val, orig_e: Val, saved_lhs: WLhs, rest: List<&2, WFrame>) -> WMach:
  match mwr:
    case MWFound{mh}:
      ar = len_vals(cxs)
      WRun{WFocus{mh, lhs_ext(saved_lhs, ck, ar)}, push_cxs_wapps(cxs, rest)}
    case MWDefault{def_t}:
      WRun{WFocus{def_t, saved_lhs}, Con{WFApp{VCtr{ck, cxs}}, rest}}
    case MWStuck{}:
      WRun{WBack{VApp{wlhs_or(saved_lhs, mt), orig_e}}, rest}

def w_mat_ctr(+ck: List<&2, U32>, cxs: List<&2, Val>, +mt: Val, orig_e: Val, saved_lhs: WLhs, rest: List<&2, WFrame>) -> WMach:
  w_mat_walk_res(mat_walk_loop(10000n, MWCont{mt}, ck), ck, cxs, mt, orig_e, saved_lhs, rest)

def opt_val_or(mv: Maybe<&2, Val>, fallback: Val) -> Val:
  match mv:
    case Some{v}:
      v
    case None{}:
      fallback

def w_mat_dispatch(tm3: Val, mat_t: Val, orig_e: Val, saved_lhs: WLhs, rest: List<&2, WFrame>) -> WMach:
  match tm3:
    case VCtr{ck, cxs}:
      w_mat_ctr(ck, cxs, mat_t, orig_e, saved_lhs, rest)
    case _:
      WRun{WBack{VApp{wlhs_or(saved_lhs, mat_t), orig_e}}, rest}

def w_mat_back(+tm: Val, mat_t: Val, orig_e: Val, saved_lhs: WLhs, rest: List<&2, WFrame>) -> WMach:
  w_mat_dispatch(opt_val_or(lit_step_val(tm), tm), mat_t, orig_e, saved_lhs, rest)

def w_mnb_back(tm: Val, a: Val, rest: List<&2, WFrame>) -> WMach:
  match tm:
    case VQua{A.QMany{}}:
      WRun{WBack{a}, rest}
    case VQua{A.QNone{}}:
      WRun{WBack{VQua{A.QNone{}}}, rest}
    case VQua{A.QLone{}}:
      match a:
        case VQua{_}:
          WRun{WBack{VQua{A.QLone{}}}, rest}
        case other:
          WRun{WBack{VMin{other, VQua{A.QLone{}}}}, rest}
    case other:
      WRun{WBack{VMin{a, other}}, rest}

def w_back_step(frs: List<&2, WFrame>, tm: Val) -> WMach:
  match frs:
    case Nil{}:
      WDone{tm}
    case Con{fr, rest}:
      match fr:
        case WFApp{x}:
          WRun{WBack{VApp{tm, x}}, rest}
        case WFMnA{b}:
          match tm:
            case VQua{A.QMany{}}:
              WRun{WFocus{b, WLNone{}}, rest}
            case VQua{A.QNone{}}:
              WRun{WBack{VQua{A.QNone{}}}, rest}
            case other:
              WRun{WFocus{b, WLNone{}}, Con{WFMnB{other}, rest}}
        case WFMnB{a}:
          w_mnb_back(tm, a, rest)
        case WFMat{mat_t, orig_e, saved_lhs}:
          w_mat_back(tm, mat_t, orig_e, saved_lhs, rest)
        case WFRwt{orig_e, p, f}:
          match tm:
            case VRfl{}:
              WRun{WFocus{f, WLNone{}}, rest}
            case _:
              WRun{WBack{VRwt{orig_e, p, f}}, rest}
        case WFGoalNext{c_k, xs_rev, all_B}:
          match tm:
            case VAll{q, k, tyA, tyB}:
              WRun{WBack{VAll{q, k, tyA, CLGoal{c_k, tyB, xs_rev, all_B}}}, rest}
            case _:
              WRun{WApplyClos{all_B, VCtr{c_k, rev_vals(xs_rev, Nil{})}, WLNone{}}, rest}
        case WFRebuildNext{c_k, f_adt, xs_rev, x_f}:
          match tm:
            case VAll{_, k, _, tyB}:
              WRun{WBack{VLam{k, A.QLone{}, CLRebuild{c_k, f_adt, tyB, xs_rev, x_f}}}, rest}
            case _:
              WRun{WApplyClos{x_f, VAnn{VCtr{c_k, rev_vals(xs_rev, Nil{})}, f_adt}, WLNone{}}, rest}
        case WFLamTyped{v_orig, v_head}:
          match v_head tm:
            case VLam{k, q, vf} VAll{_, _, _, gB}:
              WRun{WBack{VLam{k, q, CLLamTyped{vf, gB}}}, rest}
            case _ other_g:
              WRun{WBack{typed_val(v_orig, Some{other_g})}, rest}

def w_ref_adt_if(is_z: Bool, k: List<&2, U32>, off: Bool, frs: List<&2, WFrame>) -> WMach:
  match is_z:
    case True{}:
      WRun{WBack{VADT{k, Nil{}, Nil{}}}, frs}
    case False{}:
      WRun{WBack{VRef{k, off}}, frs}

def w_ref_def_if(sat: Bool, body: C.CTerm, k: List<&2, U32>, off: Bool, n: U32, frs: List<&2, WFrame>) -> WMach:
  match sat:
    case True{}:
      WRun{WFocus{VThunk{body, C.ITEmp{}}, WLSome{VRef{k, off}, n}}, frs}
    case False{}:
      WRun{WBack{VRef{k, off}}, frs}

def w_ref_tld(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, off: Bool, +frs: List<&2, WFrame>) -> WMach:
  match mt:
    case None{}:
      WRun{WBack{VRef{k, off}}, frs}
    case Some{C.CADTDecl{n, _, _, _, _}}:
      w_ref_adt_if(U32.is_eq(n, 0), k, off, frs)
    case Some{C.CDefDecl{+n, _, _, mv, _, _, _, _, _}}:
      match mv:
        case None{}:
          WRun{WBack{VRef{k, off}}, frs}
        case Some{body}:
          w_ref_def_if(U32.is_ge(count_wapps_go(frs, 0), n), body, k, off, n, frs)

def w_ref_step(bk: C.CBook, +k: List<&2, U32>, off: Bool, frs: List<&2, WFrame>) -> WMach:
  w_ref_tld(tld_get(bk, k), k, off, frs)

def w_efq_if(pos: Bool, t: Val, frs: List<&2, WFrame>) -> WMach:
  match pos:
    case True{}:
      WRun{WBack{t}, frs}
    case False{}:
      WRun{WBack{VEfq{}}, frs}

def w_efq_step(lhs: WLhs, frs: List<&2, WFrame>) -> WMach:
  match lhs frs:
    case WLSome{t, n} Con{WFApp{x}, rest}:
      w_efq_if(U32.is_gt(n, 0), t, Con{WFApp{x}, rest})
    case _ _:
      WRun{WBack{VEfq{}}, frs}

def w_lhsext_if(is_z: Bool, parent: Val, ck: List<&2, U32>, rem: U32, xs2: List<&2, Val>, lhs: WLhs, frs: List<&2, WFrame>) -> WMach:
  match is_z:
    case True{}:
      WRun{WFocus{VApp{parent, VCtr{ck, rev_vals(xs2, Nil{})}}, lhs}, frs}
    case False{}:
      WRun{WBack{VLam{C.str_to_bytes("_"), A.QLone{}, CLLhsExt{parent, ck, U32.sub(rem, 1), xs2}}}, frs}

def w_apply_clos_step(cl: VClos, arg: Val, lhs: WLhs, frs: List<&2, WFrame>) -> WMach:
  match cl:
    case CLTerm{i, body, env}:
      WRun{WFocus{VThunk{body, C.it_set(Val, env, i, arg)}, lhs}, frs}
    case CLEta{t, _}:
      WRun{WFocus{VApp{t, arg}, lhs}, frs}
    case CLGoal{c_k, tyB, xs_rev, all_B}:
      +arg2 = arg
      WRun{WApplyClos{tyB, arg2, WLNone{}}, Con{WFGoalNext{c_k, Con{arg2, xs_rev}, all_B}, frs}}
    case CLRebuild{c_k, f_adt, tyB, xs_rev, x_f}:
      +arg2 = arg
      WRun{WApplyClos{tyB, arg2, WLNone{}}, Con{WFRebuildNext{c_k, f_adt, Con{arg2, xs_rev}, x_f}, frs}}
    case CLLamTyped{v_f, _}:
      WRun{WApplyClos{v_f, arg, lhs}, frs}
    case CLLhsExt{parent, ck, +rem, xs_rev}:
      w_lhsext_if(U32.is_eq(rem, 0), parent, ck, rem, Con{arg, xs_rev}, lhs, frs)

def w_var_let(mlv: Maybe<&2, Val>, k: List<&2, U32>, lvl: U32, frs: List<&2, WFrame>) -> WMach:
  match mlv:
    case Some{lv}:
      WRun{WFocus{lv, WLNone{}}, frs}
    case None{}:
      WRun{WBack{VVar{k, lvl}}, frs}

def w_focus_val(bk: C.CBook, let_env: C.IntTrie<Val>, fv: Val, lhs: WLhs, frs: List<&2, WFrame>) -> WMach:
  match fv:
    case VVar{k, +lvl}:
      w_var_let(C.it_get(Val, let_env, lvl), k, lvl, frs)
    case VAnn{x, _}:
      WRun{WFocus{x, lhs}, frs}
    case VMin{a, b}:
      WRun{WFocus{a, WLNone{}}, Con{WFMnA{b}, frs}}
    case VLet{_, ids, _, vs, f, env}:
      WRun{WFocus{VThunk{f, extend_env_vals(ids, vs, env)}, lhs}, frs}
    case VLet{_, ids, _, vs, f, env}:
      SynRun{SynGo{VThunk{f, extend_env_vals(ids, vs, env)}}, ks}
    case VApp{f, x}:
      WRun{WFocus{f, WLNone{}}, Con{WFApp{x}, frs}}
    case VLam{k, q, cl}:
      match frs:
        case Con{WFApp{+arg}, rest}:
          WRun{WApplyClos{cl, arg, lhs_step_app(lhs, arg)}, rest}
        case _:
          WRun{WBack{VLam{k, q, cl}}, frs}
    case VMat{k, h, m}:
      match frs:
        case Con{WFApp{+arg}, rest}:
          WRun{WFocus{arg, WLNone{}}, Con{WFMat{VMat{k, h, m}, arg, lhs}, rest}}
        case _:
          WRun{WBack{VMat{k, h, m}}, frs}
    case VEfq{}:
      w_efq_step(lhs, frs)
    case VRwt{+e, p, f}:
      WRun{WFocus{e, WLNone{}}, Con{WFRwt{e, p, f}, frs}}
    case VRef{k, off}:
      w_ref_step(bk, k, off, frs)
    case other:
      WRun{WBack{other}, frs}

def w_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, m: WMach) -> Val:
  match fuel:
    case 0n:
      match m:
        case WDone{v}:
          v
        case WRun{WFocus{tm, _}, _}:
          tm
        case WRun{WBack{tm}, _}:
          tm
        case WRun{WApplyClos{_, arg, _}, _}:
          arg
    case 1n+fl:
      match m:
        case WDone{v}:
          v
        case WRun{ph, frs}:
          match ph:
            case WFocus{tm, lhs}:
              w_loop(fl, bk, let_env, w_focus_val(bk, let_env, force_head(tm), lhs, frs))
            case WBack{tm}:
              w_loop(fl, bk, let_env, w_back_step(frs, tm))
            case WApplyClos{cl, arg, lhs}:
              w_loop(fl, bk, let_env, w_apply_clos_step(cl, arg, lhs, frs))

def wnf_env(bk: C.CBook, let_env: C.IntTrie<Val>, v: Val) -> Val:
  w_loop(500000n, bk, let_env, WRun{WFocus{v, WLNone{}}, Nil{}})

def wnf(bk: C.CBook, v: Val) -> Val:
  wnf_env(bk, C.ITEmp{}, v)

# ---- Closure Application preserving VAnn ----

type ACSt is Data:
  ACGo{cl: VClos, arg: Val}
  ACRet{v: Val}

type ACK is Data:
  ACKEta{t: Val, arg: Val}
  ACKGoal{c_k: List<&2, U32>, xs_rev: List<&2, Val>, all_B: VClos}
  ACKRebuild{c_k: List<&2, U32>, f_adt: Val, xs_rev: List<&2, Val>, x_f: VClos}
  ACKLamTyped1{g_B: VClos, arg: Val}
  ACKLamTyped2{v_res: Val}

type ACMach is Data:
  ACRun{st: ACSt, ks: List<&2, ACK>}
  ACDone{v: Val}

def ac_lhsext_if(is_z: Bool, parent: Val, ck: List<&2, U32>, rem: U32, xs2: List<&2, Val>, ks: List<&2, ACK>) -> ACMach:
  match is_z:
    case True{}:
      ACRun{ACRet{VApp{parent, VCtr{ck, rev_vals(xs2, Nil{})}}}, ks}
    case False{}:
      ACRun{ACRet{VLam{C.str_to_bytes("_"), A.QLone{}, CLLhsExt{parent, ck, U32.sub(rem, 1), xs2}}}, ks}

def ac_goal_wnf(wv: Val, c_k: List<&2, U32>, xs_rev: List<&2, Val>, all_B: VClos, rest: List<&2, ACK>) -> ACMach:
  match wv:
    case VAll{q, nm, tyA, tyB}:
      ACRun{ACRet{VAll{q, nm, tyA, CLGoal{c_k, tyB, xs_rev, all_B}}}, rest}
    case _:
      ACRun{ACGo{all_B, VCtr{c_k, rev_vals(xs_rev, Nil{})}}, rest}

def ac_rebuild_wnf(wv: Val, c_k: List<&2, U32>, f_adt: Val, xs_rev: List<&2, Val>, x_f: VClos, rest: List<&2, ACK>) -> ACMach:
  match wv:
    case VAll{_, nm, _, tyB}:
      ACRun{ACRet{VLam{nm, A.QLone{}, CLRebuild{c_k, f_adt, tyB, xs_rev, x_f}}}, rest}
    case _:
      ACRun{ACGo{x_f, VAnn{VCtr{c_k, rev_vals(xs_rev, Nil{})}, f_adt}}, rest}

def ac_lamtyped_finish(hv: Val, wg: Val, v_orig: Val, rest: List<&2, ACK>) -> ACMach:
  match hv wg:
    case VLam{nm, q, vf} VAll{gq, gk, gA, +gB}:
      ACRun{ACRet{VAnn{VLam{nm, q, CLLamTyped{vf, gB}}, VAll{gq, gk, gA, gB}}}, rest}
    case _ other_g:
      ACRun{ACRet{typed_val(v_orig, Some{other_g})}, rest}

def ac_step(+bk: C.CBook, +let_env: C.IntTrie<Val>, st: ACSt, ks: List<&2, ACK>) -> ACMach:
  match st:
    case ACGo{cl, arg}:
      match cl:
        case CLTerm{i, body, env}:
          ACRun{ACRet{VThunk{body, C.it_set(Val, env, i, arg)}}, ks}
        case CLEta{t, tyB}:
          +arg2 = arg
          ACRun{ACGo{tyB, arg2}, Con{ACKEta{t, arg2}, ks}}
        case CLGoal{c_k, tyB, xs_rev, all_B}:
          +arg2 = arg
          ACRun{ACGo{tyB, arg2}, Con{ACKGoal{c_k, Con{arg2, xs_rev}, all_B}, ks}}
        case CLRebuild{c_k, f_adt, tyB, xs_rev, x_f}:
          +arg2 = arg
          ACRun{ACGo{tyB, arg2}, Con{ACKRebuild{c_k, f_adt, Con{arg2, xs_rev}, x_f}, ks}}
        case CLLamTyped{v_f, g_B}:
          +arg2 = arg
          ACRun{ACGo{v_f, arg2}, Con{ACKLamTyped1{g_B, arg2}, ks}}
        case CLLhsExt{parent, ck, +rem, xs_rev}:
          ac_lhsext_if(U32.is_eq(rem, 0), parent, ck, rem, Con{arg, xs_rev}, ks)
    case ACRet{v}:
      match ks:
        case Nil{}:
          ACDone{v}
        case Con{k, rest}:
          match k:
            case ACKEta{t, arg}:
              ACRun{ACRet{VAnn{VApp{t, arg}, v}}, rest}
            case ACKGoal{c_k, xs_rev, all_B}:
              ac_goal_wnf(wnf_env(bk, let_env, v), c_k, xs_rev, all_B, rest)
            case ACKRebuild{c_k, f_adt, xs_rev, x_f}:
              ac_rebuild_wnf(wnf_env(bk, let_env, v), c_k, f_adt, xs_rev, x_f, rest)
            case ACKLamTyped1{g_B, arg}:
              ACRun{ACGo{g_B, arg}, Con{ACKLamTyped2{v}, rest}}
            case ACKLamTyped2{+v_res}:
              ac_lamtyped_finish(force_head(v_res), wnf_env(bk, let_env, v), v_res, rest)

def ac_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, m: ACMach) -> Val:
  match fuel:
    case 0n:
      match m:
        case ACDone{v}:
          v
        case ACRun{ACRet{v}, _}:
          v
        case ACRun{ACGo{_, arg}, _}:
          arg
    case 1n+fl:
      match m:
        case ACDone{v}:
          v
        case ACRun{st, ks}:
          ac_loop(fl, bk, let_env, ac_step(bk, let_env, st, ks))

def apply_clos_env(bk: C.CBook, let_env: C.IntTrie<Val>, cl: VClos, arg: Val) -> Val:
  ac_loop(100000n, bk, let_env, ACRun{ACGo{cl, arg}, Nil{}})

def apply_clos(bk: C.CBook, cl: VClos, arg: Val) -> Val:
  apply_clos_env(bk, C.ITEmp{}, cl, arg)

def make_lam_typed_m(hv: Val, wg: Val, v: Val) -> Val:
  match hv wg:
    case VLam{nm, q, vf} VAll{gq, gk, gA, +gB}:
      VAnn{VLam{nm, q, CLLamTyped{vf, gB}}, VAll{gq, gk, gA, gB}}
    case _ other_g:
      typed_val(v, Some{other_g})

def make_lam_typed(bk: C.CBook, +v: Val, A: Val) -> Val:
  make_lam_typed_m(force_head(v), wnf(bk, A), v)

def make_eta(t: Val, +all_q: A.Quan, +all_k: List<&2, U32>, +all_A: Val, +all_B: VClos) -> Val:
  +all_T : Val = VAll{all_q, all_k, all_A, all_B}
  VAnn{VLam{all_k, A.QLone{}, CLEta{typed_val(t, Some{all_T}), all_B}}, all_T}

def make_goal_m(wu: Val, bk: C.CBook, let_env: C.IntTrie<Val>, c_k: List<&2, U32>, all_B: VClos) -> Val:
  match wu:
    case VAll{q, nm, tyA, tyB}:
      VAll{q, nm, tyA, CLGoal{c_k, tyB, Nil{}, all_B}}
    case _:
      apply_clos_env(bk, let_env, all_B, VCtr{c_k, Nil{}})

def make_goal(+bk: C.CBook, +let_env: C.IntTrie<Val>, c_k: List<&2, U32>, U: Val, all_B: VClos) -> Val:
  make_goal_m(wnf_env(bk, let_env, U), bk, let_env, c_k, all_B)

def make_rebuild_m(wu: Val, bk: C.CBook, let_env: C.IntTrie<Val>, c_k: List<&2, U32>, f_adt: Val, x_f: VClos) -> Val:
  match wu:
    case VAll{_, nm, _, tyB}:
      VLam{nm, A.QLone{}, CLRebuild{c_k, f_adt, tyB, Nil{}, x_f}}
    case _:
      apply_clos_env(bk, let_env, x_f, VAnn{VCtr{c_k, Nil{}}, f_adt})

def make_rebuild_branch(+bk: C.CBook, +let_env: C.IntTrie<Val>, c_k: List<&2, U32>, f_adt: Val, U: Val, x_f: VClos) -> Val:
  make_rebuild_m(wnf_env(bk, let_env, U), bk, let_env, c_k, f_adt, x_f)

# ---- Tele Fill & Unbind ----

def tele_fill_step(wt: Val, bk: C.CBook, let_env: C.IntTrie<Val>, x: Val) -> Val:
  match wt:
    case VAll{_, _, _, tyB}:
      apply_clos_env(bk, let_env, tyB, x)
    case other:
      other

def tele_fill_env(xs: List<&2, Val>, +bk: C.CBook, +let_env: C.IntTrie<Val>, tel: Val) -> Val:
  match xs:
    case Nil{}:
      tel
    case Con{x, rest}:
      tel2 = tele_fill_step(wnf_env(bk, let_env, tel), bk, let_env, x)
      tele_fill_env(rest, bk, let_env, tel2)

def tele_fill(bk: C.CBook, tel: Val, xs: List<&2, Val>) -> Val:
  tele_fill_env(xs, bk, C.ITEmp{}, tel)

type DomEntry is Data:
  DomEntry{q: A.Quan, k: List<&2, U32>, A: Val}

def rev_doms(xs: List<&2, DomEntry>, acc: List<&2, DomEntry>) -> List<&2, DomEntry>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_doms(rest, Con{x, acc})

type TeleUnbindRes is Data:
  TeleUnbindRes{doms: List<&2, DomEntry>, ret: Val}

type TUSt is Data:
  TUCont{tel: Val, d: U32, acc: List<&2, DomEntry>}
  TUDone{res: TeleUnbindRes}

def tu_step(wt: Val, bk: C.CBook, +d: U32, acc: List<&2, DomEntry>) -> TUSt:
  match wt:
    case VAll{q, +k, A, B}:
      tel2 = apply_clos(bk, B, VVar{k, d})
      TUCont{tel2, U32.add(d, 1), Con{DomEntry{q, k, A}, acc}}
    case other:
      TUDone{TeleUnbindRes{rev_doms(acc, Nil{}), other}}

def tele_unbind_loop(fuel: Nat, +bk: C.CBook, st: TUSt) -> TeleUnbindRes:
  match fuel:
    case 0n:
      match st:
        case TUDone{r}:
          r
        case TUCont{tel, _, acc}:
          TeleUnbindRes{rev_doms(acc, Nil{}), tel}
    case 1n+f:
      match st:
        case TUDone{r}:
          r
        case TUCont{tel, d, acc}:
          tele_unbind_loop(f, bk, tu_step(wnf(bk, tel), bk, d, acc))

def tele_unbind(bk: C.CBook, T: Val) -> TeleUnbindRes:
  tele_unbind_loop(10000n, bk, TUCont{T, 0, Nil{}})

# ---- Quote (Val -> CTerm) & SNF (Strong Normal Form -> CTerm) ----

type QState is Data:
  QSVal{v: Val, d: U32}
  QSMat{v: Val, rem: List<&2, List<&2, U32>>, d: U32}
  QSList{vs: List<&2, Val>, d: U32, acc: List<&2, C.CTerm>}
  QSRet{t: C.CTerm}

type QK is Data:
  QKListItem{more: List<&2, Val>, d: U32, acc: List<&2, C.CTerm>}
  QKTyp{}
  QKMinA{b: Val, d: U32}
  QKMinB{ta: C.CTerm}
  QKAllA{q: A.Quan, k: List<&2, U32>, tyB: VClos, d: U32}
  QKAllB{q: A.Quan, k: List<&2, U32>, d: U32, ta: C.CTerm}
  QKLam{k: List<&2, U32>, d: U32, q: A.Quan}
  QKLetVs{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, f: C.CTerm, env: C.IntTrie<Val>, d: U32}
  QKLetF{ks: List<&2, List<&2, U32>>, new_ids: List<&2, U32>, qs: List<&2, A.Quan>, ts: List<&2, C.CTerm>}
  QKAppF{x: Val, d: U32}
  QKAppX{tf: C.CTerm}
  QKADT{k: List<&2, U32>, r: List<&2, List<&2, U32>>}
  QKCtr{k: List<&2, U32>}
  QKMatH{k: List<&2, U32>, m: Val, d: U32}
  QKMatHRem{k: List<&2, U32>, m: Val, rem: List<&2, List<&2, U32>>, d: U32}
  QKMatM{k: List<&2, U32>, th: C.CTerm}
  QKEqlA{b: Val, T: Val, d: U32}
  QKEqlB{ta: C.CTerm, T: Val, d: U32}
  QKEqlT{ta: C.CTerm, tb: C.CTerm}
  QKRwtE{p: Val, f: Val, d: U32}
  QKRwtP{te: C.CTerm, f: Val, d: U32}
  QKRwtF{te: C.CTerm, tp: C.CTerm}
  QKAnnX{T: Val, d: U32}
  QKAnnT{tx: C.CTerm}

type QMach is Data:
  QRun{st: QState, ks: List<&2, QK>}
  QDone{t: C.CTerm}

type LetBindOut is Data:
  LetBindOut{env: C.IntTrie<Val>, new_ids: List<&2, U32>, next_d: U32}

def q_let_env(ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, d: U32, env: C.IntTrie<Val>, acc_ids: List<&2, U32>) -> LetBindOut:
  match ks ids:
    case Con{k, kr} Con{bi, ir}:
      +d2 = d
      q_let_env(kr, ir, U32.add(d2, 1), C.it_set(Val, env, bi, VVar{k, d2}), Con{d2, acc_ids})
    case _ _:
      LetBindOut{env, C.rev_u32(acc_ids, Nil{}), d}

def q_norm_head(do_wnf: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, v: Val) -> Val:
  match do_wnf:
    case True{}:
      wnf_env(bk, let_env, v)
    case False{}:
      force_head(v)

def q_app_f_check(hf: Val, f_orig: Val, x: Val, +d: U32, ks: List<&2, QK>) -> QMach:
  match hf:
    case VRef{rk, roff}:
      QRun{QSVal{x, d}, Con{QKAppX{C.CRef{rk, roff}}, ks}}
    case _:
      QRun{QSVal{f_orig, d}, Con{QKAppF{x, d}, ks}}

def q_app_f(do_wnf: Bool, +f: Val, x: Val, +d: U32, ks: List<&2, QK>) -> QMach:
  match do_wnf:
    case True{}:
      q_app_f_check(force_head(f), f, x, d, ks)
    case False{}:
      QRun{QSVal{f, d}, Con{QKAppF{x, d}, ks}}

def cons_name_if_not(eq: Bool, ck: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match eq:
    case True{}:
      rest
    case False{}:
      Con{ck, rest}

def ctrs_drop_name(rem: List<&2, List<&2, U32>>, +drop_k: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match rem:
    case Nil{}:
      Nil{}
    case Con{+ck, rest}:
      cons_name_if_not(C.u32_list_eq(ck, drop_k), ck, ctrs_drop_name(rest, drop_k))

def ctrs_info_names(ctrs: List<&2, C.CCtrInfo>) -> List<&2, List<&2, U32>>:
  match ctrs:
    case Nil{}:
      Nil{}
    case Con{C.CCtrInfo{ck, _, _, _}, rest}:
      Con{ck, ctrs_info_names(rest)}

def q_mat_tld_rem(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      Some{ctrs_drop_name(ctrs_info_names(ctrs), k)}
    case _:
      None{}

def q_mat_ctr_rem(mc: Maybe<&2, C.CCtrInfo>, bk: C.CBook, k: List<&2, U32>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match mc:
    case Some{C.CCtrInfo{_, _, _, adt_k}}:
      q_mat_tld_rem(tld_get(bk, adt_k), k)
    case None{}:
      None{}

def q_mat_start_rem(mrem: Maybe<&2, List<&2, List<&2, U32>>>, k: List<&2, U32>, h: Val, m: Val, +d: U32, ks: List<&2, QK>) -> QMach:
  match mrem:
    case None{}:
      QRun{QSVal{h, d}, Con{QKMatH{k, m, d}, ks}}
    case Some{rem}:
      QRun{QSVal{h, d}, Con{QKMatHRem{k, m, rem, d}, ks}}

def q_mat_dispatch(do_wnf: Bool, +bk: C.CBook, +k: List<&2, U32>, h: Val, m: Val, +d: U32, ks: List<&2, QK>) -> QMach:
  match do_wnf:
    case False{}:
      QRun{QSVal{h, d}, Con{QKMatH{k, m, d}, ks}}
    case True{}:
      q_mat_start_rem(q_mat_ctr_rem(ctr_get(bk, k), bk, k), k, h, m, d, ks)

def q_val_step(do_wnf: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, hv: Val, +d: U32, ks: List<&2, QK>) -> QMach:
  match hv:
    case VVar{k, lvl}:
      QRun{QSRet{C.CVar{k, lvl, False{}, None{}}}, ks}
    case VPlusVar{k}:
      QRun{QSRet{C.CVar{k, 0, True{}, None{}}}, ks}
    case VRef{k, off}:
      QRun{QSRet{C.CRef{k, off}}, ks}
    case VTyp{g}:
      QRun{QSVal{g, d}, Con{QKTyp{}, ks}}
    case VQnt{}:
      QRun{QSRet{C.CQnt{}}, ks}
    case VQua{q}:
      QRun{QSRet{C.CQua{q}}, ks}
    case VMin{a, b}:
      QRun{QSVal{a, d}, Con{QKMinA{b, d}, ks}}
    case VAll{q, k, tyA, tyB}:
      QRun{QSVal{tyA, d}, Con{QKAllA{q, k, tyB, d}, ks}}
    case VLam{+k, q, cl}:
      body = apply_clos_env(bk, let_env, cl, VVar{k, d})
      QRun{QSVal{body, U32.add(d, 1)}, Con{QKLam{k, d, q}, ks}}
    case VLet{lks, lids, lqs, vs, f, env}:
      QRun{QSList{vs, d, Nil{}}, Con{QKLetVs{lks, lids, lqs, f, env, d}, ks}}
    case VLet{_, ids, _, vs, f, env}:
      SynRun{SynGo{VThunk{f, extend_env_vals(ids, vs, env)}}, ks}
    case VApp{f, x}:
      q_app_f(do_wnf, f, x, d, ks)
    case VADT{k, xs, r}:
      QRun{QSList{xs, d, Nil{}}, Con{QKADT{k, r}, ks}}
    case VCtr{k, xs}:
      QRun{QSList{xs, d, Nil{}}, Con{QKCtr{k}, ks}}
    case VLitNat{n}:
      QRun{QSRet{C.CLitNat{n}}, ks}
    case VLitU32{n}:
      QRun{QSRet{C.CLitU32{n}}, ks}
    case VLitF32{bits}:
      QRun{QSRet{C.CLitF32{bits}}, ks}
    case VLitStr{cs}:
      QRun{QSRet{C.CLitStr{cs}}, ks}
    case VMat{k, h, m}:
      q_mat_dispatch(do_wnf, bk, k, h, m, d, ks)
    case VEfq{}:
      QRun{QSRet{C.CEfq{}}, ks}
    case VEql{a, b, T}:
      QRun{QSVal{a, d}, Con{QKEqlA{b, T, d}, ks}}
    case VRfl{}:
      QRun{QSRet{C.CRfl{}}, ks}
    case VRwt{e, p, f}:
      QRun{QSVal{e, d}, Con{QKRwtE{p, f, d}, ks}}
    case VHol{k}:
      QRun{QSRet{C.CHol{k}}, ks}
    case VAnn{x, T}:
      QRun{QSVal{x, d}, Con{QKAnnX{T, d}, ks}}
    case VThunk{_, _}:
      QRun{QSRet{C.CEfq{}}, ks}

def q_let_cont(lbo: LetBindOut, lks: List<&2, List<&2, U32>>, lqs: List<&2, A.Quan>, f: C.CTerm, ts: List<&2, C.CTerm>, rest: List<&2, QK>) -> QMach:
  match lbo:
    case LetBindOut{env2, new_ids, next_d}:
      QRun{QSVal{VThunk{f, env2}, next_d}, Con{QKLetF{lks, new_ids, lqs, ts}, rest}}

def q_mat_chain_step(do_wnf: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, hv: Val, rem: List<&2, List<&2, U32>>, +d: U32, ks: List<&2, QK>) -> QMach:
  match hv:
    case VMat{+k, h, m}:
      QRun{QSVal{h, d}, Con{QKMatHRem{k, m, ctrs_drop_name(rem, k), d}, ks}}
    case other:
      q_val_step(do_wnf, bk, let_env, other, d, ks)

def q_step(+do_wnf: Bool, +bk: C.CBook, +let_env: C.IntTrie<Val>, st: QState, ks: List<&2, QK>) -> QMach:
  match st:
    case QSVal{v, d}:
      q_val_step(do_wnf, bk, let_env, q_norm_head(do_wnf, bk, let_env, v), d, ks)
    case QSMat{v, rem, d}:
      q_mat_chain_step(do_wnf, bk, let_env, q_norm_head(do_wnf, bk, let_env, v), rem, d, ks)
    case QSList{vs, d, acc}:
      match vs:
        case Nil{}:
          match ks:
            case Con{QKADT{k, r}, rest}:
              QRun{QSRet{C.CADT{k, C.rev_cterms(acc, Nil{}), r}}, rest}
            case Con{QKCtr{k}, rest}:
              QRun{QSRet{C.CCtr{k, C.rev_cterms(acc, Nil{})}}, rest}
            case Con{QKLetVs{+lks, lids, lqs, f, env, ld}, rest}:
              q_let_cont(q_let_env(lks, lids, ld, env, Nil{}), lks, lqs, f, C.rev_cterms(acc, Nil{}), rest)
            case _:
              QDone{C.CEfq{}}
        case Con{v, more}:
          +d2 = d
          QRun{QSVal{v, d2}, Con{QKListItem{more, d2, acc}, ks}}
    case QSRet{t}:
      match ks:
        case Nil{}:
          QDone{t}
        case Con{k, rest}:
          match k:
            case QKListItem{more, d, acc}:
              QRun{QSList{more, d, Con{t, acc}}, rest}
            case QKTyp{}:
              QRun{QSRet{C.CTyp{t}}, rest}
            case QKMinA{b, d}:
              QRun{QSVal{b, d}, Con{QKMinB{t}, rest}}
            case QKMinB{ta}:
              QRun{QSRet{C.CMin{ta, t}}, rest}
            case QKAllA{q, +nm, tyB, +d}:
              body = apply_clos_env(bk, let_env, tyB, VVar{nm, d})
              QRun{QSVal{body, U32.add(d, 1)}, Con{QKAllB{q, nm, d, t}, rest}}
            case QKAllB{q, nm, d, ta}:
              QRun{QSRet{C.CAll{q, nm, d, ta, t}}, rest}
            case QKLam{nm, d, q}:
              QRun{QSRet{C.CLam{nm, d, q, t}}, rest}
            case QKLetF{lks, new_ids, lqs, ts}:
              QRun{QSRet{C.CLet{lks, new_ids, lqs, ts, t}}, rest}
            case QKAppF{x, d}:
              QRun{QSVal{x, d}, Con{QKAppX{t}, rest}}
            case QKAppX{tf}:
              QRun{QSRet{C.CApp{tf, t}}, rest}
            case QKMatH{nm, m, d}:
              QRun{QSVal{m, d}, Con{QKMatM{nm, t}, rest}}
            case QKMatHRem{nm, m, rem, d}:
              match rem:
                case Nil{}:
                  QRun{QSRet{C.CMat{nm, t, C.CEfq{}}}, rest}
                case Con{r0, rr}:
                  QRun{QSMat{m, Con{r0, rr}, d}, Con{QKMatM{nm, t}, rest}}
            case QKMatM{nm, th}:
              QRun{QSRet{C.CMat{nm, th, t}}, rest}
            case QKEqlA{b, T, +d}:
              QRun{QSVal{b, d}, Con{QKEqlB{t, T, d}, rest}}
            case QKEqlB{ta, T, d}:
              QRun{QSVal{T, d}, Con{QKEqlT{ta, t}, rest}}
            case QKEqlT{ta, tb}:
              QRun{QSRet{C.CEql{ta, tb, t}}, rest}
            case QKRwtE{p, f, +d}:
              QRun{QSVal{p, d}, Con{QKRwtP{t, f, d}, rest}}
            case QKRwtP{te, f, d}:
              QRun{QSVal{f, d}, Con{QKRwtF{te, t}, rest}}
            case QKRwtF{te, tp}:
              QRun{QSRet{C.CRwt{te, tp, t}}, rest}
            case QKAnnX{T, d}:
              QRun{QSVal{T, d}, Con{QKAnnT{t}, rest}}
            case QKAnnT{tx}:
              QRun{QSRet{C.CAnn{tx, t}}, rest}
            case _:
              QDone{t}

def q_loop(fuel: Nat, +do_wnf: Bool, +bk: C.CBook, +let_env: C.IntTrie<Val>, m: QMach) -> C.CTerm:
  match fuel:
    case 0n:
      C.CEfq{}
    case 1n+fl:
      match m:
        case QDone{t}:
          t
        case QRun{st, ks}:
          q_loop(fl, do_wnf, bk, let_env, q_step(do_wnf, bk, let_env, st, ks))

def quote_val(bk: C.CBook, v: Val, d: U32) -> C.CTerm:
  q_loop(500000n, False{}, bk, C.ITEmp{}, QRun{QSVal{v, d}, Nil{}})

def snf_term(bk: C.CBook, let_env: C.IntTrie<Val>, v: Val, d: U32) -> C.CTerm:
  q_loop(500000n, True{}, bk, let_env, QRun{QSVal{v, d}, Nil{}})

# ---- Conversion Checker: term_compare(mode, bk, a, b, dep) ----

type CmpJob is Data:
  CmpPair{le: Bool, a: Val, b: Val, d: U32}
  CmpOr{le: Bool, a1: Val, b1: Val, a2: Val, b2: Val, d: U32}

def push_val_pairs(xs: List<&2, Val>, ys: List<&2, Val>, +d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match xs ys:
    case Nil{} Nil{}:
      Some{jobs}
    case Con{x, xr} Con{y, yr}:
      push_val_pairs(xr, yr, d, Con{CmpPair{False{}, x, y, d}, jobs})
    case _ _:
      None{}

type AFSt is Data:
  AFCont{f: Val, g: Val, d: U32, n: U32}
  AFDone{f: Val, g: Val, d: U32}

def af_step_if(is_z: Bool, f: Val, g: Val, +d: U32, n: U32) -> AFSt:
  match is_z:
    case True{}:
      AFDone{f, g, d}
    case False{}:
      +v : Val = VVar{C.str_to_bytes("_"), d}
      AFCont{VApp{f, v}, VApp{g, v}, U32.add(d, 1), U32.sub(n, 1)}

def af_loop(fuel: Nat, st: AFSt) -> AFSt:
  match fuel:
    case 0n:
      st
    case 1n+fl:
      match st:
        case AFDone{f, g, d}:
          AFDone{f, g, d}
        case AFCont{f, g, d, +n}:
          af_loop(fl, af_step_if(U32.is_eq(n, 0), f, g, d, n))

def u32_max_if(ge: Bool, a: U32, b: U32) -> U32:
  match ge:
    case True{}:
      a
    case False{}:
      b

def u32_max(+a: U32, +b: U32) -> U32:
  u32_max_if(U32.is_ge(a, b), a, b)

def ref_arity_m(mt: Maybe<&2, C.CTLD>) -> U32:
  match mt:
    case None{}:
      0
    case Some{tld}:
      tld_arity(tld)

def ref_arity_in(bk: C.CBook, k: List<&2, U32>) -> U32:
  ref_arity_m(tld_get(bk, k))

def cmp_bool_jobs(ok: Bool, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match ok:
    case True{}:
      Some{jobs}
    case False{}:
      None{}

def cmp_app_head_m(haf: Val, hbf: Val, af: Val, bf: Val, d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match haf hbf:
    case VRef{ak, _} VRef{bk_nm, _}:
      cmp_bool_jobs(C.u32_list_eq(ak, bk_nm), jobs)
    case _ _:
      Some{Con{CmpPair{False{}, af, bf, d}, jobs}}

def cmp_app_head(+af: Val, +bf: Val, d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  cmp_app_head_m(force_head(af), force_head(bf), af, bf, d, jobs)

def cmp_typ_le_m(+g: Val, +h: Val, +d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match g h:
    case VQua{A.QMany{}} _:
      Some{jobs}
    case _ VQua{A.QNone{}}:
      Some{jobs}
    case _ VQua{A.QLone{}}:
      Some{jobs}
    case VMin{ga, gb} _:
      Some{Con{CmpPair{True{}, VTyp{ga}, VTyp{h}, d}, Con{CmpPair{True{}, VTyp{gb}, VTyp{h}, d}, jobs}}}
    case _ VMin{ha, hb}:
      Some{Con{CmpOr{True{}, VTyp{g}, VTyp{ha}, VTyp{g}, VTyp{hb}, d}, jobs}}
    case _ _:
      Some{Con{CmpPair{True{}, g, h, d}, jobs}}

def cmp_typ_le(+bk: C.CBook, +let_env: C.IntTrie<Val>, ag: Val, bg: Val, d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  cmp_typ_le_m(wnf_env(bk, let_env, ag), wnf_env(bk, let_env, bg), d, jobs)

def cmp_lit_vs_ctr(+a: Val, b: Val) -> Val:
  match b:
    case VCtr{_, _}:
      opt_val_or(lit_step_val(a), a)
    case _:
      a

def cmp_ref_eta_res(af: AFSt, le: Bool, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match af:
    case AFDone{f2, g2, d2}:
      Some{Con{CmpPair{le, f2, g2, d2}, jobs}}
    case AFCont{f2, g2, d2, _}:
      Some{Con{CmpPair{le, f2, g2, d2}, jobs}}

def cmp_ref_eta_if(pos: Bool, le: Bool, a: Val, b: Val, d: U32, n: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match pos:
    case True{}:
      cmp_ref_eta_res(af_loop(1000n, AFCont{a, b, d, n}), le, jobs)
    case False{}:
      None{}

def cmp_ref_eq(eq: Bool, +bk: C.CBook, le: Bool, +ak: List<&2, U32>, aoff: Bool, +bk_nm: List<&2, U32>, boff: Bool, d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match eq:
    case True{}:
      Some{jobs}
    case False{}:
      +n = u32_max(ref_arity_in(bk, ak), ref_arity_in(bk, bk_nm))
      cmp_ref_eta_if(U32.is_gt(n, 0), le, VRef{ak, aoff}, VRef{bk_nm, boff}, d, n, jobs)

def cmp_all_eq(eq: Bool, +bk: C.CBook, +let_env: C.IntTrie<Val>, +le: Bool, ak: List<&2, U32>, aA: Val, aB: VClos, bA: Val, bB: VClos, +d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match eq:
    case False{}:
      None{}
    case True{}:
      +x : Val = VVar{ak, d}
      aBx = apply_clos_env(bk, let_env, aB, x)
      bBx = apply_clos_env(bk, let_env, bB, x)
      Some{Con{CmpPair{le, bA, aA, d}, Con{CmpPair{le, aBx, bBx, U32.add(d, 1)}, jobs}}}

def cmp_adt_r_ok(le: Bool, +ar: List<&2, List<&2, U32>>, +br: List<&2, List<&2, U32>>) -> Bool:
  match le:
    case False{}:
      Bool.and(U32.is_eq(len_names(ar), len_names(br)), names_subset(br, ar))
    case True{}:
      names_subset(br, ar)

def cmp_adt_args(ok: Bool, axs: List<&2, Val>, bxs: List<&2, Val>, d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      push_val_pairs(axs, bxs, d, jobs)

def cmp_adt_eq(eq: Bool, le: Bool, axs: List<&2, Val>, ar: List<&2, List<&2, U32>>, bxs: List<&2, Val>, br: List<&2, List<&2, U32>>, d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match eq:
    case False{}:
      None{}
    case True{}:
      cmp_adt_args(cmp_adt_r_ok(le, ar, br), axs, bxs, d, jobs)

def cmp_mat_eq(eq: Bool, ah: Val, am: Val, bh: Val, bm: Val, +d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match eq:
    case False{}:
      None{}
    case True{}:
      Some{Con{CmpPair{False{}, ah, bh, d}, Con{CmpPair{False{}, am, bm, d}, jobs}}}

def cmp_vals_m(bk: C.CBook, let_env: C.IntTrie<Val>, a2: Val, b2: Val, le: Bool, +d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match a2 b2:
    case VVar{_, al} VVar{_, bl}:
      cmp_bool_jobs(U32.is_eq(al, bl), jobs)
    case VPlusVar{_} VPlusVar{_}:
      Some{jobs}
    case VRef{+ak, aoff} VRef{+bk_nm, boff}:
      cmp_ref_eq(C.u32_list_eq(ak, bk_nm), bk, le, ak, aoff, bk_nm, boff, d, jobs)
    case VTyp{ag} VTyp{bg}:
      match le:
        case False{}:
          Some{Con{CmpPair{False{}, ag, bg, d}, jobs}}
        case True{}:
          cmp_typ_le(bk, let_env, ag, bg, d, jobs)
    case VQnt{} VQnt{}:
      Some{jobs}
    case VEfq{} VEfq{}:
      Some{jobs}
    case VRfl{} VRfl{}:
      Some{jobs}
    case VQua{aq} VQua{bq}:
      cmp_bool_jobs(quant_eq(aq, bq), jobs)
    case VMin{aa, ab} VMin{ba, bb}:
      Some{Con{CmpPair{False{}, aa, ba, d}, Con{CmpPair{False{}, ab, bb, d}, jobs}}}
    case VAll{aq, ak, aA, aB} VAll{bq, _, bA, bB}:
      cmp_all_eq(quant_eq(aq, bq), bk, let_env, le, ak, aA, aB, bA, bB, d, jobs)
    case VApp{af, ax} VApp{bf, bx}:
      cmp_app_head(af, bf, d, Con{CmpPair{False{}, ax, bx, d}, jobs})
    case VADT{ak, axs, ar} VADT{bk_nm, bxs, br}:
      cmp_adt_eq(C.u32_list_eq(ak, bk_nm), le, axs, ar, bxs, br, d, jobs)
    case VCtr{ak, axs} VCtr{bk_nm, bxs}:
      cmp_adt_args(C.u32_list_eq(ak, bk_nm), axs, bxs, d, jobs)
    case VLitNat{av} VLitNat{bv}:
      cmp_bool_jobs(U32.is_eq(av, bv), jobs)
    case VLitU32{av} VLitU32{bv}:
      cmp_bool_jobs(U32.is_eq(av, bv), jobs)
    case VLitF32{av} VLitF32{bv}:
      cmp_bool_jobs(U32.is_eq(av, bv), jobs)
    case VLitStr{acs} VLitStr{bcs}:
      cmp_bool_jobs(C.u32_list_eq(acs, bcs), jobs)
    case VMat{ak, ah, am} VMat{bk_nm, bh, bm}:
      cmp_mat_eq(C.u32_list_eq(ak, bk_nm), ah, am, bh, bm, d, jobs)
    case VEql{aa, ab, aT} VEql{ba, bb, bT}:
      Some{Con{CmpPair{False{}, aa, ba, d}, Con{CmpPair{False{}, ab, bb, d}, Con{CmpPair{False{}, aT, bT, d}, jobs}}}}
    case VHol{ak} VHol{bk_nm}:
      cmp_bool_jobs(C.u32_list_eq(ak, bk_nm), jobs)
    case VRwt{ae, ap, af} VRwt{be, bp, bf}:
      Some{Con{CmpPair{False{}, ae, be, d}, Con{CmpPair{False{}, ap, bp, d}, Con{CmpPair{False{}, af, bf, d}, jobs}}}}
    case _ _:
      None{}

def cmp_wnf_pair(bk: C.CBook, let_env: C.IntTrie<Val>, le: Bool, +a: Val, +b: Val, +d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  match a b:
    case VLam{_, _, _} _:
      +x : Val = VVar{C.str_to_bytes("_"), d}
      Some{Con{CmpPair{le, VApp{a, x}, VApp{b, x}, U32.add(d, 1)}, jobs}}
    case _ VLam{_, _, _}:
      +x : Val = VVar{C.str_to_bytes("_"), d}
      Some{Con{CmpPair{le, VApp{a, x}, VApp{b, x}, U32.add(d, 1)}, jobs}}
    case _ _:
      +a2 = cmp_lit_vs_ctr(a, b)
      b2 = cmp_lit_vs_ctr(b, a2)
      cmp_vals_m(bk, let_env, a2, b2, le, d, jobs)

def cmp_step_pair(+bk: C.CBook, +let_env: C.IntTrie<Val>, le: Bool, lhs: Val, rhs: Val, d: U32, jobs: List<&2, CmpJob>) -> Maybe<&2, List<&2, CmpJob>>:
  cmp_wnf_pair(bk, let_env, le, wnf_env(bk, let_env, lhs), wnf_env(bk, let_env, rhs), d, jobs)

type CmpSt is Data:
  CSRun{jobs: List<&2, CmpJob>, alts: List<&2, List<&2, CmpJob>>}
  CSDone{ok: Bool}

def cmp_pair_res(mr: Maybe<&2, List<&2, CmpJob>>, alts: List<&2, List<&2, CmpJob>>) -> CmpSt:
  match mr:
    case Some{jobs2}:
      CSRun{jobs2, alts}
    case None{}:
      match alts:
        case Nil{}:
          CSDone{False{}}
        case Con{alt, more}:
          CSRun{alt, more}

def cmp_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, st: CmpSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case CSDone{ok}:
          ok
        case CSRun{jobs, alts}:
          match jobs:
            case Nil{}:
              True{}
            case Con{job, rest}:
              match job:
                case CmpPair{le, a, b, d}:
                  cmp_loop(fl, bk, let_env, cmp_pair_res(cmp_step_pair(bk, let_env, le, a, b, d, rest), alts))
                case CmpOr{+le, a1, b1, a2, b2, +d}:
                  +rest2 = rest
                  alt : List<&2, CmpJob> = Con{CmpPair{le, a2, b2, d}, rest2}
                  cmp_loop(fl, bk, let_env, CSRun{Con{CmpPair{le, a1, b1, d}, rest2}, Con{alt, alts}})

def compare_go(le: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, a: Val, b: Val, d: U32) -> Bool:
  cmp_loop(200000n, bk, let_env, CSRun{Con{CmpPair{le, a, b, d}, Nil{}}, Nil{}})

def term_compare_if(rigid_ok: Bool, le: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, a: Val, b: Val, d: U32) -> Bool:
  match rigid_ok:
    case True{}:
      True{}
    case False{}:
      compare_go(le, bk, let_env, a, b, d)

def term_compare_env(+le: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, +a: Val, +b: Val, +d: U32) -> Bool:
  term_compare_if(compare_go(le, C.cbook_nil(), C.ITEmp{}, a, b, d), le, bk, let_env, a, b, d)

def term_compare(le: Bool, bk: C.CBook, a: Val, b: Val, d: U32) -> Bool:
  term_compare_env(le, bk, C.ITEmp{}, a, b, d)

# ---- Nat / U32 Extraction on CTerm & Val ----

type NatCTSt is Data:
  NCTCont{t: C.CTerm, acc: U32}
  NCTDone{r: Maybe<&2, U32>}

def nct_zero_if(is_z: Bool, xs: List<&2, C.CTerm>, acc: U32) -> NatCTSt:
  match is_z xs:
    case True{} Nil{}:
      NCTDone{Some{acc}}
    case _ _:
      NCTDone{None{}}

def nct_succ_if(is_s: Bool, k: List<&2, U32>, xs: List<&2, C.CTerm>, acc: U32) -> NatCTSt:
  match is_s xs:
    case True{} Con{x0, Nil{}}:
      NCTCont{x0, U32.add(acc, 1)}
    case False{} _:
      nct_zero_if(C.u32_list_eq(k, C.str_to_bytes("Zero")), xs, acc)
    case True{} _:
      NCTDone{None{}}

def nat_from_cterm_loop(fuel: Nat, st: NatCTSt) -> Maybe<&2, U32>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match st:
        case NCTDone{r}:
          r
        case NCTCont{t, acc}:
          match t:
            case C.CCtr{+k, xs}:
              nat_from_cterm_loop(f, nct_succ_if(C.u32_list_eq(k, C.str_to_bytes("Succ")), k, xs, acc))
            case C.CLitNat{v}:
              Some{U32.add(acc, v)}
            case _:
              None{}

def nat_from_cterm(t: C.CTerm) -> Maybe<&2, U32>:
  nat_from_cterm_loop(100000n, NCTCont{t, 0})

type NatVSt is Data:
  NVCont{v: Val, acc: U32}
  NVDone{r: Maybe<&2, U32>}

def nv_zero_if(is_z: Bool, xs: List<&2, Val>, acc: U32) -> NatVSt:
  match is_z xs:
    case True{} Nil{}:
      NVDone{Some{acc}}
    case _ _:
      NVDone{None{}}

def nv_succ_if(is_s: Bool, k: List<&2, U32>, xs: List<&2, Val>, acc: U32) -> NatVSt:
  match is_s xs:
    case True{} Con{x0, Nil{}}:
      NVCont{x0, U32.add(acc, 1)}
    case False{} _:
      nv_zero_if(C.u32_list_eq(k, C.str_to_bytes("Zero")), xs, acc)
    case True{} _:
      NVDone{None{}}

def nv_step(hv: Val, acc: U32) -> NatVSt:
  match hv:
    case VCtr{+k, xs}:
      nv_succ_if(C.u32_list_eq(k, C.str_to_bytes("Succ")), k, xs, acc)
    case VLitNat{n}:
      NVDone{Some{U32.add(acc, n)}}
    case _:
      NVDone{None{}}

def nat_from_val_loop(fuel: Nat, st: NatVSt) -> Maybe<&2, U32>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match st:
        case NVDone{r}:
          r
        case NVCont{v, acc}:
          nat_from_val_loop(f, nv_step(force_head(v), acc))

def nat_from_val(v: Val) -> Maybe<&2, U32>:
  nat_from_val_loop(100000n, NVCont{v, 0})

type WordSt is Data:
  WSCont{w: Val, i: U32, acc: U32}
  WSDone{r: Maybe<&2, U32>}

def wb_false_if(is_f: Bool, rest: Val, i: U32, acc: U32) -> WordSt:
  match is_f:
    case True{}:
      WSCont{rest, U32.add(i, 1), acc}
    case False{}:
      WSDone{None{}}

def wb_bit_if(is_t: Bool, bk: List<&2, U32>, rest: Val, +i: U32, acc: U32) -> WordSt:
  match is_t:
    case True{}:
      WSCont{rest, U32.add(i, 1), U32.or(acc, U32.shln(1, U32.to_nat(i)))}
    case False{}:
      wb_false_if(C.u32_list_eq(bk, C.str_to_bytes("False")), rest, i, acc)

def wb_bit_val(sb: Val, rest: Val, i: U32, acc: U32) -> WordSt:
  match sb:
    case VCtr{+bk, Nil{}}:
      wb_bit_if(C.u32_list_eq(bk, C.str_to_bytes("True")), bk, rest, i, acc)
    case _:
      WSDone{None{}}

def wb_nil_check(is_nil: Bool, is_32: Bool, xs: List<&2, Val>, acc: U32) -> WordSt:
  match is_nil is_32 xs:
    case True{} True{} Nil{}:
      WSDone{Some{acc}}
    case _ _ _:
      WSDone{None{}}

def wb_con_if(is_con: Bool, k: List<&2, U32>, xs: List<&2, Val>, i: U32, acc: U32) -> WordSt:
  match is_con xs:
    case True{} Con{b, Con{rest, Nil{}}}:
      wb_bit_val(strip_val(b), rest, i, acc)
    case False{} _:
      wb_nil_check(C.u32_list_eq(k, C.str_to_bytes("WNil")), U32.is_eq(i, 32), xs, acc)
    case True{} _:
      WSDone{None{}}

def wb_step(sw: Val, i: U32, acc: U32) -> WordSt:
  match sw:
    case VCtr{+k, xs}:
      wb_con_if(C.u32_list_eq(k, C.str_to_bytes("WCon")), k, xs, i, acc)
    case _:
      WSDone{None{}}

def u32_word_bits_loop(fuel: Nat, st: WordSt) -> Maybe<&2, U32>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      match st:
        case WSDone{r}:
          r
        case WSCont{w, i, acc}:
          u32_word_bits_loop(f, wb_step(strip_val(w), i, acc))

def word_want_name(is_f32: Bool) -> List<&2, U32>:
  match is_f32:
    case False{}:
      C.str_to_bytes("U32")
    case True{}:
      C.str_to_bytes("F32")

def u32_from_ctr_if(eq: Bool, w: Val) -> Maybe<&2, U32>:
  match eq:
    case True{}:
      u32_word_bits_loop(40n, WSCont{w, 0, 0})
    case False{}:
      None{}

def u32_from_strip(sv: Val, is_f32: Bool) -> Maybe<&2, U32>:
  match sv is_f32:
    case VLitU32{n} False{}:
      Some{n}
    case VLitF32{bits} True{}:
      Some{bits}
    case VCtr{k, Con{w, Nil{}}} f32:
      u32_from_ctr_if(C.u32_list_eq(k, word_want_name(f32)), w)
    case _ _:
      None{}

def u32_from_val_k(v: Val, is_f32: Bool) -> Maybe<&2, U32>:
  u32_from_strip(strip_val(v), is_f32)

def word_or_f32(mu: Maybe<&2, U32>, v: Val) -> Maybe<&2, U32>:
  match mu:
    case Some{n}:
      Some{n}
    case None{}:
      u32_from_val_k(v, True{})

def word_from_val(+v: Val) -> Maybe<&2, U32>:
  word_or_f32(u32_from_val_k(v, False{}), v)

# ---- Mentions, Canonical Keys (tkey, model_key) on CTerm ----

type MentSt is Data:
  MentCont{stk: List<&2, C.CTerm>}
  MentDone{found: Bool}

def ment_lt_if(hit: Bool, rest: List<&2, C.CTerm>) -> MentSt:
  match hit:
    case True{}:
      MentDone{True{}}
    case False{}:
      MentCont{rest}

def mentions_lt_loop(fuel: Nat, st: MentSt, +d: U32) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case MentDone{found}:
          found
        case MentCont{stk}:
          match stk:
            case Nil{}:
              False{}
            case Con{t, rest}:
              match t:
                case C.CVar{_, i, False{}, _}:
                  mentions_lt_loop(fl, ment_lt_if(U32.is_lt(i, d), rest), d)
                case C.CLet{_, _, _, vs, f}:
                  mentions_lt_loop(fl, MentCont{C.app_cterms(vs, Con{f, rest})}, d)
                case C.CTyp{g}:
                  mentions_lt_loop(fl, MentCont{Con{g, rest}}, d)
                case C.CMin{a, b}:
                  mentions_lt_loop(fl, MentCont{Con{a, Con{b, rest}}}, d)
                case C.CAll{_, _, _, tyA, tyB}:
                  mentions_lt_loop(fl, MentCont{Con{tyA, Con{tyB, rest}}}, d)
                case C.CLam{_, _, _, f}:
                  mentions_lt_loop(fl, MentCont{Con{f, rest}}, d)
                case C.CApp{f, x}:
                  mentions_lt_loop(fl, MentCont{Con{f, Con{x, rest}}}, d)
                case C.CADT{_, xs, _}:
                  mentions_lt_loop(fl, MentCont{C.app_cterms(xs, rest)}, d)
                case C.CCtr{_, xs}:
                  mentions_lt_loop(fl, MentCont{C.app_cterms(xs, rest)}, d)
                case C.CMat{_, h, m}:
                  mentions_lt_loop(fl, MentCont{Con{h, Con{m, rest}}}, d)
                case C.CEql{a, b, T}:
                  mentions_lt_loop(fl, MentCont{Con{a, Con{b, Con{T, rest}}}}, d)
                case C.CRwt{e, p, f}:
                  mentions_lt_loop(fl, MentCont{Con{e, Con{p, Con{f, rest}}}}, d)
                case C.CAnn{x, T}:
                  mentions_lt_loop(fl, MentCont{Con{x, Con{T, rest}}}, d)
                case _:
                  mentions_lt_loop(fl, MentCont{rest}, d)

def mentions_lt(t: C.CTerm, d: U32) -> Bool:
  mentions_lt_loop(500000n, MentCont{Con{t, Nil{}}}, d)

def ment_set_m(m: Maybe<&2, U32>, rest: List<&2, C.CTerm>) -> MentSt:
  match m:
    case Some{_}:
      MentDone{True{}}
    case None{}:
      MentCont{rest}

def mentions_in_set_loop(fuel: Nat, st: MentSt, +set: C.IntTrie<U32>) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case MentDone{found}:
          found
        case MentCont{stk}:
          match stk:
            case Nil{}:
              False{}
            case Con{t, rest}:
              match t:
                case C.CVar{_, i, False{}, _}:
                  mentions_in_set_loop(fl, ment_set_m(C.it_get(U32, set, i), rest), set)
                case C.CLet{_, _, _, vs, f}:
                  mentions_in_set_loop(fl, MentCont{C.app_cterms(vs, Con{f, rest})}, set)
                case C.CTyp{g}:
                  mentions_in_set_loop(fl, MentCont{Con{g, rest}}, set)
                case C.CMin{a, b}:
                  mentions_in_set_loop(fl, MentCont{Con{a, Con{b, rest}}}, set)
                case C.CAll{_, _, _, tyA, tyB}:
                  mentions_in_set_loop(fl, MentCont{Con{tyA, Con{tyB, rest}}}, set)
                case C.CLam{_, _, _, f}:
                  mentions_in_set_loop(fl, MentCont{Con{f, rest}}, set)
                case C.CApp{f, x}:
                  mentions_in_set_loop(fl, MentCont{Con{f, Con{x, rest}}}, set)
                case C.CADT{_, xs, _}:
                  mentions_in_set_loop(fl, MentCont{C.app_cterms(xs, rest)}, set)
                case C.CCtr{_, xs}:
                  mentions_in_set_loop(fl, MentCont{C.app_cterms(xs, rest)}, set)
                case C.CMat{_, h, m}:
                  mentions_in_set_loop(fl, MentCont{Con{h, Con{m, rest}}}, set)
                case C.CEql{a, b, T}:
                  mentions_in_set_loop(fl, MentCont{Con{a, Con{b, Con{T, rest}}}}, set)
                case C.CRwt{e, p, f}:
                  mentions_in_set_loop(fl, MentCont{Con{e, Con{p, Con{f, rest}}}}, set)
                case C.CAnn{x, T}:
                  mentions_in_set_loop(fl, MentCont{Con{x, Con{T, rest}}}, set)
                case _:
                  mentions_in_set_loop(fl, MentCont{rest}, set)

def mentions_in_set(t: C.CTerm, set: C.IntTrie<U32>) -> Bool:
  mentions_in_set_loop(500000n, MentCont{Con{t, Nil{}}}, set)

# Canonical key for a CTerm
def key_var_id_if(ge: Bool, i: U32, d: U32, mask_free: Bool) -> String:
  match ge mask_free:
    case True{} _:
      C.flatten_rev_chunks(Con{C.u32_show(U32.sub(i, d)), Con{"^", Nil{}}}, SNil{})
    case False{} True{}:
      "_"
    case False{} False{}:
      C.u32_show(i)

def key_var_id(+i: U32, +d: U32, mask_free: Bool) -> String:
  key_var_id_if(U32.is_ge(i, d), i, d, mask_free)

type KeyItem is Data:
  KIStr{s: String}
  KITerm{t: C.CTerm}
  KIList{xs: List<&2, C.CTerm>, first: Bool}
  KINames{xs: List<&2, List<&2, U32>>, first: Bool}
  KILetBinds{qs: List<&2, A.Quan>, ids: List<&2, U32>, first: Bool}
  KICodes{cs: List<&2, U32>, first: Bool}

type KeyMach is Data:
  KMRun{stk: List<&2, KeyItem>, out: List<&2, String>}
  KMentDone{out: List<&2, String>}

def key_let_push(first: Bool, s_it: String, qr: List<&2, A.Quan>, ir: List<&2, U32>, rest: List<&2, KeyItem>, out: List<&2, String>) -> KeyMach:
  match first:
    case True{}:
      KMRun{Con{KILetBinds{qr, ir, False{}}, rest}, Con{s_it, out}}
    case False{}:
      KMRun{Con{KILetBinds{qr, ir, False{}}, rest}, Con{s_it, Con{" ", out}}}

def key_step(+d: U32, +mask_free: Bool, item: KeyItem, rest: List<&2, KeyItem>, out: List<&2, String>) -> KeyMach:
  match item:
    case KIStr{s}:
      KMRun{rest, Con{s, out}}
    case KICodes{cs, first}:
      match cs first:
        case Nil{} _:
          KMRun{rest, out}
        case Con{c, more} True{}:
          KMRun{Con{KICodes{more, False{}}, rest}, Con{C.u32_show(c), out}}
        case Con{c, more} False{}:
          KMRun{Con{KICodes{more, False{}}, rest}, Con{C.u32_show(c), Con{",", out}}}
    case KINames{xs, first}:
      match xs first:
        case Nil{} _:
          KMRun{rest, out}
        case Con{nm, more} True{}:
          KMRun{Con{KINames{more, False{}}, rest}, Con{C.bytes_to_str(nm), out}}
        case Con{nm, more} False{}:
          KMRun{Con{KINames{more, False{}}, rest}, Con{C.bytes_to_str(nm), Con{" ", out}}}
    case KILetBinds{qs, ids, first}:
      match qs ids:
        case Con{q, qr} Con{i, ir}:
          s_it = C.flatten_rev_chunks(Con{key_var_id(i, d, mask_free), Con{":", Con{C.quant_str(q), Nil{}}}}, SNil{})
          key_let_push(first, s_it, qr, ir, rest, out)
        case _ _:
          KMRun{rest, out}
    case KIList{xs, first}:
      match xs first:
        case Nil{} _:
          KMRun{rest, out}
        case Con{x, more} True{}:
          KMRun{Con{KITerm{x}, Con{KIList{more, False{}}, rest}}, out}
        case Con{x, more} False{}:
          KMRun{Con{KITerm{x}, Con{KIList{more, False{}}, rest}}, Con{" ", out}}
    case KITerm{t}:
      match t:
        case C.CVar{_, i, is_plus, _}:
          match is_plus:
            case True{}:
              KMRun{rest, Con{"(V-1)", out}}
            case False{}:
              KMRun{rest, Con{")", Con{key_var_id(i, d, mask_free), Con{"(V ", out}}}}
        case C.CRef{k, off}:
          match off:
            case True{}:
              KMRun{rest, Con{")", Con{C.bytes_to_str(k), Con{"(R! ", out}}}}
            case False{}:
              KMRun{rest, Con{")", Con{C.bytes_to_str(k), Con{"(R ", out}}}}
        case C.CLet{_, ids, qs, vs, f}:
          KMRun{Con{KILetBinds{qs, ids, True{}}, Con{KIStr{"] ["}, Con{KIList{vs, True{}}, Con{KIStr{"] "}, Con{KITerm{f}, Con{KIStr{")"}, rest}}}}}}, Con{"(Let [", out}}
        case C.CTyp{g}:
          KMRun{Con{KITerm{g}, Con{KIStr{")"}, rest}}, Con{"(Typ ", out}}
        case C.CQnt{}:
          KMRun{rest, Con{"(Qnt)", out}}
        case C.CQua{q}:
          KMRun{rest, Con{")", Con{C.quant_str(q), Con{"(Qua ", out}}}}
        case C.CMin{a, b}:
          KMRun{Con{KITerm{a}, Con{KIStr{" "}, Con{KITerm{b}, Con{KIStr{")"}, rest}}}}, Con{"(Min ", out}}
        case C.CAll{q, _, i, tyA, tyB}:
          KMRun{Con{KITerm{tyA}, Con{KIStr{" "}, Con{KITerm{tyB}, Con{KIStr{")"}, rest}}}}, Con{" ", Con{key_var_id(i, d, mask_free), Con{" ", Con{C.quant_str(q), Con{"(All ", out}}}}}}
        case C.CLam{_, i, q, f}:
          KMRun{Con{KITerm{f}, Con{KIStr{")"}, rest}}, Con{" ", Con{key_var_id(i, d, mask_free), Con{" ", Con{C.quant_str(q), Con{"(Lam ", out}}}}}}
        case C.CApp{f, x}:
          KMRun{Con{KITerm{f}, Con{KIStr{" "}, Con{KITerm{x}, Con{KIStr{")"}, rest}}}}, Con{"(App ", out}}
        case C.CADT{k, xs, r}:
          KMRun{Con{KIList{xs, True{}}, Con{KIStr{"] ["}, Con{KINames{r, True{}}, Con{KIStr{"])"}, rest}}}}, Con{" [", Con{C.bytes_to_str(k), Con{"(ADT ", out}}}}
        case C.CCtr{k, xs}:
          KMRun{Con{KIList{xs, True{}}, Con{KIStr{"])"}, rest}}, Con{" [", Con{C.bytes_to_str(k), Con{"(Ctr ", out}}}}
        case C.CLitNat{v}:
          KMRun{rest, Con{")", Con{C.u32_show(v), Con{"(Nat ", out}}}}
        case C.CLitU32{v}:
          KMRun{rest, Con{")", Con{C.u32_show(v), Con{"(U32 ", out}}}}
        case C.CLitF32{bits}:
          KMRun{rest, Con{")", Con{C.u32_show(bits), Con{"(F32 ", out}}}}
        case C.CLitStr{cs}:
          KMRun{Con{KICodes{cs, True{}}, Con{KIStr{")"}, rest}}, Con{"(Str ", out}}
        case C.CMat{k, h, m}:
          KMRun{Con{KITerm{h}, Con{KIStr{" "}, Con{KITerm{m}, Con{KIStr{")"}, rest}}}}, Con{" ", Con{C.bytes_to_str(k), Con{"(Mat ", out}}}}
        case C.CEfq{}:
          KMRun{rest, Con{"(Efq)", out}}
        case C.CEql{a, b, T}:
          KMRun{Con{KITerm{a}, Con{KIStr{" "}, Con{KITerm{b}, Con{KIStr{" "}, Con{KITerm{T}, Con{KIStr{")"}, rest}}}}}}, Con{"(Eql ", out}}
        case C.CRfl{}:
          KMRun{rest, Con{"(Rfl)", out}}
        case C.CRwt{e, p, f}:
          KMRun{Con{KITerm{e}, Con{KIStr{" "}, Con{KITerm{p}, Con{KIStr{" "}, Con{KITerm{f}, Con{KIStr{")"}, rest}}}}}}, Con{"(Rwt ", out}}
        case C.CHol{k}:
          KMRun{rest, Con{")", Con{C.bytes_to_str(k), Con{"(Hol ", out}}}}
        case C.CAnn{x, T}:
          KMRun{Con{KITerm{x}, Con{KIStr{" "}, Con{KITerm{T}, Con{KIStr{")"}, rest}}}}, Con{"(Ann ", out}}
        case C.CSub{_, _, f}:
          KMRun{Con{KITerm{f}, rest}, out}

def key_loop(fuel: Nat, +d: U32, +mask_free: Bool, m: KeyMach) -> List<&2, U32>:
  match fuel:
    case 0n:
      C.str_to_bytes("<KEY_OOF>")
    case 1n+fl:
      match m:
        case KMentDone{out}:
          C.str_to_bytes(C.flatten_rev_chunks(out, SNil{}))
        case KMRun{stk, out}:
          match stk:
            case Nil{}:
              C.str_to_bytes(C.flatten_rev_chunks(out, SNil{}))
            case Con{it, rest}:
              key_loop(fl, d, mask_free, key_step(d, mask_free, it, rest, out))

def cterm_key(t: C.CTerm, d: U32, mask_free: Bool) -> List<&2, U32>:
  key_loop(500000n, d, mask_free, KMRun{Con{KITerm{t}, Nil{}}, Nil{}})

def tkey_val(bk: C.CBook, v: Val) -> List<&2, U32>:
  cterm_key(quote_val(bk, v, 0), 0, False{})

def model_key_val(bk: C.CBook, v: Val, +d: U32, mask_free: Bool) -> List<&2, U32>:
  cterm_key(quote_val(bk, v, d), d, mask_free)

# ---- Eta-Finite Check (datum, size, embeds, eta_finite) ----

type DatumSt is Data:
  DSGo{v: Val}
  DSList{xs: List<&2, Val>, acc: List<&2, Val>}
  DSRet{v: Val}

type DatumK is Data:
  DKCtr{k: List<&2, U32>}
  DKItem{more: List<&2, Val>, acc: List<&2, Val>}

type DatumMach is Data:
  DMRun{st: DatumSt, ks: List<&2, DatumK>}
  DMentDone{v: Val}

def datum_nat_m(mn: Maybe<&2, U32>, c: Val) -> Val:
  match mn:
    case Some{n}:
      VLitNat{n}
    case None{}:
      c

def datum_nat_collapse(+c: Val) -> Val:
  datum_nat_m(nat_from_val(c), c)

def datum_wnf_m(wv: Val, orig: Val, ks: List<&2, DatumK>) -> DatumMach:
  match wv:
    case VCtr{k, xs}:
      DMRun{DSList{xs, Nil{}}, Con{DKCtr{k}, ks}}
    case VLitNat{n}:
      DMRun{DSRet{VLitNat{n}}, ks}
    case VLitU32{n}:
      DMRun{DSRet{VLitU32{n}}, ks}
    case VLitF32{b}:
      DMRun{DSRet{VLitF32{b}}, ks}
    case VLitStr{cs}:
      DMRun{DSRet{VLitStr{cs}}, ks}
    case VADT{k, xs, r}:
      DMRun{DSRet{VADT{k, xs, r}}, ks}
    case _:
      DMRun{DSRet{datum_nat_collapse(orig)}, ks}

def datum_step(bk: C.CBook, let_env: C.IntTrie<Val>, st: DatumSt, ks: List<&2, DatumK>) -> DatumMach:
  match st:
    case DSGo{+v}:
      datum_wnf_m(wnf_env(bk, let_env, v), v, ks)
    case DSList{xs, acc}:
      match xs:
        case Nil{}:
          match ks:
            case Con{DKCtr{k}, rest}:
              DMRun{DSRet{datum_nat_collapse(VCtr{k, rev_vals(acc, Nil{})})}, rest}
            case _:
              DMentDone{VEfq{}}
        case Con{x, more}:
          DMRun{DSGo{x}, Con{DKItem{more, acc}, ks}}
    case DSRet{v}:
      match ks:
        case Nil{}:
          DMentDone{v}
        case Con{DKItem{more, acc}, rest}:
          DMRun{DSList{more, Con{v, acc}}, rest}
        case Con{DKCtr{_}, _}:
          DMentDone{v}

def datum_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, m: DatumMach) -> Val:
  match fuel:
    case 0n:
      VEfq{}
    case 1n+fl:
      match m:
        case DMentDone{v}:
          v
        case DMRun{st, ks}:
          datum_loop(fl, bk, let_env, datum_step(bk, let_env, st, ks))

def datum_val(bk: C.CBook, let_env: C.IntTrie<Val>, v: Val) -> Val:
  datum_loop(200000n, bk, let_env, DMRun{DSGo{v}, Nil{}})

def cterm_kids(t: C.CTerm) -> List<&2, C.CTerm>:
  match t:
    case C.CLet{_, _, _, vs, f}:
      C.app_cterms(vs, Con{f, Nil{}})
    case C.CTyp{g}:
      Con{g, Nil{}}
    case C.CMin{a, b}:
      Con{a, Con{b, Nil{}}}
    case C.CAll{_, _, _, tyA, tyB}:
      Con{tyA, Con{tyB, Nil{}}}
    case C.CLam{_, _, _, f}:
      Con{f, Nil{}}
    case C.CApp{f, x}:
      Con{f, Con{x, Nil{}}}
    case C.CADT{_, xs, _}:
      xs
    case C.CCtr{_, xs}:
      xs
    case C.CMat{_, h, m}:
      Con{h, Con{m, Nil{}}}
    case C.CEql{a, b, T}:
      Con{a, Con{b, Con{T, Nil{}}}}
    case C.CRwt{e, p, f}:
      Con{e, Con{p, Con{f, Nil{}}}}
    case C.CAnn{x, T}:
      Con{x, Con{T, Nil{}}}
    case _:
      Nil{}

type SizeSt is Data:
  SzCont{stk: List<&2, C.CTerm>, acc: U32}

def sz_nat_m(mn: Maybe<&2, U32>, t: C.CTerm, rest: List<&2, C.CTerm>, acc: U32) -> SizeSt:
  match mn:
    case Some{n}:
      SzCont{rest, U32.add(acc, n)}
    case None{}:
      SzCont{C.app_cterms(cterm_kids(t), rest), U32.add(acc, 1)}

def cterm_size_loop(fuel: Nat, st: SizeSt) -> U32:
  match fuel:
    case 0n:
      match st:
        case SzCont{_, acc}:
          acc
    case 1n+fl:
      match st:
        case SzCont{stk, acc}:
          match stk:
            case Nil{}:
              acc
            case Con{+t, rest}:
              cterm_size_loop(fl, sz_nat_m(nat_from_cterm(t), t, rest, acc))

def cterm_size(t: C.CTerm) -> U32:
  cterm_size_loop(200000n, SzCont{Con{t, Nil{}}, 0})

def cterm_tag(t: C.CTerm) -> List<&2, U32>:
  match t:
    case C.CVar{_, _, _, _}:
      Nil{}
    case C.CRef{k, _}:
      Con{82, Con{32, k}}
    case C.CLet{_, _, _, _, _}:
      C.str_to_bytes("Let")
    case C.CTyp{_}:
      C.str_to_bytes("Typ")
    case C.CQnt{}:
      C.str_to_bytes("Qnt")
    case C.CQua{q}:
      C.str_to_bytes(C.flatten_rev_chunks(Con{C.quant_str(q), Con{"Qua ", Nil{}}}, SNil{}))
    case C.CMin{_, _}:
      C.str_to_bytes("Min")
    case C.CAll{_, _, _, _, _}:
      C.str_to_bytes("All")
    case C.CLam{_, _, _, _}:
      C.str_to_bytes("Lam")
    case C.CApp{_, _}:
      C.str_to_bytes("App")
    case C.CADT{k, _, _}:
      C.str_to_bytes(C.flatten_rev_chunks(Con{C.bytes_to_str(k), Con{"ADT ", Nil{}}}, SNil{}))
    case C.CCtr{k, _}:
      Con{67, Con{32, k}}
    case C.CLitNat{_}:
      C.str_to_bytes("Lit Nat")
    case C.CLitU32{_}:
      C.str_to_bytes("Lit U32")
    case C.CLitF32{_}:
      C.str_to_bytes("Lit F32")
    case C.CLitStr{_}:
      C.str_to_bytes("Lit Str")
    case C.CMat{k, _, _}:
      Con{77, Con{32, k}}
    case C.CEfq{}:
      C.str_to_bytes("Efq")
    case C.CEql{_, _, _}:
      C.str_to_bytes("Eql")
    case C.CRfl{}:
      C.str_to_bytes("Rfl")
    case C.CRwt{_, _, _}:
      C.str_to_bytes("Rwt")
    case C.CHol{k}:
      Con{72, Con{32, k}}
    case C.CAnn{_, _}:
      C.str_to_bytes("Ann")
    case C.CSub{_, _, _}:
      C.str_to_bytes("Sub")

# Homeomorphic embedding check (CEK backtracking)
type EmbPair is Data:
  EmbPair{a: C.CTerm, b: C.CTerm}

type EmbSt is Data:
  ERun{jobs: List<&2, EmbPair>, alts: List<&2, List<&2, EmbPair>>}
  EDone{ok: Bool}

def zip_emb_pairs(as: List<&2, C.CTerm>, bs: List<&2, C.CTerm>, acc: List<&2, EmbPair>) -> Maybe<&2, List<&2, EmbPair>>:
  match as bs:
    case Nil{} Nil{}:
      Some{acc}
    case Con{a, ar} Con{b, br}:
      zip_emb_pairs(ar, br, Con{EmbPair{a, b}, acc})
    case _ _:
      None{}

def push_emb_alts(+a: C.CTerm, bs: List<&2, C.CTerm>, +rest: List<&2, EmbPair>, alts: List<&2, List<&2, EmbPair>>) -> List<&2, List<&2, EmbPair>>:
  match bs:
    case Nil{}:
      alts
    case Con{b, more}:
      push_emb_alts(a, more, rest, Con{Con{EmbPair{a, b}, rest}, alts})

def emb_pop_alt(alts: List<&2, List<&2, EmbPair>>) -> EmbSt:
  match alts:
    case Nil{}:
      EDone{False{}}
    case Con{alt, more}:
      ERun{alt, more}

def emb_zip_res(mz: Maybe<&2, List<&2, EmbPair>>, alts: List<&2, List<&2, EmbPair>>) -> EmbSt:
  match mz:
    case Some{jobs2}:
      ERun{jobs2, alts}
    case None{}:
      emb_pop_alt(alts)

def emb_tag_if(same: Bool, a: C.CTerm, bs: List<&2, C.CTerm>, rest: List<&2, EmbPair>, alts2: List<&2, List<&2, EmbPair>>) -> EmbSt:
  match same:
    case True{}:
      emb_zip_res(zip_emb_pairs(cterm_kids(a), bs, rest), alts2)
    case False{}:
      emb_pop_alt(alts2)

def emb_nat_le_if(ok: Bool, rest: List<&2, EmbPair>, alts: List<&2, List<&2, EmbPair>>) -> EmbSt:
  match ok:
    case True{}:
      ERun{rest, alts}
    case False{}:
      emb_pop_alt(alts)

def emb_step_nats(mna: Maybe<&2, U32>, mnb: Maybe<&2, U32>, +a: C.CTerm, +b: C.CTerm, +rest: List<&2, EmbPair>, alts: List<&2, List<&2, EmbPair>>) -> EmbSt:
  match mna mnb:
    case Some{na} Some{nb}:
      emb_nat_le_if(U32.is_le(na, nb), rest, alts)
    case _ _:
      +bs = cterm_kids(b)
      alts2 = push_emb_alts(a, bs, rest, alts)
      emb_tag_if(C.u32_list_eq(cterm_tag(a), cterm_tag(b)), a, bs, rest, alts2)

def embeds_loop(fuel: Nat, st: EmbSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case EDone{ok}:
          ok
        case ERun{jobs, alts}:
          match jobs:
            case Nil{}:
              True{}
            case Con{EmbPair{+a, +b}, rest}:
              embeds_loop(fl, emb_step_nats(nat_from_cterm(a), nat_from_cterm(b), a, b, rest, alts))

def embeds(a: C.CTerm, b: C.CTerm) -> Bool:
  embeds_loop(50000n, ERun{Con{EmbPair{a, b}, Nil{}}, Nil{}})

type UpCall is Data:
  UpCall{r: List<&2, U32>, x: C.CTerm, z: U32}

def up_emb_check(ok: Bool, ux: C.CTerm, cx: C.CTerm) -> Bool:
  match ok:
    case False{}:
      False{}
    case True{}:
      embeds(ux, cx)

def up_embeds_step(rest: List<&2, UpCall>, hit: Bool, +cr: List<&2, U32>, +cx: C.CTerm, +cz: U32) -> Bool:
  match rest hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{UpCall{ur, ux, uz}, more} False{}:
      ok = Bool.and(C.u32_list_eq(ur, cr), U32.is_le(uz, cz))
      up_embeds_step(more, up_emb_check(ok, ux, cx), cr, cx, cz)

def up_embeds_any(up: List<&2, UpCall>, cr: List<&2, U32>, cx: C.CTerm, cz: U32) -> Bool:
  up_embeds_step(up, False{}, cr, cx, cz)

def datum_apply_args(xs: List<&2, Val>, +bk: C.CBook, +let_env: C.IntTrie<Val>, f: Val) -> Val:
  match xs:
    case Nil{}:
      f
    case Con{x, rest}:
      datum_apply_args(rest, bk, let_env, VApp{f, datum_val(bk, let_env, x)})

type EFItem is Data:
  EFVisit{T0: Val, d: U32, up: List<&2, UpCall>}
  EFFinish{k: List<&2, U32>}

type EFRes is Data:
  EFRes{ok: Bool, fin: C.NameMap<Bool>}

type EFMach is Data:
  EFRun{stk: List<&2, EFItem>, fin: C.NameMap<Bool>, last: Bool}
  EFDone{res: EFRes}

def ef_finish_m(mb: Maybe<&2, Bool>, k: List<&2, U32>, rest: List<&2, EFItem>, fin: C.NameMap<Bool>) -> EFMach:
  match mb:
    case Some{b}:
      EFRun{rest, fin, b}
    case None{}:
      EFRun{rest, C.nm_set(Bool, fin, k, True{}), True{}}

def ef_head_is_call(h: Val) -> Bool:
  match h:
    case VAll{_, _, _, _}:
      False{}
    case _:
      True{}

def ef_head_ref(h: Val) -> List<&2, U32>:
  match h:
    case VRef{rk, _}:
      rk
    case _:
      Nil{}

def ef_check_emb(is_call: Bool, up: List<&2, UpCall>, r: List<&2, U32>, x: C.CTerm, z: U32) -> Bool:
  match is_call:
    case True{}:
      up_embeds_any(up, r, x, z)
    case False{}:
      False{}

def ef_push_up(is_call: Bool, r: List<&2, U32>, x: C.CTerm, z: U32, up: List<&2, UpCall>) -> List<&2, UpCall>:
  match is_call:
    case True{}:
      Con{UpCall{r, x, z}, up}
    case False{}:
      up

def ef_wnf_all(wT: Val, bk: C.CBook, let_env: C.IntTrie<Val>, k: List<&2, U32>, +d: U32, +on: List<&2, UpCall>, rest: List<&2, EFItem>, fin: C.NameMap<Bool>) -> EFMach:
  match wT:
    case VAll{_, nm, tyA, tyB}:
      body = apply_clos_env(bk, let_env, tyB, VVar{nm, d})
      stk2 : List<&2, EFItem> = Con{EFVisit{tyA, d, on}, Con{EFVisit{body, U32.add(d, 1), on}, Con{EFFinish{k}, rest}}}
      EFRun{stk2, fin, True{}}
    case _:
      EFRun{rest, C.nm_set(Bool, fin, k, True{}), True{}}

def ef_emb_if(emb: Bool, +bk: C.CBook, +let_env: C.IntTrie<Val>, T: Val, k: List<&2, U32>, d: U32, on: List<&2, UpCall>, rest: List<&2, EFItem>, fin: C.NameMap<Bool>) -> EFMach:
  match emb:
    case True{}:
      EFRun{rest, C.nm_set(Bool, fin, k, False{}), False{}}
    case False{}:
      ef_wnf_all(wnf_env(bk, let_env, T), bk, let_env, k, d, on, rest, fin)

def ef_visit_open(or: OpenRes, bk: C.CBook, let_env: C.IntTrie<Val>, T: Val, +x: C.CTerm, k: List<&2, U32>, d: U32, +up: List<&2, UpCall>, rest: List<&2, EFItem>, fin: C.NameMap<Bool>) -> EFMach:
  match or:
    case OpenRes{+h, _}:
      +is_call = ef_head_is_call(h)
      +r = ef_head_ref(h)
      +z = cterm_size(x)
      emb = ef_check_emb(is_call, up, r, x, z)
      on = ef_push_up(is_call, r, x, z, up)
      ef_emb_if(emb, bk, let_env, T, k, d, on, rest, fin)

def ef_visit_cache(mc: Maybe<&2, Bool>, bk: C.CBook, let_env: C.IntTrie<Val>, f: Val, T: Val, x: C.CTerm, k: List<&2, U32>, d: U32, up: List<&2, UpCall>, rest: List<&2, EFItem>, fin: C.NameMap<Bool>) -> EFMach:
  match mc:
    case Some{b}:
      EFRun{rest, fin, b}
    case None{}:
      ef_visit_open(open_val(f), bk, let_env, T, x, k, d, up, rest, fin)

def ef_visit_unapp(ua: UnappRes, +bk: C.CBook, +let_env: C.IntTrie<Val>, +d: U32, up: List<&2, UpCall>, rest: List<&2, EFItem>, +fin: C.NameMap<Bool>) -> EFMach:
  match ua:
    case UnappRes{+f, xs}:
      +T = datum_apply_args(xs, bk, let_env, f)
      +x = quote_val(bk, T, d)
      +k = cterm_key(x, d, True{})
      ef_visit_cache(C.nm_get(Bool, fin, k), bk, let_env, f, T, x, k, d, up, rest, fin)

def ef_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, m: EFMach) -> EFRes:
  match fuel:
    case 0n:
      match m:
        case EFDone{r}:
          r
        case EFRun{_, fin, _}:
          EFRes{False{}, fin}
    case 1n+fl:
      match m:
        case EFDone{r}:
          r
        case EFRun{stk, +fin, last}:
          match stk:
            case Nil{}:
              EFRes{last, fin}
            case Con{item, rest}:
              match item:
                case EFFinish{+k}:
                  ef_loop(fl, bk, let_env, ef_finish_m(C.nm_get(Bool, fin, k), k, rest, fin))
                case EFVisit{T0, d, up}:
                  ef_loop(fl, bk, let_env, ef_visit_unapp(unapply_val(T0), bk, let_env, d, up, rest, fin))

def eta_finite(bk: C.CBook, let_env: C.IntTrie<Val>, fin: C.NameMap<Bool>, T0: Val, d: U32) -> EFRes:
  ef_loop(50000n, bk, let_env, EFRun{Con{EFVisit{T0, d, Nil{}}, Nil{}}, fin, True{}})

# ---- Predicate Helpers: no_ctr_left, qsig_eq, kind, pick, goals, rebuild ----

def all_ctrs_removed_go(ctrs: List<&2, C.CCtrInfo>, ok: Bool, +rem: List<&2, List<&2, U32>>) -> Bool:
  match ctrs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{C.CCtrInfo{ck, _, _, _}, rest} True{}:
      all_ctrs_removed_go(rest, name_in_list(rem, ck), rem)

def no_ctr_tld(mt: Maybe<&2, C.CTLD>, rem: List<&2, List<&2, U32>>) -> Bool:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      all_ctrs_removed_go(ctrs, True{}, rem)
    case _:
      False{}

def no_ctr_wnf(wT: Val, bk: C.CBook) -> Bool:
  match wT:
    case VADT{k, _, r}:
      no_ctr_tld(tld_get(bk, k), r)
    case _:
      False{}

def no_ctr_left(+bk: C.CBook, let_env: C.IntTrie<Val>, T: Val) -> Bool:
  no_ctr_wnf(wnf_env(bk, let_env, T), bk)

type QSigSt is Data:
  QSCont{T: Val, A: Val, d: U32}
  QSDone{ok: Bool}

def qsig_eq_if(eq: Bool, +bk: C.CBook, +let_env: C.IntTrie<Val>, gk: List<&2, U32>, fB: VClos, gB: VClos, +d: U32) -> QSigSt:
  match eq:
    case False{}:
      QSDone{False{}}
    case True{}:
      +x : Val = VVar{gk, d}
      QSCont{apply_clos_env(bk, let_env, fB, x), apply_clos_env(bk, let_env, gB, x), U32.add(d, 1)}

def qsig_step(wT: Val, wA: Val, bk: C.CBook, let_env: C.IntTrie<Val>, d: U32) -> QSigSt:
  match wT wA:
    case VAll{fq, _, _, fB} VAll{gq, gk, _, gB}:
      qsig_eq_if(quant_eq(fq, gq), bk, let_env, gk, fB, gB, d)
    case VAll{_, _, _, _} _:
      QSDone{False{}}
    case _ VAll{_, _, _, _}:
      QSDone{False{}}
    case _ _:
      QSDone{True{}}

def qsig_eq_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, st: QSigSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case QSDone{ok}:
          ok
        case QSCont{T, A, d}:
          qsig_eq_loop(fl, bk, let_env, qsig_step(wnf_env(bk, let_env, T), wnf_env(bk, let_env, A), bk, let_env, d))

def qsig_eq(bk: C.CBook, let_env: C.IntTrie<Val>, T: Val, A: Val, d: U32) -> Bool:
  qsig_eq_loop(1000n, bk, let_env, QSCont{T, A, d})

# Substitute specialized/inlined bend2 vars and check closed SNF
def closed_val_if(ment: Bool, nf_t: C.CTerm) -> Maybe<&2, Val>:
  match ment:
    case True{}:
      None{}
    case False{}:
      Some{VThunk{nf_t, C.ITEmp{}}}

def closed_val_env(+bk: C.CBook, let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, +d: U32, x: Val) -> Maybe<&2, Val>:
  raw = quote_val(bk, x, d)
  +nf_t = snf_term(bk, let_env, VThunk{raw, spec_env}, d)
  closed_val_if(mentions_lt(nf_t, d), nf_t)

def kind_qua_m(wg: Val) -> Maybe<&2, U32>:
  match wg:
    case VQua{A.QMany{}}:
      Some{2}
    case _:
      Some{1}

def kind_closed_m(mg: Maybe<&2, Val>, bk: C.CBook, let_env: C.IntTrie<Val>) -> Maybe<&2, U32>:
  match mg:
    case None{}:
      None{}
    case Some{gv}:
      kind_qua_m(wnf_env(bk, let_env, gv))

def kind_typ_m(wK: Val, +bk: C.CBook, +let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32) -> Maybe<&2, U32>:
  match wK:
    case VTyp{g}:
      kind_closed_m(closed_val_env(bk, let_env, spec_env, d, g), bk, let_env)
    case _:
      None{}

def kind_tld_m(mt: Maybe<&2, C.CTLD>, +bk: C.CBook, +let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32, xs: List<&2, Val>) -> Maybe<&2, U32>:
  match mt:
    case None{}:
      None{}
    case Some{tld}:
      filled = tele_fill_env(xs, bk, let_env, VThunk{tld_type(tld), C.ITEmp{}})
      kind_typ_m(wnf_env(bk, let_env, filled), bk, let_env, spec_env, d)

def kind_head_m(sh: Val, +bk: C.CBook, let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32, xs: List<&2, Val>) -> Maybe<&2, U32>:
  match sh:
    case VRef{k, _}:
      kind_tld_m(tld_get(bk, k), bk, let_env, spec_env, d, xs)
    case _:
      None{}

def kind_unapp_m(ua: UnappRes, bk: C.CBook, let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32) -> Maybe<&2, U32>:
  match ua:
    case UnappRes{h, xs}:
      kind_head_m(strip_val(h), bk, let_env, spec_env, d, xs)

def kind_strip_m(sT: Val, +bk: C.CBook, let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32) -> Maybe<&2, U32>:
  match sT:
    case VADT{k, xs, _}:
      kind_tld_m(tld_get(bk, k), bk, let_env, spec_env, d, xs)
    case other:
      kind_unapp_m(unapply_val(other), bk, let_env, spec_env, d)

def reapply_vals(xs: List<&2, Val>, h: Val) -> Val:
  match xs:
    case Nil{}:
      h
    case Con{x, rest}:
      reapply_vals(rest, VApp{h, x})

type BHSt is Data:
  BHCont{v: Val}
  BHDone{v: Val}

def bh_arg_wnf(wT: Val, x0: Val) -> Val:
  match wT:
    case VAll{_, _, fA, _}:
      typed_val(x0, Some{fA})
    case _:
      x0

def bh_arg_typed(mT: Maybe<&2, Val>, bk: C.CBook, let_env: C.IntTrie<Val>, x0: Val) -> Val:
  match mT:
    case Some{T}:
      bh_arg_wnf(wnf_env(bk, let_env, T), x0)
    case None{}:
      x0

def bh_head_m(or: OpenRes, h_orig: Val, x0: Val, xr: List<&2, Val>, +bk: C.CBook, +let_env: C.IntTrie<Val>) -> BHSt:
  match or:
    case OpenRes{VLam{_, _, cl}, mT}:
      BHCont{reapply_vals(xr, apply_clos_env(bk, let_env, cl, bh_arg_typed(mT, bk, let_env, x0)))}
    case _:
      BHDone{reapply_vals(Con{x0, xr}, h_orig)}

def bh_unapp(ua: UnappRes, bk: C.CBook, let_env: C.IntTrie<Val>) -> BHSt:
  match ua:
    case UnappRes{h, Nil{}}:
      BHDone{h}
    case UnappRes{+h, Con{x0, xr}}:
      bh_head_m(open_val(h), h, x0, xr, bk, let_env)

def bh_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, st: BHSt) -> Val:
  match fuel st:
    case 0n BHDone{v}:
      v
    case 0n BHCont{v}:
      v
    case 1n+_ BHDone{v}:
      v
    case 1n+fl BHCont{v}:
      bh_loop(fl, bk, let_env, bh_unapp(unapply_val(v), bk, let_env))

def beta_head_val(bk: C.CBook, let_env: C.IntTrie<Val>, v: Val) -> Val:
  bh_loop(1000n, bk, let_env, BHCont{v})

def kind_of(+bk: C.CBook, +let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32, T: Val) -> Maybe<&2, U32>:
  kind_strip_m(strip_val(beta_head_val(bk, let_env, T)), bk, let_env, spec_env, d)

type PickRes is Data:
  PickOk{h: Val, vs: List<&2, Val>}
  PickErr{}

type PWSt is Data:
  PWCont{m: Val}
  PWDone{r: PickRes}

def pw_eq_if(eq: Bool, mh: Val, mm: Val, cxs: List<&2, Val>) -> PWSt:
  match eq:
    case True{}:
      PWDone{PickOk{mh, cxs}}
    case False{}:
      PWCont{mm}

def pw_step(sm: Val, +ck: List<&2, U32>, cxs: List<&2, Val>) -> PWSt:
  match sm:
    case VMat{mk, mh, mm}:
      pw_eq_if(C.u32_list_eq(mk, ck), mh, mm, cxs)
    case VEfq{}:
      PWDone{PickErr{}}
    case other:
      PWDone{PickOk{other, Con{VCtr{ck, cxs}, Nil{}}}}

def pick_walk_loop(fuel: Nat, st: PWSt, +ck: List<&2, U32>, +cxs: List<&2, Val>) -> PickRes:
  match fuel:
    case 0n:
      PickErr{}
    case 1n+fl:
      match st:
        case PWDone{r}:
          r
        case PWCont{m}:
          pick_walk_loop(fl, pw_step(strip_val(m), ck, cxs), ck, cxs)

def pick_ctr_m(c: Val, t: Val) -> PickRes:
  match c:
    case VCtr{ck, cxs}:
      pick_walk_loop(10000n, PWCont{t}, ck, cxs)
    case _:
      PickErr{}

def pick_arm(bk: C.CBook, t: Val, v: Val) -> PickRes:
  +w = wnf(bk, v)
  pick_ctr_m(opt_val_or(lit_step_val(w), w), t)

# Rebuild a linear Lam into a Mat over Data fields (safe.ts lines 906-921)
type FADSt is Data:
  FADCont{U: Val}
  FADDone{ok: Bool}

def fad_is2_if(is2: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, gk: List<&2, U32>, gB: VClos) -> FADSt:
  match is2:
    case True{}:
      FADCont{apply_clos_env(bk, let_env, gB, VPlusVar{gk})}
    case False{}:
      FADDone{False{}}

def fad_kind_if(mk: Maybe<&2, U32>, bk: C.CBook, let_env: C.IntTrie<Val>, gk: List<&2, U32>, gB: VClos) -> FADSt:
  match mk:
    case Some{k}:
      fad_is2_if(U32.is_eq(k, 2), bk, let_env, gk, gB)
    case None{}:
      FADDone{False{}}

def fad_step(wU: Val, +bk: C.CBook, +let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32) -> FADSt:
  match wU:
    case VAll{_, gk, gA, gB}:
      fad_kind_if(kind_of(bk, let_env, spec_env, d, wnf_env(bk, let_env, gA)), bk, let_env, gk, gB)
    case _:
      FADDone{True{}}

def fields_all_data_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, +spec_env: C.IntTrie<Val>, +d: U32, st: FADSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case FADDone{ok}:
          ok
        case FADCont{U}:
          fields_all_data_loop(fl, bk, let_env, spec_env, d, fad_step(wnf_env(bk, let_env, U), bk, let_env, spec_env, d))

type CtrFilled is Data:
  CtrFilled{k: List<&2, U32>, U: Val}

def filter_fill_push(in_rem: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, ck: List<&2, U32>, cT: C.CTerm, fxs: List<&2, Val>, acc: List<&2, CtrFilled>) -> List<&2, CtrFilled>:
  match in_rem:
    case True{}:
      acc
    case False{}:
      Con{CtrFilled{ck, tele_fill_env(fxs, bk, let_env, VThunk{cT, C.ITEmp{}})}, acc}

def filter_fill_ctrs(ctrs: List<&2, C.CCtrInfo>, +bk: C.CBook, +let_env: C.IntTrie<Val>, +rem: List<&2, List<&2, U32>>, +fxs: List<&2, Val>, acc: List<&2, CtrFilled>) -> List<&2, CtrFilled>:
  match ctrs:
    case Nil{}:
      acc
    case Con{C.CCtrInfo{+ck, _, cT, _}, rest}:
      acc2 = filter_fill_push(name_in_list(rem, ck), bk, let_env, ck, cT, fxs, acc)
      filter_fill_ctrs(rest, bk, let_env, rem, fxs, acc2)

def all_ctrs_data_go(cs: List<&2, CtrFilled>, ok: Bool, +bk: C.CBook, +let_env: C.IntTrie<Val>, +spec_env: C.IntTrie<Val>, +d: U32) -> Bool:
  match cs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{CtrFilled{_, U}, rest} True{}:
      all_ctrs_data_go(rest, fields_all_data_loop(1000n, bk, let_env, spec_env, d, FADCont{U}), bk, let_env, spec_env, d)

def build_rebuild_mat(cs_rev: List<&2, CtrFilled>, +bk: C.CBook, +let_env: C.IntTrie<Val>, +f_adt: Val, +x_f: VClos, acc: Val) -> Val:
  match cs_rev:
    case Nil{}:
      acc
    case Con{CtrFilled{+ck, U}, rest}:
      br = make_rebuild_branch(bk, let_env, ck, f_adt, U, x_f)
      build_rebuild_mat(rest, bk, let_env, f_adt, x_f, VMat{ck, br, acc})

def rebuild_check_data(ok: Bool, bk: C.CBook, let_env: C.IntTrie<Val>, f_adt: Val, x_f: VClos, cs_rev: List<&2, CtrFilled>, all_v: Val) -> Maybe<&2, Val>:
  match ok:
    case True{}:
      Some{VAnn{build_rebuild_mat(cs_rev, bk, let_env, f_adt, x_f, VEfq{}), all_v}}
    case False{}:
      None{}

def rebuild_tld_m(mt: Maybe<&2, C.CTLD>, +bk: C.CBook, +let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32, fk: List<&2, U32>, +fxs: List<&2, Val>, +fr: List<&2, List<&2, U32>>, x_f: VClos, all_v: Val) -> Maybe<&2, Val>:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      +cs_rev = filter_fill_ctrs(ctrs, bk, let_env, fr, fxs, Nil{})
      ok = all_ctrs_data_go(cs_rev, True{}, bk, let_env, spec_env, d)
      rebuild_check_data(ok, bk, let_env, VADT{fk, fxs, fr}, x_f, cs_rev, all_v)
    case _:
      None{}

def rebuild_wnf_m(wA: Val, +bk: C.CBook, let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32, x_f: VClos, all_v: Val) -> Maybe<&2, Val>:
  match wA:
    case VADT{+fk, fxs, fr}:
      rebuild_tld_m(tld_get(bk, fk), bk, let_env, spec_env, d, fk, fxs, fr, x_f, all_v)
    case _:
      None{}

def rebuild_lam(+bk: C.CBook, +let_env: C.IntTrie<Val>, spec_env: C.IntTrie<Val>, d: U32, x_f: VClos, all_q: A.Quan, all_k: List<&2, U32>, +all_A: Val, all_B: VClos) -> Maybe<&2, Val>:
  rebuild_wnf_m(wnf_env(bk, let_env, all_A), bk, let_env, spec_env, d, x_f, VAll{all_q, all_k, all_A, all_B})

# ---- Lightweight Bidirectional Type Synthesizer ----

type SynSt is Data:
  SynGo{v: Val}
  SynRet{mT: Maybe<&2, Val>}

type SynK is Data:
  SynKApp{arg: Val}

type SynMach is Data:
  SynRun{st: SynSt, ks: List<&2, SynK>}
  SynDone{mT: Maybe<&2, Val>}

def syn_tld_m(mt: Maybe<&2, C.CTLD>, ks: List<&2, SynK>) -> SynMach:
  match mt:
    case Some{tld}:
      SynRun{SynRet{Some{VThunk{tld_type(tld), C.ITEmp{}}}}, ks}
    case None{}:
      SynRun{SynRet{None{}}, ks}

def syn_adt_tld_m(mt: Maybe<&2, C.CTLD>, bk: C.CBook, let_env: C.IntTrie<Val>, xs: List<&2, Val>, ks: List<&2, SynK>) -> SynMach:
  match mt:
    case Some{tld}:
      SynRun{SynRet{Some{tele_fill_env(xs, bk, let_env, VThunk{tld_type(tld), C.ITEmp{}})}}, ks}
    case None{}:
      SynRun{SynRet{None{}}, ks}

def syn_go_val(hv: Val, +bk: C.CBook, let_env: C.IntTrie<Val>, ty_env: C.IntTrie<Val>, ks: List<&2, SynK>) -> SynMach:
  match hv:
    case VAnn{_, T}:
      SynRun{SynRet{Some{T}}, ks}
    case VVar{_, lvl}:
      SynRun{SynRet{C.it_get(Val, ty_env, lvl)}, ks}
    case VRef{k, _}:
      syn_tld_m(tld_get(bk, k), ks)
    case VTyp{_}:
      SynRun{SynRet{Some{VTyp{VQua{A.QLone{}}}}}, ks}
    case VQnt{}:
      SynRun{SynRet{Some{VTyp{VQua{A.QLone{}}}}}, ks}
    case VQua{_}:
      SynRun{SynRet{Some{VQnt{}}}, ks}
    case VMin{_, _}:
      SynRun{SynRet{Some{VQnt{}}}, ks}
    case VAll{_, _, _, _}:
      SynRun{SynRet{Some{VTyp{VQua{A.QLone{}}}}}, ks}
    case VEql{_, _, _}:
      SynRun{SynRet{Some{VTyp{VQua{A.QMany{}}}}}, ks}
    case VADT{k, xs, _}:
      syn_adt_tld_m(tld_get(bk, k), bk, let_env, xs, ks)
    case VLet{_, ids, _, vs, f, env}:
      SynRun{SynGo{VThunk{f, extend_env_vals(ids, vs, env)}}, ks}
    case VApp{f, x}:
      SynRun{SynGo{f}, Con{SynKApp{x}, ks}}
    case _:
      SynRun{SynRet{None{}}, ks}

def syn_app_wnf(wfT: Val, bk: C.CBook, let_env: C.IntTrie<Val>, arg: Val, rest: List<&2, SynK>) -> SynMach:
  match wfT:
    case VAll{_, _, _, tyB}:
      SynRun{SynRet{Some{apply_clos_env(bk, let_env, tyB, arg)}}, rest}
    case _:
      SynDone{None{}}

def syn_ret_app(mT: Maybe<&2, Val>, +bk: C.CBook, +let_env: C.IntTrie<Val>, arg: Val, rest: List<&2, SynK>) -> SynMach:
  match mT:
    case None{}:
      SynDone{None{}}
    case Some{fT}:
      syn_app_wnf(wnf_env(bk, let_env, fT), bk, let_env, arg, rest)

def syn_step(+bk: C.CBook, +let_env: C.IntTrie<Val>, ty_env: C.IntTrie<Val>, st: SynSt, ks: List<&2, SynK>) -> SynMach:
  match st:
    case SynGo{v}:
      syn_go_val(force_head(v), bk, let_env, ty_env, ks)
    case SynRet{mT}:
      match ks:
        case Nil{}:
          SynDone{mT}
        case Con{SynKApp{arg}, rest}:
          syn_ret_app(mT, bk, let_env, arg, rest)

def syn_loop(fuel: Nat, +bk: C.CBook, +let_env: C.IntTrie<Val>, +ty_env: C.IntTrie<Val>, m: SynMach) -> Maybe<&2, Val>:
  match fuel:
    case 0n:
      None{}
    case 1n+fl:
      match m:
        case SynDone{mT}:
          mT
        case SynRun{st, ks}:
          syn_loop(fl, bk, let_env, ty_env, syn_step(bk, let_env, ty_env, st, ks))

def synth_val(bk: C.CBook, let_env: C.IntTrie<Val>, ty_env: C.IntTrie<Val>, v: Val) -> Maybe<&2, Val>:
  syn_loop(10000n, bk, let_env, ty_env, SynRun{SynGo{v}, Nil{}})

# ---- Model Search CEK Machine ----

type HypEntry is Data:
  HypEntry{x: Val, A: Val}

def find_hyp_step(rest: List<&2, HypEntry>, eq: Bool, x: Val, +mb: C.CBook, +F: Val, +d: U32) -> Maybe<&2, Val>:
  match rest eq:
    case _ True{}:
      Some{x}
    case Nil{} False{}:
      None{}
    case Con{HypEntry{x2, A2}, more} False{}:
      find_hyp_step(more, term_compare(False{}, mb, A2, F, d), x2, mb, F, d)

def find_hyp(+mb: C.CBook, hs: List<&2, HypEntry>, +F: Val, +d: U32) -> Maybe<&2, Val>:
  match hs:
    case Nil{}:
      None{}
    case Con{HypEntry{x, A}, rest}:
      find_hyp_step(rest, term_compare(False{}, mb, A, F, d), x, mb, F, d)

def filter_avail_push(in_rem: Bool, ctr: C.CCtrInfo, acc: List<&2, C.CCtrInfo>) -> List<&2, C.CCtrInfo>:
  match in_rem:
    case True{}:
      acc
    case False{}:
      Con{ctr, acc}

def filter_avail_ctrs(ctrs: List<&2, C.CCtrInfo>, +rem: List<&2, List<&2, U32>>, acc: List<&2, C.CCtrInfo>) -> List<&2, C.CCtrInfo>:
  match ctrs:
    case Nil{}:
      C.rev_cctrs(acc, Nil{})
    case Con{C.CCtrInfo{+ck, cn, cT, cf}, rest}:
      filter_avail_ctrs(rest, rem, filter_avail_push(name_in_list(rem, ck), C.CCtrInfo{ck, cn, cT, cf}, acc))

type Probe is Data:
  Probe{left: U32, depth: U32, cut: Bool}

type MState is Data:
  MSGoal{T: Val, d: U32, path: List<&2, List<&2, U32>>, path_len: U32, hs: List<&2, HypEntry>}
  MSCtrTry{ctrs: List<&2, C.CCtrInfo>, F: Val, fxs: List<&2, Val>, d: U32, path2: List<&2, List<&2, U32>>, path_len2: U32, hs: List<&2, HypEntry>}
  MSFields{ck: List<&2, U32>, U: Val, xs_rev: List<&2, Val>, rest_ctrs: List<&2, C.CCtrInfo>, F: Val, fxs: List<&2, Val>, d: U32, path2: List<&2, List<&2, U32>>, path_len2: U32, hs: List<&2, HypEntry>}
  MSRet{mv: Maybe<&2, Val>}

type MK is Data:
  MKAll{q: A.Quan, k: List<&2, U32>, d: U32, F: Val}
  MKField{ck: List<&2, U32>, tyB: VClos, xs_rev: List<&2, Val>, rest_ctrs: List<&2, C.CCtrInfo>, F: Val, fxs: List<&2, Val>, d: U32, path2: List<&2, List<&2, U32>>, path_len2: U32, hs: List<&2, HypEntry>}

type MMach is Data:
  MRun{st: MState, ks: List<&2, MK>, pr: Probe}
  ModDone{mv: Maybe<&2, Val>, pr: Probe}

def probe_sub_if(gt: Bool, left: U32, cost: U32, depth: U32, cut: Bool) -> Probe:
  match gt:
    case True{}:
      Probe{U32.sub(left, cost), depth, cut}
    case False{}:
      Probe{0, depth, cut}

def probe_sub(pr: Probe, +cost: U32) -> Probe:
  match pr:
    case Probe{+left, depth, cut}:
      probe_sub_if(U32.is_gt(left, cost), left, cost, depth, cut)

def m_unit_tld(mt: Maybe<&2, C.CTLD>) -> Maybe<&2, Val>:
  match mt:
    case Some{C.CADTDecl{0, _, _, _, _}}:
      Some{VADT{C.str_to_bytes("Unit"), Nil{}, Nil{}}}
    case _:
      None{}

def m_eql_if(eq: Bool, F: Val) -> Maybe<&2, Val>:
  match eq:
    case True{}:
      Some{VAnn{VRfl{}, F}}
    case False{}:
      None{}

def m_adt_path_if(in_path: Bool, mb: C.CBook, ctrs: List<&2, C.CCtrInfo>, rem: List<&2, List<&2, U32>>, F: Val, fxs: List<&2, Val>, d: U32, key: List<&2, U32>, path: List<&2, List<&2, U32>>, plen: U32, hs: List<&2, HypEntry>, ks: List<&2, MK>, pr2: Probe) -> MMach:
  match in_path:
    case True{}:
      MRun{MSRet{find_hyp(mb, hs, F, d)}, ks, pr2}
    case False{}:
      avail = filter_avail_ctrs(ctrs, rem, Nil{})
      MRun{MSCtrTry{avail, F, fxs, d, Con{key, path}, U32.add(plen, 1), hs}, ks, pr2}

def m_adt_hyp_m(mh: Maybe<&2, Val>, mb: C.CBook, ctrs: List<&2, C.CCtrInfo>, rem: List<&2, List<&2, U32>>, F: Val, fxs: List<&2, Val>, d: U32, +key: List<&2, U32>, +path: List<&2, List<&2, U32>>, plen: U32, hs: List<&2, HypEntry>, ks: List<&2, MK>, pr2: Probe) -> MMach:
  match mh:
    case Some{hv}:
      MRun{MSRet{Some{hv}}, ks, pr2}
    case None{}:
      m_adt_path_if(name_in_list(path, key), mb, ctrs, rem, F, fxs, d, key, path, plen, hs, ks, pr2)

def m_proj_hyp(proj: Bool, mb: C.CBook, hs: List<&2, HypEntry>, F: Val, d: U32) -> Maybe<&2, Val>:
  match proj:
    case True{}:
      find_hyp(mb, hs, F, d)
    case False{}:
      None{}

def m_adt_tld(mt: Maybe<&2, C.CTLD>, +mb: C.CBook, proj: Bool, rem: List<&2, List<&2, U32>>, +F: Val, fxs: List<&2, Val>, +d: U32, key: List<&2, U32>, path: List<&2, List<&2, U32>>, plen: U32, +hs: List<&2, HypEntry>, ks: List<&2, MK>, pr2: Probe) -> MMach:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      m_adt_hyp_m(m_proj_hyp(proj, mb, hs, F, d), mb, ctrs, rem, F, fxs, d, key, path, plen, hs, ks, pr2)
    case _:
      MRun{MSRet{find_hyp(mb, hs, F, d)}, ks, pr2}

def m_hyp_push(q: A.Quan, x: Val, tyA: Val, hs: List<&2, HypEntry>) -> List<&2, HypEntry>:
  match q:
    case A.QNone{}:
      hs
    case _:
      Con{HypEntry{x, tyA}, hs}

def m_goal_wnf(+F: Val, +mb: C.CBook, proj: Bool, +d: U32, path: List<&2, List<&2, U32>>, plen: U32, +hs: List<&2, HypEntry>, ks: List<&2, MK>, pr1: Probe) -> MMach:
  match F:
    case VTyp{_}:
      MRun{MSRet{m_unit_tld(tld_get(mb, C.str_to_bytes("Unit")))}, ks, pr1}
    case VAll{q, +k, tyA, tyB}:
      +x : Val = VVar{k, d}
      hs2 = m_hyp_push(q, x, tyA, hs)
      body = apply_clos(mb, tyB, x)
      MRun{MSGoal{body, U32.add(d, 1), path, plen, hs2}, Con{MKAll{q, k, d, F}, ks}, pr1}
    case VADT{ak, fxs, rem}:
      +key = model_key_val(mb, F, d, False{})
      pr2 = probe_sub(pr1, C.len_u32(key))
      m_adt_tld(tld_get(mb, ak), mb, proj, rem, F, fxs, d, key, path, plen, hs, ks, pr2)
    case VEql{a, b, _}:
      MRun{MSRet{m_eql_if(term_compare(False{}, mb, a, b, d), F)}, ks, pr1}
    case _:
      MRun{MSRet{find_hyp(mb, hs, F, d)}, ks, pr1}

def m_goal_cut_if(cut_now: Bool, +mb: C.CBook, proj: Bool, T: Val, d: U32, path: List<&2, List<&2, U32>>, plen: U32, hs: List<&2, HypEntry>, ks: List<&2, MK>, left: U32, depth: U32, cut: Bool) -> MMach:
  match cut_now:
    case True{}:
      MRun{MSRet{None{}}, ks, Probe{left, depth, True{}}}
    case False{}:
      m_goal_wnf(wnf(mb, T), mb, proj, d, path, plen, hs, ks, Probe{U32.sub(left, 1), depth, cut})

def m_fields_wnf(wU: Val, ck: List<&2, U32>, xs_rev: List<&2, Val>, rest_ctrs: List<&2, C.CCtrInfo>, F: Val, fxs: List<&2, Val>, +d: U32, +path2: List<&2, List<&2, U32>>, +plen2: U32, hs: List<&2, HypEntry>, ks: List<&2, MK>, pr: Probe) -> MMach:
  match wU:
    case VAll{_, _, tyA, tyB}:
      MRun{MSGoal{tyA, d, path2, plen2, Nil{}}, Con{MKField{ck, tyB, xs_rev, rest_ctrs, F, fxs, d, path2, plen2, hs}, ks}, pr}
    case _:
      MRun{MSRet{Some{VAnn{VCtr{ck, rev_vals(xs_rev, Nil{})}, F}}}, ks, pr}

def m_ret_all(mv: Maybe<&2, Val>, mb: C.CBook, nm: List<&2, U32>, +d: U32, F: Val) -> Maybe<&2, Val>:
  match mv:
    case None{}:
      None{}
    case Some{t}:
      body_ct = quote_val(mb, t, U32.add(d, 1))
      Some{VAnn{VLam{nm, A.QLone{}, CLTerm{d, body_ct, C.ITEmp{}}}, F}}

def m_ret_field(mv: Maybe<&2, Val>, mb: C.CBook, ck: List<&2, U32>, tyB: VClos, xs_rev: List<&2, Val>, rest_ctrs: List<&2, C.CCtrInfo>, F: Val, fxs: List<&2, Val>, d: U32, path2: List<&2, List<&2, U32>>, plen2: U32, hs: List<&2, HypEntry>, rest: List<&2, MK>, pr: Probe) -> MMach:
  match mv:
    case None{}:
      MRun{MSCtrTry{rest_ctrs, F, fxs, d, path2, plen2, hs}, rest, pr}
    case Some{+x}:
      U2 = apply_clos(mb, tyB, x)
      MRun{MSFields{ck, U2, Con{x, xs_rev}, rest_ctrs, F, fxs, d, path2, plen2, hs}, rest, pr}

def m_step(+mb: C.CBook, proj: Bool, st: MState, ks: List<&2, MK>, pr: Probe) -> MMach:
  match st:
    case MSGoal{T, +d, path, +plen, hs}:
      match pr:
        case Probe{+left, +depth, cut}:
          cut_now = Bool.or(U32.is_gt(U32.add(plen, d), depth), U32.is_eq(left, 0))
          m_goal_cut_if(cut_now, mb, proj, T, d, path, plen, hs, ks, left, depth, cut)
    case MSCtrTry{ctrs, F, fxs, d, path2, plen2, hs}:
      match ctrs:
        case Nil{}:
          MRun{MSRet{find_hyp(mb, hs, F, d)}, ks, pr}
        case Con{C.CCtrInfo{ck, _, cT, _}, rest_ctrs}:
          +fxs2 = fxs
          U = tele_fill(mb, VThunk{cT, C.ITEmp{}}, fxs2)
          MRun{MSFields{ck, U, Nil{}, rest_ctrs, F, fxs2, d, path2, plen2, hs}, ks, pr}
    case MSFields{ck, U, xs_rev, rest_ctrs, F, fxs, d, path2, plen2, hs}:
      m_fields_wnf(wnf(mb, U), ck, xs_rev, rest_ctrs, F, fxs, d, path2, plen2, hs, ks, pr)
    case MSRet{mv}:
      match ks:
        case Nil{}:
          ModDone{mv, pr}
        case Con{k, rest}:
          match k:
            case MKAll{_, nm, d, F}:
              MRun{MSRet{m_ret_all(mv, mb, nm, d, F)}, rest, pr}
            case MKField{ck, tyB, xs_rev, rest_ctrs, F, fxs, d, path2, plen2, hs}:
              m_ret_field(mv, mb, ck, tyB, xs_rev, rest_ctrs, F, fxs, d, path2, plen2, hs, rest, pr)

def m_loop(fuel: Nat, +mb: C.CBook, +proj: Bool, m: MMach) -> MMach:
  match fuel:
    case 0n:
      m
    case 1n+fl:
      match m:
        case ModDone{mv, pr}:
          ModDone{mv, pr}
        case MRun{st, ks, pr}:
          m_loop(fl, mb, proj, m_step(mb, proj, st, ks, pr))

type MBySt is Data:
  MBCont{pr: Probe, acc: Maybe<&2, Val>}
  MBDone{acc: Maybe<&2, Val>}

def mb_pick_acc(cut2: Bool, acc: Maybe<&2, Val>, mv: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match cut2 acc:
    case True{} Some{m0}:
      Some{m0}
    case True{} None{}:
      mv
    case False{} _:
      mv

def mb_round_res(m: MMach, acc: Maybe<&2, Val>) -> MBySt:
  match m:
    case ModDone{mv, Probe{l2, d2, +cut2}}:
      MBCont{Probe{l2, U32.mul(d2, 2), cut2}, mb_pick_acc(cut2, acc, mv)}
    case MRun{_, _, _}:
      MBDone{acc}

def mb_left_if(is_z: Bool, mb: C.CBook, T: Val, proj: Bool, left: U32, depth: U32, acc: Maybe<&2, Val>) -> MBySt:
  match is_z:
    case True{}:
      MBDone{acc}
    case False{}:
      init : MMach = MRun{MSGoal{T, 0, Nil{}, 0, Nil{}}, Nil{}, Probe{left, depth, False{}}}
      mb_round_res(m_loop(2000000n, mb, proj, init), acc)

def model_by_loop(rounds: Nat, +mb: C.CBook, +T: Val, +proj: Bool, st: MBySt) -> Maybe<&2, Val>:
  match rounds:
    case 0n:
      match st:
        case MBDone{acc}:
          acc
        case MBCont{_, acc}:
          acc
    case 1n+r:
      match st:
        case MBDone{acc}:
          acc
        case MBCont{Probe{+left, depth, cut}, acc}:
          match cut:
            case False{}:
              acc
            case True{}:
              model_by_loop(r, mb, T, proj, mb_left_if(U32.is_eq(left, 0), mb, T, proj, left, depth, acc))

def model_by(mb: C.CBook, T: Val, proj: Bool) -> Maybe<&2, Val>:
  model_by_loop(16n, mb, T, proj, MBCont{Probe{4194304, 8, True{}}, None{}})

type FDMSt is Data:
  FDMentCont{ks: List<&2, List<&2, U32>>}
  FDMentDone{r: Maybe<&2, Val>}

def fdm_cmp_if(eq: Bool, k: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> FDMSt:
  match eq:
    case True{}:
      FDMentDone{Some{VRef{k, False{}}}}
    case False{}:
      FDMentCont{rest}

def fdm_x_if(is_z: Bool, mb: C.CBook, dT: C.CTerm, T: Val, k: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> FDMSt:
  match is_z:
    case True{}:
      fdm_cmp_if(term_compare(False{}, mb, VThunk{dT, C.ITEmp{}}, T, 0), k, rest)
    case False{}:
      FDMentCont{rest}

def fdm_tld_m(mt: Maybe<&2, C.CTLD>, mb: C.CBook, T: Val, k: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> FDMSt:
  match mt:
    case Some{C.CDefDecl{_, x, dT, Some{_}, _, False{}, _, _, _}}:
      fdm_x_if(U32.is_eq(x, 0), mb, dT, T, k, rest)
    case _:
      FDMentCont{rest}

def fdm_loop(fuel: Nat, +bk: C.CBook, +mb: C.CBook, +T: Val, st: FDMSt) -> Maybe<&2, Val>:
  match fuel:
    case 0n:
      None{}
    case 1n+fl:
      match st:
        case FDMentDone{r}:
          r
        case FDMentCont{ks}:
          match ks:
            case Nil{}:
              None{}
            case Con{+k, rest}:
              fdm_loop(fl, bk, mb, T, fdm_tld_m(tld_get(bk, k), mb, T, k, rest))

def find_model_step2(m2: Maybe<&2, Val>, +bk: C.CBook, mb: C.CBook, T: Val) -> Maybe<&2, Val>:
  match m2:
    case Some{m}:
      Some{m}
    case None{}:
      match bk:
        case C.CBook{_, _, order, _}:
          fdm_loop(100000n, bk, mb, T, FDMentCont{C.rev_names(order, Nil{})})

def find_model_step1(m1: Maybe<&2, Val>, bk: C.CBook, +mb: C.CBook, +T: Val) -> Maybe<&2, Val>:
  match m1:
    case Some{m}:
      Some{m}
    case None{}:
      find_model_step2(model_by(mb, T, True{}), bk, mb, T)

def find_model(bk: C.CBook, +mb: C.CBook, +T: Val) -> Maybe<&2, Val>:
  find_model_step1(model_by(mb, T, False{}), bk, mb, T)
