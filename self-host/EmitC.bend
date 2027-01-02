import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./Flatten.bend as FL
import ./CompIR.bend as IR

# ---- Foreign C Scanner & ID Rewriter ----

type EffFile is Data:
  EffFile{path: List<&2, U32>, ns: List<&2, U32>, src: List<&2, U32>}

type EffScanOut is Data:
  EffScanOut{cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>}

type LineContSt is Data:
  LCScan{xs: List<&2, U32>, acc: List<&2, U32>}
  LCSkipWS{xs: List<&2, U32>, saved: List<&2, U32>, acc: List<&2, U32>}
  LCDone{out: List<&2, U32>}

type ArgReadOut is Data:
  ArgReadOk{name: List<&2, U32>, rest: List<&2, U32>}
  ArgReadNo{}

type ArgReadSt is Data:
  ARCont{xs: List<&2, U32>, acc: List<&2, U32>}
  ARDone{out: ArgReadOut}

type CIdMode is Data:
  CMNorm{prev_id: Bool}
  CMLine{}
  CMBlk{}
  CMDStr{esc: Bool}
  CMSStr{esc: Bool}

type CIdSt is Data:
  CIdCont{mode: CIdMode, xs: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>}
  CIdDone{out: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>}

type CIdOut is Data:
  CIdOut{out: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>}

type TplSt is Data:
  TplCont{bs: List<&2, U32>, acc: List<&2, String>}
  TplDone{s: String}

type Spine is Data:
  Spine{
    h: C.CTerm,
    t: C.CTerm,
    all: List<&2, C.CTerm>,
    args: List<&2, C.CTerm>,
    live: List<&2, Bool>,
    k: Maybe<&2, List<&2, U32>>,
    xs: List<&2, C.CTerm>,
    bang: Bool
  }

type AppCell is Data:
  AppCell{f: C.CTerm, x: C.CTerm}

type PeelSpOut is Data:
  PeelSpOut{h: C.CTerm, c: C.CTerm, apps: List<&2, AppCell>}

type UCSt is Data:
  UCTerm{t: C.CTerm}
  UCList{xs: List<&2, C.CTerm>, acc: U32}
  UCRet{n: U32}

type UCK is Data:
  UKList{rest: List<&2, C.CTerm>, acc: U32}
  UKMatH{m: C.CTerm}
  UKMatM{nh: U32}
  UKLetBody{ids: List<&2, U32>, vs: List<&2, C.CTerm>}

type UCMach is Data:
  UCMRun{st: UCSt, ks: List<&2, UCK>}
  UCMDone{n: U32}

type EtaWrap is Data:
  EtaWrap{ni: U32, q: A.Quan, T: C.CTerm}

type EtaSt is Data:
  EtaCont{t: C.CTerm, T: C.CTerm, frs: U32, ws: List<&2, EtaWrap>}
  EtaDone{out: IR.SubOut}

type AnfBind is Data:
  AnfBind{k: List<&2, U32>, i: U32, v: C.CTerm}

type AnfSt is Data:
  AGo{u: C.CTerm, top: Bool, ty: Maybe<&2, C.CTerm>}
  ACtr{k: List<&2, U32>, xs: List<&2, C.CTerm>, ds: List<&2, IR.Dom>, acc: List<&2, C.CTerm>}
  ASpine{v: C.CTerm, lv_rev: List<&2, Bool>, cut_after: Bool, top_ty: Maybe<&2, C.CTerm>}
  ALetVs{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, vs: List<&2, C.CTerm>, body: C.CTerm, top: Bool, ty: Maybe<&2, C.CTerm>}
  ARet{t: C.CTerm}

type AnfOut is Data:
  AnfOut{tm: C.CTerm, frs: U32}

type AnfK2 is Data:
  AK2Ann{T: C.CTerm}
  AK2Ctr{k: List<&2, U32>, xr: List<&2, C.CTerm>, dr: List<&2, IR.Dom>, acc: List<&2, C.CTerm>}
  AK2AppF{x: C.CTerm, on: Bool, f_ty: Maybe<&2, C.CTerm>}
  AK2AppCut{x: C.CTerm}
  AK2AppBuild{g: C.CTerm}
  AK2Cut{ty: Maybe<&2, C.CTerm>}
  AK2LetOne{k: List<&2, U32>, i: U32, rem_ks: List<&2, List<&2, U32>>, rem_ids: List<&2, U32>, rem_vs: List<&2, C.CTerm>, body: C.CTerm, top: Bool, ty: Maybe<&2, C.CTerm>}

type AnfMach2 is Data:
  AM2Run{st: AnfSt, ks: List<&2, AnfK2>, binds_rev: List<&2, AnfBind>, frs: U32}
  AM2Done{t: C.CTerm, binds_rev: List<&2, AnfBind>, frs: U32}

type AnfGoOut is Data:
  AnfGoOut{t: C.CTerm, binds_rev: List<&2, AnfBind>, frs: U32}

type AnfVsOut is Data:
  AnfVsOut{vs: List<&2, C.CTerm>, binds_rev: List<&2, AnfBind>, frs: U32}

type Val is Data:
  Val{ws: List<&2, String>, lay: IR.Lay, stat: Bool}

type Bind is Data:
  Bind{val: Val, n: U32, ty: C.CTerm}

type Spare is Data:
  Spare{cls: U32, name: String}

type FrameAt is Data:
  FrameAt{is_neg: Bool, mag: U32}

type SegKind is Data:
  SKDef{}
  SKClo{}
  SKNative{}

type OptInfo is Data:
  OptInfo{
    flats: C.NameMap<Unit>,
    forkys: C.NameMap<Unit>,
    has_any_fork: Bool,
    any_open_hot: Bool,
    hot_adts: C.NameMap<Unit>
  }

type WorkQ is Data:
  WorkQ{
    wl_seen: C.NameMap<Unit>,
    wl_q: List<&2, List<&2, U32>>,
    spin_seen: C.NameMap<Unit>,
    spin_q: List<&2, List<&2, U32>>
  }

type Seg is Data:
  Seg{
    fid: String,
    def_k: List<&2, U32>,
    ret: IR.Lay,
    lines_rev: List<&2, String>,
    params: List<&2, String>,
    ks: List<&2, IR.WKind>,
    has_frame: Bool,
    frame_pop: U32,
    frame_at: List<&2, FrameAt>,
    refs_rev: List<&2, String>,
    tab: U32,
    spin: Bool,
    fork: Bool,
    kind: SegKind
  }

type Scope is Data:
  Scope{
    seg: Seg,
    fresh: C.NameMap<U32>,
    locals: C.NameMap<List<&2, U32>>,
    spares: List<&2, Spare>,
    uses: C.IntTrie<Bind>,
    use_keys: List<&2, U32>,
    rest: List<&2, C.CTerm>,
    def_k: List<&2, U32>
  }

type LocalOut is Data:
  LocalOut{name: String, sc: Scope}

type HoldOut is Data:
  HoldOut{names: List<&2, String>, sc: Scope}

type SpareTake is Data:
  SpareHit{name: String, rest: List<&2, Spare>}
  SpareMiss{rest: List<&2, Spare>}

type CEmit is Data:
  CEmit{
    bk: C.CBook,
    intrs: C.NameMap<IR.IntrC>,
    ig: IR.IdGen,
    fcache: C.NameMap<IR.FunInfo>,
    ncache: C.NameMap<IR.Lay>,
    segs_rev: List<&2, Seg>,
    clos_rev: List<&2, String>,
    img_rev: List<&2, String>,
    img_len: U32,
    lits: C.NameMap<U32>,
    seg_cnt: U32,
    frs: U32,
    has_arr: Bool,
    opt: OptInfo,
    wq: WorkQ
  }

type CeIdOut is Data:
  CeIdOut{id: String, ce: CEmit}

type CeNameOut is Data:
  CeNameOut{name: List<&2, U32>, ce: CEmit}

type CeLayOut is Data:
  CeLayOut{lay: IR.Lay, ce: CEmit}

type CeStatOut is Data:
  CeStatOut{at: U32, ce: CEmit}

type ValOut is Data:
  ValOut{v: Val, sc: Scope, ce: CEmit}

type StrOut is Data:
  StrOut{s: String, sc: Scope, ce: CEmit}

type ScValOut is Data:
  ScValOut{v: Val, sc: Scope}

type FieldsOut is Data:
  FieldsOut{vs: List<&2, Val>, sc: Scope, ce: CEmit}

type VTSt is Data:
  VTConv{v: Val, dst: IR.Lay}
  VTArms{dst: IR.Lay, sel: String, is_box: Bool, src_val: Val, arms: List<&2, IR.ArmLay>, idx: U32, out_ws: List<&2, String>, saved_spares: List<&2, Spare>}
  VTArmFlds{fs: List<&2, Val>, ls: List<&2, IR.Lay>, acc_ws: List<&2, String>}
  VTBoxArms{src_val: Val, tag: String, arms: List<&2, IR.ArmLay>, idx: U32, out_w: String, saved_spares: List<&2, Spare>}
  VTRet{v: Val}
  VTRetWs{ws: List<&2, String>}

type VTK is Data:
  VKArmFlds{fs: List<&2, Val>, ls: List<&2, IR.Lay>, acc_ws: List<&2, String>}
  VKSingleArm{dst: IR.Lay}
  VKMultiArm{dst: IR.Lay, sel: String, is_box: Bool, src_val: Val, rem_arms: List<&2, IR.ArmLay>, idx: U32, out_ws: List<&2, String>, saved_spares: List<&2, Spare>}
  VKBoxSingle{ck: List<&2, U32>}
  VKBoxMulti{ck: List<&2, U32>, src_val: Val, tag: String, rem_arms: List<&2, IR.ArmLay>, idx: U32, out_w: String, saved_spares: List<&2, Spare>}

type VTMach is Data:
  VMRun{st: VTSt, ks: List<&2, VTK>, sc: Scope, ce: CEmit}
  VMDone{v: Val, sc: Scope, ce: CEmit}

type MatArm is Data:
  MatArm{k: List<&2, U32>, h: C.CTerm}

type MatArmsOut is Data:
  MatArmsOut{arms: List<&2, MatArm>, end: C.CTerm}

type MatRow is Data:
  MatRow{arm: C.CTerm, bits: U32, val: U32, flds: U32}

type RepSelfOut is Data:
  RepSelfOut{arm: C.CTerm, flds: U32}

type PeelLamsOut is Data:
  PeelLamsOut{ids: List<&2, U32>, vs: List<&2, C.CTerm>, body: C.CTerm}

type RepSt is Data:
  RepTerm{t: C.CTerm}
  RepList{xs: List<&2, C.CTerm>, acc: List<&2, C.CTerm>}
  RepRet{t: C.CTerm}
  RepRetL{xs: List<&2, C.CTerm>}

type RepK is Data:
  RKAppF{x: C.CTerm}
  RKAppX{f: C.CTerm}
  RKCtr{k: List<&2, U32>}
  RKLam{k: List<&2, U32>, i: U32, q: A.Quan}
  RKMatH{k: List<&2, U32>, m: C.CTerm}
  RKMatM{k: List<&2, U32>, h: C.CTerm}
  RKAnn{T: C.CTerm}
  RKRwt{e: C.CTerm, p: C.CTerm}
  RKLetV{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, body: C.CTerm}
  RKLetB{ks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, C.CTerm>}
  RKList{rest: List<&2, C.CTerm>, acc: List<&2, C.CTerm>}

type RepMach is Data:
  RMRun{st: RepSt, ks: List<&2, RepK>}
  RMDone{t: C.CTerm}

type NatRowSt is Data:
  NRCont{m: C.CTerm, n: U32, acc: List<&2, MatRow>}
  NRDone{rows: List<&2, MatRow>}

type LitItem is Data:
  LIWalk{t: C.CTerm, bits: U32, val: U32, cov_key: Maybe<&2, List<&2, U32>>}
  LIPush{row: MatRow}

type ScCeOut is Data:
  ScCeOut{sc: Scope, ce: CEmit}

type LiveCap is Data:
  LiveCap{pid: U32, bind: Bind}

type SegOpenOut is Data:
  SegOpenOut{sc: Scope, res_val: Val}

type FreshCapsOut is Data:
  FreshCapsOut{vals: List<&2, Val>, params: List<&2, String>, ks: List<&2, IR.WKind>, sc: Scope}

type MatBranch is Data:
  MBWord{cond: String, arm: C.CTerm, is_word: Bool, bits: U32, val: U32, flds: U32, sw: String, lay: IR.Lay}
  MBArr{cond: String, arm: C.CTerm, is_leaf: Bool, sw: String, el: IR.Lay}
  MBCtr{cond: String, arm: C.CTerm, ck: List<&2, U32>, is_def: Bool, is_box: Bool, u: Val, sw: String}

type ForkItem is Data:
  ForkItem{k: List<&2, U32>, pid: U32, ty: C.CTerm, sp: Spine}

type EmSt is Data:
  EmBody{t: C.CTerm, mty: Maybe<&2, C.CTerm>, args: List<&2, Val>}
  EmExpr{t: C.CTerm, mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>}
  EmList{xs: List<&2, C.CTerm>, ats: List<&2, Maybe<&2, IR.Lay>>, tys: List<&2, Maybe<&2, C.CTerm>>, acc: List<&2, Val>, orig_rest: List<&2, C.CTerm>}
  EmMatLoop{mbs: List<&2, MatBranch>, idx: U32, multi: Bool, rem_args: List<&2, Val>, saved_uses: C.IntTrie<Bind>, saved_uk: List<&2, U32>, saved_spares: List<&2, Spare>}
  EmForkParArgs{fis: List<&2, ForkItem>, orig_vs: List<&2, C.CTerm>, body: C.CTerm, idx: U32, acc_args: List<&2, List<&2, String>>, j_name: List<&2, U32>, j_fid: String, seq_sc: Scope, all_fis: List<&2, ForkItem>}
  EmForkSeqLoop{fis: List<&2, ForkItem>, body: C.CTerm, idx: U32, is_fork: Bool, j_name: List<&2, U32>, j_fid: String, hold_caps: List<&2, LiveCap>, pos_map: C.IntTrie<U32>, depth: U32, orig_fis: List<&2, ForkItem>}
  EmRetVal{v: Val}
  EmRetVals{vs: List<&2, Val>}
  EmSegDone{}

type EmK is Data:
  EKList{xr: List<&2, C.CTerm>, ar: List<&2, Maybe<&2, IR.Lay>>, tr: List<&2, Maybe<&2, C.CTerm>>, acc: List<&2, Val>, orig_rest: List<&2, C.CTerm>}
  EKPut{}
  EKCloFinish{saved_sc: Scope, clo_str: String}
  EKRestoreSeg{saved_sc: Scope}
  EKLetExpr{pid: U32, pnm: List<&2, U32>, vty: C.CTerm, body: C.CTerm, mat: Maybe<&2, IR.Lay>, orig_rest: List<&2, C.CTerm>}
  EKLetBody{pid: U32, pnm: List<&2, U32>, vty: C.CTerm, body: C.CTerm}
  EKIntr{k: List<&2, U32>, ic: IR.IntrC, m: Spine, mty: Maybe<&2, C.CTerm>}
  EKForClo{rk: List<&2, U32>}
  EKCtrNat{n: U32}
  EKCtrArr{ck: List<&2, U32>, el: IR.Lay}
  EKCtrWord{wlay: IR.Lay}
  EKCtrAdt{ck: List<&2, U32>, pos: IR.Lay, lay: IR.Lay, is_box_pos: Bool}
  EKSpinCall{dk: List<&2, U32>, lays: List<&2, IR.Lay>}
  EKTailCall{ck_k: List<&2, U32>, ck_bang: Bool, lays: List<&2, IR.Lay>}
  EKMatArm{rem_mbs: List<&2, MatBranch>, idx: U32, multi: Bool, rem_args: List<&2, Val>, saved_uses: C.IntTrie<Bind>, saved_uk: List<&2, U32>, saved_spares: List<&2, Spare>}
  EKForkParOne{rem_fis: List<&2, ForkItem>, orig_vs: List<&2, C.CTerm>, body: C.CTerm, idx: U32, acc_args: List<&2, List<&2, String>>, j_name: List<&2, U32>, j_fid: String, seq_sc: Scope, all_fis: List<&2, ForkItem>, lays: List<&2, IR.Lay>}
  EKForkSeqOne{fi: ForkItem, rem_fis: List<&2, ForkItem>, body: C.CTerm, idx: U32, is_fork: Bool, j_name: List<&2, U32>, j_fid: String, hold_caps: List<&2, LiveCap>, pos_map: C.IntTrie<U32>, depth: U32, orig_fis: List<&2, ForkItem>, lays: List<&2, IR.Lay>}

type EmMach is Data:
  EMRun{st: EmSt, ks: List<&2, EmK>, sc: Scope, ce: CEmit}
  EMDone{ce: CEmit}

type WsOut is Data:
  WsOut{ws: List<&2, String>, sc: Scope, ce: CEmit}

type CloCapOut is Data:
  CloCapOut{caps: List<&2, LiveCap>, words: List<&2, String>, sc: Scope}

type CtrMbsOut is Data:
  CtrMbsOut{mbs: List<&2, MatBranch>, ce: CEmit}

type PosOut is Data:
  PosOut{ws: List<&2, String>, pos_map: C.IntTrie<U32>, depth: U32}

type Edge is Data:
  Edge{src: List<&2, U32>, dst: List<&2, U32>}

type GCloseOut is Data:
  GCloseOut{set: C.NameMap<Unit>, q: List<&2, List<&2, U32>>}

type CidEntry is Data:
  CidEntry{mac: String, ar: U32, hot: Bool, spine: U32}

type CidColOut is Data:
  CidColOut{es: List<&2, CidEntry>, ce: CEmit}

type SpliceSt is Data:
  SpCont{xs: List<&2, U32>, cur_rev: List<&2, U32>, chunks_rev: List<&2, String>}
  SpDone{out: String}

def is_c_id_byte(+b: U32) -> Bool:
  Bool.or(IR.is_ident_byte(b), Bool.or(U32.is_eq(b, 36), U32.is_ge(b, 128)))

def is_cid_arg_byte(+b: U32) -> Bool:
  is_dot = U32.is_eq(b, 46)
  is_sl = U32.is_eq(b, 47)
  is_tl = U32.is_eq(b, 126)
  is_hy = U32.is_eq(b, 45)
  Bool.or(IR.is_ident_byte(b), Bool.or(Bool.or(is_dot, is_sl), Bool.or(is_tl, is_hy)))

def lc_is_ws(+b: U32) -> Bool:
  Bool.or(U32.is_eq(b, 32), U32.is_eq(b, 9))

def lc_cr_next(is_lf: Bool, b2: U32, r2: List<&2, U32>, acc: List<&2, U32>) -> LineContSt:
  match is_lf:
    case True{}:
      LCScan{r2, acc}
    case False{}:
      LCScan{Con{b2, r2}, acc}

def lc_ws_step2(is_ws: Bool, is_lf: Bool, is_cr: Bool, b: U32, rest: List<&2, U32>, saved: List<&2, U32>, acc: List<&2, U32>) -> LineContSt:
  match is_ws is_lf is_cr:
    case True{} _ _:
      LCSkipWS{rest, Con{b, saved}, acc}
    case False{} True{} _:
      LCScan{rest, acc}
    case False{} False{} True{}:
      match rest:
        case Con{+b2, r2}:
          lc_cr_next(U32.is_eq(b2, 10), b2, r2, acc)
        case Nil{}:
          LCScan{Nil{}, acc}
    case False{} False{} False{}:
      LCScan{Con{b, rest}, C.rev_u32(saved, acc)}

def lc_bs_step(is_bs: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>) -> LineContSt:
  match is_bs:
    case True{}:
      LCSkipWS{rest, Con{92, Nil{}}, acc}
    case False{}:
      LCScan{rest, Con{b, acc}}

def lc_loop(fuel: Nat, st: LineContSt) -> List<&2, U32>:
  match fuel st:
    case _ LCDone{o}:
      o
    case 0n LCScan{_, acc}:
      C.rev_u32(acc, Nil{})
    case 0n LCSkipWS{_, _, acc}:
      C.rev_u32(acc, Nil{})
    case 1n+f LCScan{Nil{}, acc}:
      C.rev_u32(acc, Nil{})
    case 1n+f LCScan{Con{+b, rest}, acc}:
      lc_loop(f, lc_bs_step(U32.is_eq(b, 92), b, rest, acc))
    case 1n+f LCSkipWS{Nil{}, saved, acc}:
      C.rev_u32(C.rev_u32(saved, acc), Nil{})
    case 1n+f LCSkipWS{Con{+b, rest}, saved, acc}:
      lc_loop(f, lc_ws_step2(lc_is_ws(b), U32.is_eq(b, 10), U32.is_eq(b, 13), b, rest, saved, acc))

def strip_c_line_cont(src: List<&2, U32>) -> List<&2, U32>:
  lc_loop(2000000n, LCScan{src, Nil{}})

def pick_q2(h1: Bool, h2: Bool, q1: List<&2, U32>, q2: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match h1 h2:
    case True{} _:
      Some{q1}
    case False{} True{}:
      Some{q2}
    case False{} False{}:
      None{}

def is_rt_fid(+k: List<&2, U32>) -> Bool:
  Bool.or(C.u32_list_eq(k, C.str_to_bytes("Clo~apply")), C.u32_list_eq(k, C.str_to_bytes("IO~emit")))

def resolve_c_id_ns2(ns: List<&2, U32>, +bk: C.CBook, +k: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match ns:
    case Nil{}:
      +tlds2 = IR.bk_tlds(bk)
      +ctrs2 = IR.bk_ctrs(bk)
      pick_q2(Bool.or(is_rt_fid(k), Bool.or(C.nm_has(C.CCtrInfo, ctrs2, k), C.nm_has(C.CTLD, tlds2, k))), False{}, k, k)
    case _:
      +tlds2 = IR.bk_tlds(bk)
      +ctrs2 = IR.bk_ctrs(bk)
      +q1 = C.rev_u32_app(ns, Con{58, k})
      h1 = Bool.or(C.nm_has(C.CCtrInfo, ctrs2, q1), C.nm_has(C.CTLD, tlds2, q1))
      h2 = Bool.or(is_rt_fid(k), Bool.or(C.nm_has(C.CCtrInfo, ctrs2, k), C.nm_has(C.CTLD, tlds2, k)))
      pick_q2(h1, h2, q1, k)

def ar_step(is_rp: Bool, is_ok: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>) -> ArgReadSt:
  match is_rp is_ok:
    case True{} _:
      match acc:
        case Nil{}:
          ARDone{ArgReadNo{}}
        case _:
          ARDone{ArgReadOk{C.rev_u32(acc, Nil{}), rest}}
    case False{} True{}:
      ARCont{rest, Con{b, acc}}
    case False{} False{}:
      ARDone{ArgReadNo{}}

def ar_loop(fuel: Nat, st: ArgReadSt) -> ArgReadOut:
  match fuel st:
    case _ ARDone{o}:
      o
    case 0n _:
      ArgReadNo{}
    case 1n+f ARCont{Nil{}, _}:
      ArgReadNo{}
    case 1n+f ARCont{Con{+b, rest}, acc}:
      ar_loop(f, ar_step(U32.is_eq(b, 41), is_cid_arg_byte(b), b, rest, acc))

# Mode: 0=normal, 1=line comment, 2=block comment, 3=dquote, 4=squote

def cid_record_ctr(mc: Maybe<&2, C.CCtrInfo>, cids: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match mc:
    case Some{C.CCtrInfo{_, _, _, fam}}:
      Con{fam, cids}
    case None{}:
      cids

def cid_record_def2(runs: Bool, q: List<&2, U32>, fids: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match runs:
    case True{}:
      Con{q, fids}
    case False{}:
      fids

def cid_record_tld(mt: Maybe<&2, C.CTLD>, q: List<&2, U32>, fids: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match mt:
    case Some{tld}:
      cid_record_def2(IR.def_runs(tld), q, fids)
    case None{}:
      fids

def cid_apply_hit(is_cid: Bool, mq: Maybe<&2, List<&2, U32>>, bk: C.CBook, +raw_p: U32, raw_nm: List<&2, U32>, rest: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match is_cid mq:
    case True{} Some{+q}:
      +_tmp = IR.cid_mac(ig, q)
      id_s = IR.id_str(_tmp)
      ig2 = IR.id_gen(_tmp)
      cids2 = cid_record_ctr(C.nm_get(C.CCtrInfo, IR.bk_ctrs(bk), q), cids)
      CIdCont{CMNorm{False{}}, rest, C.rev_u32(C.str_to_bytes(id_s), out_rev), ig2, cids2, fids}
    case False{} Some{+q}:
      +_tmp = IR.seg_fid(ig, q)
      id_s = IR.id_str(_tmp)
      ig2 = IR.id_gen(_tmp)
      fids2 = cid_record_tld(C.nm_get(C.CTLD, IR.bk_tlds(bk), q), q, fids)
      CIdCont{CMNorm{False{}}, rest, C.rev_u32(C.str_to_bytes(id_s), out_rev), ig2, cids, fids2}
    case _ None{}:
      orig : List<&2, U32> = Con{raw_p, Con{73, Con{68, Con{40, C.rev_u32_app(raw_nm, Con{41, Nil{}})}}}}
      CIdCont{CMNorm{False{}}, rest, C.rev_u32(orig, out_rev), ig, cids, fids}

def cid_try_macro(ar: ArgReadOut, is_cid: Bool, bk: C.CBook, ns: List<&2, U32>, b0: U32, fallback_rest: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match ar:
    case ArgReadOk{+nm, rest2}:
      +bk2 = bk
      cid_apply_hit(is_cid, resolve_c_id_ns2(ns, bk2, nm), bk2, b0, nm, rest2, out_rev, ig, cids, fids)
    case ArgReadNo{}:
      CIdCont{CMNorm{True{}}, fallback_rest, Con{b0, out_rev}, ig, cids, fids}

def cid_norm_lp(ok: Bool, is_cid: Bool, b0: U32, b1: U32, b2: U32, b3: U32, r3: List<&2, U32>, bk: C.CBook, ns: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match ok:
    case True{}:
      +r3b = r3
      cid_try_macro(ar_loop(512n, ARCont{r3b, Nil{}}), is_cid, bk, ns, b0, Con{b1, Con{b2, Con{b3, r3b}}}, out_rev, ig, cids, fids)
    case False{}:
      CIdCont{CMNorm{True{}}, Con{b1, Con{b2, Con{b3, r3}}}, Con{b0, out_rev}, ig, cids, fids}

def cid_norm_macro(is_cf: Bool, is_cid: Bool, prev_id: Bool, +b0: U32, rest: List<&2, U32>, bk: C.CBook, ns: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match is_cf prev_id rest:
    case True{} False{} Con{+b1, Con{+b2, Con{+b3, r3}}}:
      is_id_lp = Bool.and(U32.is_eq(b1, 73), Bool.and(U32.is_eq(b2, 68), U32.is_eq(b3, 40)))
      cid_norm_lp(is_id_lp, is_cid, b0, b1, b2, b3, r3, bk, ns, out_rev, ig, cids, fids)
    case _ _ _:
      CIdCont{CMNorm{is_c_id_byte(b0)}, rest, Con{b0, out_rev}, ig, cids, fids}

def cid_norm_slash(is_sl: Bool, is_st: Bool, b1: U32, r1: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match is_sl is_st:
    case True{} _:
      CIdCont{CMLine{}, r1, Con{47, Con{47, out_rev}}, ig, cids, fids}
    case False{} True{}:
      CIdCont{CMBlk{}, r1, Con{42, Con{47, out_rev}}, ig, cids, fids}
    case False{} False{}:
      CIdCont{CMNorm{False{}}, Con{b1, r1}, Con{47, out_rev}, ig, cids, fids}

def cid_norm_char(is_sl: Bool, is_dq: Bool, is_sq: Bool, prev_id: Bool, +b0: U32, rest: List<&2, U32>, bk: C.CBook, ns: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match is_sl is_dq is_sq:
    case True{} _ _:
      match rest:
        case Con{+b1, r1}:
          cid_norm_slash(U32.is_eq(b1, 47), U32.is_eq(b1, 42), b1, r1, out_rev, ig, cids, fids)
        case Nil{}:
          CIdCont{CMNorm{False{}}, Nil{}, Con{47, out_rev}, ig, cids, fids}
    case False{} True{} _:
      CIdCont{CMDStr{False{}}, rest, Con{34, out_rev}, ig, cids, fids}
    case False{} False{} True{}:
      CIdCont{CMSStr{False{}}, rest, Con{39, out_rev}, ig, cids, fids}
    case False{} False{} False{}:
      +is_c = U32.is_eq(b0, 67)
      is_f = U32.is_eq(b0, 70)
      cid_norm_macro(Bool.or(is_c, is_f), is_c, prev_id, b0, rest, bk, ns, out_rev, ig, cids, fids)

def cid_blk_sl(is_sl: Bool, b1: U32, r1: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match is_sl:
    case True{}:
      CIdCont{CMNorm{False{}}, r1, Con{47, Con{42, out_rev}}, ig, cids, fids}
    case False{}:
      CIdCont{CMBlk{}, Con{b1, r1}, Con{42, out_rev}, ig, cids, fids}

def cid_blk_end(is_st: Bool, b0: U32, rest: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match is_st rest:
    case True{} Con{+b1, r1}:
      cid_blk_sl(U32.is_eq(b1, 47), b1, r1, out_rev, ig, cids, fids)
    case _ _:
      CIdCont{CMBlk{}, rest, Con{b0, out_rev}, ig, cids, fids}

def cid_line_step(is_nl: Bool, b0: U32, rest: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match is_nl:
    case True{}:
      CIdCont{CMNorm{False{}}, rest, Con{b0, out_rev}, ig, cids, fids}
    case False{}:
      CIdCont{CMLine{}, rest, Con{b0, out_rev}, ig, cids, fids}

def cid_str_step(is_dq_mode: Bool, esc: Bool, is_q: Bool, is_bs: Bool, b0: U32, rest: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match is_dq_mode esc is_q is_bs:
    case True{} True{} _ _:
      CIdCont{CMDStr{False{}}, rest, Con{b0, out_rev}, ig, cids, fids}
    case False{} True{} _ _:
      CIdCont{CMSStr{False{}}, rest, Con{b0, out_rev}, ig, cids, fids}
    case _ False{} True{} _:
      CIdCont{CMNorm{False{}}, rest, Con{b0, out_rev}, ig, cids, fids}
    case True{} False{} False{} True{}:
      CIdCont{CMDStr{True{}}, rest, Con{b0, out_rev}, ig, cids, fids}
    case False{} False{} False{} True{}:
      CIdCont{CMSStr{True{}}, rest, Con{b0, out_rev}, ig, cids, fids}
    case True{} False{} False{} False{}:
      CIdCont{CMDStr{False{}}, rest, Con{b0, out_rev}, ig, cids, fids}
    case False{} False{} False{} False{}:
      CIdCont{CMSStr{False{}}, rest, Con{b0, out_rev}, ig, cids, fids}

def cid_step(mode: CIdMode, xs: List<&2, U32>, bk: C.CBook, ns: List<&2, U32>, out_rev: List<&2, U32>, ig: IR.IdGen, cids: List<&2, List<&2, U32>>, fids: List<&2, List<&2, U32>>) -> CIdSt:
  match mode xs:
    case _ Nil{}:
      CIdDone{C.rev_u32(out_rev, Nil{}), ig, cids, fids}
    case CMNorm{prev_id} Con{+b0, rest}:
      cid_norm_char(U32.is_eq(b0, 47), U32.is_eq(b0, 34), U32.is_eq(b0, 39), prev_id, b0, rest, bk, ns, out_rev, ig, cids, fids)
    case CMLine{} Con{+b0, rest}:
      cid_line_step(Bool.or(U32.is_eq(b0, 10), U32.is_eq(b0, 13)), b0, rest, out_rev, ig, cids, fids)
    case CMBlk{} Con{+b0, rest}:
      cid_blk_end(U32.is_eq(b0, 42), b0, rest, out_rev, ig, cids, fids)
    case CMDStr{esc} Con{+b0, rest}:
      cid_str_step(True{}, esc, U32.is_eq(b0, 34), U32.is_eq(b0, 92), b0, rest, out_rev, ig, cids, fids)
    case CMSStr{esc} Con{+b0, rest}:
      cid_str_step(False{}, esc, U32.is_eq(b0, 39), U32.is_eq(b0, 92), b0, rest, out_rev, ig, cids, fids)

def cid_out_src(o: CIdOut) -> List<&2, U32>:
  match o:
    case CIdOut{s, _, _, _}:
      s

def cid_out_ig(o: CIdOut) -> IR.IdGen:
  match o:
    case CIdOut{_, g, _, _}:
      g

def cid_out_cids(o: CIdOut) -> List<&2, List<&2, U32>>:
  match o:
    case CIdOut{_, _, c, _}:
      c

def cid_out_fids(o: CIdOut) -> List<&2, List<&2, U32>>:
  match o:
    case CIdOut{_, _, _, f}:
      f

def cid_loop(fuel: Nat, +bk: C.CBook, +ns: List<&2, U32>, st: CIdSt) -> CIdOut:
  match fuel st:
    case _ CIdDone{o, ig, cs, fs}:
      CIdOut{o, ig, cs, fs}
    case 0n CIdCont{_, _, out_rev, ig, cs, fs}:
      CIdOut{C.rev_u32(out_rev, Nil{}), ig, cs, fs}
    case 1n+f CIdCont{mode, xs, out_rev, ig, cs, fs}:
      cid_loop(f, bk, ns, cid_step(mode, xs, bk, ns, out_rev, ig, cs, fs))

def process_c_src(bk: C.CBook, ns: List<&2, U32>, raw_src: List<&2, U32>, ig: IR.IdGen) -> CIdOut:
  clean = strip_c_line_cont(raw_src)
  cid_loop(2000000n, bk, ns, CIdCont{CMNorm{False{}}, clean, Nil{}, ig, Nil{}, Nil{}})

# ---- String / List Helpers for Codegen ----

def rev_bools(xs: List<&2, Bool>, acc: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_bools(rest, Con{x, acc})

def app_strs(xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:
  C.rev_strs(C.rev_strs(xs, Nil{}), ys)

def len_strs_go(xs: List<&2, String>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_strs_go(rest, U32.add(acc, 1))

def len_strs(xs: List<&2, String>) -> U32:
  len_strs_go(xs, 0)

def join_strs_go(xs: List<&2, String>, +sep: String, first: Bool, acc: List<&2, String>) -> String:
  match xs first:
    case Nil{} _:
      C.flatten_rev_chunks(acc, SNil{})
    case Con{s, rest} True{}:
      join_strs_go(rest, sep, False{}, Con{s, acc})
    case Con{s, rest} False{}:
      join_strs_go(rest, sep, False{}, Con{s, Con{sep, acc}})

def join_strs(xs: List<&2, String>, sep: String) -> String:
  join_strs_go(xs, sep, True{}, Nil{})

def indent_str_go(fuel: Nat, acc: List<&2, String>) -> String:
  match fuel:
    case 0n:
      C.flatten_rev_chunks(acc, SNil{})
    case 1n+f:
      indent_str_go(f, Con{"  ", acc})

def indent_str(tab: U32) -> String:
  indent_str_go(U32.to_nat(tab), Nil{})

def str_at_go(fuel: Nat, xs: List<&2, String>) -> String:
  match fuel xs:
    case _ Nil{}:
      "0"
    case 0n Con{s, _}:
      s
    case 1n+f Con{_, rest}:
      str_at_go(f, rest)

def str_at(xs: List<&2, String>, idx: U32) -> String:
  str_at_go(U32.to_nat(idx), xs)

def take_strs_go(fuel: Nat, xs: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match fuel xs:
    case 0n _:
      C.rev_strs(acc, Nil{})
    case _ Nil{}:
      C.rev_strs(acc, Nil{})
    case 1n+f Con{x, rest}:
      take_strs_go(f, rest, Con{x, acc})

def drop_strs_go(fuel: Nat, xs: List<&2, String>) -> List<&2, String>:
  match fuel xs:
    case 0n _:
      xs
    case _ Nil{}:
      Nil{}
    case 1n+f Con{_, rest}:
      drop_strs_go(f, rest)

def slice_strs(xs: List<&2, String>, start: U32, len: U32) -> List<&2, String>:
  take_strs_go(U32.to_nat(len), drop_strs_go(U32.to_nat(start), xs), Nil{})

def repeat_str_go(fuel: Nat, +s: String, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      acc
    case 1n+f:
      repeat_str_go(f, s, Con{s, acc})

def repeat_str(n: U32, s: String) -> List<&2, String>:
  repeat_str_go(U32.to_nat(n), s, Nil{})

def tpl_subst_dig_step(is_dig: Bool, +b1: U32, r2: List<&2, U32>, xs: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match is_dig:
    case True{}:
      Con{str_at(xs, U32.sub(b1, 48)), acc}
    case False{}:
      Con{C.bytes_to_str(Con{b1, Nil{}}), Con{"$", acc}}

def tpl_step_dol(is_dol: Bool, b0: U32, rest: List<&2, U32>, xs: List<&2, String>, acc: List<&2, String>) -> TplSt:
  match is_dol rest:
    case True{} Con{+b1, +r2}:
      is_dig = Bool.and(U32.is_ge(b1, 48), U32.is_le(b1, 57))
      TplCont{r2, tpl_subst_dig_step(is_dig, b1, r2, xs, acc)}
    case True{} Nil{}:
      TplDone{C.flatten_rev_chunks(Con{"$", acc}, SNil{})}
    case False{} _:
      TplCont{rest, Con{C.bytes_to_str(Con{b0, Nil{}}), acc}}

def tpl_loop(fuel: Nat, +xs: List<&2, String>, st: TplSt) -> String:
  match fuel st:
    case _ TplDone{s}:
      s
    case 0n TplCont{_, acc}:
      C.flatten_rev_chunks(acc, SNil{})
    case 1n+f TplCont{Nil{}, acc}:
      C.flatten_rev_chunks(acc, SNil{})
    case 1n+f TplCont{Con{+b0, rest}, acc}:
      tpl_loop(f, xs, tpl_step_dol(U32.is_eq(b0, 36), b0, rest, xs, acc))

def tpl_subst(t: String, xs: List<&2, String>) -> String:
  tpl_loop(10000n, xs, TplCont{C.str_to_bytes(t), Nil{}})

# ---- Spine & Variable Use Analysis ----

def sp_h(s: Spine) -> C.CTerm:
  match s:
    case Spine{h, _, _, _, _, _, _, _}:
      h

def sp_t(s: Spine) -> C.CTerm:
  match s:
    case Spine{_, t, _, _, _, _, _, _}:
      t

def sp_all(s: Spine) -> List<&2, C.CTerm>:
  match s:
    case Spine{_, _, a, _, _, _, _, _}:
      a

def sp_args(s: Spine) -> List<&2, C.CTerm>:
  match s:
    case Spine{_, _, _, a, _, _, _, _}:
      a

def sp_k(s: Spine) -> Maybe<&2, List<&2, U32>>:
  match s:
    case Spine{_, _, _, _, _, k, _, _}:
      k

def sp_xs(s: Spine) -> List<&2, C.CTerm>:
  match s:
    case Spine{_, _, _, _, _, _, xs, _}:
      xs

def sp_bang(s: Spine) -> Bool:
  match s:
    case Spine{_, _, _, _, _, _, _, b}:
      b

def sp_live(s: Spine) -> List<&2, Bool>:
  match s:
    case Spine{_, _, _, _, lv, _, _, _}:
      lv

def fi_n(f: IR.FunInfo) -> U32:
  match f:
    case IR.FunInfo{n, _, _, _, _}:
      n

def fi_live(f: IR.FunInfo) -> List<&2, IR.Dom>:
  match f:
    case IR.FunInfo{_, _, lv, _, _}:
      lv

def fi_lays(f: IR.FunInfo) -> List<&2, IR.Lay>:
  match f:
    case IR.FunInfo{_, _, _, ls, _}:
      ls

def fi_ret(f: IR.FunInfo) -> IR.Lay:
  match f:
    case IR.FunInfo{_, _, _, _, r}:
      r

def np_base(p: IR.NatPeel) -> Maybe<&2, C.CTerm>:
  match p:
    case IR.NatPeel{b, _}:
      b

def np_n(p: IR.NatPeel) -> U32:
  match p:
    case IR.NatPeel{_, n}:
      n

def peel_tm(p: IR.PeelOut) -> C.CTerm:
  match p:
    case IR.PeelOut{t, _}:
      t

def peel_ty(p: IR.PeelOut) -> Maybe<&2, C.CTerm>:
  match p:
    case IR.PeelOut{_, y}:
      y

def rev_appcells(xs: List<&2, AppCell>, acc: List<&2, AppCell>) -> List<&2, AppCell>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_appcells(rest, Con{x, acc})

def peel_sp_loop(fuel: Nat, cur: C.CTerm, h: C.CTerm, apps: List<&2, AppCell>) -> PeelSpOut:
  match fuel cur:
    case 0n _:
      PeelSpOut{h, cur, apps}
    case 1n+f C.CAnn{x, _}:
      peel_sp_loop(f, x, h, apps)
    case 1n+f C.CVar{_, _, _, Some{rv}}:
      peel_sp_loop(f, rv, h, apps)
    case 1n+f C.CApp{+fn, +arg}:
      peel_sp_loop(f, fn, fn, Con{AppCell{fn, arg}, apps})
    case 1n+f other:
      PeelSpOut{h, other, apps}

def appcells_args(xs: List<&2, AppCell>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match xs:
    case Nil{}:
      C.rev_cterms(acc, Nil{})
    case Con{AppCell{_, x}, rest}:
      appcells_args(rest, Con{x, acc})

def zip_live_go(apps: List<&2, AppCell>, ds: List<&2, IR.Dom>, acc: List<&2, Bool>) -> List<&2, Bool>:
  match apps ds:
    case Nil{} _:
      rev_bools(acc, Nil{})
    case Con{_, ar} Nil{}:
      zip_live_go(ar, Nil{}, Con{True{}, acc})
    case Con{_, ar} Con{IR.Dom{q, _, _, _}, dr}:
      zip_live_go(ar, dr, Con{IR.dom_live_q(q), acc})

def filter_live_terms(xs: List<&2, C.CTerm>, lv: List<&2, Bool>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match xs lv:
    case Con{x, xr} Con{True{}, lr}:
      filter_live_terms(xr, lr, Con{x, acc})
    case Con{_, xr} Con{False{}, lr}:
      filter_live_terms(xr, lr, acc)
    case _ _:
      C.rev_cterms(acc, Nil{})

def last_live_cell(apps: List<&2, AppCell>, lv: List<&2, Bool>, best: Maybe<&2, AppCell>) -> Maybe<&2, AppCell>:
  match apps lv:
    case Con{ac, ar} Con{True{}, lr}:
      last_live_cell(ar, lr, Some{ac})
    case Con{_, ar} Con{False{}, lr}:
      last_live_cell(ar, lr, best)
    case _ _:
      best

def sp_head_ty_tld(mt: Maybe<&2, C.CTLD>, h: C.CTerm) -> Maybe<&2, C.CTerm>:
  match mt:
    case Some{C.CDefDecl{_, _, dT, _, _, _, _, _, _}}:
      Some{dT}
    case _:
      IR.ty_ann(h)

def sp_head_ty2(bk: C.CBook, c: C.CTerm, h: C.CTerm) -> Maybe<&2, C.CTerm>:
  match c:
    case C.CRef{rk, _}:
      sp_head_ty_tld(C.nm_get(C.CTLD, IR.bk_tlds(bk), rk), h)
    case _:
      IR.ty_ann(h)

def sp_doms_of(bk: C.CBook, mT: Maybe<&2, C.CTerm>, apps: List<&2, AppCell>) -> List<&2, IR.Dom>:
  match mT apps:
    case None{} _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case Some{T} _:
      IR.tele_doms(IR.tele_unbind(bk, T, 900000))

def sp_def_runs_if(runs: Bool, rk: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match runs:
    case True{}:
      Some{rk}
    case False{}:
      None{}

def sp_def_check(mt: Maybe<&2, C.CTLD>, mi: Maybe<&2, IR.IntrC>, rk: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match mt mi:
    case _ Some{_}:
      None{}
    case Some{tld} None{}:
      sp_def_runs_if(IR.def_runs(tld), rk)
    case None{} None{}:
      None{}

def fun_lays_len(f: IR.FunInfo) -> U32:
  match f:
    case IR.FunInfo{_, _, _, lays, _}:
      IR.len_lays(lays)

def sp_fun_cached_got(mf: Maybe<&2, IR.FunInfo>, bk: C.CBook, k: List<&2, U32>) -> IR.FunInfo:
  match mf:
    case Some{fi}:
      fi
    case None{}:
      IR.fun_of(bk, k)

def get_fun_info(bk: C.CBook, fcache: C.NameMap<IR.FunInfo>, +k: List<&2, U32>) -> IR.FunInfo:
  sp_fun_cached_got(C.nm_get(IR.FunInfo, fcache, k), bk, k)

def sp_is_ref(c: C.CTerm) -> Bool:
  match c:
    case C.CRef{_, _}:
      True{}
    case _:
      False{}

def sp_ref_bang(c: C.CTerm) -> Bool:
  match c:
    case C.CRef{_, b}:
      b
    case _:
      False{}

def sp_make_clo(h: C.CTerm, c: C.CTerm, all: List<&2, C.CTerm>, +args: List<&2, C.CTerm>, live: List<&2, Bool>, ml: Maybe<&2, AppCell>) -> Spine:
  match ml:
    case Some{AppCell{af, ax}}:
      Spine{h, c, all, args, live, Some{C.str_to_bytes("Clo~apply")}, Con{af, Con{ax, Nil{}}}, False{}}
    case None{}:
      Spine{h, c, all, args, live, None{}, args, False{}}

def sp_decide2(mdef: Maybe<&2, List<&2, U32>>, eq_n: Bool, gt_n: Bool, not_ref: Bool, h: C.CTerm, +c: C.CTerm, all: List<&2, C.CTerm>, +args: List<&2, C.CTerm>, +live: List<&2, Bool>, apps: List<&2, AppCell>) -> Spine:
  match mdef eq_n gt_n not_ref:
    case Some{dk} True{} _ _:
      Spine{h, c, all, args, live, Some{dk}, args, sp_ref_bang(c)}
    case Some{_} False{} True{} _:
      sp_make_clo(h, c, all, args, live, last_live_cell(apps, live, None{}))
    case None{} _ True{} True{}:
      sp_make_clo(h, c, all, args, live, last_live_cell(apps, live, None{}))
    case _ _ _ _:
      Spine{h, c, all, args, live, None{}, args, False{}}

def sp_mdef_of(bk: C.CBook, intrs: C.NameMap<IR.IntrC>, c: C.CTerm) -> Maybe<&2, List<&2, U32>>:
  match c:
    case C.CRef{+rk, _}:
      +bk2 = bk
      sp_def_check(C.nm_get(C.CTLD, IR.bk_tlds(bk2), rk), IR.intr_of(bk2, intrs, rk), rk)
    case _:
      None{}

def sp_need_of(bk: C.CBook, fcache: C.NameMap<IR.FunInfo>, mdef: Maybe<&2, List<&2, U32>>) -> U32:
  match mdef:
    case Some{dk}:
      fun_lays_len(get_fun_info(bk, fcache, dk))
    case None{}:
      0

def peel_sp_h(o: PeelSpOut) -> C.CTerm:
  match o:
    case PeelSpOut{h, _, _}:
      h

def peel_sp_c(o: PeelSpOut) -> C.CTerm:
  match o:
    case PeelSpOut{_, c, _}:
      c

def peel_sp_apps(o: PeelSpOut) -> List<&2, AppCell>:
  match o:
    case PeelSpOut{_, _, a}:
      a

def term_spine(+bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, +tm: C.CTerm) -> Spine:
  +po = peel_sp_loop(256n, tm, tm, Nil{})
  +h = peel_sp_h(po)
  +c = peel_sp_c(po)
  +apps = peel_sp_apps(po)
  mT = sp_head_ty2(bk, c, h)
  ds = sp_doms_of(bk, mT, apps)
  +live = zip_live_go(apps, ds, Nil{})
  +all = appcells_args(apps, Nil{})
  +args = filter_live_terms(all, live, Nil{})
  +mdef = sp_mdef_of(bk, intrs, c)
  +need = sp_need_of(bk, fcache, mdef)
  +al = C.len_cterms(args)
  sp_decide2(mdef, U32.is_eq(al, need), U32.is_gt(al, need), Bool.not(sp_is_ref(c)), h, c, all, args, live, apps)

# ---- Exact Variable Use Counter (CEK, max across CMat arms) ----

def trie_u32_get(m: C.IntTrie<U32>, i: U32) -> U32:
  IR.get_u32_0(C.it_get(U32, m, i))

def use_zero_ids(ids: List<&2, U32>, m: C.IntTrie<U32>) -> C.IntTrie<U32>:
  match ids:
    case Nil{}:
      m
    case Con{i, rest}:
      use_zero_ids(rest, C.it_set(U32, m, i, 0))

# Count uses of a SPECIFIC variable id `target` in term `t` (exact, fast, zero trie merging!)

def id_in_go(xs: List<&2, U32>, found: Bool, +target: U32) -> Bool:
  match xs found:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{x, rest} False{}:
      id_in_go(rest, U32.is_eq(x, target), target)

def id_in_list(xs: List<&2, U32>, target: U32) -> Bool:
  id_in_go(xs, False{}, target)

def uc_var_hit(eq: Bool, ks: List<&2, UCK>) -> UCMach:
  match eq:
    case True{}:
      UCMRun{UCRet{1}, ks}
    case False{}:
      UCMRun{UCRet{0}, ks}

def uc_lam_hit(eq: Bool, body: C.CTerm, ks: List<&2, UCK>) -> UCMach:
  match eq:
    case True{}:
      UCMRun{UCRet{0}, ks}
    case False{}:
      UCMRun{UCTerm{body}, ks}

def uc_ctr_const(is_c: Bool, bk: C.CBook, k: List<&2, U32>, xs: List<&2, C.CTerm>, ks: List<&2, UCK>) -> UCMach:
  match is_c:
    case True{}:
      UCMRun{UCRet{0}, ks}
    case False{}:
      UCMRun{UCList{IR.ctr_flds(bk, k, xs), 0}, ks}

def uc_let_step(in_ids: Bool, vs: List<&2, C.CTerm>, body: C.CTerm, ks: List<&2, UCK>) -> UCMach:
  match in_ids:
    case True{}:
      UCMRun{UCList{vs, 0}, ks}
    case False{}:
      UCMRun{UCList{Con{body, vs}, 0}, ks}

def uc_step2(+bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, +target: U32, st: UCSt, ks: List<&2, UCK>) -> UCMach:
  match st:
    case UCTerm{t}:
      match t:
        case C.CAnn{x, _}:
          UCMRun{UCTerm{x}, ks}
        case C.CRwt{_, _, f}:
          UCMRun{UCTerm{f}, ks}
        case C.CVar{_, i, False{}, None{}}:
          uc_var_hit(U32.is_eq(i, target), ks)
        case C.CVar{_, _, _, Some{rv}}:
          UCMRun{UCTerm{rv}, ks}
        case C.CLam{_, i, _, body}:
          uc_lam_hit(U32.is_eq(i, target), body, ks)
        case C.CApp{f, x}:
          +sp = term_spine(bk, intrs, fcache, C.CApp{f, x})
          UCMRun{UCList{Con{sp_h(sp), sp_args(sp)}, 0}, ks}
        case C.CCtr{+k, +xs}:
          uc_ctr_const(IR.term_const(C.CCtr{k, xs}), bk, k, xs, ks)
        case C.CMat{_, h, m}:
          UCMRun{UCTerm{h}, Con{UKMatH{m}, ks}}
        case C.CLet{_, ids, _, vs, body}:
          uc_let_step(id_in_list(ids, target), vs, body, ks)
        case _:
          UCMRun{UCRet{0}, ks}
    case UCList{xs, acc}:
      match xs:
        case Nil{}:
          UCMRun{UCRet{acc}, ks}
        case Con{x, rest}:
          UCMRun{UCTerm{x}, Con{UKList{rest, acc}, ks}}
    case UCRet{n}:
      match ks:
        case Nil{}:
          UCMDone{n}
        case Con{k, kr}:
          match k:
            case UKList{rest, acc}:
              UCMRun{UCList{rest, U32.add(acc, n)}, kr}
            case UKMatH{m}:
              UCMRun{UCTerm{m}, Con{UKMatM{n}, kr}}
            case UKMatM{nh}:
              UCMRun{UCRet{IR.u32_max(nh, n)}, kr}
            case UKLetBody{_, _}:
              UCMRun{UCRet{n}, kr}

def uc_loop(fuel: Nat, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +target: U32, mach: UCMach) -> U32:
  match fuel mach:
    case _ UCMDone{n}:
      n
    case 0n _:
      0
    case 1n+f UCMRun{st, ks}:
      uc_loop(f, bk, intrs, fcache, target, uc_step2(bk, intrs, fcache, target, st, ks))

def term_use_of(bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, t: C.CTerm, target: U32) -> U32:
  uc_loop(500000n, bk, intrs, fcache, target, UCMRun{UCTerm{t}, Nil{}})

def rest_use_go(rest: List<&2, C.CTerm>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +target: U32, acc: U32) -> U32:
  match rest:
    case Nil{}:
      acc
    case Con{r, more}:
      rest_use_go(more, bk, intrs, fcache, target, U32.add(acc, term_use_of(bk, intrs, fcache, r, target)))

def rest_use(bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, rest: List<&2, C.CTerm>, target: U32) -> U32:
  rest_use_go(rest, bk, intrs, fcache, target, 0)

# ---- Eta Expansion & ANF ----

def eta_rewrap(ws: List<&2, EtaWrap>, body: C.CTerm) -> C.CTerm:
  match ws:
    case Nil{}:
      body
    case Con{EtaWrap{ni, q, T}, rest}:
      eta_rewrap(rest, C.CAnn{C.CLam{C.str_to_bytes("x"), ni, q, body}, T})

def eta_one_step(w: C.CTerm, t: C.CTerm, T: C.CTerm, +frs: U32, ws: List<&2, EtaWrap>) -> EtaSt:
  match w:
    case C.CAll{q, _, ai, _, tyB}:
      +ni = frs
      +y : C.CTerm = C.CVar{C.str_to_bytes("x"), ni, False{}, None{}}
      +_tmp = IR.term_subst_one(tyB, ai, y, U32.add(ni, 1))
      EtaCont{C.CApp{t, y}, IR.sub_tm(_tmp), IR.sub_frs(_tmp), Con{EtaWrap{ni, q, T}, ws}}
    case _:
      EtaDone{IR.SubOut{eta_rewrap(ws, t), frs}}

def eta_loop(fuel: Nat, +bk: C.CBook, st: EtaSt) -> IR.SubOut:
  match fuel st:
    case _ EtaDone{o}:
      o
    case 0n EtaCont{t, _, frs, ws}:
      IR.SubOut{eta_rewrap(ws, t), frs}
    case 1n+f EtaCont{t, +T, frs, ws}:
      +_tmp = IR.term_wnf(bk, T, False{}, frs)
      eta_loop(f, bk, eta_one_step(IR.sub_tm(_tmp), t, T, IR.sub_frs(_tmp), ws))

def term_eta_go(fuel: Nat, bk: C.CBook, t: C.CTerm, T: C.CTerm, frs: U32) -> IR.SubOut:
  eta_loop(fuel, bk, EtaCont{t, T, frs, Nil{}})

def call_eta_chk(is_lt: Bool, +bk: C.CBook, t: C.CTerm, dT: C.CTerm, all: List<&2, C.CTerm>, +dn: U32, +all_len: U32, frs: U32) -> Maybe<&2, IR.SubOut>:
  match is_lt:
    case False{}:
      None{}
    case True{}:
      +_tmp = IR.tele_fill(bk, dT, all, frs)
      rem_T = IR.sub_tm(_tmp)
      frs1 = IR.sub_frs(_tmp)
      need_n = IR.pick_u32(U32.is_gt(dn, all_len), U32.sub(dn, all_len), 0)
      Some{term_eta_go(U32.to_nat(need_n), bk, t, rem_T, frs1)}

def call_eta_tld(mt: Maybe<&2, C.CTLD>, +bk: C.CBook, fcache: C.NameMap<IR.FunInfo>, t: C.CTerm, rk: List<&2, U32>, +all: List<&2, C.CTerm>, args_len: U32, frs: U32) -> Maybe<&2, IR.SubOut>:
  match mt:
    case Some{C.CDefDecl{_, _, dT, _, _, _, _, _, _}}:
      +_fi = get_fun_info(bk, fcache, rk)
      call_eta_chk(U32.is_lt(args_len, IR.len_doms(fi_live(_fi))), bk, t, dT, all, fi_n(_fi), C.len_cterms(all), frs)
    case _:
      None{}

def call_eta(+bk: C.CBook, fcache: C.NameMap<IR.FunInfo>, sp: Spine, t: C.CTerm, frs: U32) -> Maybe<&2, IR.SubOut>:
  match sp:
    case Spine{_, C.CRef{+rk, _}, all, args, _, _, _, _}:
      call_eta_tld(C.nm_get(C.CTLD, IR.bk_tlds(bk), rk), bk, fcache, t, rk, all, C.len_cterms(args), frs)
    case _:
      None{}

# ANF transformation

def wrap_anf_binds(bs_rev: List<&2, AnfBind>, body: C.CTerm) -> C.CTerm:
  match bs_rev:
    case Nil{}:
      body
    case Con{AnfBind{k, i, v}, rest}:
      wrap_anf_binds(rest, C.CLet{Con{k, Nil{}}, Con{i, Nil{}}, Con{A.QLone{}, Nil{}}, Con{v, Nil{}}, body})

def anf_is_call_m(mk: Maybe<&2, List<&2, U32>>) -> Bool:
  match mk:
    case Some{_}:
      True{}
    case None{}:
      False{}

def anf_is_call(sp: Spine) -> Bool:
  anf_is_call_m(sp_k(sp))

def sp_is_flat_call_m(mk: Maybe<&2, List<&2, U32>>, bang: Bool, flats: C.NameMap<Unit>) -> Bool:
  match mk bang:
    case Some{dk} False{}:
      C.nm_has(Unit, flats, dk)
    case _ _:
      False{}

def sp_is_flat_call(+sp: Spine, flats: C.NameMap<Unit>) -> Bool:
  sp_is_flat_call_m(sp_k(sp), sp_bang(sp), flats)

def anf_should_cut_m(mk: Maybe<&2, List<&2, U32>>, bang: Bool, flats: C.NameMap<Unit>) -> Bool:
  match mk bang:
    case Some{_} True{}:
      True{}
    case Some{dk} False{}:
      Bool.not(C.nm_has(Unit, flats, dk))
    case None{} _:
      False{}

def anf_should_cut(+sp: Spine, flats: C.NameMap<Unit>) -> Bool:
  anf_should_cut_m(sp_k(sp), sp_bang(sp), flats)

def anf_ctr_ds(bk: C.CBook, mc: Maybe<&2, C.CCtrInfo>) -> List<&2, IR.Dom>:
  match mc:
    case Some{c}:
      IR.ctr_tail(bk, c, None{}, 900000)
    case None{}:
      Nil{}

def anf_app_live(lv: List<&2, Bool>) -> Bool:
  match lv:
    case Con{b, _}:
      b
    case Nil{}:
      True{}

def anf_app_tl(lv: List<&2, Bool>) -> List<&2, Bool>:
  match lv:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

# Fix AKAppX -> needs separate continuation AKAppBuild{g} so order is CApp{g, x_anf}

def anf_out_tm(o: AnfOut) -> C.CTerm:
  match o:
    case AnfOut{t, _}:
      t

def anf_out_frs(o: AnfOut) -> U32:
  match o:
    case AnfOut{_, f}:
      f

def anf2_cut_if(is_call: Bool, r: C.CTerm, mT: Maybe<&2, C.CTerm>, ks: List<&2, AnfK2>, binds_rev: List<&2, AnfBind>, +frs: U32) -> AnfMach2:
  match is_call:
    case False{}:
      AM2Run{ARet{r}, ks, binds_rev, frs}
    case True{}:
      +ni = frs
      +T = IR.el_exp_or_unit(mT)
      +hn = C.str_to_bytes("h")
      v_ann : C.CTerm = C.CAnn{r, T}
      p_ann : C.CTerm = C.CAnn{C.CVar{hn, ni, False{}, None{}}, T}
      AM2Run{ARet{p_ann}, ks, Con{AnfBind{hn, ni, v_ann}, binds_rev}, U32.add(ni, 1)}

def anf2_lam_wnf(w: C.CTerm, orig: C.CTerm, i: U32, body: C.CTerm, top: Bool, ks: List<&2, AnfK2>, binds_rev: List<&2, AnfBind>, frs: U32) -> AnfMach2:
  match w:
    case C.CAll{A.QNone{}, _, ai, _, tyB}:
      +_tmp = IR.term_subst_one(body, i, IR.dummy_term(), frs)
      b2 = IR.sub_tm(_tmp)
      frs1 = IR.sub_frs(_tmp)
      +_tmp2 = IR.term_subst_one(tyB, ai, IR.dummy_term(), frs1)
      +tyB2 = IR.sub_tm(_tmp2)
      frs2 = IR.sub_frs(_tmp2)
      AM2Run{AGo{b2, top, Some{tyB2}}, Con{AK2Ann{tyB2}, ks}, binds_rev, frs2}
    case _:
      AM2Run{ARet{orig}, ks, binds_rev, frs}

def anf2_lam_erased(bk: C.CBook, orig: C.CTerm, i: U32, body: C.CTerm, top: Bool, mT: Maybe<&2, C.CTerm>, ks: List<&2, AnfK2>, binds_rev: List<&2, AnfBind>, frs: U32) -> AnfMach2:
  match mT:
    case None{}:
      AM2Run{ARet{orig}, ks, binds_rev, frs}
    case Some{T}:
      +_tmp = IR.term_wnf(bk, T, False{}, frs)
      w = IR.sub_tm(_tmp)
      frs1 = IR.sub_frs(_tmp)
      anf2_lam_wnf(w, orig, i, body, top, ks, binds_rev, frs1)

def anf2_ctr_live(live: Bool, k: List<&2, U32>, x: C.CTerm, xr: List<&2, C.CTerm>, dr: List<&2, IR.Dom>, acc: List<&2, C.CTerm>, ks: List<&2, AnfK2>, binds_rev: List<&2, AnfBind>, frs: U32) -> AnfMach2:
  match live:
    case True{}:
      AM2Run{AGo{x, False{}, None{}}, Con{AK2Ctr{k, xr, dr, acc}, ks}, binds_rev, frs}
    case False{}:
      AM2Run{ACtr{k, xr, dr, Con{x, acc}}, ks, binds_rev, frs}

def anf2_let_live(used: Bool, nm: List<&2, U32>, oi: U32, rem_ks: List<&2, List<&2, U32>>, ir: List<&2, U32>, v: C.CTerm, vr: List<&2, C.CTerm>, body: C.CTerm, top: Bool, ty: Maybe<&2, C.CTerm>, ks: List<&2, AnfK2>, binds_rev: List<&2, AnfBind>, frs: U32) -> AnfMach2:
  match used:
    case True{}:
      AM2Run{AGo{v, True{}, None{}}, Con{AK2LetOne{nm, oi, rem_ks, ir, vr, body, top, ty}, ks}, binds_rev, frs}
    case False{}:
      AM2Run{ALetVs{rem_ks, ir, vr, body, top, ty}, ks, binds_rev, frs}

def anf2_push_cut(top: Bool, ty: Maybe<&2, C.CTerm>, ks: List<&2, AnfK2>) -> List<&2, AnfK2>:
  match top:
    case True{}:
      ks
    case False{}:
      Con{AK2Cut{ty}, ks}

def anf2_go_const(is_c: Bool, u: C.CTerm, +top: Bool, +ty: Maybe<&2, C.CTerm>, +bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, ks: List<&2, AnfK2>, binds_rev: List<&2, AnfBind>, frs: U32) -> AnfMach2:
  match is_c:
    case True{}:
      AM2Run{ARet{u}, ks, binds_rev, frs}
    case False{}:
      match u:
        case C.CAnn{x, +T}:
          AM2Run{AGo{x, top, Some{T}}, Con{AK2Ann{T}, ks}, binds_rev, frs}
        case C.CRwt{_, _, f}:
          AM2Run{AGo{f, top, ty}, ks, binds_rev, frs}
        case C.CVar{_, _, _, Some{rv}}:
          AM2Run{AGo{rv, top, ty}, ks, binds_rev, frs}
        case C.CCtr{+k, xs}:
          ds = anf_ctr_ds(bk, C.nm_get(C.CCtrInfo, IR.bk_ctrs(bk), k))
          AM2Run{ACtr{k, xs, ds, Nil{}}, ks, binds_rev, frs}
        case C.CRef{k, off}:
          r : C.CTerm = C.CRef{k, off}
          AM2Run{ASpine{r, Nil{}, Bool.not(top), ty}, anf2_push_cut(top, ty, ks), binds_rev, frs}
        case C.CApp{f, x}:
          +app : C.CTerm = C.CApp{f, x}
          live = sp_live(term_spine(bk, intrs, fcache, app))
          AM2Run{ASpine{app, rev_bools(live, Nil{}), False{}, ty}, anf2_push_cut(top, ty, ks), binds_rev, frs}
        case C.CLet{lks, ids, _, vs, body}:
          AM2Run{ALetVs{lks, ids, vs, body, top, ty}, ks, binds_rev, frs}
        case C.CLam{+k, +i, q, +body}:
          anf2_lam_erased(bk, C.CLam{k, i, q, body}, i, body, top, ty, ks, binds_rev, frs)
        case other:
          AM2Run{ARet{other}, ks, binds_rev, frs}

def anf2_step(+bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, flats: C.NameMap<Unit>, st: AnfSt, ks: List<&2, AnfK2>, binds_rev: List<&2, AnfBind>, frs: U32) -> AnfMach2:
  match st:
    case AGo{+u, top, ty}:
      anf2_go_const(IR.term_const(u), u, top, ty, bk, intrs, fcache, ks, binds_rev, frs)
    case ACtr{k, xs, ds, acc}:
      match xs:
        case Nil{}:
          AM2Run{ARet{C.CCtr{k, C.rev_cterms(acc, Nil{})}}, ks, binds_rev, frs}
        case Con{x, xr}:
          match ds:
            case Con{IR.Dom{dq, _, _, _}, dr}:
              anf2_ctr_live(IR.dom_live_q(dq), k, x, xr, dr, acc, ks, binds_rev, frs)
            case Nil{}:
              AM2Run{AGo{x, False{}, None{}}, Con{AK2Ctr{k, xr, Nil{}, acc}, ks}, binds_rev, frs}
    case ASpine{v, +lv_rev, _, _}:
      match v:
        case C.CAnn{x, +T}:
          AM2Run{ASpine{x, lv_rev, False{}, None{}}, Con{AK2Ann{T}, ks}, binds_rev, frs}
        case C.CApp{+f, x}:
          +on = anf_app_live(lv_rev)
          ks2 : List<&2, AnfK2> = Con{AK2AppF{x, on, IR.ty_ann(f)}, ks}
          AM2Run{ASpine{f, anf_app_tl(lv_rev), False{}, None{}}, ks2, binds_rev, frs}
        case other:
          AM2Run{ARet{other}, ks, binds_rev, frs}
    case ALetVs{+lks, ids, vs, body, top, ty}:
      match ids vs:
        case Con{+oi, ir} Con{v, vr}:
          nm = IR.let_hd_nm(lks)
          rem_ks = IR.let_tl_nms(lks)
          +body2 = body
          used = U32.is_gt(term_use_of(bk, intrs, fcache, body2, oi), 0)
          anf2_let_live(used, nm, oi, rem_ks, ir, v, vr, body2, top, ty, ks, binds_rev, frs)
        case _ _:
          AM2Run{AGo{body, top, ty}, ks, binds_rev, frs}
    case ARet{t}:
      match ks:
        case Nil{}:
          AM2Done{t, binds_rev, frs}
        case Con{k, kr}:
          match k:
            case AK2Ann{T}:
              AM2Run{ARet{C.CAnn{t, T}}, kr, binds_rev, frs}
            case AK2Ctr{ck, xr, dr, acc}:
              AM2Run{ACtr{ck, xr, dr, Con{t, acc}}, kr, binds_rev, frs}
            case AK2Cut{mT}:
              +t2 = t
              anf2_cut_if(anf_should_cut(term_spine(bk, intrs, fcache, t2), flats), t2, mT, kr, binds_rev, frs)
            case AK2AppF{x, on, f_ty}:
              match on:
                case False{}:
                  AM2Run{ARet{C.CApp{t, x}}, kr, binds_rev, frs}
                case True{}:
                  +t2 = t
                  anf2_cut_if(anf_should_cut(term_spine(bk, intrs, fcache, t2), flats), t2, f_ty, Con{AK2AppCut{x}, kr}, binds_rev, frs)
            case AK2AppCut{x}:
              AM2Run{AGo{x, False{}, None{}}, Con{AK2AppBuild{t}, kr}, binds_rev, frs}
            case AK2AppBuild{g}:
              AM2Run{ARet{C.CApp{g, t}}, kr, binds_rev, frs}
            case AK2LetOne{nm, oi, rem_ks, ir, vr, body, top, ty}:
              AM2Run{ALetVs{rem_ks, ir, vr, body, top, ty}, kr, Con{AnfBind{nm, oi, t}, binds_rev}, frs}

def ag_t(o: AnfGoOut) -> C.CTerm:
  match o:
    case AnfGoOut{t, _, _}:
      t

def ag_bs(o: AnfGoOut) -> List<&2, AnfBind>:
  match o:
    case AnfGoOut{_, b, _}:
      b

def ag_frs(o: AnfGoOut) -> U32:
  match o:
    case AnfGoOut{_, _, f}:
      f

def anf2_loop(fuel: Nat, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +flats: C.NameMap<Unit>, mach: AnfMach2) -> AnfGoOut:
  match fuel mach:
    case _ AM2Done{t, bs, frs}:
      AnfGoOut{t, bs, frs}
    case 0n AM2Run{_, _, bs, frs}:
      AnfGoOut{C.CEfq{}, bs, frs}
    case 1n+f AM2Run{st, ks, bs, frs}:
      anf2_loop(f, bk, intrs, fcache, flats, anf2_step(bk, intrs, fcache, flats, st, ks, bs, frs))

def hd_quan(qs: List<&2, A.Quan>) -> A.Quan:
  match qs:
    case Con{q, _}:
      q
    case Nil{}:
      A.QLone{}

def tl_quan(qs: List<&2, A.Quan>) -> List<&2, A.Quan>:
  match qs:
    case Con{_, qr}:
      qr
    case Nil{}:
      Nil{}

# Notice anf_fl_step2 cannot mutually recurse with anf_filter_let2! Use a single tail-recursive function!

def anf_fl_push_nm(u: Bool, nm: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match u:
    case True{}:
      Con{nm, acc}
    case False{}:
      acc

def anf_fl_push_u32(u: Bool, x: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match u:
    case True{}:
      Con{x, acc}
    case False{}:
      acc

def anf_fl_push_q(u: Bool, q: A.Quan, acc: List<&2, A.Quan>) -> List<&2, A.Quan>:
  match u:
    case True{}:
      Con{q, acc}
    case False{}:
      acc

def anf_fl_push_t(u: Bool, v: C.CTerm, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match u:
    case True{}:
      Con{v, acc}
    case False{}:
      acc

def anf_filter_let_go(ids: List<&2, U32>, vs: List<&2, C.CTerm>, +ks: List<&2, List<&2, U32>>, +qs: List<&2, A.Quan>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +body: C.CTerm, aks: List<&2, List<&2, U32>>, aids: List<&2, U32>, aqs: List<&2, A.Quan>, avs: List<&2, C.CTerm>) -> C.CTerm:
  match ids vs:
    case Con{+oi, ir} Con{v, vr}:
      nm = IR.let_hd_nm(ks)
      rks = IR.let_tl_nms(ks)
      q0 = hd_quan(qs)
      rqs = tl_quan(qs)
      +u = U32.is_gt(term_use_of(bk, intrs, fcache, body, oi), 0)
      anf_filter_let_go(ir, vr, rks, rqs, bk, intrs, fcache, body, anf_fl_push_nm(u, nm, aks), anf_fl_push_u32(u, oi, aids), anf_fl_push_q(u, q0, aqs), anf_fl_push_t(u, v, avs))
    case _ _:
      C.CLet{C.rev_names(aks, Nil{}), C.rev_u32(aids, Nil{}), C.rev_quans(aqs, Nil{}), C.rev_cterms(avs, Nil{}), body}

def anc_step(rest: List<&2, C.CTerm>, is_c: Bool, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>) -> Bool:
  match rest is_c:
    case _ False{}:
      True{}
    case Nil{} True{}:
      False{}
    case Con{v2, r2} True{}:
      anc_step(r2, anf_is_call(term_spine(bk, intrs, fcache, v2)), bk, intrs, fcache)

def any_not_call(vs: List<&2, C.CTerm>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{v, rest}:
      anc_step(rest, anf_is_call(term_spine(bk, intrs, fcache, v)), bk, intrs, fcache)

def split_let_nested(ids: List<&2, U32>, vs: List<&2, C.CTerm>, +ks: List<&2, List<&2, U32>>, +qs: List<&2, A.Quan>, body: C.CTerm) -> C.CTerm:
  match ids vs:
    case Con{i, ir} Con{v, vr}:
      nm = IR.let_hd_nm(ks)
      rks = IR.let_tl_nms(ks)
      q0 = hd_quan(qs)
      rqs = tl_quan(qs)
      C.CLet{Con{nm, Nil{}}, Con{i, Nil{}}, Con{q0, Nil{}}, Con{v, Nil{}}, split_let_nested(ir, vr, rks, rqs, body)}
    case _ _:
      body

def av_vs(o: AnfVsOut) -> List<&2, C.CTerm>:
  match o:
    case AnfVsOut{v, _, _}:
      v

def av_bs(o: AnfVsOut) -> List<&2, AnfBind>:
  match o:
    case AnfVsOut{_, b, _}:
      b

def av_frs(o: AnfVsOut) -> U32:
  match o:
    case AnfVsOut{_, _, f}:
      f

def anf_vs_go(vs: List<&2, C.CTerm>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +flats: C.NameMap<Unit>, binds_rev: List<&2, AnfBind>, frs: U32, acc: List<&2, C.CTerm>) -> AnfVsOut:
  match vs:
    case Nil{}:
      AnfVsOut{C.rev_cterms(acc, Nil{}), binds_rev, frs}
    case Con{v, vr}:
      +_tmp = anf2_loop(500000n, bk, intrs, fcache, flats, AM2Run{AGo{v, True{}, None{}}, Nil{}, binds_rev, frs})
      anf_vs_go(vr, bk, intrs, fcache, flats, ag_bs(_tmp), ag_frs(_tmp), Con{ag_t(_tmp), acc})

def anf_maybe_ann(bs: List<&2, AnfBind>, mty: Maybe<&2, C.CTerm>, b: C.CTerm) -> C.CTerm:
  match bs mty:
    case Nil{} _:
      b
    case _ None{}:
      b
    case _ Some{T}:
      C.CAnn{b, T}

def anf_let_split(need_split: Bool, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, flats: C.NameMap<Unit>, lks: List<&2, List<&2, U32>>, ids: List<&2, U32>, qs: List<&2, A.Quan>, vs: List<&2, C.CTerm>, body: C.CTerm, frs: U32) -> AnfOut:
  match need_split:
    case True{}:
      nested = split_let_nested(ids, vs, lks, qs, body)
      +_tmp = anf2_loop(500000n, bk, intrs, fcache, flats, AM2Run{AGo{nested, True{}, None{}}, Nil{}, Nil{}, frs})
      AnfOut{wrap_anf_binds(ag_bs(_tmp), ag_t(_tmp)), ag_frs(_tmp)}
    case False{}:
      +_tmp = anf_vs_go(vs, bk, intrs, fcache, flats, Nil{}, frs, Nil{})
      ws = av_vs(_tmp)
      bs = av_bs(_tmp)
      frs2 = av_frs(_tmp)
      AnfOut{wrap_anf_binds(bs, C.CLet{lks, ids, qs, ws, body}), frs2}

def anf_let_filtered(lt: C.CTerm, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, flats: C.NameMap<Unit>, frs: U32) -> AnfOut:
  match lt:
    case C.CLet{_, Nil{}, _, _, body}:
      AnfOut{body, frs}
    case C.CLet{lks, +ids, qs, +vs, body}:
      need_split = Bool.and(U32.is_ge(C.len_u32(ids), 2), any_not_call(vs, bk, intrs, fcache))
      anf_let_split(need_split, bk, intrs, fcache, flats, lks, ids, qs, vs, body, frs)
    case other:
      AnfOut{other, frs}

def anf(+bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +flats: C.NameMap<Unit>, t: C.CTerm, +mty: Maybe<&2, C.CTerm>, frs: U32) -> AnfOut:
  match t:
    case C.CLet{lks, ids, qs, vs, body}:
      fl = anf_filter_let_go(ids, vs, lks, qs, bk, intrs, fcache, body, Nil{}, Nil{}, Nil{}, Nil{})
      anf_let_filtered(fl, bk, intrs, fcache, flats, frs)
    case other:
      +_tmp = anf2_loop(500000n, bk, intrs, fcache, flats, AM2Run{AGo{other, True{}, mty}, Nil{}, Nil{}, frs})
      +bs = ag_bs(_tmp)
      b = ag_t(_tmp)
      AnfOut{wrap_anf_binds(bs, anf_maybe_ann(bs, mty, b)), ag_frs(_tmp)}

# ---- Codegen State: Val, Bind, Spare, Seg, Scope, CEmit ----

def val_ws(v: Val) -> List<&2, String>:
  match v:
    case Val{w, _, _}:
      w

def val_lay(v: Val) -> IR.Lay:
  match v:
    case Val{_, l, _}:
      l

def val_stat(v: Val) -> Bool:
  match v:
    case Val{_, _, s}:
      s

def frame_at_str(fa: FrameAt) -> String:
  match fa:
    case FrameAt{True{}, m}:
      IR.str_app("-", C.u32_show(m))
    case FrameAt{False{}, m}:
      C.u32_show(m)

def seg_new_kind(fid: String, def_k: List<&2, U32>, ret: IR.Lay, params: List<&2, String>, ks: List<&2, IR.WKind>, has_frame: Bool, frame_pop: U32, frame_at: List<&2, FrameAt>, kind: SegKind) -> Seg:
  Seg{fid, def_k, ret, Nil{}, params, ks, has_frame, frame_pop, frame_at, Nil{}, 0, False{}, False{}, kind}

def seg_new(fid: String, def_k: List<&2, U32>, ret: IR.Lay, params: List<&2, String>, ks: List<&2, IR.WKind>, has_frame: Bool, frame_pop: U32, frame_at: List<&2, FrameAt>) -> Seg:
  Seg{fid, def_k, ret, Nil{}, params, ks, has_frame, frame_pop, frame_at, Nil{}, 0, False{}, False{}, SKDef{}}

def seg_is_native(seg: Seg) -> Bool:
  match seg:
    case Seg{_, _, _, _, _, _, _, _, _, _, _, _, _, SKNative{}}:
      True{}
    case _:
      False{}

def seg_is_clo(seg: Seg) -> Bool:
  match seg:
    case Seg{_, _, _, _, _, _, _, _, _, _, _, _, _, SKClo{}}:
      True{}
    case _:
      False{}

def seg_push_line(seg: Seg, line: String) -> Seg:
  match seg:
    case Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, +tab, sp, fk, kd}:
      Seg{fid, dk, ret, Con{IR.str_app(indent_str(tab), line), ls}, ps, ks, hf, fp, fa, refs, tab, sp, fk, kd}

def seg_push_lines(lines: List<&2, String>, seg: Seg) -> Seg:
  match lines:
    case Nil{}:
      seg
    case Con{l, rest}:
      seg_push_lines(rest, seg_push_line(seg, l))

def seg_inc_tab(seg: Seg) -> Seg:
  match seg:
    case Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, tab, sp, fk, kd}:
      Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, U32.add(tab, 1), sp, fk, kd}

def seg_dec_tab(seg: Seg) -> Seg:
  match seg:
    case Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, +tab, sp, fk, kd}:
      Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, IR.pick_u32(U32.is_gt(tab, 0), U32.sub(tab, 1), 0), sp, fk, kd}

def seg_add_ref(seg: Seg, fid_ref: String) -> Seg:
  match seg:
    case Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, tab, sp, fk, kd}:
      Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, Con{fid_ref, refs}, tab, sp, fk, kd}

def seg_mark_spin(seg: Seg) -> Seg:
  match seg:
    case Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, tab, _, fk, kd}:
      Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, tab, True{}, fk, kd}

def seg_mark_fork(seg: Seg, bang: Bool) -> Seg:
  match seg:
    case Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, tab, sp, fk, kd}:
      Seg{fid, dk, ret, ls, ps, ks, hf, fp, fa, refs, tab, sp, Bool.or(fk, bang), kd}

def sc_seg(sc: Scope) -> Seg:
  match sc:
    case Scope{s, _, _, _, _, _, _, _}:
      s

def sc_def_k(sc: Scope) -> List<&2, U32>:
  match sc:
    case Scope{_, _, _, _, _, _, _, dk}:
      dk

def sc_set_seg(sc: Scope, s2: Seg) -> Scope:
  match sc:
    case Scope{_, fr, lo, sp, us, uk, re, dk}:
      Scope{s2, fr, lo, sp, us, uk, re, dk}

def sc_restore_fresh(saved: Scope, cur: Scope) -> Scope:
  match saved cur:
    case Scope{seg, _, _, sp, us, uk, re, dk} Scope{_, fr, lo, _, _, _, _, _}:
      Scope{seg, fr, lo, sp, us, uk, re, dk}

def sc_push(sc: Scope, line: String) -> Scope:
  match sc:
    case Scope{seg, fr, lo, sp, us, uk, re, dk}:
      Scope{seg_push_line(seg, line), fr, lo, sp, us, uk, re, dk}

def sc_push_many(sc: Scope, lines: List<&2, String>) -> Scope:
  match sc:
    case Scope{seg, fr, lo, sp, us, uk, re, dk}:
      Scope{seg_push_lines(lines, seg), fr, lo, sp, us, uk, re, dk}

def sc_inc_tab(sc: Scope) -> Scope:
  match sc:
    case Scope{seg, fr, lo, sp, us, uk, re, dk}:
      Scope{seg_inc_tab(seg), fr, lo, sp, us, uk, re, dk}

def sc_dec_tab(sc: Scope) -> Scope:
  match sc:
    case Scope{seg, fr, lo, sp, us, uk, re, dk}:
      Scope{seg_dec_tab(seg), fr, lo, sp, us, uk, re, dk}

def sc_add_ref(sc: Scope, fid_ref: String) -> Scope:
  match sc:
    case Scope{seg, fr, lo, sp, us, uk, re, dk}:
      Scope{seg_add_ref(seg, fid_ref), fr, lo, sp, us, uk, re, dk}

def sc_set_rest(sc: Scope, r2: List<&2, C.CTerm>) -> Scope:
  match sc:
    case Scope{seg, fr, lo, sp, us, uk, _, dk}:
      Scope{seg, fr, lo, sp, us, uk, r2, dk}

def sc_clear_spares(sc: Scope) -> Scope:
  match sc:
    case Scope{seg, fr, lo, _, us, uk, re, dk}:
      Scope{seg, fr, lo, Nil{}, us, uk, re, dk}

def lo_name(o: LocalOut) -> String:
  match o:
    case LocalOut{n, _}:
      n

def lo_sc(o: LocalOut) -> Scope:
  match o:
    case LocalOut{_, sc}:
      sc

def name_local(sc: Scope, +k: List<&2, U32>) -> LocalOut:
  match sc:
    case Scope{seg, +fresh, locals, sp, us, uk, re, dk}:
      +base = IR.strip_lead_us(IR.name_clean(k))
      +n = IR.get_u32_0(C.nm_get(U32, fresh, base))
      fresh2 = C.nm_set(U32, fresh, base, U32.add(n, 1))
      +nm_s = C.flatten_rev_chunks(Con{C.u32_show(n), Con{"_", Con{C.bytes_to_str(base), Con{"_", Nil{}}}}}, SNil{})
      locals2 = C.nm_set(List<&2, U32>, locals, C.str_to_bytes(nm_s), k)
      LocalOut{nm_s, Scope{seg, fresh2, locals2, sp, us, uk, re, dk}}

def emit_alias_if(has: Bool, +e: String, k: List<&2, U32>, kd: IR.WKind, sc: Scope) -> LocalOut:
  match has:
    case True{}:
      LocalOut{e, sc}
    case False{}:
      +_tmp = name_local(sc, k)
      +al = lo_name(_tmp)
      sc1 = lo_sc(_tmp)
      line = C.flatten_rev_chunks(Con{";", Con{e, Con{" = ", Con{al, Con{" ", Con{IR.kind_c(kd), Nil{}}}}}}}, SNil{})
      LocalOut{al, sc_push(sc1, line)}

def emit_alias(sc: Scope, +e: String, k: List<&2, U32>, kd: IR.WKind) -> LocalOut:
  match sc:
    case Scope{seg, fr, +locals, sp, us, uk, re, dk}:
      emit_alias_if(C.nm_has(List<&2, U32>, locals, C.str_to_bytes(e)), e, k, kd, Scope{seg, fr, locals, sp, us, uk, re, dk})

def ho_names(o: HoldOut) -> List<&2, String>:
  match o:
    case HoldOut{n, _}:
      n

def ho_sc(o: HoldOut) -> Scope:
  match o:
    case HoldOut{_, s}:
      s

def hd_wkind(ks: List<&2, IR.WKind>) -> IR.WKind:
  match ks:
    case Con{k0, _}:
      k0
    case Nil{}:
      IR.KW64{}

def tl_wkind(ks: List<&2, IR.WKind>) -> List<&2, IR.WKind>:
  match ks:
    case Con{_, kr}:
      kr
    case Nil{}:
      Nil{}

def emit_hold(exprs: List<&2, String>, +ks: List<&2, IR.WKind>, +k: List<&2, U32>, sc: Scope, acc: List<&2, String>) -> HoldOut:
  match exprs:
    case Nil{}:
      HoldOut{C.rev_strs(acc, Nil{}), sc}
    case Con{ex, er}:
      kd = hd_wkind(ks)
      kr = tl_wkind(ks)
      +_tmp = name_local(sc, k)
      +al = lo_name(_tmp)
      sc1 = lo_sc(_tmp)
      line = C.flatten_rev_chunks(Con{";", Con{ex, Con{" = ", Con{al, Con{" ", Con{IR.kind_c(kd), Nil{}}}}}}}, SNil{})
      emit_hold(er, kr, k, sc_push(sc1, line), Con{al, acc})

def spare_free_line(s: Spare) -> String:
  match s:
    case Spare{cls, nm}:
      C.flatten_rev_chunks(Con{");", Con{nm, Con{", ", Con{C.u32_show(cls), Con{"spare_free(e, ", Nil{}}}}}}, SNil{})

def rev_spares(xs: List<&2, Spare>, acc: List<&2, Spare>) -> List<&2, Spare>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_spares(rest, Con{x, acc})

def spare_flush_go(spares: List<&2, Spare>, sc: Scope) -> Scope:
  match spares:
    case Nil{}:
      sc
    case Con{s, rest}:
      spare_flush_go(rest, sc_push(sc, spare_free_line(s)))

def spare_flush(sc: Scope) -> Scope:
  match sc:
    case Scope{seg, fr, lo, spares, us, uk, re, dk}:
      spare_flush_go(spares, Scope{seg, fr, lo, Nil{}, us, uk, re, dk})

def spare_take_hit(rest: List<&2, Spare>, eq: Bool, nm: String, s: Spare, acc: List<&2, Spare>, +cls: U32) -> SpareTake:
  match rest eq:
    case _ True{}:
      SpareHit{nm, rev_spares(acc, rest)}
    case Nil{} False{}:
      SpareMiss{rev_spares(Con{s, acc}, Nil{})}
    case Con{Spare{+c2, +nm2}, r2} False{}:
      spare_take_hit(r2, U32.is_eq(c2, cls), nm2, Spare{c2, nm2}, Con{s, acc}, cls)

def spare_take(spares: List<&2, Spare>, +cls: U32) -> SpareTake:
  match spares:
    case Nil{}:
      SpareMiss{Nil{}}
    case Con{Spare{+c, +nm}, rest}:
      spare_take_hit(rest, U32.is_eq(c, cls), nm, Spare{c, nm}, Nil{}, cls)

# ---- Global Emitter State CEmit ----

def opt_flats(o: OptInfo) -> C.NameMap<Unit>:
  match o:
    case OptInfo{fl, _, _, _, _}:
      fl

def opt_forkys(o: OptInfo) -> C.NameMap<Unit>:
  match o:
    case OptInfo{_, fk, _, _, _}:
      fk

def opt_has_any_fork(o: OptInfo) -> Bool:
  match o:
    case OptInfo{_, _, hf, _, _}:
      hf

def opt_any_open_hot(o: OptInfo) -> Bool:
  match o:
    case OptInfo{_, _, _, oh, _}:
      oh

def opt_hot_adts(o: OptInfo) -> C.NameMap<Unit>:
  match o:
    case OptInfo{_, _, _, _, ha}:
      ha

def ce_opt(ce: CEmit) -> OptInfo:
  match ce:
    case CEmit{_, _, _, _, _, _, _, _, _, _, _, _, _, o, _}:
      o

def ce_wq(ce: CEmit) -> WorkQ:
  match ce:
    case CEmit{_, _, _, _, _, _, _, _, _, _, _, _, _, _, w}:
      w

def ce_set_wq(ce: CEmit, w2: WorkQ) -> CEmit:
  match ce:
    case CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, _}:
      CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, w2}

def ce_flats(ce: CEmit) -> C.NameMap<Unit>:
  opt_flats(ce_opt(ce))

def ce_is_flat(ce: CEmit, k: List<&2, U32>) -> Bool:
  C.nm_has(Unit, ce_flats(ce), k)

def wq_add_wl_if(add: Bool, wq: WorkQ, +k: List<&2, U32>) -> WorkQ:
  match add wq:
    case False{} _:
      wq
    case True{} WorkQ{ws, wql, ss, sq}:
      WorkQ{C.nm_set(Unit, ws, k, Unit{}), Con{k, wql}, ss, sq}

def wq_queue_wl(bk: C.CBook, wq: WorkQ, +k: List<&2, U32>) -> WorkQ:
  match wq:
    case WorkQ{+ws, wql, ss, sq}:
      is_def = C.nm_has(C.CTLD, IR.bk_tlds(bk), k)
      not_seen = Bool.not(C.nm_has(Unit, ws, k))
      wq_add_wl_if(Bool.and(is_def, not_seen), WorkQ{ws, wql, ss, sq}, k)

def wq_add_spin_if(add: Bool, wq: WorkQ, +k: List<&2, U32>) -> WorkQ:
  match add wq:
    case False{} _:
      wq
    case True{} WorkQ{ws, wql, ss, sq}:
      WorkQ{ws, wql, C.nm_set(Unit, ss, k, Unit{}), Con{k, sq}}

def wq_queue_spin(wq: WorkQ, +k: List<&2, U32>) -> WorkQ:
  match wq:
    case WorkQ{ws, wql, +ss, sq}:
      wq_add_spin_if(Bool.not(C.nm_has(Unit, ss, k)), WorkQ{ws, wql, ss, sq}, k)

def ce_segs_rev(ce: CEmit) -> List<&2, Seg>:
  match ce:
    case CEmit{_, _, _, _, _, s, _, _, _, _, _, _, _, _, _}:
      s

def ce_clos_rev(ce: CEmit) -> List<&2, String>:
  match ce:
    case CEmit{_, _, _, _, _, _, c, _, _, _, _, _, _, _, _}:
      c

def ce_img_rev(ce: CEmit) -> List<&2, String>:
  match ce:
    case CEmit{_, _, _, _, _, _, _, i, _, _, _, _, _, _, _}:
      i

def ce_img_len(ce: CEmit) -> U32:
  match ce:
    case CEmit{_, _, _, _, _, _, _, _, l, _, _, _, _, _, _}:
      l

def ce_has_arr(ce: CEmit) -> Bool:
  match ce:
    case CEmit{_, _, _, _, _, _, _, _, _, _, _, _, h, _, _}:
      h

def ce_bk(ce: CEmit) -> C.CBook:
  match ce:
    case CEmit{b, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      b

def ce_intrs(ce: CEmit) -> C.NameMap<IR.IntrC>:
  match ce:
    case CEmit{_, i, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      i

def ce_fcache(ce: CEmit) -> C.NameMap<IR.FunInfo>:
  match ce:
    case CEmit{_, _, _, f, _, _, _, _, _, _, _, _, _, _, _}:
      f

def ce_frs(ce: CEmit) -> U32:
  match ce:
    case CEmit{_, _, _, _, _, _, _, _, _, _, _, fr, _, _, _}:
      fr

def ce_set_frs(ce: CEmit, fr2: U32) -> CEmit:
  match ce:
    case CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, _, ha, opt, wq}:
      CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr2, ha, opt, wq}

def ce_mark_arr(ce: CEmit) -> CEmit:
  match ce:
    case CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, _, opt, wq}:
      CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, True{}, opt, wq}

def ce_push_seg(ce: CEmit, s: Seg) -> CEmit:
  match ce:
    case CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq}:
      CEmit{bk, intrs, ig, fc, nc, Con{s, sg}, cl, im, il, lt, sc, fr, ha, opt, wq}

def ce_add_clo(ce: CEmit, fid: String) -> CEmit:
  match ce:
    case CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq}:
      CEmit{bk, intrs, ig, fc, nc, sg, Con{fid, cl}, im, il, lt, sc, fr, ha, opt, wq}

def ci_id(o: CeIdOut) -> String:
  match o:
    case CeIdOut{i, _}:
      i

def ci_ce(o: CeIdOut) -> CEmit:
  match o:
    case CeIdOut{_, c}:
      c

def ce_cid(ce: CEmit, k: List<&2, U32>) -> CeIdOut:
  match ce:
    case CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq}:
      +_tmp = IR.cid_mac(ig, k)
      CeIdOut{IR.id_str(_tmp), CEmit{bk, intrs, IR.id_gen(_tmp), fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq}}

def ce_fid(ce: CEmit, +k: List<&2, U32>) -> CeIdOut:
  match ce:
    case CEmit{+bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq}:
      +_tmp = IR.seg_fid(ig, k)
      wq2 = wq_queue_wl(bk, wq, k)
      CeIdOut{IR.id_str(_tmp), CEmit{bk, intrs, IR.id_gen(_tmp), fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq2}}

def ce_spin_fid(ce: CEmit, +k: List<&2, U32>) -> CeIdOut:
  match ce:
    case CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq}:
      +_tmp = IR.name_id(ig, C.str_to_bytes("spin_"), k)
      wq2 = wq_queue_spin(wq, k)
      CeIdOut{IR.id_str(_tmp), CEmit{bk, intrs, IR.id_gen(_tmp), fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq2}}

def cn_name(o: CeNameOut) -> List<&2, U32>:
  match o:
    case CeNameOut{n, _}:
      n

def cn_ce(o: CeNameOut) -> CEmit:
  match o:
    case CeNameOut{_, c}:
      c

def ce_seg_name(ce: CEmit, def_k: List<&2, U32>, stem: String) -> CeNameOut:
  match ce:
    case CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, +sc, fr, ha, opt, wq}:
      nm = C.rev_u32_app(def_k, Con{36, C.rev_u32_app(C.str_to_bytes(stem), C.str_to_bytes(C.u32_show(sc)))})
      CeNameOut{nm, CEmit{bk, intrs, ig, fc, nc, sg, cl, im, il, lt, U32.add(sc, 1), fr, ha, opt, wq}}

def cl_lay(o: CeLayOut) -> IR.Lay:
  match o:
    case CeLayOut{l, _}:
      l

def cl_ce(o: CeLayOut) -> CEmit:
  match o:
    case CeLayOut{_, c}:
      c

def ce_node_got(ml: Maybe<&2, IR.Lay>, ce: CEmit, +k: List<&2, U32>) -> CeLayOut:
  match ml ce:
    case Some{l} _:
      CeLayOut{l, ce}
    case None{} CEmit{+bk, intrs, ig, fc, nc, sg, cl, im, il, lt, sc, fr, ha, opt, wq}:
      +l = IR.lay_node(bk, k)
      CeLayOut{l, CEmit{bk, intrs, ig, fc, C.nm_set(IR.Lay, nc, k, l), sg, cl, im, il, lt, sc, fr, ha, opt, wq}}

def ce_lay_node(+ce: CEmit, +k: List<&2, U32>) -> CeLayOut:
  match ce:
    case CEmit{_, _, _, _, nc, _, _, _, _, _, _, _, _, _, _}:
      ce_node_got(C.nm_get(IR.Lay, nc, k), ce, k)

def cs_at(o: CeStatOut) -> U32:
  match o:
    case CeStatOut{a, _}:
      a

def cs_ce(o: CeStatOut) -> CEmit:
  match o:
    case CeStatOut{_, c}:
      c

def push_img_rev(xs: List<&2, String>, acc: List<&2, String>, n: U32) -> List<&2, String>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      push_img_rev(rest, Con{x, acc}, U32.add(n, 1))

def ce_stat_got(mo: Maybe<&2, U32>, ce: CEmit, key: List<&2, U32>, exprs: List<&2, String>) -> CeStatOut:
  match mo ce:
    case Some{at} _:
      CeStatOut{at, ce}
    case None{} CEmit{bk, intrs, ig, fc, nc, sg, cl, im, +il, lt, sc, fr, ha, opt, wq}:
      +exprs2 = exprs
      im2 = push_img_rev(exprs2, im, il)
      il2 = U32.add(il, len_strs(exprs2))
      lt2 = C.nm_set(U32, lt, key, il)
      CeStatOut{il, CEmit{bk, intrs, ig, fc, nc, sg, cl, im2, il2, lt2, sc, fr, ha, opt, wq}}

def ce_stat_add(+ce: CEmit, +exprs: List<&2, String>) -> CeStatOut:
  match ce:
    case CEmit{_, _, _, _, _, _, _, _, _, lt, _, _, _, _, _}:
      +key = C.str_to_bytes(join_strs(exprs, ", "))
      ce_stat_got(C.nm_get(U32, lt, key), ce, key, exprs)

# ---- Node Building, Unpacking, Val Boxing/Unboxing ----

def vo_v(o: ValOut) -> Val:
  match o:
    case ValOut{v, _, _}:
      v

def vo_sc(o: ValOut) -> Scope:
  match o:
    case ValOut{_, s, _}:
      s

def vo_ce(o: ValOut) -> CEmit:
  match o:
    case ValOut{_, _, c}:
      c

def so_s(o: StrOut) -> String:
  match o:
    case StrOut{s, _, _}:
      s

def so_sc(o: StrOut) -> Scope:
  match o:
    case StrOut{_, sc, _}:
      sc

def so_ce(o: StrOut) -> CEmit:
  match o:
    case StrOut{_, _, ce}:
      ce

def seal_word(seal: Bool, w: String) -> String:
  match seal:
    case True{}:
      C.flatten_rev_chunks(Con{")", Con{w, Con{"rfc_seal(e, ", Nil{}}}}, SNil{})
    case False{}:
      w

def kd_is_box(kd: IR.WKind) -> Bool:
  match kd:
    case IR.KBox{}:
      True{}
    case _:
      False{}

def node_fill_lines_ks(exprs: List<&2, String>, +ks: List<&2, IR.WKind>, +nd: String, +j: U32, +seal: Bool, sc: Scope) -> Scope:
  match exprs:
    case Nil{}:
      sc
    case Con{w, rest}:
      kd = hd_wkind(ks)
      kr = tl_wkind(ks)
      do_s = Bool.and(seal, kd_is_box(kd))
      line = C.flatten_rev_chunks(Con{";", Con{seal_word(do_s, w), Con{" = ", Con{"]", Con{C.u32_show(j), Con{" + ", Con{nd, Con{"e.mem[", Nil{}}}}}}}}}, SNil{})
      node_fill_lines_ks(rest, kr, nd, U32.add(j, 1), seal, sc_push(sc, line))

def node_fill_ks(sc: Scope, k: List<&2, U32>, alloc: String, exprs: List<&2, String>, ks: List<&2, IR.WKind>, seal: Bool) -> LocalOut:
  +_tmp = name_local(sc, k)
  +nd = lo_name(_tmp)
  sc1 = lo_sc(_tmp)
  l0 = C.flatten_rev_chunks(Con{";", Con{alloc, Con{" = ", Con{nd, Con{"u64 ", Nil{}}}}}}, SNil{})
  LocalOut{nd, node_fill_lines_ks(exprs, ks, nd, 0, seal, sc_push(sc1, l0))}

def node_fill(sc: Scope, k: List<&2, U32>, alloc: String, exprs: List<&2, String>, seal: Bool) -> LocalOut:
  node_fill_ks(sc, k, alloc, exprs, Nil{}, seal)

def adt_is_hot(+opt: OptInfo, +fam: List<&2, U32>) -> Bool:
  is_io = C.u32_list_eq(fam, C.str_to_bytes("IO.OP"))
  Bool.and(Bool.not(is_io), Bool.or(opt_any_open_hot(opt), C.nm_has(Unit, opt_hot_adts(opt), fam)))

def ctr_fam_is_hot(mc: Maybe<&2, C.CCtrInfo>, opt: OptInfo) -> Bool:
  match mc:
    case Some{C.CCtrInfo{_, _, _, fam}}:
      adt_is_hot(opt, fam)
    case None{}:
      False{}

def ctr_needs_take(bk: C.CBook, opt: OptInfo, k: List<&2, U32>) -> Bool:
  ctr_fam_is_hot(C.nm_get(C.CCtrInfo, IR.bk_ctrs(bk), k), opt)

def ctr_needs_seal(bk: C.CBook, opt: OptInfo, k: List<&2, U32>, node: IR.Lay) -> Bool:
  Bool.and(ctr_needs_take(bk, opt, k), IR.lay_has_box(node))

def ctr_build_alloc(st: SpareTake, +alloc: String, sc: Scope, exprs: List<&2, String>, ks: List<&2, IR.WKind>, seal: Bool, cid: String, ce: CEmit) -> StrOut:
  match st sc:
    case SpareHit{+sp_nm, rest_sp} Scope{seg, fr, lo, _, us, uk, re, dk}:
      got = C.flatten_rev_chunks(Con{alloc, Con{" : ", Con{sp_nm, Con{" >= HEAP_OFF ? ", Con{sp_nm, Nil{}}}}}}, SNil{})
      +_tmp = node_fill_ks(Scope{seg, fr, lo, rest_sp, us, uk, re, dk}, C.str_to_bytes("nd"), got, exprs, ks, seal)
      res = C.flatten_rev_chunks(Con{")", Con{lo_name(_tmp), Con{", ", Con{cid, Con{"term_ctr(", Nil{}}}}}}, SNil{})
      StrOut{res, lo_sc(_tmp), ce}
    case SpareMiss{rest_sp} Scope{seg, fr, lo, _, us, uk, re, dk}:
      +_tmp = node_fill_ks(Scope{seg, fr, lo, rest_sp, us, uk, re, dk}, C.str_to_bytes("nd"), alloc, exprs, ks, seal)
      res = C.flatten_rev_chunks(Con{")", Con{lo_name(_tmp), Con{", ", Con{cid, Con{"term_ctr(", Nil{}}}}}}, SNil{})
      StrOut{res, lo_sc(_tmp), ce}

def hd_str_0(xs: List<&2, String>) -> String:
  match xs:
    case Con{x, _}:
      x
    case Nil{}:
      "0"

def ctr_build_kind2(is_pak: Bool, stat: Bool, cid: String, +exprs: List<&2, String>, ks: List<&2, IR.WKind>, seal: Bool, sc: Scope, ce: CEmit) -> StrOut:
  match is_pak stat sc:
    case True{} _ _:
      res = C.flatten_rev_chunks(Con{")", Con{hd_str_0(exprs), Con{", ", Con{cid, Con{"term_pak(", Nil{}}}}}}, SNil{})
      StrOut{res, sc, ce}
    case False{} True{} _:
      +_tmp = ce_stat_add(ce, exprs)
      res = C.flatten_rev_chunks(Con{")", Con{C.u32_show(cs_at(_tmp)), Con{"STAT_OFF + ", Con{", ", Con{cid, Con{"term_ctr(", Nil{}}}}}}}, SNil{})
      StrOut{res, sc, cs_ce(_tmp)}
    case False{} False{} Scope{seg, fr, lo, spares, us, uk, re, dk}:
      +cls = IR.cls_fit(len_strs(exprs))
      alloc = C.flatten_rev_chunks(Con{")", Con{C.u32_show(cls), Con{"heap_alloc(e, ", Nil{}}}}, SNil{})
      ctr_build_alloc(spare_take(spares, cls), alloc, Scope{seg, fr, lo, Nil{}, us, uk, re, dk}, exprs, ks, seal, cid, ce)

def ctr_build(ce: CEmit, sc: Scope, +k: List<&2, U32>, +exprs: List<&2, String>, stat: Bool) -> StrOut:
  +_tmp1 = ce_cid(ce, k)
  cid = ci_id(_tmp1)
  ce1 = ci_ce(_tmp1)
  +_tmp2 = ce_lay_node(ce1, k)
  +node = cl_lay(_tmp2)
  +ce2 = cl_ce(_tmp2)
  is_pak = Bool.or(IR.lay_is_single_w32(node), U32.is_eq(len_strs(exprs), 0))
  seal = ctr_needs_seal(ce_bk(ce2), ce_opt(ce2), k, node)
  ctr_build_kind2(is_pak, stat, cid, exprs, IR.lay_ks(node), seal, sc, ce2)

# Unpack fields of an unboxed Val for arm k

def find_arm_if(rest: List<&2, IR.ArmLay>, eq: Bool, ls: List<&2, IR.Lay>, +k: List<&2, U32>) -> List<&2, IR.Lay>:
  match rest eq:
    case _ True{}:
      ls
    case Nil{} False{}:
      Nil{}
    case Con{IR.ArmLay{ak2, ls2}, r2} False{}:
      find_arm_if(r2, C.u32_list_eq(ak2, k), ls2, k)

def find_arm_lays(arms: List<&2, IR.ArmLay>, +k: List<&2, U32>) -> List<&2, IR.Lay>:
  match arms:
    case Nil{}:
      Nil{}
    case Con{IR.ArmLay{ak, ls}, rest}:
      find_arm_if(rest, C.u32_list_eq(ak, k), ls, k)

def arm_index_if(rest: List<&2, IR.ArmLay>, eq: Bool, +k: List<&2, U32>, +idx: U32) -> U32:
  match rest eq:
    case _ True{}:
      idx
    case Nil{} False{}:
      0
    case Con{IR.ArmLay{ak2, _}, r2} False{}:
      arm_index_if(r2, C.u32_list_eq(ak2, k), k, U32.add(idx, 1))

def arm_index_go(arms: List<&2, IR.ArmLay>, +k: List<&2, U32>, +idx: U32) -> U32:
  match arms:
    case Nil{}:
      0
    case Con{IR.ArmLay{ak, _}, rest}:
      arm_index_if(rest, C.u32_list_eq(ak, k), k, idx)

def rev_vals(xs: List<&2, Val>, acc: List<&2, Val>) -> List<&2, Val>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_vals(rest, Con{x, acc})

def slice_vals_go(flays: List<&2, IR.Lay>, +ws: List<&2, String>, +at: U32, acc: List<&2, Val>) -> List<&2, Val>:
  match flays:
    case Nil{}:
      rev_vals(acc, Nil{})
    case Con{+l, rest}:
      +w = IR.len_kinds(IR.lay_ks(l))
      v : Val = Val{slice_strs(ws, at, w), l, False{}}
      slice_vals_go(rest, ws, U32.add(at, w), Con{v, acc})

def val_arm(v: Val, k: List<&2, U32>) -> List<&2, Val>:
  match v:
    case Val{ws, IR.LPack{_, +arms}, _}:
      at = IR.pick_u32(U32.is_gt(IR.len_arms(arms), 1), 1, 0)
      slice_vals_go(find_arm_lays(arms, k), ws, at, Nil{})
    case _:
      Nil{}

def val_arm0(v: Val) -> List<&2, Val>:
  match v:
    case Val{ws, IR.LPack{_, Con{IR.ArmLay{_, ls}, Nil{}}}, _}:
      slice_vals_go(ls, ws, 0, Nil{})
    case Val{ws, IR.LPack{_, Con{IR.ArmLay{_, ls}, _}}, _}:
      slice_vals_go(ls, ws, 1, Nil{})
    case _:
      Nil{}

# Actually avoid dummy_ce — return a clean ScopeValOut!

def svo_v(o: ScValOut) -> Val:
  match o:
    case ScValOut{v, _}:
      v

def svo_sc(o: ScValOut) -> Scope:
  match o:
    case ScValOut{_, s}:
      s

def val_hold_sc(sc: Scope, v: Val, k: List<&2, U32>) -> ScValOut:
  match v:
    case Val{ws, +lay, _}:
      +_tmp = emit_hold(ws, IR.lay_ks(lay), k, sc, Nil{})
      ScValOut{Val{ho_names(_tmp), lay, False{}}, ho_sc(_tmp)}

def val_sink_go(ws: List<&2, String>, ks: List<&2, IR.WKind>, sc: Scope) -> Scope:
  match ws ks:
    case Con{w, wr} Con{IR.KBox{}, kr}:
      line = C.flatten_rev_chunks(Con{");", Con{w, Con{"term_sink(e, ", Nil{}}}}, SNil{})
      val_sink_go(wr, kr, sc_push(sc, line))
    case Con{_, wr} Con{_, kr}:
      val_sink_go(wr, kr, sc)
    case _ _:
      sc

def val_sink(sc: Scope, v: Val) -> Scope:
  match v:
    case Val{ws, lay, _}:
      val_sink_go(ws, IR.lay_ks(lay), sc)

# Unpack a heap constructor node via ctr_take (or term_loc if packed)

def fo_vs(o: FieldsOut) -> List<&2, Val>:
  match o:
    case FieldsOut{v, _, _}:
      v

def fo_sc(o: FieldsOut) -> Scope:
  match o:
    case FieldsOut{_, s, _}:
      s

def fo_ce(o: FieldsOut) -> CEmit:
  match o:
    case FieldsOut{_, _, c}:
      c

def mk_fb_exprs_go(fuel: Nat, +fb: String, +j: U32, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      C.rev_strs(acc, Nil{})
    case 1n+f:
      ex = C.flatten_rev_chunks(Con{"]", Con{C.u32_show(j), Con{"[", Con{fb, Nil{}}}}}, SNil{})
      mk_fb_exprs_go(f, fb, U32.add(j, 1), Con{ex, acc})

def node_fields_spare(tail: Bool, s: Spare, sc: Scope) -> Scope:
  match tail sc:
    case True{} Scope{seg, fr, lo, spares, us, uk, re, dk}:
      Scope{seg, fr, lo, Con{s, spares}, us, uk, re, dk}
    case False{} _:
      sc_push(sc, spare_free_line(s))

def mk_mem_exprs_go(fuel: Nat, +sp: String, +j: U32, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      C.rev_strs(acc, Nil{})
    case 1n+f:
      ex = C.flatten_rev_chunks(Con{"]", Con{C.u32_show(j), Con{" + ", Con{sp, Con{"e.mem[", Nil{}}}}}}, SNil{})
      mk_mem_exprs_go(f, sp, U32.add(j, 1), Con{ex, acc})

def node_fields_packed(is_pak: Bool, taken: Bool, +node: IR.Lay, +t: String, tail: Bool, sc: Scope, ce: CEmit) -> FieldsOut:
  match is_pak taken:
    case True{} _:
      loc_s = C.flatten_rev_chunks(Con{")", Con{t, Con{"term_loc(", Nil{}}}}, SNil{})
      ws = repeat_str(IR.len_kinds(IR.lay_ks(node)), loc_s)
      FieldsOut{val_arm0(Val{ws, node, False{}}), sc, ce}
    case False{} True{}:
      +ks = IR.lay_ks(node)
      +n = IR.len_kinds(ks)
      +_tmp1 = name_local(sc, C.str_to_bytes("sp"))
      +sp = lo_name(_tmp1)
      sc1 = lo_sc(_tmp1)
      +_tmp2 = name_local(sc1, C.str_to_bytes("fb"))
      +fb = lo_name(_tmp2)
      sc2 = lo_sc(_tmp2)
      l_fb = C.flatten_rev_chunks(Con{"];", Con{C.u32_show(n), Con{"[", Con{fb, Con{"Term ", Nil{}}}}}}, SNil{})
      l_sp = C.flatten_rev_chunks(Con{");", Con{fb, Con{", ", Con{C.u32_show(n), Con{", ", Con{t, Con{" = ctr_take(e, ", Con{sp, Con{"u64 ", Nil{}}}}}}}}}}, SNil{})
      sc3 = sc_push(sc_push(sc2, l_fb), l_sp)
      exprs = mk_fb_exprs_go(U32.to_nat(n), fb, 0, Nil{})
      +_tmp3 = emit_hold(exprs, ks, C.str_to_bytes("f"), sc3, Nil{})
      ws = ho_names(_tmp3)
      sc4 = ho_sc(_tmp3)
      cls = IR.cls_fit(n)
      sc5 = node_fields_spare(tail, Spare{cls, sp}, sc4)
      FieldsOut{val_arm0(Val{ws, node, False{}}), sc5, ce}
    case False{} False{}:
      +ks = IR.lay_ks(node)
      +n = IR.len_kinds(ks)
      +_tmp1 = name_local(sc, C.str_to_bytes("sp"))
      +sp = lo_name(_tmp1)
      sc1 = lo_sc(_tmp1)
      l_sp = C.flatten_rev_chunks(Con{");", Con{t, Con{" = term_loc(", Con{sp, Con{"u64 ", Nil{}}}}}}, SNil{})
      sc2 = sc_push(sc1, l_sp)
      exprs = mk_mem_exprs_go(U32.to_nat(n), sp, 0, Nil{})
      +_tmp3 = emit_hold(exprs, ks, C.str_to_bytes("f"), sc2, Nil{})
      ws = ho_names(_tmp3)
      sc4 = ho_sc(_tmp3)
      cls = IR.cls_fit(n)
      sc5 = node_fields_spare(tail, Spare{cls, sp}, sc4)
      FieldsOut{val_arm0(Val{ws, node, False{}}), sc5, ce}

def node_fields(ce: CEmit, sc: Scope, t: String, +k: List<&2, U32>, tail: Bool) -> FieldsOut:
  +_tmp = ce_lay_node(ce, k)
  +node = cl_lay(_tmp)
  +ce1 = cl_ce(_tmp)
  taken = ctr_needs_take(ce_bk(ce1), ce_opt(ce1), k)
  node_fields_packed(IR.lay_packed(node), taken, node, t, tail, sc, ce1)

# ---- CEK val_to / val_box / val_unbox ----
# Handles converting Val from any Lay to any target Lay (including nested packed ADTs!)

def assign_out_ws(ws: List<&2, String>, outs: List<&2, String>, sc: Scope) -> Scope:
  match ws outs:
    case Con{w, wr} Con{o, or2}:
      line = C.flatten_rev_chunks(Con{";", Con{w, Con{" = ", Con{o, Nil{}}}}}, SNil{})
      assign_out_ws(wr, or2, sc_push(sc, line))
    case _ _:
      sc

def vt_kw(is_z: Bool) -> String:
  match is_z:
    case True{}:
      "if ("
    case False{}:
      "} else if ("

def vt_open_branch2(idx: U32, is_last: Bool, cond: String, sc: Scope) -> Scope:
  match is_last:
    case True{}:
      sc_inc_tab(sc_push(sc, "} else {"))
    case False{}:
      sc_inc_tab(sc_push(sc, C.flatten_rev_chunks(Con{") {", Con{cond, Con{vt_kw(U32.is_eq(idx, 0)), Nil{}}}}, SNil{})))

def is_nil_arms(xs: List<&2, IR.ArmLay>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case _:
      False{}

# Clean version of vt_conv_box & vt_conv_arms without hacks!

def node_arm_lays(node: IR.Lay) -> List<&2, IR.Lay>:
  match node:
    case IR.LPack{_, Con{IR.ArmLay{_, ls}, _}}:
      ls
    case _:
      Nil{}

def pick_sel_kd(is_box: Bool) -> IR.WKind:
  match is_box:
    case True{}:
      IR.KBox{}
    case False{}:
      IR.KW32{}

def vt_single_arm_src(is_box: Bool, v: Val, ck: List<&2, U32>, als: List<&2, IR.Lay>, dst_full: IR.Lay, ks: List<&2, VTK>, sc: Scope, ce: CEmit) -> VTMach:
  match is_box:
    case True{}:
      +_tmp1 = emit_alias(sc, hd_str_0(val_ws(v)), C.str_to_bytes("u"), IR.KBox{})
      u = lo_name(_tmp1)
      sc1 = lo_sc(_tmp1)
      +_tmp2 = node_fields(ce, sc1, u, ck, False{})
      VMRun{VTArmFlds{fo_vs(_tmp2), als, Nil{}}, Con{VKSingleArm{dst_full}, ks}, fo_sc(_tmp2), fo_ce(_tmp2)}
    case False{}:
      VMRun{VTArmFlds{val_arm(v, ck), als, Nil{}}, Con{VKSingleArm{dst_full}, ks}, sc, ce}

def vt_start_multi(dst_full: IR.Lay, sel: String, is_src_box: Bool, v2: Val, arms: List<&2, IR.ArmLay>, out_ws: List<&2, String>, ks: List<&2, VTK>, sc2: Scope, ce: CEmit) -> VTMach:
  match sc2:
    case Scope{seg, fr, lo, spares, us, uk, re, dk}:
      VMRun{VTArms{dst_full, sel, is_src_box, v2, arms, 0, out_ws, spares}, ks, Scope{seg, fr, lo, Nil{}, us, uk, re, dk}, ce}

def vt_conv_to_pack2(+is_src_box: Bool, v: Val, dst: IR.Lay, ks: List<&2, VTK>, sc: Scope, ce: CEmit) -> VTMach:
  match dst:
    case IR.LWord{kd}:
      +v2 = v
      VMRun{VTRet{Val{Con{hd_str_0(val_ws(v2)), Nil{}}, IR.LWord{kd}, val_stat(v2)}}, ks, sc, ce}
    case IR.LPack{dks, Nil{}}:
      VMRun{VTRet{Val{Nil{}, IR.LPack{dks, Nil{}}, True{}}}, ks, sc, ce}
    case IR.LPack{dks, Con{IR.ArmLay{+ck, als}, Nil{}}}:
      dst_full : IR.Lay = IR.LPack{dks, Con{IR.ArmLay{ck, als}, Nil{}}}
      vt_single_arm_src(is_src_box, v, ck, als, dst_full, ks, sc, ce)
    case IR.LPack{+dks, +arms}:
      dst_full : IR.Lay = IR.LPack{dks, arms}
      +_tmp1 = emit_hold(repeat_str(IR.len_kinds(dks), "0"), dks, C.str_to_bytes("o"), sc, Nil{})
      out_ws = ho_names(_tmp1)
      sc1 = ho_sc(_tmp1)
      +v2 = v
      +_tmp2 = emit_alias(sc1, hd_str_0(val_ws(v2)), C.str_to_bytes("t"), pick_sel_kd(is_src_box))
      sel = lo_name(_tmp2)
      sc2 = lo_sc(_tmp2)
      vt_start_multi(dst_full, sel, is_src_box, v2, arms, out_ws, ks, sc2, ce)

def vt_arm_read(is_box: Bool, sel: String, src_val: Val, ck: List<&2, U32>, sc: Scope, ce: CEmit) -> FieldsOut:
  match is_box:
    case True{}:
      node_fields(ce, sc, sel, ck, False{})
    case False{}:
      FieldsOut{val_arm(src_val, ck), sc, ce}

def vt_arm_cond(is_box: Bool, sel: String, ck: List<&2, U32>, idx: U32, ce: CEmit) -> CeIdOut:
  match is_box:
    case True{}:
      +_tmp = ce_cid(ce, ck)
      cond = C.flatten_rev_chunks(Con{ci_id(_tmp), Con{" == ", Con{")", Con{sel, Con{"term_aux(", Nil{}}}}}}, SNil{})
      CeIdOut{cond, ci_ce(_tmp)}
    case False{}:
      CeIdOut{C.flatten_rev_chunks(Con{C.u32_show(idx), Con{" == ", Con{sel, Nil{}}}}, SNil{}), ce}

def sc_restore_spares(sc: Scope, spares: List<&2, Spare>) -> Scope:
  match sc:
    case Scope{seg, fr, lo, _, us, uk, re, dk}:
      Scope{seg, fr, lo, spares, us, uk, re, dk}

def lay_at_if(is_open: Bool, bk: C.CBook, A: C.CTerm, v: Val) -> IR.Lay:
  match is_open:
    case True{}:
      val_lay(v)
    case False{}:
      IR.lay_of(bk, A)

def lay_at2(+bk: C.CBook, +A: C.CTerm, v: Val) -> IR.Lay:
  lay_at_if(IR.ty_holds_open(bk, A), bk, A, v)

def lay_lazy(v: Val, dst: IR.Lay) -> Bool:
  is_b = IR.lay_is_box(val_lay(v))
  +ks = IR.lay_ks(dst)
  Bool.and(is_b, Bool.and(U32.is_gt(IR.len_kinds(ks), 1), Bool.not(IR.kinds_has_box(ks))))

def fpi_step(rest: List<&2, String>, eq: Bool, +w: String, +idx: U32) -> Maybe<&2, U32>:
  match rest eq:
    case _ True{}:
      Some{idx}
    case Nil{} False{}:
      None{}
    case Con{p2, r2} False{}:
      fpi_step(r2, String.eq(p2, w), w, U32.add(idx, 1))

def find_param_idx_go(ps: List<&2, String>, +w: String, +idx: U32) -> Maybe<&2, U32>:
  match ps:
    case Nil{}:
      None{}
    case Con{p, rest}:
      fpi_step(rest, String.eq(p, w), w, idx)

def fag_step(rest: List<&2, FrameAt>, is_z: Bool, fa: FrameAt, +idx: U32) -> Maybe<&2, FrameAt>:
  match rest is_z:
    case _ True{}:
      Some{fa}
    case Nil{} False{}:
      None{}
    case Con{fa2, r2} False{}:
      fag_step(r2, U32.is_eq(U32.sub(idx, 1), 0), fa2, U32.sub(idx, 1))

def frame_at_get(fas: List<&2, FrameAt>, +idx: U32) -> Maybe<&2, FrameAt>:
  match fas:
    case Nil{}:
      None{}
    case Con{fa, rest}:
      fag_step(rest, U32.is_eq(idx, 0), fa, idx)

def keep_stk_pfx_fa(mfa: Maybe<&2, FrameAt>) -> String:
  match mfa:
    case Some{fa}:
      C.flatten_rev_chunks(Con{") = ", Con{frame_at_str(fa), Con{"STK(", Nil{}}}}, SNil{})
    case None{}:
      ""

def keep_stk_pfx_idx(mi: Maybe<&2, U32>, fas: List<&2, FrameAt>) -> String:
  match mi:
    case Some{i}:
      keep_stk_pfx_fa(frame_at_get(fas, i))
    case None{}:
      ""

def keep_stk_pfx(seg: Seg, w: String) -> String:
  match seg:
    case Seg{_, _, _, _, params, _, True{}, 0, fa, _, _, _, _, _}:
      keep_stk_pfx_idx(find_param_idx_go(params, w, 0), fa)
    case _:
      ""

def emit_keep_ws(ws: List<&2, String>, ks: List<&2, IR.WKind>, sc: Scope) -> Scope:
  match ws ks:
    case Con{+w, wr} Con{IR.KBox{}, kr}:
      +sc0 = sc
      pfx = keep_stk_pfx(sc_seg(sc0), w)
      line = C.flatten_rev_chunks(Con{", 1);", Con{w, Con{" = term_keep(e, ", Con{w, Con{pfx, Nil{}}}}}}, SNil{})
      emit_keep_ws(wr, kr, sc_push(sc0, line))
    case Con{_, wr} Con{_, kr}:
      emit_keep_ws(wr, kr, sc)
    case _ _:
      sc

def push_u32_if(keep: Bool, x: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match keep:
    case True{}:
      Con{x, acc}
    case False{}:
      acc

def remove_u32_go(xs: List<&2, U32>, +target: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{+x, rest}:
      remove_u32_go(rest, target, push_u32_if(U32.is_ne(x, target), x, acc))

def add_u32_uniq_if(has: Bool, xs: List<&2, U32>, k: U32) -> List<&2, U32>:
  match has:
    case True{}:
      xs
    case False{}:
      Con{k, xs}

def add_u32_u(+xs: List<&2, U32>, +k: U32) -> List<&2, U32>:
  add_u32_uniq_if(id_in_list(xs, k), xs, k)

def bind_set_if(gt0: Bool, sc: Scope, +pid: U32, +v: Val, n: U32, ty: C.CTerm) -> Scope:
  match gt0 sc:
    case True{} Scope{seg, fr, lo, sp, us, uk, re, dk}:
      Scope{seg, fr, lo, sp, C.it_set(Bind, us, pid, Bind{v, n, ty}), add_u32_u(uk, pid), re, dk}
    case False{} Scope{seg, fr, lo, sp, us, uk, re, dk}:
      val_sink(Scope{seg, fr, lo, sp, C.it_set(Bind, us, pid, Bind{v, 0, ty}), remove_u32_go(uk, pid, Nil{}), re, dk}, v)

def bind_set(sc: Scope, pid: U32, v: Val, +n: U32, ty: C.CTerm) -> Scope:
  bind_set_if(U32.is_gt(n, 0), sc, pid, v, n, ty)

def bind_uses(+ce: CEmit, sc: Scope, +pid: U32, v: Val, rest: List<&2, C.CTerm>, ty: C.CTerm) -> Scope:
  n = rest_use(ce_bk(ce), ce_intrs(ce), ce_fcache(ce), rest, pid)
  bind_set(sc, pid, v, n, ty)

def bind_pop_le1(le1: Bool, sc: Scope, +pid: U32, +v: Val, n: U32, ty: C.CTerm) -> ScValOut:
  match le1 sc:
    case True{} Scope{seg, fr, lo, sp, us, uk, re, dk}:
      ScValOut{v, Scope{seg, fr, lo, sp, C.it_set(Bind, us, pid, Bind{v, 0, ty}), remove_u32_go(uk, pid, Nil{}), re, dk}}
    case False{} _:
      sc1 = bind_set(sc, pid, v, U32.sub(n, 1), ty)
      sc2 = emit_keep_ws(val_ws(v), IR.lay_ks(val_lay(v)), sc1)
      ScValOut{v, sc2}

def bind_pop_got(mb: Maybe<&2, Bind>, sc: Scope, pid: U32) -> ScValOut:
  match mb:
    case Some{Bind{v, +n, ty}}:
      bind_pop_le1(U32.is_le(n, 1), sc, pid, v, n, ty)
    case None{}:
      ScValOut{Val{Con{"0", Nil{}}, IR.lay_box(), False{}}, sc}

def bind_pop(sc: Scope, +pid: U32) -> ScValOut:
  match sc:
    case Scope{seg, fr, lo, sp, +us, uk, re, dk}:
      bind_pop_got(C.it_get(Bind, us, pid), Scope{seg, fr, lo, sp, us, uk, re, dk}, pid)

def bind_dead_nz(gt0: Bool, +ce: CEmit, sc: Scope, +pid: U32, v: Val, n: U32, ty: C.CTerm, rest: List<&2, C.CTerm>) -> Scope:
  match gt0:
    case True{}:
      r = rest_use(ce_bk(ce), ce_intrs(ce), ce_fcache(ce), rest, pid)
      bind_set(sc, pid, v, IR.u32_min(n, r), ty)
    case False{}:
      sc

def bind_dead_got(mb: Maybe<&2, Bind>, ce: CEmit, sc: Scope, pid: U32, rest: List<&2, C.CTerm>) -> Scope:
  match mb:
    case Some{Bind{v, +n, ty}}:
      bind_dead_nz(U32.is_gt(n, 0), ce, sc, pid, v, n, ty, rest)
    case None{}:
      sc

def bind_dead_go(pids: List<&2, U32>, +ce: CEmit, sc: Scope, +rest: List<&2, C.CTerm>) -> Scope:
  match pids:
    case Nil{}:
      sc
    case Con{+pid, more}:
      match sc:
        case Scope{seg, fr, lo, sp, +us, uk, re, dk}:
          sc1 = bind_dead_got(C.it_get(Bind, us, pid), ce, Scope{seg, fr, lo, sp, us, uk, re, dk}, pid, rest)
          bind_dead_go(more, ce, sc1, rest)

def bind_dead(ce: CEmit, sc: Scope, rest: List<&2, C.CTerm>) -> Scope:
  match sc:
    case Scope{seg, fr, lo, sp, us, +uk, re, dk}:
      bind_dead_go(uk, ce, Scope{seg, fr, lo, sp, us, uk, re, dk}, rest)

# ---- Array Operations ----

def arr_lgs(el: IR.Lay) -> U32:
  IR.cls_fit(IR.len_kinds(IR.lay_ks(el)))

def arr_is_arr(el: IR.Lay) -> U32:
  IR.pick_u32(IR.kinds_has_non_w32(IR.lay_ks(el)), 1, 0)

def arr_cell_expr(kd: IR.WKind, l: String, at: String, j: U32, arr_bit: U32, box_tpl: String) -> String:
  match kd:
    case IR.KBox{}:
      pos = C.flatten_rev_chunks(Con{C.u32_show(j), Con{" + ", Con{at, Con{" + ", Con{l, Nil{}}}}}}, SNil{})
      tpl_subst(box_tpl, Con{pos, Nil{}})
    case _:
      C.flatten_rev_chunks(Con{")", Con{C.u32_show(j), Con{" + ", Con{at, Con{", ", Con{l, Con{", ", Con{C.u32_show(arr_bit), Con{"blk_read(e.mem, ", Nil{}}}}}}}}}}, SNil{})

def arr_cells_exprs(ks: List<&2, IR.WKind>, +l: String, +at: String, +j: U32, +arr_bit: U32, +box_tpl: String, acc: List<&2, String>) -> List<&2, String>:
  match ks:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{kd, rest}:
      ex = arr_cell_expr(kd, l, at, j, arr_bit, box_tpl)
      arr_cells_exprs(rest, l, at, U32.add(j, 1), arr_bit, box_tpl, Con{ex, acc})

def arr_cells(sc: Scope, l: String, at: String, +el: IR.Lay, box_tpl: String) -> ScValOut:
  +ks = IR.lay_ks(el)
  exprs = arr_cells_exprs(ks, l, at, 0, arr_is_arr(el), box_tpl, Nil{})
  +_tmp = emit_hold(exprs, ks, C.str_to_bytes("c"), sc, Nil{})
  ScValOut{Val{ho_names(_tmp), el, False{}}, ho_sc(_tmp)}

def arr_fv_lines(ws: List<&2, String>, +fv: String, +j: U32, sc: Scope) -> Scope:
  match ws:
    case Nil{}:
      sc
    case Con{w, rest}:
      line = C.flatten_rev_chunks(Con{";", Con{w, Con{" = ", Con{"]", Con{C.u32_show(j), Con{"[", Con{fv, Nil{}}}}}}}}, SNil{})
      arr_fv_lines(rest, fv, U32.add(j, 1), sc_push(sc, line))

def arr_write_lines(ws: List<&2, String>, +arr_bit: U32, +l: String, +at: String, +j: U32, sc: Scope) -> Scope:
  match ws:
    case Nil{}:
      sc
    case Con{w, rest}:
      line = C.flatten_rev_chunks(Con{");", Con{w, Con{", ", Con{C.u32_show(j), Con{" + ", Con{at, Con{", ", Con{l, Con{", ", Con{C.u32_show(arr_bit), Con{"blk_write(e.mem, ", Nil{}}}}}}}}}}}}, SNil{})
      arr_write_lines(rest, arr_bit, l, at, U32.add(j, 1), sc_push(sc, line))

def arr_tuple_lay(el: IR.Lay) -> IR.Lay:
  IR.lay_pack(Con{IR.ArmLay{C.str_to_bytes("Tuple"), Con{IR.lay_box(), Con{el, Nil{}}}}, Nil{}})

def val_at_go(fuel: Nat, xs: List<&2, Val>) -> Val:
  match fuel xs:
    case _ Nil{}:
      Val{Con{"0", Nil{}}, IR.lay_box(), False{}}
    case 0n Con{v, _}:
      v
    case 1n+f Con{_, rest}:
      val_at_go(f, rest)

def val_at(xs: List<&2, Val>, idx: U32) -> Val:
  val_at_go(U32.to_nat(idx), xs)

def arr_at_expr(is_raw: Bool, a: String, idx_w: String, lgs: U32) -> String:
  match is_raw:
    case True{}:
      C.flatten_rev_chunks(Con{")", Con{C.u32_show(lgs), Con{" << ", Con{idx_w, Con{"((u32)", Nil{}}}}}}, SNil{})
    case False{}:
      C.flatten_rev_chunks(Con{")", Con{C.u32_show(lgs), Con{", ", Con{idx_w, Con{", ", Con{a, Con{"blk_at(", Nil{}}}}}}}}, SNil{})

def arr_box_tpl(is_get: Bool) -> String:
  match is_get:
    case True{}:
      "blk_keep(e, $0)"
    case False{}:
      "e.mem[$0]"

def arr_leaf(sc: Scope, +s: String, el: IR.Lay) -> ScValOut:
  l_expr = C.flatten_rev_chunks(Con{")", Con{s, Con{"blk_loc(e.mem, ", Nil{}}}}, SNil{})
  box_tpl = C.flatten_rev_chunks(Con{"e.mem[$0]", Con{") ? blk_keep(e, $0) : ", Con{s, Con{"blk_shr(", Nil{}}}}}, SNil{})
  +_tmp = arr_cells(sc, l_expr, "0", el, box_tpl)
  free_l = C.flatten_rev_chunks(Con{");", Con{s, Con{"blk_free(e, ", Nil{}}}}, SNil{})
  ScValOut{svo_v(_tmp), sc_push(svo_sc(_tmp), free_l)}

# ---- Static String Literal Direct Builder ----

def emit_lit_str_go(cs_rev: List<&2, U32>, ce: CEmit, tail_s: String, +cid_scon: String) -> CeIdOut:
  match cs_rev:
    case Nil{}:
      CeIdOut{tail_s, ce}
    case Con{c, rest}:
      c_str = IR.str_app(C.u32_show(c), "ull")
      +_tmp = ce_stat_add(ce, Con{c_str, Con{tail_s, Nil{}}})
      node_s = C.flatten_rev_chunks(Con{")", Con{C.u32_show(cs_at(_tmp)), Con{"STAT_OFF + ", Con{", ", Con{cid_scon, Con{"term_ctr(", Nil{}}}}}}}, SNil{})
      emit_lit_str_go(rest, cs_ce(_tmp), node_s, cid_scon)

def emit_lit_str(ce: CEmit, cs: List<&2, U32>) -> CeIdOut:
  +_tmp1 = ce_cid(ce, C.str_to_bytes("SNil"))
  snil = C.flatten_rev_chunks(Con{", 0)", Con{ci_id(_tmp1), Con{"term_pak(", Nil{}}}}, SNil{})
  +_tmp2 = ce_cid(ci_ce(_tmp1), C.str_to_bytes("SCon"))
  emit_lit_str_go(C.rev_u32(cs, Nil{}), ci_ce(_tmp2), snil, ci_id(_tmp2))

# ---- Pattern Match Helpers: mat_arms, Nat rows, U32/F32 lit rows ----

def rev_matarms(xs: List<&2, MatArm>, acc: List<&2, MatArm>) -> List<&2, MatArm>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_matarms(rest, Con{x, acc})

def ma_arms(o: MatArmsOut) -> List<&2, MatArm>:
  match o:
    case MatArmsOut{a, _}:
      a

def ma_end(o: MatArmsOut) -> C.CTerm:
  match o:
    case MatArmsOut{_, e}:
      e

type MatUnwrapSt is Data:
  MACont{cur: C.CTerm, acc: List<&2, MatArm>}
  MADone{out: MatArmsOut}

def mat_unwrap(fuel: Nat, t: C.CTerm) -> Maybe<&2, C.CTerm>:
  match fuel t:
    case 0n _:
      None{}
    case 1n+f C.CAnn{x, _}:
      mat_unwrap(f, x)
    case 1n+f C.CVar{_, _, _, Some{rv}}:
      mat_unwrap(f, rv)
    case 1n+f C.CMat{k, h, m}:
      Some{C.CMat{k, h, m}}
    case _ _:
      None{}

def mat_arms_step(mu: Maybe<&2, C.CTerm>, cur0: C.CTerm, acc: List<&2, MatArm>) -> MatUnwrapSt:
  match mu:
    case Some{C.CMat{k, h, m}}:
      MACont{m, Con{MatArm{k, h}, acc}}
    case _:
      MADone{MatArmsOut{rev_matarms(acc, Nil{}), cur0}}

def mat_arms_loop(fuel: Nat, st: MatUnwrapSt) -> MatArmsOut:
  match fuel st:
    case _ MADone{o}:
      o
    case 0n MACont{cur, acc}:
      MatArmsOut{rev_matarms(acc, Nil{}), cur}
    case 1n+f MACont{+cur0, acc}:
      mat_arms_loop(f, mat_arms_step(mat_unwrap(32n, cur0), cur0, acc))

def mat_arms(t: C.CTerm) -> MatArmsOut:
  mat_arms_loop(512n, MACont{t, Nil{}})

def fma_step(rest: List<&2, MatArm>, eq: Bool, ah: C.CTerm, +k: List<&2, U32>) -> Maybe<&2, C.CTerm>:
  match rest eq:
    case _ True{}:
      Some{ah}
    case Nil{} False{}:
      None{}
    case Con{MatArm{ak2, ah2}, r2} False{}:
      fma_step(r2, C.u32_list_eq(ak2, k), ah2, k)

def find_mat_arm(arms: List<&2, MatArm>, +k: List<&2, U32>) -> Maybe<&2, C.CTerm>:
  match arms:
    case Nil{}:
      None{}
    case Con{MatArm{ak, ah}, rest}:
      fma_step(rest, C.u32_list_eq(ak, k), ah, k)

def rev_matrows(xs: List<&2, MatRow>, acc: List<&2, MatRow>) -> List<&2, MatRow>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_matrows(rest, Con{x, acc})

# Replace occurrences of `back_key` (the reconstructed scrutinee) with `self_tm`

def rs_arm(o: RepSelfOut) -> C.CTerm:
  match o:
    case RepSelfOut{a, _}:
      a

def rs_flds(o: RepSelfOut) -> U32:
  match o:
    case RepSelfOut{_, f}:
      f

def mk_succ_n(fuel: Nat, base: C.CTerm) -> C.CTerm:
  match fuel:
    case 0n:
      base
    case 1n+f:
      mk_succ_n(f, C.CCtr{C.str_to_bytes("Succ"), Con{base, Nil{}}})

def mk_word_back_go(fuel: Nat, +bits: U32, +val: U32, w: C.CTerm) -> C.CTerm:
  match fuel:
    case 0n:
      w
    case 1n+f:
      +i = U32.sub(bits, 1)
      bit = U32.is_ne(U32.and(U32.shrn(val, U32.to_nat(i)), 1), 0)
      bc : C.CTerm = C.CCtr{FL.bool_ctr_name(bit), Nil{}}
      mk_word_back_go(f, i, val, C.CCtr{C.str_to_bytes("WCon"), Con{bc, Con{w, Nil{}}}})

def mk_word_back_w0(ps: List<&2, C.CTerm>) -> C.CTerm:
  match ps:
    case Con{p0, Con{p1, Nil{}}}:
      C.CCtr{C.str_to_bytes("WCon"), Con{p0, Con{p1, Nil{}}}}
    case Con{p0, _}:
      p0
    case Nil{}:
      IR.dummy_term()

def mk_word_back(adt_k: List<&2, U32>, +bits: U32, val: U32, ps: List<&2, C.CTerm>) -> C.CTerm:
  C.CCtr{adt_k, Con{mk_word_back_go(U32.to_nat(bits), bits, val, mk_word_back_w0(ps)), Nil{}}}

# Peel up to n leading lambdas, return (var_ids, var_terms, body)

def pl_ids(o: PeelLamsOut) -> List<&2, U32>:
  match o:
    case PeelLamsOut{i, _, _}:
      i

def pl_vs(o: PeelLamsOut) -> List<&2, C.CTerm>:
  match o:
    case PeelLamsOut{_, v, _}:
      v

def pl_body(o: PeelLamsOut) -> C.CTerm:
  match o:
    case PeelLamsOut{_, _, b}:
      b

type PeelLamSt is Data:
  PLCont{need: U32, t: C.CTerm, aids: List<&2, U32>, avs: List<&2, C.CTerm>}
  PLDone{out: PeelLamsOut}

def peel_lams_step(is_z: Bool, t: C.CTerm, need: U32, aids: List<&2, U32>, avs: List<&2, C.CTerm>) -> PeelLamSt:
  match is_z t:
    case True{} _:
      PLDone{PeelLamsOut{C.rev_u32(aids, Nil{}), C.rev_cterms(avs, Nil{}), t}}
    case False{} C.CAnn{x, _}:
      PLCont{need, x, aids, avs}
    case False{} C.CLam{k, +i, _, body}:
      PLCont{U32.sub(need, 1), body, Con{i, aids}, Con{C.CVar{k, i, False{}, None{}}, avs}}
    case False{} other:
      PLDone{PeelLamsOut{C.rev_u32(aids, Nil{}), C.rev_cterms(avs, Nil{}), other}}

def peel_lams_loop(fuel: Nat, st: PeelLamSt) -> PeelLamsOut:
  match fuel st:
    case _ PLDone{o}:
      o
    case 0n PLCont{_, t, aids, avs}:
      PeelLamsOut{C.rev_u32(aids, Nil{}), C.rev_cterms(avs, Nil{}), t}
    case 1n+f PLCont{+need, t, aids, avs}:
      peel_lams_loop(f, peel_lams_step(U32.is_eq(need, 0), t, need, aids, avs))

def peel_lams_go(fuel: Nat, need: U32, t: C.CTerm, aids: List<&2, U32>, avs: List<&2, C.CTerm>) -> PeelLamsOut:
  peel_lams_loop(fuel, PLCont{need, t, aids, avs})

# CEK replace any subterm matching `target_key` (only checked on CCtr nodes!) with `repl`

def rep_ctr_if(eq: Bool, k: List<&2, U32>, xs: List<&2, C.CTerm>, repl: C.CTerm, ks: List<&2, RepK>) -> RepMach:
  match eq:
    case True{}:
      RMRun{RepRet{repl}, ks}
    case False{}:
      RMRun{RepList{xs, Nil{}}, Con{RKCtr{k}, ks}}

def rep_step(+tkey: List<&2, U32>, +repl: C.CTerm, st: RepSt, ks: List<&2, RepK>) -> RepMach:
  match st:
    case RepTerm{t}:
      match t:
        case C.CCtr{+k, +xs}:
          eq = C.u32_list_eq(IR.term_key(C.CCtr{k, xs}), tkey)
          rep_ctr_if(eq, k, xs, repl, ks)
        case C.CAnn{x, T}:
          RMRun{RepTerm{x}, Con{RKAnn{T}, ks}}
        case C.CApp{f, x}:
          RMRun{RepTerm{f}, Con{RKAppF{x}, ks}}
        case C.CLam{k, i, q, body}:
          RMRun{RepTerm{body}, Con{RKLam{k, i, q}, ks}}
        case C.CMat{k, h, m}:
          RMRun{RepTerm{h}, Con{RKMatH{k, m}, ks}}
        case C.CRwt{e, p, f}:
          RMRun{RepTerm{f}, Con{RKRwt{e, p}, ks}}
        case C.CLet{lks, ids, qs, vs, body}:
          RMRun{RepList{vs, Nil{}}, Con{RKLetV{lks, ids, qs, body}, ks}}
        case other:
          RMRun{RepRet{other}, ks}
    case RepList{xs, acc}:
      match xs:
        case Nil{}:
          RMRun{RepRetL{C.rev_cterms(acc, Nil{})}, ks}
        case Con{x, rest}:
          RMRun{RepTerm{x}, Con{RKList{rest, acc}, ks}}
    case RepRet{v}:
      match ks:
        case Nil{}:
          RMDone{v}
        case Con{k, kr}:
          match k:
            case RKAnn{T}:
              RMRun{RepRet{C.CAnn{v, T}}, kr}
            case RKAppF{x}:
              RMRun{RepTerm{x}, Con{RKAppX{v}, kr}}
            case RKAppX{f}:
              RMRun{RepRet{C.CApp{f, v}}, kr}
            case RKLam{nm, i, q}:
              RMRun{RepRet{C.CLam{nm, i, q, v}}, kr}
            case RKMatH{nm, m}:
              RMRun{RepTerm{m}, Con{RKMatM{nm, v}, kr}}
            case RKMatM{nm, h}:
              RMRun{RepRet{C.CMat{nm, h, v}}, kr}
            case RKRwt{e, p}:
              RMRun{RepRet{C.CRwt{e, p, v}}, kr}
            case RKLetB{lks, ids, qs, vs}:
              RMRun{RepRet{C.CLet{lks, ids, qs, vs, v}}, kr}
            case RKList{rest, acc}:
              RMRun{RepList{rest, Con{v, acc}}, kr}
            case _:
              RMDone{v}
    case RepRetL{vs}:
      match ks:
        case Con{RKCtr{nm}, kr}:
          RMRun{RepRet{C.CCtr{nm, vs}}, kr}
        case Con{RKLetV{lks, ids, qs, body}, kr}:
          RMRun{RepTerm{body}, Con{RKLetB{lks, ids, qs, vs}, kr}}
        case _:
          RMDone{C.CEfq{}}

def rep_loop(fuel: Nat, +tkey: List<&2, U32>, +repl: C.CTerm, mach: RepMach) -> C.CTerm:
  match fuel mach:
    case _ RMDone{t}:
      t
    case 0n _:
      C.CEfq{}
    case 1n+f RMRun{st, ks}:
      rep_loop(f, tkey, repl, rep_step(tkey, repl, st, ks))

def aiu_step(rest: List<&2, U32>, hit: Bool, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +body: C.CTerm) -> Bool:
  match rest hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{i2, r2} False{}:
      aiu_step(r2, U32.is_gt(term_use_of(bk, intrs, fcache, body, i2), 0), bk, intrs, fcache, body)

def any_id_used(ids: List<&2, U32>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +body: C.CTerm) -> Bool:
  match ids:
    case Nil{}:
      False{}
    case Con{i, rest}:
      aiu_step(rest, U32.is_gt(term_use_of(bk, intrs, fcache, body, i), 0), bk, intrs, fcache, body)

def arm_self_finish(ok_drop: Bool, body2: C.CTerm, orig_rep: C.CTerm, n: U32) -> RepSelfOut:
  match ok_drop:
    case True{}:
      RepSelfOut{body2, 0}
    case False{}:
      RepSelfOut{orig_rep, n}

type NatSuccSt is Data:
  NSCont{t: C.CTerm, left: U32}
  NSDone{ok: Bool}

def nat_is_succ_n_ctr(is_s: Bool, inner: C.CTerm, left: U32) -> NatSuccSt:
  match is_s:
    case True{}:
      NSCont{inner, left}
    case False{}:
      NSDone{False{}}

def nat_is_succ_n_step(is_z: Bool, t: C.CTerm, +left: U32, pid: U32) -> NatSuccSt:
  match is_z t:
    case True{} C.CAnn{x, _}:
      NSCont{x, 0}
    case True{} C.CVar{_, i, False{}, None{}}:
      NSDone{U32.is_eq(i, pid)}
    case True{} _:
      NSDone{False{}}
    case False{} C.CAnn{x, _}:
      NSCont{x, left}
    case False{} C.CCtr{k, Con{inner, Nil{}}}:
      nat_is_succ_n_ctr(C.u32_list_eq(k, C.str_to_bytes("Succ")), inner, U32.sub(left, 1))
    case False{} _:
      NSDone{False{}}

def nat_is_succ_n_loop(fuel: Nat, st: NatSuccSt, +pid: U32) -> Bool:
  match fuel st:
    case _ NSDone{ok}:
      ok
    case 0n _:
      False{}
    case 1n+f NSCont{t, +left}:
      nat_is_succ_n_loop(f, nat_is_succ_n_step(U32.is_eq(left, 0), t, left, pid), pid)

def nat_is_succ_n_var(fuel: Nat, t: C.CTerm, left: U32, pid: U32) -> Bool:
  nat_is_succ_n_loop(fuel, NSCont{t, left}, pid)

def rep_nat_step(+val: U32, +pid: U32, +repl: C.CTerm, st: RepSt, ks: List<&2, RepK>) -> RepMach:
  match st:
    case RepTerm{t}:
      match t:
        case C.CCtr{+k, +xs}:
          eq = nat_is_succ_n_var(4096n, C.CCtr{k, xs}, val, pid)
          rep_ctr_if(eq, k, xs, repl, ks)
        case C.CAnn{x, T}:
          RMRun{RepTerm{x}, Con{RKAnn{T}, ks}}
        case C.CApp{f, x}:
          RMRun{RepTerm{f}, Con{RKAppF{x}, ks}}
        case C.CLam{k, i, q, body}:
          RMRun{RepTerm{body}, Con{RKLam{k, i, q}, ks}}
        case C.CMat{k, h, m}:
          RMRun{RepTerm{h}, Con{RKMatH{k, m}, ks}}
        case C.CRwt{e, p, f}:
          RMRun{RepTerm{f}, Con{RKRwt{e, p}, ks}}
        case C.CLet{lks, ids, qs, vs, body}:
          RMRun{RepList{vs, Nil{}}, Con{RKLetV{lks, ids, qs, body}, ks}}
        case other:
          RMRun{RepRet{other}, ks}
    case RepList{xs, acc}:
      match xs:
        case Nil{}:
          RMRun{RepRetL{C.rev_cterms(acc, Nil{})}, ks}
        case Con{x, rest}:
          RMRun{RepTerm{x}, Con{RKList{rest, acc}, ks}}
    case RepRet{v}:
      match ks:
        case Nil{}:
          RMDone{v}
        case Con{k, kr}:
          match k:
            case RKAnn{T}:
              RMRun{RepRet{C.CAnn{v, T}}, kr}
            case RKAppF{x}:
              RMRun{RepTerm{x}, Con{RKAppX{v}, kr}}
            case RKAppX{f}:
              RMRun{RepRet{C.CApp{f, v}}, kr}
            case RKLam{nm, i, q}:
              RMRun{RepRet{C.CLam{nm, i, q, v}}, kr}
            case RKMatH{nm, m}:
              RMRun{RepTerm{m}, Con{RKMatM{nm, v}, kr}}
            case RKMatM{nm, h}:
              RMRun{RepRet{C.CMat{nm, h, v}}, kr}
            case RKRwt{e, p}:
              RMRun{RepRet{C.CRwt{e, p, v}}, kr}
            case RKLetB{lks, ids, qs, vs}:
              RMRun{RepRet{C.CLet{lks, ids, qs, vs, v}}, kr}
            case RKList{rest, acc}:
              RMRun{RepList{rest, Con{v, acc}}, kr}
            case _:
              RMDone{v}
    case RepRetL{vs}:
      match ks:
        case Con{RKCtr{nm}, kr}:
          RMRun{RepRet{C.CCtr{nm, vs}}, kr}
        case Con{RKLetV{lks, ids, qs, body}, kr}:
          RMRun{RepTerm{body}, Con{RKLetB{lks, ids, qs, vs}, kr}}
        case _:
          RMDone{C.CEfq{}}

def rep_nat_loop(fuel: Nat, +val: U32, +pid: U32, +repl: C.CTerm, mach: RepMach) -> C.CTerm:
  match fuel mach:
    case _ RMDone{t}:
      t
    case 0n _:
      C.CEfq{}
    case 1n+f RMRun{st, ks}:
      rep_nat_loop(f, val, pid, repl, rep_nat_step(val, pid, repl, st, ks))

def arm_self_nat_finish(ok_drop: Bool, body2: C.CTerm, arm: C.CTerm, val: U32, pid: U32, self_tm: C.CTerm) -> RepSelfOut:
  match ok_drop:
    case True{}:
      RepSelfOut{body2, 0}
    case False{}:
      RepSelfOut{rep_nat_loop(500000n, val, pid, self_tm, RMRun{RepTerm{arm}, Nil{}}), 1}

def arm_self_nat_vs(ids: List<&2, U32>, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, arm: C.CTerm, +val: U32, +self_tm: C.CTerm, body: C.CTerm) -> RepSelfOut:
  match ids:
    case Con{+pid, Nil{}}:
      +body2 = rep_nat_loop(500000n, val, pid, self_tm, RMRun{RepTerm{body}, Nil{}})
      ok_drop = Bool.not(U32.is_gt(term_use_of(bk, intrs, fcache, body2, pid), 0))
      arm_self_nat_finish(ok_drop, body2, arm, val, pid, self_tm)
    case _:
      RepSelfOut{arm, 1}

def arm_self_nat(bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, +arm: C.CTerm, val: U32, self_tm: C.CTerm) -> RepSelfOut:
  +pl = peel_lams_go(64n, 1, arm, Nil{}, Nil{})
  arm_self_nat_vs(pl_ids(pl), bk, intrs, fcache, arm, val, self_tm, pl_body(pl))

def arm_self_w_finish(ok_drop: Bool, body2: C.CTerm, arm: C.CTerm, tkey: List<&2, U32>, self_tm: C.CTerm, n: U32) -> RepSelfOut:
  match ok_drop:
    case True{}:
      RepSelfOut{body2, 0}
    case False{}:
      RepSelfOut{rep_loop(500000n, tkey, self_tm, RMRun{RepTerm{arm}, Nil{}}), n}

def arm_self_w_if(has_all: Bool, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, arm: C.CTerm, n: U32, adt_k: List<&2, U32>, bits: U32, val: U32, +self_tm: C.CTerm, ids: List<&2, U32>, vs: List<&2, C.CTerm>, body: C.CTerm) -> RepSelfOut:
  match has_all:
    case False{}:
      RepSelfOut{arm, n}
    case True{}:
      +tkey = IR.term_key(mk_word_back(adt_k, bits, val, vs))
      +body2 = rep_loop(500000n, tkey, self_tm, RMRun{RepTerm{body}, Nil{}})
      ok_drop = Bool.not(any_id_used(ids, bk, intrs, fcache, body2))
      arm_self_w_finish(ok_drop, body2, arm, tkey, self_tm, n)

# Build Nat match rows

def arm_self_word(+bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +arm: C.CTerm, +n: U32, adt_k: List<&2, U32>, bits: U32, val: U32, +self_tm: C.CTerm) -> RepSelfOut:
  +pl = peel_lams_go(64n, n, arm, Nil{}, Nil{})
  +ids = pl_ids(pl)
  +vs = pl_vs(pl)
  has_all = U32.is_eq(C.len_u32(ids), n)
  arm_self_w_if(has_all, bk, intrs, fcache, arm, n, adt_k, bits, val, self_tm, ids, vs, pl_body(pl))

def is_mat_stripped(t: C.CTerm) -> Bool:
  match t:
    case C.CMat{_, _, _}:
      True{}
    case _:
      False{}

def is_mat_term(t: C.CTerm) -> Bool:
  is_mat_stripped(IR.term_strip(t))

def nr_succ_cont(is_m: Bool, sh: C.CTerm, +n: U32, acc1: List<&2, MatRow>, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, self_tm: C.CTerm) -> NatRowSt:
  match is_m:
    case True{}:
      NRCont{sh, U32.add(n, 1), acc1}
    case False{}:
      +n1 = U32.add(n, 1)
      +_rs = arm_self_nat(bk, intrs, fcache, sh, n1, self_tm)
      NRDone{rev_matrows(Con{MatRow{rs_arm(_rs), 0, n1, rs_flds(_rs)}, acc1}, Nil{})}

def nr_row_z(mz: Maybe<&2, C.CTerm>, end: C.CTerm, +n: U32, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, self_tm: C.CTerm) -> MatRow:
  match mz:
    case Some{zh}:
      MatRow{zh, 64, n, 0}
    case None{}:
      +_rs = arm_self_nat(bk, intrs, fcache, end, n, self_tm)
      MatRow{rs_arm(_rs), 64, n, rs_flds(_rs)}

def nr_step2(mz: Maybe<&2, C.CTerm>, ms: Maybe<&2, C.CTerm>, +end: C.CTerm, +n: U32, acc: List<&2, MatRow>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +self_tm: C.CTerm) -> NatRowSt:
  match ms:
    case Some{+sh}:
      acc1 : List<&2, MatRow> = Con{nr_row_z(mz, end, n, bk, intrs, fcache, self_tm), acc}
      nr_succ_cont(is_mat_term(sh), sh, n, acc1, bk, intrs, fcache, self_tm)
    case None{}:
      acc1 : List<&2, MatRow> = Con{nr_row_z(mz, end, n, bk, intrs, fcache, self_tm), acc}
      +_rs2 = arm_self_nat(bk, intrs, fcache, end, n, self_tm)
      NRDone{rev_matrows(Con{MatRow{rs_arm(_rs2), 0, n, rs_flds(_rs2)}, acc1}, Nil{})}

def nat_rows_loop(fuel: Nat, st: NatRowSt, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +self_tm: C.CTerm) -> List<&2, MatRow>:
  match fuel st:
    case _ NRDone{rs}:
      rs
    case 0n NRCont{_, _, acc}:
      rev_matrows(acc, Nil{})
    case 1n+f NRCont{m, n, acc}:
      +_ma = mat_arms(m)
      +arms = ma_arms(_ma)
      mz = find_mat_arm(arms, C.str_to_bytes("Zero"))
      ms = find_mat_arm(arms, C.str_to_bytes("Succ"))
      nat_rows_loop(f, nr_step2(mz, ms, ma_end(_ma), n, acc, bk, intrs, fcache, self_tm), bk, intrs, fcache, self_tm)

# Build U32/F32 literal match rows (CEK tree walk over WCon/True/False)

def li_len_arms_go(xs: List<&2, MatArm>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      li_len_arms_go(rest, U32.add(acc, 1))

def li_push_bit_arms(arms: List<&2, MatArm>, +bits: U32, +val: U32, +sub_cov: Maybe<&2, List<&2, U32>>, stk: List<&2, LitItem>) -> List<&2, LitItem>:
  match arms:
    case Nil{}:
      stk
    case Con{MatArm{ck, ah}, rest}:
      add_v = IR.pick_u32(C.u32_list_eq(ck, C.str_to_bytes("True")), U32.shln(1, U32.to_nat(bits)), 0)
      Con{LIWalk{ah, U32.add(bits, 1), U32.add(val, add_v), sub_cov}, li_push_bit_arms(rest, bits, val, sub_cov, stk)}

def li_same_cov(mcov: Maybe<&2, List<&2, U32>>, key: List<&2, U32>) -> Bool:
  match mcov:
    case None{}:
      False{}
    case Some{ck}:
      C.u32_list_eq(ck, key)

def pick_cov(own: Bool, end_key: List<&2, U32>, cov_key: Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match own:
    case True{}:
      Some{end_key}
    case False{}:
      cov_key

def push_own_row(own: Bool, row: MatRow, stk: List<&2, LitItem>) -> List<&2, LitItem>:
  match own:
    case True{}:
      Con{LIPush{row}, stk}
    case False{}:
      stk

def li_walk_inner2(has_h: Bool, inner_t: C.CTerm, +bits: U32, +val: U32, cov_key: Maybe<&2, List<&2, U32>>, rest_stk: List<&2, LitItem>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +adt_k: List<&2, U32>, +self_tm: C.CTerm) -> List<&2, LitItem>:
  +_ma = mat_arms(inner_t)
  +arms = ma_arms(_ma)
  end = ma_end(_ma)
  lt2 = U32.is_lt(li_len_arms_go(arms, 0), 2)
  n_flds = IR.pick_u32(has_h, 2, 1)
  +_rs = arm_self_word(bk, intrs, fcache, end, n_flds, adt_k, bits, val, self_tm)
  +arm_s = rs_arm(_rs)
  flds_s = rs_flds(_rs)
  +end_key = IR.term_key(arm_s)
  +cov2 = cov_key
  +own = Bool.and(lt2, Bool.not(li_same_cov(cov2, end_key)))
  sub_cov = pick_cov(own, end_key, cov2)
  stk1 = push_own_row(own, MatRow{arm_s, bits, val, flds_s}, rest_stk)
  li_push_bit_arms(arms, bits, val, sub_cov, stk1)

def li_walk_hit32(is32: Bool, h: C.CTerm, bits: U32, val: U32, cov_key: Maybe<&2, List<&2, U32>>, rest_stk: List<&2, LitItem>, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, adt_k: List<&2, U32>, self_tm: C.CTerm) -> List<&2, LitItem>:
  match is32:
    case True{}:
      Con{LIPush{MatRow{h, bits, val, 0}}, rest_stk}
    case False{}:
      li_walk_inner2(True{}, h, bits, val, cov_key, rest_stk, bk, intrs, fcache, adt_k, self_tm)

def li_walk_top_arms(arms: List<&2, MatArm>, t: C.CTerm, +bits: U32, val: U32, cov_key: Maybe<&2, List<&2, U32>>, rest_stk: List<&2, LitItem>, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, adt_k: List<&2, U32>, self_tm: C.CTerm) -> List<&2, LitItem>:
  match arms:
    case Con{MatArm{_, h}, _}:
      li_walk_hit32(U32.is_eq(bits, 32), h, bits, val, cov_key, rest_stk, bk, intrs, fcache, adt_k, self_tm)
    case Nil{}:
      li_walk_inner2(False{}, t, bits, val, cov_key, rest_stk, bk, intrs, fcache, adt_k, self_tm)

def li_walk_top(+t: C.CTerm, bits: U32, val: U32, cov_key: Maybe<&2, List<&2, U32>>, rest_stk: List<&2, LitItem>, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, adt_k: List<&2, U32>, self_tm: C.CTerm) -> List<&2, LitItem>:
  li_walk_top_arms(ma_arms(mat_arms(t)), t, bits, val, cov_key, rest_stk, bk, intrs, fcache, adt_k, self_tm)

def mat_lits_loop(fuel: Nat, stk: List<&2, LitItem>, acc: List<&2, MatRow>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +adt_k: List<&2, U32>, +self_tm: C.CTerm) -> List<&2, MatRow>:
  match fuel stk:
    case 0n _:
      rev_matrows(acc, Nil{})
    case _ Nil{}:
      rev_matrows(acc, Nil{})
    case 1n+f Con{LIPush{r}, rest}:
      mat_lits_loop(f, rest, Con{r, acc}, bk, intrs, fcache, adt_k, self_tm)
    case 1n+f Con{LIWalk{t, bits, val, cov}, rest}:
      stk2 = li_walk_top(t, bits, val, cov, rest, bk, intrs, fcache, adt_k, self_tm)
      mat_lits_loop(f, stk2, acc, bk, intrs, fcache, adt_k, self_tm)

def mat_lits_hd(arms: List<&2, MatArm>, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, adt_k: List<&2, U32>, self_tm: C.CTerm) -> List<&2, MatRow>:
  match arms:
    case Con{MatArm{_, h0}, _}:
      mat_lits_loop(200000n, Con{LIWalk{h0, 0, 0, None{}}, Nil{}}, Nil{}, bk, intrs, fcache, adt_k, self_tm)
    case Nil{}:
      Nil{}

def mat_lits(x: C.CTerm, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, adt_k: List<&2, U32>, self_tm: C.CTerm) -> List<&2, MatRow>:
  mat_lits_hd(ma_arms(mat_arms(x)), bk, intrs, fcache, adt_k, self_tm)

def lits_cond_if(ge32: Bool, w: String, bits: U32, val: U32) -> String:
  match ge32:
    case True{}:
      C.flatten_rev_chunks(Con{C.u32_show(val), Con{" == ", Con{w, Nil{}}}}, SNil{})
    case False{}:
      mask = U32.sub(U32.shln(1, U32.to_nat(bits)), 1)
      C.flatten_rev_chunks(Con{C.u32_show(val), Con{") == ", Con{C.u32_show(mask), Con{" & ", Con{w, Con{"(", Nil{}}}}}}}, SNil{})

def lits_cond(w: String, +bits: U32, val: U32) -> String:
  lits_cond_if(U32.is_ge(bits, 32), w, bits, val)

def is_efq_stripped(t: C.CTerm) -> Bool:
  match t:
    case C.CEfq{}:
      True{}
    case _:
      False{}

def is_efq_term(t: C.CTerm) -> Bool:
  is_efq_stripped(IR.term_strip(t))

def len_cctrs_go(cs: List<&2, C.CCtrInfo>, acc: U32) -> U32:
  match cs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_cctrs_go(rest, U32.add(acc, 1))

def adt_ctr_cnt_tld(mt: Maybe<&2, C.CTLD>) -> U32:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      len_cctrs_go(ctrs, 0)
    case _:
      0

def adt_ctr_count(bk: C.CBook, k: List<&2, U32>) -> U32:
  adt_ctr_cnt_tld(C.nm_get(C.CTLD, IR.bk_tlds(bk), k))

def app_matarms(xs: List<&2, MatArm>, ys: List<&2, MatArm>) -> List<&2, MatArm>:
  rev_matarms(rev_matarms(xs, Nil{}), ys)

def mat_ctrs_pick(is_io: Bool, not_efq: Bool, need_def: Bool, arms: List<&2, MatArm>, end: C.CTerm) -> List<&2, MatArm>:
  match is_io not_efq need_def:
    case True{} True{} _:
      app_matarms(arms, Con{MatArm{C.str_to_bytes("_"), end}, Con{MatArm{Nil{}, C.CEfq{}}, Nil{}}})
    case True{} False{} _:
      app_matarms(arms, Con{MatArm{Nil{}, end}, Nil{}})
    case False{} _ True{}:
      app_matarms(arms, Con{MatArm{Nil{}, end}, Nil{}})
    case False{} _ False{}:
      arms

def mat_ctrs(bk: C.CBook, x: C.CTerm, +adt_k: List<&2, U32>) -> List<&2, MatArm>:
  +_ma = mat_arms(x)
  +arms = ma_arms(_ma)
  +end = ma_end(_ma)
  +is_io = C.u32_list_eq(adt_k, C.str_to_bytes("IO.OP"))
  not_efq = Bool.not(is_efq_term(end))
  need_def = U32.is_lt(li_len_arms_go(arms, 0), adt_ctr_count(bk, adt_k))
  mat_ctrs_pick(is_io, not_efq, need_def, arms, end)

# ---- Segment Opening, Closure Creation, Jump & Put Emission ----

def seg_clo(ce: CEmit, sc: Scope, +fid: String, +words: List<&2, String>) -> StrOut:
  match words:
    case Nil{}:
      ce1 = ce_add_clo(ce, fid)
      sc1 = sc_add_ref(sc, fid)
      res = C.flatten_rev_chunks(Con{", 0)", Con{fid, Con{"term_clo(", Nil{}}}}, SNil{})
      StrOut{res, sc1, ce1}
    case _:
      ce1 = ce_add_clo(ce, fid)
      sc1 = sc_add_ref(sc, fid)
      cls = IR.cls_fit(len_strs(words))
      alloc = C.flatten_rev_chunks(Con{")", Con{C.u32_show(cls), Con{"heap_alloc(e, ", Nil{}}}}, SNil{})
      +_tmp = node_fill(sc1, C.str_to_bytes("nd"), alloc, words, False{})
      res = C.flatten_rev_chunks(Con{")", Con{lo_name(_tmp), Con{", ", Con{fid, Con{"term_clo(", Nil{}}}}}}, SNil{})
      StrOut{res, lo_sc(_tmp), ce1}

def emit_task(sc: Scope, +fid: String, rem: U32, words: List<&2, String>, cont: String, idx_s: String) -> LocalOut:
  sc1 = sc_add_ref(sc, fid)
  alloc = C.flatten_rev_chunks(Con{")", Con{C.u32_show(rem), Con{", ", Con{idx_s, Con{", ", Con{cont, Con{", ", Con{fid, Con{"task_node(e, ", Nil{}}}}}}}}}}, SNil{})
  node_fill(sc1, C.str_to_bytes("t"), alloc, words, False{})

def emit_r_assigns(args: List<&2, String>, +i: U32, sc: Scope) -> Scope:
  match args:
    case Nil{}:
      sc
    case Con{a, rest}:
      line = C.flatten_rev_chunks(Con{";", Con{a, Con{" = ", Con{C.u32_show(i), Con{"r", Nil{}}}}}}, SNil{})
      emit_r_assigns(rest, U32.add(i, 1), sc_push(sc, line))

def emit_p_assigns(ps: List<&2, String>, +i: U32, sc: Scope) -> Scope:
  match ps:
    case Nil{}:
      sc
    case Con{p, rest}:
      line = C.flatten_rev_chunks(Con{";", Con{C.u32_show(i), Con{" = r", Con{p, Nil{}}}}}, SNil{})
      emit_p_assigns(rest, U32.add(i, 1), sc_push(sc, line))

def seg_def_k(seg: Seg) -> List<&2, U32>:
  match seg:
    case Seg{_, dk, _, _, _, _, _, _, _, _, _, _, _, _}:
      dk

def seg_fid_of(seg: Seg) -> String:
  match seg:
    case Seg{f, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      f

def seg_ret_of(seg: Seg) -> IR.Lay:
  match seg:
    case Seg{_, _, r, _, _, _, _, _, _, _, _, _, _, _}:
      r

def seg_params_of(seg: Seg) -> List<&2, String>:
  match seg:
    case Seg{_, _, _, _, ps, _, _, _, _, _, _, _, _, _}:
      ps

def jump_cond_str(bang: Bool, fid: String) -> String:
  match bang:
    case True{}:
      "!seq"
    case False{}:
      C.flatten_rev_chunks(Con{")", Con{fid, Con{"!DEVICE && !seq && fid_nofk(", Nil{}}}}, SNil{})

def emit_jump_offload2(do_off: Bool, bang: Bool, +fid: String, args: List<&2, String>, sc: Scope) -> Scope:
  match do_off:
    case False{}:
      sc
    case True{}:
      cond = jump_cond_str(bang, fid)
      sc1 = sc_inc_tab(sc_push(sc, C.flatten_rev_chunks(Con{") {", Con{cond, Con{"if (", Nil{}}}}, SNil{})))
      +_tmp = emit_task(sc1, fid, 0, args, "WL_CONT", "WL_IDX")
      ret_l = C.flatten_rev_chunks(Con{");", Con{lo_name(_tmp), Con{", ", Con{fid, Con{"return term_tsk(", Nil{}}}}}}, SNil{})
      sc_push(sc_dec_tab(sc_push(lo_sc(_tmp), ret_l)), "}")

def emit_jump_tail(is_self: Bool, +fid: String, sc: Scope) -> Scope:
  match is_self:
    case False{}:
      sc1 = sc_add_ref(sc, fid)
      sc_push(sc1, C.flatten_rev_chunks(Con{");", Con{fid, Con{"WL_JMP(", Nil{}}}}, SNil{}))
    case True{}:
      +sc0 = sc
      +seg1 = seg_mark_spin(sc_seg(sc0))
      sc1 = sc_set_seg(sc0, seg1)
      sc2 = emit_p_assigns(seg_params_of(seg1), 0, sc1)
      sc_push(sc2, C.flatten_rev_chunks(Con{");", Con{seg_fid_of(seg1), Con{"WL_AGAIN(", Nil{}}}}, SNil{}))

def emit_jump_fid(is_self: Bool, ce: CEmit, k: List<&2, U32>, cur_fid: String) -> CeIdOut:
  match is_self:
    case True{}:
      CeIdOut{cur_fid, ce}
    case False{}:
      ce_fid(ce, k)

def emit_jump(ce: CEmit, sc: Scope, +args: List<&2, String>, +k: List<&2, U32>, +bang: Bool) -> ScCeOut:
  +sc0 = sc
  +seg0 = sc_seg(sc0)
  +is_self = C.u32_list_eq(seg_def_k(seg0), k)
  +_tmp = emit_jump_fid(is_self, ce, k, seg_fid_of(seg0))
  +fid = ci_id(_tmp)
  +ce1 = ci_ce(_tmp)
  +opt = ce_opt(ce1)
  sc1 = sc_set_seg(sc0, seg_mark_fork(seg0, bang))
  can_seq0 = Bool.and(opt_has_any_fork(opt), Bool.or(seg_is_clo(seg0), C.nm_has(Unit, opt_forkys(opt), sc_def_k(sc0))))
  do_off = Bool.or(bang, Bool.and(Bool.not(is_self), can_seq0))
  sc2 = emit_jump_offload2(do_off, bang, fid, args, sc1)
  sc3 = emit_r_assigns(args, 0, sc2)
  sc4 = emit_jump_tail(is_self, fid, sc3)
  ScCeOut{sc4, ce1}

def sco_sc(o: ScCeOut) -> Scope:
  match o:
    case ScCeOut{s, _}:
      s

def sco_ce(o: ScCeOut) -> CEmit:
  match o:
    case ScCeOut{_, c}:
      c

def rev_livecaps(xs: List<&2, LiveCap>, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_livecaps(rest, Con{x, acc})

def soo_sc(o: SegOpenOut) -> Scope:
  match o:
    case SegOpenOut{s, _}:
      s

def soo_rv(o: SegOpenOut) -> Val:
  match o:
    case SegOpenOut{_, v}:
      v

def fresh_ws_for_lay(ks: List<&2, IR.WKind>, +k: List<&2, U32>, sc: Scope, acc: List<&2, String>) -> HoldOut:
  match ks:
    case Nil{}:
      HoldOut{C.rev_strs(acc, Nil{}), sc}
    case Con{_, rest}:
      +_tmp = name_local(sc, k)
      fresh_ws_for_lay(rest, k, lo_sc(_tmp), Con{lo_name(_tmp), acc})

def fco_vals(o: FreshCapsOut) -> List<&2, Val>:
  match o:
    case FreshCapsOut{v, _, _, _}:
      v

def fco_ps(o: FreshCapsOut) -> List<&2, String>:
  match o:
    case FreshCapsOut{_, p, _, _}:
      p

def fco_ks(o: FreshCapsOut) -> List<&2, IR.WKind>:
  match o:
    case FreshCapsOut{_, _, k, _}:
      k

def fco_sc(o: FreshCapsOut) -> Scope:
  match o:
    case FreshCapsOut{_, _, _, s}:
      s

def local_orig_got(m: Maybe<&2, List<&2, U32>>) -> List<&2, U32>:
  match m:
    case Some{nm}:
      nm
    case None{}:
      C.str_to_bytes("v")

def local_orig_name(locals: C.NameMap<List<&2, U32>>, w: String) -> List<&2, U32>:
  local_orig_got(C.nm_get(List<&2, U32>, locals, C.str_to_bytes(w)))

def fresh_ws_from_old(old_ws: List<&2, String>, +old_locals: C.NameMap<List<&2, U32>>, sc: Scope, acc: List<&2, String>) -> HoldOut:
  match old_ws:
    case Nil{}:
      HoldOut{C.rev_strs(acc, Nil{}), sc}
    case Con{w, rest}:
      nm = local_orig_name(old_locals, w)
      +_tmp = name_local(sc, nm)
      fresh_ws_from_old(rest, old_locals, lo_sc(_tmp), Con{lo_name(_tmp), acc})

def fresh_caps_go(caps: List<&2, LiveCap>, +old_locals: C.NameMap<List<&2, U32>>, sc: Scope, av: List<&2, Val>, ap: List<&2, String>, ak: List<&2, IR.WKind>) -> FreshCapsOut:
  match caps:
    case Nil{}:
      FreshCapsOut{rev_vals(av, Nil{}), C.rev_strs(ap, Nil{}), IR.rev_kinds(ak, Nil{}), sc}
    case Con{LiveCap{_, Bind{Val{ws, +lay, _}, _, _}}, rest}:
      +_tmp = fresh_ws_from_old(ws, old_locals, sc, Nil{})
      +nws = ho_names(_tmp)
      fresh_caps_go(rest, old_locals, ho_sc(_tmp), Con{Val{nws, lay, False{}}, av}, C.rev_strs(nws, ap), IR.rev_kinds(IR.lay_ks(lay), ak))

def bind_caps_go(caps: List<&2, LiveCap>, vals: List<&2, Val>, +ce: CEmit, sc: Scope, +rest: List<&2, C.CTerm>) -> Scope:
  match caps vals:
    case Con{LiveCap{pid, Bind{_, _, ty}}, cr} Con{v, vr}:
      bind_caps_go(cr, vr, ce, bind_uses(ce, sc, pid, v, rest, ty), rest)
    case _ _:
      sc

def sc_locals(sc: Scope) -> C.NameMap<List<&2, U32>>:
  match sc:
    case Scope{_, _, lo, _, _, _, _, _}:
      lo

def sc_fresh(sc: Scope) -> C.NameMap<U32>:
  match sc:
    case Scope{_, fr, _, _, _, _, _, _}:
      fr

def seg_open_kind(+ce: CEmit, +old_sc: Scope, +fid: String, +seg_def: List<&2, U32>, +ret: IR.Lay, +has_frame: Bool, +frame_pop: U32, +frame_at: List<&2, FrameAt>, +caps: List<&2, LiveCap>, +res_nm: List<&2, U32>, +res_lay: IR.Lay, +rest: List<&2, C.CTerm>, +kind: SegKind) -> SegOpenOut:
  dummy_seg = seg_new_kind(fid, seg_def, ret, Nil{}, Nil{}, has_frame, frame_pop, frame_at, kind)
  sc0 : Scope = Scope{dummy_seg, sc_fresh(old_sc), sc_locals(old_sc), Nil{}, C.ITEmp{}, Nil{}, Nil{}, sc_def_k(old_sc)}
  +_tmp1 = fresh_caps_go(caps, sc_locals(old_sc), sc0, Nil{}, Nil{}, Nil{})
  +_tmp2 = fresh_ws_for_lay(IR.lay_ks(res_lay), res_nm, fco_sc(_tmp1), Nil{})
  +rws = ho_names(_tmp2)
  sc1 = ho_sc(_tmp2)
  all_ps = app_strs(fco_ps(_tmp1), rws)
  all_ks = IR.app_kinds(fco_ks(_tmp1), IR.lay_ks(res_lay))
  real_seg = seg_new_kind(fid, seg_def, ret, all_ps, all_ks, has_frame, frame_pop, frame_at, kind)
  sc2 = bind_caps_go(caps, fco_vals(_tmp1), ce, sc_set_seg(sc1, real_seg), rest)
  SegOpenOut{sc2, Val{rws, res_lay, False{}}}

def seg_open(ce: CEmit, old_sc: Scope, fid: String, seg_def: List<&2, U32>, ret: IR.Lay, has_frame: Bool, frame_pop: U32, frame_at: List<&2, FrameAt>, caps: List<&2, LiveCap>, res_nm: List<&2, U32>, res_lay: IR.Lay, rest: List<&2, C.CTerm>) -> SegOpenOut:
  seg_open_kind(ce, old_sc, fid, seg_def, ret, has_frame, frame_pop, frame_at, caps, res_nm, res_lay, rest, SKDef{})

# Emit word bit extraction for raw Word match on U32/F32

def mk_word_bits_go(fuel: Nat, +sw: String, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      C.rev_strs(acc, Nil{})
    case 1n+f:
      ex = C.flatten_rev_chunks(Con{") & 1)", Con{C.u32_show(i), Con{" >> ", Con{sw, Con{"((", Nil{}}}}}}, SNil{})
      mk_word_bits_go(f, sw, U32.add(i, 1), Con{ex, acc})

def peel_word_val_go(fuel: Nat, v: Val) -> Val:
  match fuel:
    case 0n:
      v
    case 1n+f:
      peel_word_val_go(f, val_at(val_arm0(v), 1))

def hd_lay_box(ls: List<&2, IR.Lay>) -> IR.Lay:
  match ls:
    case Con{l0, _}:
      l0
    case Nil{}:
      IR.lay_box()

def word_row_vals_pick(is_z: Bool, is_one: Bool, sw: String, node: IR.Lay, bits: U32) -> List<&2, Val>:
  match is_z is_one:
    case True{} _:
      Nil{}
    case False{} True{}:
      +node2 = node
      wlay = hd_lay_box(node_arm_lays(node2))
      ws = mk_word_bits_go(U32.to_nat(IR.len_kinds(IR.lay_ks(node2))), sw, 0, Nil{})
      Con{peel_word_val_go(U32.to_nat(bits), Val{ws, wlay, False{}}), Nil{}}
    case False{} False{}:
      +node2 = node
      wlay = hd_lay_box(node_arm_lays(node2))
      ws = mk_word_bits_go(U32.to_nat(IR.len_kinds(IR.lay_ks(node2))), sw, 0, Nil{})
      val_arm0(peel_word_val_go(U32.to_nat(bits), Val{ws, wlay, False{}}))

def word_row_vals2(sw: String, node: IR.Lay, bits: U32, +flds: U32) -> List<&2, Val>:
  word_row_vals_pick(U32.is_eq(flds, 0), U32.is_eq(flds, 1), sw, node, bits)

def nat_row_vals(is_z: Bool, sw: String, n: U32, lay: IR.Lay) -> List<&2, Val>:
  match is_z:
    case True{}:
      Nil{}
    case False{}:
      ex = C.flatten_rev_chunks(Con{")", Con{C.u32_show(n), Con{" - ", Con{sw, Con{"(", Nil{}}}}}}, SNil{})
      Con{Val{Con{ex, Nil{}}, lay, False{}}, Nil{}}

# ---- Unified CEK Emitter Types & Machine ----

def rev_mbs(xs: List<&2, MatBranch>, acc: List<&2, MatBranch>) -> List<&2, MatBranch>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_mbs(rest, Con{x, acc})

def is_nil_mbs(xs: List<&2, MatBranch>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case _:
      False{}

def rev_fis(xs: List<&2, ForkItem>, acc: List<&2, ForkItem>) -> List<&2, ForkItem>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_fis(rest, Con{x, acc})

def app_vals(xs: List<&2, Val>, ys: List<&2, Val>) -> List<&2, Val>:
  rev_vals(rev_vals(xs, Nil{}), ys)

def rev_mlays(xs: List<&2, Maybe<&2, IR.Lay>>, acc: List<&2, Maybe<&2, IR.Lay>>) -> List<&2, Maybe<&2, IR.Lay>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_mlays(rest, Con{x, acc})

def map_some_lays(ls: List<&2, IR.Lay>, acc: List<&2, Maybe<&2, IR.Lay>>) -> List<&2, Maybe<&2, IR.Lay>>:
  match ls:
    case Nil{}:
      rev_mlays(acc, Nil{})
    case Con{l, rest}:
      map_some_lays(rest, Con{Some{l}, acc})

def rev_mtys(xs: List<&2, Maybe<&2, C.CTerm>>, acc: List<&2, Maybe<&2, C.CTerm>>) -> List<&2, Maybe<&2, C.CTerm>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_mtys(rest, Con{x, acc})

def map_some_tys(ts: List<&2, C.CTerm>, acc: List<&2, Maybe<&2, C.CTerm>>) -> List<&2, Maybe<&2, C.CTerm>>:
  match ts:
    case Nil{}:
      rev_mtys(acc, Nil{})
    case Con{t, rest}:
      map_some_tys(rest, Con{Some{t}, acc})

def hd_mlay(xs: List<&2, Maybe<&2, IR.Lay>>) -> Maybe<&2, IR.Lay>:
  match xs:
    case Con{x, _}:
      x
    case Nil{}:
      None{}

def tl_mlay(xs: List<&2, Maybe<&2, IR.Lay>>) -> List<&2, Maybe<&2, IR.Lay>>:
  match xs:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

def hd_mty(xs: List<&2, Maybe<&2, C.CTerm>>) -> Maybe<&2, C.CTerm>:
  match xs:
    case Con{x, _}:
      x
    case Nil{}:
      None{}

def tl_mty(xs: List<&2, Maybe<&2, C.CTerm>>) -> List<&2, Maybe<&2, C.CTerm>>:
  match xs:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

# Clean version returning (ws, sc, ce)

def wo_ws(o: WsOut) -> List<&2, String>:
  match o:
    case WsOut{w, _, _}:
      w

def wo_sc(o: WsOut) -> Scope:
  match o:
    case WsOut{_, s, _}:
      s

def wo_ce(o: WsOut) -> CEmit:
  match o:
    case WsOut{_, _, c}:
      c

def op_bare_s(t: C.CTerm) -> Bool:
  match t:
    case C.CVar{_, _, _, _}:
      True{}
    case C.CLitU32{_}:
      True{}
    case C.CLitF32{_}:
      True{}
    case C.CLitNat{_}:
      True{}
    case _:
      False{}

def op_bare(t: C.CTerm) -> Bool:
  op_bare_s(IR.term_strip(t))

def intr_alias_one(is_b: Bool, w: String, sc: Scope) -> LocalOut:
  match is_b:
    case True{}:
      LocalOut{w, sc}
    case False{}:
      emit_alias(sc, w, C.str_to_bytes("a"), IR.KW64{})

def lay_1_or_box_if(eq1: Bool, l: IR.Lay) -> IR.Lay:
  match eq1:
    case True{}:
      l
    case False{}:
      IR.lay_box()

def hd_cterm_unit(xs: List<&2, C.CTerm>) -> C.CTerm:
  match xs:
    case Con{x, _}:
      x
    case Nil{}:
      IR.mk_unit_ty()

def fun_live_wnf(w: C.CTerm) -> Bool:
  match w:
    case C.CAll{q, _, _, _, _}:
      IR.dom_live_q(q)
    case _:
      True{}

def fun_live_mty(bk: C.CBook, mty: Maybe<&2, C.CTerm>) -> Bool:
  match mty:
    case Some{T}:
      fun_live_wnf(IR.sub_tm(IR.term_wnf(bk, T, False{}, 900000)))
    case None{}:
      True{}

# Collect live captured variables for closure over term `x`

def fun_live_check(x: C.CTerm, bk: C.CBook, mty: Maybe<&2, C.CTerm>) -> Bool:
  match x:
    case C.CMat{_, _, _}:
      True{}
    case C.CEfq{}:
      True{}
    case C.CLam{_, _, _, _}:
      fun_live_mty(bk, mty)
    case _:
      False{}

def cco_caps(o: CloCapOut) -> List<&2, LiveCap>:
  match o:
    case CloCapOut{c, _, _}:
      c

def cco_words(o: CloCapOut) -> List<&2, String>:
  match o:
    case CloCapOut{_, w, _}:
      w

def cco_sc(o: CloCapOut) -> Scope:
  match o:
    case CloCapOut{_, _, s}:
      s

def clo_cap_step(gt0: Bool, +u: U32, +pid: U32, +b: Bind, sc: Scope, acc_c: List<&2, LiveCap>, acc_w: List<&2, String>) -> CloCapOut:
  match gt0 b:
    case False{} _:
      CloCapOut{acc_c, acc_w, sc}
    case True{} Bind{+v, +n, +ty}:
      n_adj = U32.add(IR.pick_u32(U32.is_ge(n, u), U32.sub(n, u), 0), 1)
      sc1 = bind_set(sc, pid, v, n_adj, ty)
      +_tmp = bind_pop(sc1, pid)
      +v2 = svo_v(_tmp)
      sc2 = svo_sc(_tmp)
      CloCapOut{Con{LiveCap{pid, Bind{v2, n, ty}}, acc_c}, C.rev_strs(val_ws(v2), acc_w), sc2}

def clo_cap_got(mb: Maybe<&2, Bind>, +ce: CEmit, sc: Scope, +pid: U32, +x: C.CTerm, acc_c: List<&2, LiveCap>, acc_w: List<&2, String>) -> CloCapOut:
  match mb:
    case Some{b}:
      +u = term_use_of(ce_bk(ce), ce_intrs(ce), ce_fcache(ce), x, pid)
      clo_cap_step(U32.is_gt(u, 0), u, pid, b, sc, acc_c, acc_w)
    case None{}:
      CloCapOut{acc_c, acc_w, sc}

def clo_caps_go(uk: List<&2, U32>, +ce: CEmit, sc: Scope, +x: C.CTerm, acc_c: List<&2, LiveCap>, acc_w: List<&2, String>) -> CloCapOut:
  match uk:
    case Nil{}:
      CloCapOut{rev_livecaps(acc_c, Nil{}), C.rev_strs(acc_w, Nil{}), sc}
    case Con{+pid, rest}:
      match sc:
        case Scope{seg, fr, lo, sp, +us, uks, re, dk}:
          +_tmp = clo_cap_got(C.it_get(Bind, us, pid), ce, Scope{seg, fr, lo, sp, us, uks, re, dk}, pid, x, acc_c, acc_w)
          clo_caps_go(rest, ce, cco_sc(_tmp), x, cco_caps(_tmp), cco_words(_tmp))

def sc_use_keys(sc: Scope) -> List<&2, U32>:
  match sc:
    case Scope{_, _, _, _, _, uk, _, _}:
      uk

def sc_uses(sc: Scope) -> C.IntTrie<Bind>:
  match sc:
    case Scope{_, _, _, _, us, _, _, _}:
      us

def sc_spares(sc: Scope) -> List<&2, Spare>:
  match sc:
    case Scope{_, _, _, sp, _, _, _, _}:
      sp

def vt_conv_box(v: Val, ks: List<&2, VTK>, sc: Scope, ce: CEmit) -> VTMach:
  match v:
    case Val{ws, IR.LWord{_}, stat}:
      VMRun{VTRet{Val{Con{hd_str_0(ws), Nil{}}, IR.lay_box(), stat}}, ks, sc, ce}
    case Val{_, IR.LPack{_, Nil{}}, _}:
      VMRun{VTRet{Val{Con{"0", Nil{}}, IR.lay_box(), True{}}}, ks, sc, ce}
    case Val{ws, IR.LPack{pks, Con{IR.ArmLay{+ck, als}, Nil{}}}, stat}:
      v_full : Val = Val{ws, IR.LPack{pks, Con{IR.ArmLay{ck, als}, Nil{}}}, stat}
      +_tmp = ce_lay_node(ce, ck)
      node = cl_lay(_tmp)
      ce1 = cl_ce(_tmp)
      VMRun{VTArmFlds{val_arm(v_full, ck), node_arm_lays(node), Nil{}}, Con{VKBoxSingle{ck}, ks}, sc, ce1}
    case Val{+ws, IR.LPack{pks, +arms}, stat}:
      v_full : Val = Val{ws, IR.LPack{pks, arms}, stat}
      +_tmp1 = emit_hold(Con{"0", Nil{}}, Con{IR.KBox{}, Nil{}}, C.str_to_bytes("b"), sc, Nil{})
      out_w = hd_str_0(ho_names(_tmp1))
      sc1 = ho_sc(_tmp1)
      +_tmp2 = emit_alias(sc1, hd_str_0(ws), C.str_to_bytes("t"), IR.KW32{})
      tag = lo_name(_tmp2)
      +sc2 = lo_sc(_tmp2)
      VMRun{VTBoxArms{v_full, tag, arms, 0, out_w, sc_spares(sc2)}, ks, sc_clear_spares(sc2), ce}

def vt_conv_dispatch(eq: Bool, dst_box: Bool, src_box: Bool, v: Val, dst: IR.Lay, ks: List<&2, VTK>, sc: Scope, ce: CEmit) -> VTMach:
  match eq dst_box:
    case True{} _:
      VMRun{VTRet{v}, ks, sc, ce}
    case False{} True{}:
      vt_conv_box(v, ks, sc, ce)
    case False{} False{}:
      vt_conv_to_pack2(src_box, v, dst, ks, sc, ce)

def vt_step(st: VTSt, ks: List<&2, VTK>, sc: Scope, ce: CEmit) -> VTMach:
  match st:
    case VTConv{+v, +dst}:
      vt_conv_dispatch(IR.lay_eq(val_lay(v), dst), IR.lay_is_box(dst), IR.lay_is_box(val_lay(v)), v, dst, ks, sc, ce)
    case VTArmFlds{fs, ls, acc_ws}:
      match fs ls:
        case Con{f, fr} Con{l, lr}:
          VMRun{VTConv{f, l}, Con{VKArmFlds{fr, lr, acc_ws}, ks}, sc, ce}
        case _ _:
          VMRun{VTRetWs{C.rev_strs(acc_ws, Nil{})}, ks, sc, ce}
    case VTArms{dst, +sel, +is_box, +src_val, arms, +idx, +out_ws, saved_spares}:
      match arms:
        case Nil{}:
          sc1 = sc_restore_spares(sc_push(sc, "}"), saved_spares)
          VMRun{VTRet{Val{out_ws, dst, False{}}}, ks, sc1, ce}
        case Con{IR.ArmLay{+ck, als}, +rem}:
          +_tmp1 = vt_arm_cond(is_box, sel, ck, idx, ce)
          sc1 = vt_open_branch2(idx, is_nil_arms(rem), ci_id(_tmp1), sc_clear_spares(sc))
          l_tag = C.flatten_rev_chunks(Con{";", Con{C.u32_show(idx), Con{" = ", Con{hd_str_0(out_ws), Nil{}}}}}, SNil{})
          sc2 = sc_push(sc1, l_tag)
          +_tmp2 = vt_arm_read(is_box, sel, src_val, ck, sc2, ci_ce(_tmp1))
          VMRun{VTArmFlds{fo_vs(_tmp2), als, Nil{}}, Con{VKMultiArm{dst, sel, is_box, src_val, rem, idx, out_ws, saved_spares}, ks}, fo_sc(_tmp2), fo_ce(_tmp2)}
    case VTBoxArms{+src_val, +tag, arms, +idx, +out_w, saved_spares}:
      match arms:
        case Nil{}:
          sc1 = sc_restore_spares(sc_push(sc, "}"), saved_spares)
          VMRun{VTRet{Val{Con{out_w, Nil{}}, IR.lay_box(), False{}}}, ks, sc1, ce}
        case Con{IR.ArmLay{+ck, _}, +rem}:
          cond = C.flatten_rev_chunks(Con{C.u32_show(idx), Con{" == ", Con{tag, Nil{}}}}, SNil{})
          sc1 = vt_open_branch2(idx, is_nil_arms(rem), cond, sc_clear_spares(sc))
          +_tmp = ce_lay_node(ce, ck)
          node = cl_lay(_tmp)
          ce1 = cl_ce(_tmp)
          VMRun{VTArmFlds{val_arm(src_val, ck), node_arm_lays(node), Nil{}}, Con{VKBoxMulti{ck, src_val, tag, rem, idx, out_w, saved_spares}, ks}, sc1, ce1}
    case VTRet{v}:
      match ks:
        case Nil{}:
          VMDone{v, sc, ce}
        case Con{VKArmFlds{fr, lr, acc_ws}, kr}:
          VMRun{VTArmFlds{fr, lr, C.rev_strs(val_ws(v), acc_ws)}, kr, sc, ce}
        case _:
          VMDone{v, sc, ce}
    case VTRetWs{ws}:
      match ks:
        case Con{VKSingleArm{dst}, kr}:
          VMRun{VTRet{Val{ws, dst, False{}}}, kr, sc, ce}
        case Con{VKMultiArm{dst, sel, is_box, src_val, rem, idx, +out_ws, saved_spares}, kr}:
          sc1 = sc_dec_tab(assign_out_ws(ws, drop_strs_go(1n, out_ws), sc))
          VMRun{VTArms{dst, sel, is_box, src_val, rem, U32.add(idx, 1), out_ws, saved_spares}, kr, sc1, ce}
        case Con{VKBoxSingle{ck}, kr}:
          +_tmp = ctr_build(ce, sc, ck, ws, False{})
          VMRun{VTRet{Val{Con{so_s(_tmp), Nil{}}, IR.lay_box(), False{}}}, kr, so_sc(_tmp), so_ce(_tmp)}
        case Con{VKBoxMulti{ck, src_val, tag, rem, idx, +out_w, saved_spares}, kr}:
          +_tmp = ctr_build(ce, sc, ck, ws, False{})
          line = C.flatten_rev_chunks(Con{";", Con{so_s(_tmp), Con{" = ", Con{out_w, Nil{}}}}}, SNil{})
          sc1 = sc_dec_tab(sc_push(so_sc(_tmp), line))
          VMRun{VTBoxArms{src_val, tag, rem, U32.add(idx, 1), out_w, saved_spares}, kr, sc1, so_ce(_tmp)}
        case _:
          VMDone{Val{ws, IR.lay_box(), False{}}, sc, ce}

def vt_loop(fuel: Nat, mach: VTMach) -> ValOut:
  match fuel mach:
    case _ VMDone{v, sc, ce}:
      ValOut{v, sc, ce}
    case 0n VMRun{_, _, sc, ce}:
      ValOut{Val{Con{"0", Nil{}}, IR.lay_box(), False{}}, sc, ce}
    case 1n+f VMRun{st, ks, sc, ce}:
      vt_loop(f, vt_step(st, ks, sc, ce))

def val_to(ce: CEmit, sc: Scope, v: Val, dst: IR.Lay) -> ValOut:
  vt_loop(100000n, VMRun{VTConv{v, dst}, Nil{}, sc, ce})

# ---- Bind Management (Ownership, Refcounting, Dead-Binding Sinking) ----

def arr_new(ce: CEmit, sc: Scope, d: String, v: Val, +el: IR.Lay) -> StrOut:
  ce0 = ce_mark_arr(ce)
  +_tmp1 = val_to(ce0, sc, v, el)
  +ws = val_ws(vo_v(_tmp1))
  sc1 = vo_sc(_tmp1)
  ce1 = vo_ce(_tmp1)
  +_tmp2 = name_local(sc1, C.str_to_bytes("fv"))
  +fv = lo_name(_tmp2)
  sc2 = lo_sc(_tmp2)
  +wn = len_strs(ws)
  sz = IR.pick_u32(U32.is_gt(wn, 0), wn, 1)
  l0 = C.flatten_rev_chunks(Con{"];", Con{C.u32_show(sz), Con{"[", Con{fv, Con{"Term ", Nil{}}}}}}, SNil{})
  sc3 = arr_fv_lines(ws, fv, 0, sc_push(sc2, l0))
  res = C.flatten_rev_chunks(Con{")", Con{fv, Con{", ", Con{C.u32_show(wn), Con{", ", Con{C.u32_show(arr_lgs(el)), Con{", ", Con{d, Con{", ", Con{C.u32_show(arr_is_arr(el)), Con{"blk_new(e, ", Nil{}}}}}}}}}}}}, SNil{})
  StrOut{res, sc3, ce1}

def arr_op_finish(is_get: Bool, is_swap: Bool, a: String, l: String, at: String, arr_bit: U32, +el: IR.Lay, v2: Val, old: Val, sc2: Scope, ce: CEmit) -> ValOut:
  match is_get is_swap:
    case True{} _:
      ValOut{Val{Con{a, val_ws(old)}, arr_tuple_lay(el), False{}}, sc2, ce}
    case False{} True{}:
      +_tmp = val_to(ce, sc2, v2, el)
      sc3 = arr_write_lines(val_ws(vo_v(_tmp)), arr_bit, l, at, 0, vo_sc(_tmp))
      ValOut{Val{Con{a, val_ws(old)}, arr_tuple_lay(el), False{}}, sc3, vo_ce(_tmp)}
    case False{} False{}:
      +_tmp = val_to(ce, sc2, v2, el)
      sc3 = arr_write_lines(val_ws(vo_v(_tmp)), arr_bit, l, at, 0, vo_sc(_tmp))
      sc4 = val_sink(sc3, old)
      ValOut{Val{Con{a, Nil{}}, IR.lay_box(), False{}}, sc4, vo_ce(_tmp)}

def arr_op_dispatch(is_new: Bool, is_size: Bool, is_raw: Bool, +is_get: Bool, is_swap: Bool, +el: IR.Lay, +args: List<&2, Val>, sc: Scope, ce: CEmit) -> ValOut:
  match is_new is_size:
    case True{} _:
      ce0 = ce_mark_arr(ce)
      +_tmp = arr_new(ce0, sc, hd_str_0(val_ws(val_at(args, 0))), val_at(args, 1), el)
      ValOut{Val{Con{so_s(_tmp), Nil{}}, IR.lay_box(), False{}}, so_sc(_tmp), so_ce(_tmp)}
    case False{} True{}:
      ce0 = ce_mark_arr(ce)
      +_tmp = emit_alias(sc, hd_str_0(val_ws(val_at(args, 0))), C.str_to_bytes("a"), IR.KBox{})
      +a = lo_name(_tmp)
      sz_e = C.flatten_rev_chunks(Con{"))", Con{C.u32_show(arr_lgs(el)), Con{" - ", Con{")", Con{a, Con{"(1ull << (blk_cls(", Nil{}}}}}}}, SNil{})
      ValOut{Val{Con{a, Con{sz_e, Nil{}}}, arr_tuple_lay(IR.lay_w32()), False{}}, lo_sc(_tmp), ce0}
    case False{} False{}:
      ce0 = ce_mark_arr(ce)
      +_tmp = emit_alias(sc, hd_str_0(val_ws(val_at(args, 0))), C.str_to_bytes("a"), IR.KBox{})
      +a = lo_name(_tmp)
      sc0 = lo_sc(_tmp)
      +lgs = arr_lgs(el)
      +arr_bit = arr_is_arr(el)
      l_expr = C.flatten_rev_chunks(Con{")", Con{a, Con{"blk_loc(e.mem, ", Nil{}}}}, SNil{})
      at_expr = arr_at_expr(is_raw, a, hd_str_0(val_ws(val_at(args, 1))), lgs)
      +_tmp1 = emit_hold(Con{l_expr, Con{at_expr, Nil{}}}, Con{IR.KW64{}, Con{IR.KW64{}, Nil{}}}, C.str_to_bytes("at"), sc0, Nil{})
      +lat = ho_names(_tmp1)
      +l = str_at(lat, 0)
      +at = str_at(lat, 1)
      sc1 = ho_sc(_tmp1)
      +_tmp2 = arr_cells(sc1, l, at, el, arr_box_tpl(is_get))
      arr_op_finish(is_get, is_swap, a, l, at, arr_bit, el, val_at(args, 2), svo_v(_tmp2), svo_sc(_tmp2), ce0)

def arr_op(ce: CEmit, sc: Scope, +k: List<&2, U32>, el: IR.Lay, args: List<&2, Val>) -> ValOut:
  is_new = C.u32_list_eq(k, C.str_to_bytes("Array.new"))
  is_size = C.u32_list_eq(k, C.str_to_bytes("Array.size"))
  +is_raw = C.u32_list_eq(k, C.str_to_bytes("Array.get_unchecked"))
  is_get = Bool.or(is_raw, C.u32_list_eq(k, C.str_to_bytes("Array.get")))
  is_swap = C.u32_list_eq(k, C.str_to_bytes("Array.swap"))
  arr_op_dispatch(is_new, is_size, is_raw, is_get, is_swap, el, args, sc, ce)

def emit_o_assigns(ws: List<&2, String>, +i: U32, sc: Scope) -> Scope:
  match ws:
    case Nil{}:
      sc
    case Con{w, rest}:
      line = C.flatten_rev_chunks(Con{";", Con{w, Con{"] = ", Con{C.u32_show(i), Con{"o[", Nil{}}}}}}, SNil{})
      emit_o_assigns(rest, U32.add(i, 1), sc_push(sc, line))

def emit_put_kind(is_nat: Bool, +ce0: CEmit, sc: Scope, v: Val) -> ScCeOut:
  match is_nat:
    case True{}:
      +sc1 = bind_dead(ce0, sc, Nil{})
      ret_lay = seg_ret_of(sc_seg(sc1))
      +_tmp = val_to(ce0, sc1, v, ret_lay)
      sc2 = emit_o_assigns(val_ws(vo_v(_tmp)), 0, vo_sc(_tmp))
      ScCeOut{sc2, vo_ce(_tmp)}
    case False{}:
      +sc1 = spare_flush(bind_dead(ce0, sc, Nil{}))
      ret_lay = seg_ret_of(sc_seg(sc1))
      +_tmp = val_to(ce0, sc1, v, ret_lay)
      +ws = val_ws(vo_v(_tmp))
      sc2 = emit_r_assigns(ws, 0, vo_sc(_tmp))
      ret_l = C.flatten_rev_chunks(Con{");", Con{C.u32_show(len_strs(ws)), Con{"WL_RETN(", Nil{}}}}, SNil{})
      ScCeOut{sc_push(sc2, ret_l), vo_ce(_tmp)}

def emit_put(ce: CEmit, sc: Scope, v: Val) -> ScCeOut:
  +sc0 = sc
  emit_put_kind(seg_is_native(sc_seg(sc0)), ce, sc0, v)

# ---- Unified CEK Body & Expression Emitter ----
# Single unified CEK machine handles emit_expr, emit_body, emit_match, emit_clo, emit_fork!

def conv_vals_ws(vs: List<&2, Val>, ls: List<&2, IR.Lay>, ce: CEmit, sc: Scope, acc: List<&2, String>) -> WsOut:
  match vs ls:
    case Con{v, vr} Con{l, lr}:
      +_tmp = val_to(ce, sc, v, l)
      conv_vals_ws(vr, lr, vo_ce(_tmp), vo_sc(_tmp), C.rev_strs(val_ws(vo_v(_tmp)), acc))
    case _ _:
      WsOut{C.rev_strs(acc, Nil{}), sc, ce}

def conv_vals_box_ws(vs: List<&2, Val>, ce: CEmit, sc: Scope, acc: List<&2, String>) -> WsOut:
  match vs:
    case Nil{}:
      WsOut{C.rev_strs(acc, Nil{}), sc, ce}
    case Con{v, vr}:
      +_tmp = val_to(ce, sc, v, IR.lay_box())
      conv_vals_box_ws(vr, vo_ce(_tmp), vo_sc(_tmp), Con{hd_str_0(val_ws(vo_v(_tmp))), acc})

def intr_alias_args(vs: List<&2, Val>, ls: List<&2, IR.Lay>, orig_xs: List<&2, C.CTerm>, ce: CEmit, sc: Scope, acc: List<&2, String>) -> WsOut:
  match vs ls orig_xs:
    case Con{v, vr} Con{l, lr} Con{ox, oxr}:
      +_tmp = val_to(ce, sc, v, l)
      w = hd_str_0(val_ws(vo_v(_tmp)))
      sc1 = vo_sc(_tmp)
      ce1 = vo_ce(_tmp)
      +_tmp2 = intr_alias_one(op_bare(ox), w, sc1)
      intr_alias_args(vr, lr, oxr, ce1, lo_sc(_tmp2), Con{lo_name(_tmp2), acc})
    case _ _ _:
      WsOut{C.rev_strs(acc, Nil{}), sc, ce}

def emit_intr_finish2(k: List<&2, U32>, ic: IR.IntrC, m: Spine, mty: Maybe<&2, C.CTerm>, vs: List<&2, Val>, sc: Scope, +ce: CEmit) -> ValOut:
  match ic:
    case IR.ICArr{}:
      el_ty = hd_cterm_unit(sp_all(m))
      arr_op(ce, sc, k, IR.lay_el(ce_bk(ce), el_ty), vs)
    case IR.ICOne{tpl}:
      +bk = ce_bk(ce)
      lays = fi_lays(get_fun_info(bk, ce_fcache(ce), k))
      +_tmp = intr_alias_args(vs, lays, sp_args(m), ce, sc, Nil{})
      res_s = tpl_subst(tpl, wo_ws(_tmp))
      +rl0 = IR.lay_of(bk, IR.el_exp_or_unit(mty))
      rl = lay_1_or_box_if(U32.is_eq(IR.len_kinds(IR.lay_ks(rl0)), 1), rl0)
      ValOut{Val{Con{res_s, Nil{}}, rl, False{}}, wo_sc(_tmp), wo_ce(_tmp)}
    case IR.ICTwo{t0, t1}:
      +bk = ce_bk(ce)
      lays = fi_lays(get_fun_info(bk, ce_fcache(ce), k))
      +_tmp = intr_alias_args(vs, lays, sp_args(m), ce, sc, Nil{})
      +as = wo_ws(_tmp)
      +_tmp1 = emit_alias(wo_sc(_tmp), tpl_subst(t0, as), C.str_to_bytes("a"), IR.KW64{})
      +_tmp2 = emit_alias(lo_sc(_tmp1), tpl_subst(t1, as), C.str_to_bytes("a"), IR.KW64{})
      rl = IR.lay_of(bk, IR.el_exp_or_unit(mty))
      ValOut{Val{Con{lo_name(_tmp1), Con{lo_name(_tmp2), Nil{}}}, rl, False{}}, lo_sc(_tmp2), wo_ce(_tmp)}

def start_clo(x: C.CTerm, mty: Maybe<&2, C.CTerm>, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  +x2 = x
  +_tmp1 = clo_caps_go(sc_use_keys(sc), ce, sc, x2, Nil{}, Nil{})
  caps = cco_caps(_tmp1)
  words = cco_words(_tmp1)
  +sc1 = cco_sc(_tmp1)
  +_tmp2 = ce_seg_name(ce, sc_def_k(sc1), "c")
  +cname = cn_name(_tmp2)
  +_tmp3 = ce_fid(cn_ce(_tmp2), cname)
  +cfid = ci_id(_tmp3)
  +_tmp4 = seg_clo(ci_ce(_tmp3), sc1, cfid, words)
  clo_str = so_s(_tmp4)
  +sc2 = so_sc(_tmp4)
  +ce2 = so_ce(_tmp4)
  +_tmp5 = seg_open_kind(ce2, sc2, cfid, cname, IR.lay_box(), False{}, 0, Nil{}, caps, C.str_to_bytes("x"), IR.lay_box(), Con{x2, Nil{}}, SKClo{})
  EMRun{EmBody{x2, mty, Con{soo_rv(_tmp5), Nil{}}}, Con{EKCloFinish{sc2, clo_str}, ks}, soo_sc(_tmp5), ce2}

# Pack word bits OR expression for U32{w}/F32{w}

def pack_word_or_go(ws: List<&2, String>, +i: U32, acc: List<&2, String>) -> String:
  match ws:
    case Nil{}:
      IR.str_app("(", IR.str_app(join_strs(C.rev_strs(acc, Nil{}), " | "), ")"))
    case Con{w, rest}:
      part = C.flatten_rev_chunks(Con{")", Con{C.u32_show(i), Con{" << ", Con{w, Con{"((u64)", Nil{}}}}}}, SNil{})
      pack_word_or_go(rest, U32.add(i, 1), Con{part, acc})

def pack_word_val_if(gt1: Bool, ws: List<&2, String>) -> String:
  match gt1:
    case True{}:
      pack_word_or_go(ws, 0, Nil{})
    case False{}:
      C.flatten_rev_chunks(Con{")", Con{hd_str_0(ws), Con{"term_word(e, ", Nil{}}}}, SNil{})

def all_vals_stat_go(vs: List<&2, Val>, ok: Bool) -> Bool:
  match vs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{Val{_, _, s}, rest} True{}:
      all_vals_stat_go(rest, s)

def pad_ws_0_go(fuel: Nat, ws: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match fuel ws:
    case 0n _:
      C.rev_strs(acc, Nil{})
    case 1n+f Con{w, rest}:
      pad_ws_0_go(f, rest, Con{w, acc})
    case 1n+f Nil{}:
      pad_ws_0_go(f, Nil{}, Con{"0", acc})

def ctr_adt_info(+bk: C.CBook, ck: List<&2, U32>, mty: Maybe<&2, C.CTerm>) -> C.CTerm:
  t0 = IR.el_ctr_adt_ty(bk, ck, mty)
  IR.sub_tm(IR.term_wnf(bk, t0, False{}, 900000))

def adt_args_of(adt: C.CTerm) -> List<&2, C.CTerm>:
  match adt:
    case C.CADT{_, xs, _}:
      xs
    case _:
      Nil{}

def adt_k_of(adt: C.CTerm) -> List<&2, U32>:
  match adt:
    case C.CADT{k, _, _}:
      k
    case _:
      Nil{}

def emit_ctr_nat_m(mb: Maybe<&2, C.CTerm>, n: U32, adt: C.CTerm, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  match mb:
    case None{}:
      EMRun{EmRetVal{Val{Con{IR.str_app(C.u32_show(n), "ull"), Nil{}}, IR.lay_w64(), True{}}}, ks, sc, ce}
    case Some{base}:
      EMRun{EmExpr{base, Some{adt}, None{}}, Con{EKCtrNat{n}, ks}, sc, ce}

def sc_rest(sc: Scope) -> List<&2, C.CTerm>:
  match sc:
    case Scope{_, _, _, _, _, _, re, _}:
      re

def emit_ctr_word_arr(is_nat: Bool, is_arr: Bool, +ck: List<&2, U32>, xs: List<&2, C.CTerm>, +adt: C.CTerm, wlay: IR.Lay, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  match is_nat is_arr:
    case True{} _:
      +_np = IR.nat_peel(C.CCtr{ck, xs})
      emit_ctr_nat_m(np_base(_np), np_n(_np), adt, ks, sc, ce)
    case False{} True{}:
      +bk = ce_bk(ce)
      flds = IR.ctr_flds(bk, ck, xs)
      el = IR.lay_el(bk, hd_cterm_unit(adt_args_of(adt)))
      ce1 = ce_mark_arr(ce)
      EMRun{EmList{flds, Nil{}, Nil{}, Nil{}, sc_rest(sc)}, Con{EKCtrArr{ck, el}, ks}, sc, ce1}
    case False{} False{}:
      flds = IR.ctr_flds(ce_bk(ce), ck, xs)
      EMRun{EmList{flds, Nil{}, Nil{}, Nil{}, sc_rest(sc)}, Con{EKCtrWord{wlay}, ks}, sc, ce}

def pick_pos_lay(mat: Maybe<&2, IR.Lay>, bk: C.CBook, adt: C.CTerm) -> IR.Lay:
  match mat:
    case Some{al}:
      al
    case None{}:
      IR.lay_of(bk, adt)

def pick_ctr_lay(is_b: Bool, ce: CEmit, ck: List<&2, U32>, pos: IR.Lay) -> CeLayOut:
  match is_b:
    case True{}:
      ce_lay_node(ce, ck)
    case False{}:
      CeLayOut{pos, ce}

def lay_arm_lays_for(lay: IR.Lay, ck: List<&2, U32>) -> List<&2, IR.Lay>:
  match lay:
    case IR.LPack{_, arms}:
      find_arm_lays(arms, ck)
    case IR.LWord{_}:
      Nil{}

def ctr_doms_got(bk: C.CBook, mc: Maybe<&2, C.CCtrInfo>, axs: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match mc:
    case Some{c}:
      IR.ctr_doms(bk, c, Some{axs}, 900000)
    case None{}:
      Nil{}

def emit_ctr_kind2(mw: Maybe<&2, IR.Lay>, is_arr: Bool, +ck: List<&2, U32>, xs: List<&2, C.CTerm>, +adt: C.CTerm, +ak: List<&2, U32>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  match mw is_arr:
    case Some{wl} _:
      emit_ctr_word_arr(C.u32_list_eq(ak, C.str_to_bytes("Nat")), False{}, ck, xs, adt, wl, ks, sc, ce)
    case None{} True{}:
      emit_ctr_word_arr(False{}, True{}, ck, xs, adt, IR.lay_box(), ks, sc, ce)
    case None{} False{}:
      +bk = ce_bk(ce)
      +pos = pick_pos_lay(mat, bk, adt)
      +is_b = IR.lay_is_box(pos)
      +_tmp = pick_ctr_lay(is_b, ce, ck, pos)
      +lay = cl_lay(_tmp)
      ce1 = cl_ce(_tmp)
      flds = IR.ctr_flds(bk, ck, xs)
      arm_ls = lay_arm_lays_for(lay, ck)
      ftys = ctr_doms_got(bk, C.nm_get(C.CCtrInfo, IR.bk_ctrs(bk), ck), adt_args_of(adt))
      EMRun{EmList{flds, map_some_lays(arm_ls, Nil{}), map_some_tys(ftys, Nil{}), Nil{}, sc_rest(sc)}, Con{EKCtrAdt{ck, pos, lay, is_b}, ks}, sc, ce1}

def emit_ctr_u32_chk(mu: Maybe<&2, U32>, +ck: List<&2, U32>, xs: List<&2, C.CTerm>, +adt: C.CTerm, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match mu:
    case Some{u}:
      EMRun{EmRetVal{Val{Con{IR.str_app(C.u32_show(u), "ull"), Nil{}}, IR.lay_w32(), True{}}}, ks, sc, ce}
    case None{}:
      +ak = adt_k_of(adt)
      +mw = IR.is_word_adt(ak)
      is_arr = C.u32_list_eq(ak, C.str_to_bytes("Array"))
      emit_ctr_kind2(mw, is_arr, ck, xs, adt, ak, mat, ks, sc, ce)

def emit_ctr_start(+ck: List<&2, U32>, +xs: List<&2, C.CTerm>, mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  +adt = ctr_adt_info(ce_bk(ce), ck, mty)
  +ak = adt_k_of(adt)
  mu = IR.u32_from_term(C.CCtr{ck, xs}, ak)
  emit_ctr_u32_chk(mu, ck, xs, adt, mat, ks, sc, ce)

# Match branch builder

def build_word_mbs(rows: List<&2, MatRow>, +is_word: Bool, +sw: String, +lay: IR.Lay, acc: List<&2, MatBranch>) -> List<&2, MatBranch>:
  match rows:
    case Nil{}:
      rev_mbs(acc, Nil{})
    case Con{MatRow{arm, +bits, +val, flds}, rest}:
      cond = lits_cond(sw, bits, val)
      build_word_mbs(rest, is_word, sw, lay, Con{MBWord{cond, arm, is_word, bits, val, flds, sw, lay}, acc})

def arr_cmp_op(is_leaf: Bool) -> String:
  match is_leaf:
    case True{}:
      " == "
    case False{}:
      " != "

def build_arr_mbs2(arms: List<&2, MatArm>, +sw: String, +el: IR.Lay, acc: List<&2, MatBranch>) -> List<&2, MatBranch>:
  match arms:
    case Nil{}:
      rev_mbs(acc, Nil{})
    case Con{MatArm{+ck, ah}, rest}:
      +is_leaf = C.u32_list_eq(ck, C.str_to_bytes("ALeaf"))
      cond = C.flatten_rev_chunks(Con{C.u32_show(arr_lgs(el)), Con{arr_cmp_op(is_leaf), Con{")", Con{sw, Con{"blk_cls(", Nil{}}}}}}, SNil{})
      build_arr_mbs2(rest, sw, el, Con{MBArr{cond, ah, is_leaf, sw, el}, acc})

def cmo_mbs(o: CtrMbsOut) -> List<&2, MatBranch>:
  match o:
    case CtrMbsOut{m, _}:
      m

def cmo_ce(o: CtrMbsOut) -> CEmit:
  match o:
    case CtrMbsOut{_, c}:
      c

def io_ops_cond(+sw: String, ce: CEmit) -> CeIdOut:
  +_t1 = ce_cid(ce, C.str_to_bytes("Emit"))
  +_t2 = ce_cid(ci_ce(_t1), C.str_to_bytes("Halt"))
  +_t3 = ce_cid(ci_ce(_t2), C.str_to_bytes("Exit"))
  c0 = C.flatten_rev_chunks(Con{ci_id(_t1), Con{" == ", Con{")", Con{sw, Con{"term_aux(", Nil{}}}}}}, SNil{})
  c1 = C.flatten_rev_chunks(Con{ci_id(_t2), Con{" == ", Con{")", Con{sw, Con{"term_aux(", Nil{}}}}}}, SNil{})
  c2 = C.flatten_rev_chunks(Con{ci_id(_t3), Con{" == ", Con{")", Con{sw, Con{"term_aux(", Nil{}}}}}}, SNil{})
  CeIdOut{C.flatten_rev_chunks(Con{c2, Con{" || ", Con{c1, Con{" || ", Con{c0, Nil{}}}}}}, SNil{}), ci_ce(_t3)}

def rows_arms_list(rows: List<&2, MatRow>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match rows:
    case Nil{}:
      C.rev_cterms(acc, Nil{})
    case Con{MatRow{a, _, _, _}, rest}:
      rows_arms_list(rest, Con{a, acc})

def len_mbs_go(xs: List<&2, MatBranch>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_mbs_go(rest, U32.add(acc, 1))

def pick_lazy_lay(is_lz: Bool, at: IR.Lay) -> IR.Lay:
  match is_lz:
    case True{}:
      IR.lay_box()
    case False{}:
      at

def all_ty_a(bk: C.CBook, w: C.CTerm) -> C.CTerm:
  match w:
    case C.CAll{_, _, _, tyA, _}:
      IR.sub_tm(IR.term_wnf(bk, tyA, False{}, 901000))
    case _:
      IR.mk_unit_ty()

def build_fork_items(ids: List<&2, U32>, vs: List<&2, C.CTerm>, +lks: List<&2, List<&2, U32>>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, acc: List<&2, ForkItem>) -> List<&2, ForkItem>:
  match ids vs:
    case Con{pid, ir} Con{+v, vr}:
      nm = IR.let_hd_nm(lks)
      rks = IR.let_tl_nms(lks)
      vty = IR.el_exp_or_unit(IR.ty_ann(v))
      sp = term_spine(bk, intrs, fcache, v)
      build_fork_items(ir, vr, rks, bk, intrs, fcache, Con{ForkItem{nm, pid, vty, sp}, acc})
    case _ _:
      rev_fis(acc, Nil{})

def fis_to_let(fis: List<&2, ForkItem>, body: C.CTerm) -> C.CTerm:
  match fis:
    case Nil{}:
      body
    case Con{ForkItem{nm, pid, vty, +sp}, rest}:
      # Reconstruct dummy Let mentioning all remaining call args so rest_use sees them!
      C.CLet{Con{nm, Nil{}}, Con{pid, Nil{}}, Con{A.QLone{}, Nil{}}, Con{C.CAnn{IR.apply_cterms(sp_all(sp), sp_h(sp)), vty}, Nil{}}, fis_to_let(rest, body)}

def push_lc_if(gt0: Bool, lc: LiveCap, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match gt0:
    case True{}:
      Con{lc, acc}
    case False{}:
      acc

def push_live_cap_got(mb: Maybe<&2, Bind>, pid: U32, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match mb:
    case Some{Bind{v, +n, ty}}:
      push_lc_if(U32.is_gt(n, 0), LiveCap{pid, Bind{v, n, ty}}, acc)
    case None{}:
      acc

def collect_all_live_caps(uk: List<&2, U32>, +us: C.IntTrie<Bind>, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match uk:
    case Nil{}:
      rev_livecaps(acc, Nil{})
    case Con{+pid, rest}:
      collect_all_live_caps(rest, us, push_live_cap_got(C.it_get(Bind, us, pid), pid, acc))

def caps_ws_go(caps: List<&2, LiveCap>, acc: List<&2, String>) -> List<&2, String>:
  match caps:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{LiveCap{_, Bind{v, _, _}}, rest}:
      caps_ws_go(rest, C.rev_strs(val_ws(v), acc))

def has_box_or_used(v: Val, used: Bool) -> Bool:
  Bool.or(IR.lay_has_box(val_lay(v)), used)

def push_hold_got(mb: Maybe<&2, Bind>, pid: U32, used: Bool, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match mb:
    case Some{Bind{+v, +n, ty}}:
      keep = Bool.and(U32.is_gt(n, 0), has_box_or_used(v, used))
      push_lc_if(keep, LiveCap{pid, Bind{v, n, ty}}, acc)
    case None{}:
      acc

def collect_hold_caps(uk: List<&2, U32>, +us: C.IntTrie<Bind>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +body: C.CTerm, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match uk:
    case Nil{}:
      rev_livecaps(acc, Nil{})
    case Con{+pid, rest}:
      used = U32.is_gt(term_use_of(bk, intrs, fcache, body, pid), 0)
      acc2 = push_hold_got(C.it_get(Bind, us, pid), pid, used, acc)
      collect_hold_caps(rest, us, bk, intrs, fcache, body, acc2)

def sp_k_or_clo_m(mk: Maybe<&2, List<&2, U32>>) -> List<&2, U32>:
  match mk:
    case Some{k}:
      k
    case None{}:
      C.str_to_bytes("Clo~apply")

def sp_k_or_clo(sp: Spine) -> List<&2, U32>:
  sp_k_or_clo_m(sp_k(sp))

def emit_par_spawn_go2(fis: List<&2, ForkItem>, margs: List<&2, List<&2, String>>, +jn: String, +jt: String, +idx: U32, sc: Scope, ce: CEmit) -> ScCeOut:
  match fis margs:
    case Con{ForkItem{_, _, _, sp}, fr} Con{cargs, ar}:
      +ck = sp_k_or_clo(sp)
      +_t1 = ce_fid(ce, ck)
      +fj = ci_id(_t1)
      +ce1 = ci_ce(_t1)
      +_t2 = emit_task(sc, fj, 0, cargs, jt, C.u32_show(idx))
      line = C.flatten_rev_chunks(Con{");", Con{lo_name(_t2), Con{", ", Con{fj, Con{"] = term_tsk(", Con{C.u32_show(idx), Con{" + ", Con{jn, Con{"e.mem[", Nil{}}}}}}}}}}, SNil{})
      ret = fi_ret(get_fun_info(ce_bk(ce1), ce_fcache(ce1), ck))
      emit_par_spawn_go2(fr, ar, jn, jt, U32.add(idx, IR.len_kinds(IR.lay_ks(ret))), sc_push(lo_sc(_t2), line), ce1)
    case _ _:
      ScCeOut{sc, ce}

def emit_stk_stores(ws: List<&2, String>, +j: U32, sc: Scope) -> Scope:
  match ws:
    case Nil{}:
      sc
    case Con{w, rest}:
      line = C.flatten_rev_chunks(Con{";", Con{w, Con{") = ", Con{C.u32_show(j), Con{"STK(", Nil{}}}}}}, SNil{})
      emit_stk_stores(rest, U32.add(j, 1), sc_push(sc, line))

def po_ws(o: PosOut) -> List<&2, String>:
  match o:
    case PosOut{w, _, _}:
      w

def po_pm(o: PosOut) -> C.IntTrie<U32>:
  match o:
    case PosOut{_, p, _}:
      p

def po_dep(o: PosOut) -> U32:
  match o:
    case PosOut{_, _, d}:
      d

def assign_stk_pos(caps: List<&2, LiveCap>, pos_map: C.IntTrie<U32>, +depth: U32, acc_ws: List<&2, String>) -> PosOut:
  match caps:
    case Nil{}:
      PosOut{C.rev_strs(acc_ws, Nil{}), pos_map, depth}
    case Con{LiveCap{pid, Bind{v, _, _}}, rest}:
      +ws = val_ws(v)
      +nw = len_strs(ws)
      assign_stk_pos(rest, C.it_set(U32, pos_map, pid, depth), U32.add(depth, nw), C.rev_strs(ws, acc_ws))

def filter_pid_cap(caps: List<&2, LiveCap>, +pid: U32, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match caps:
    case Nil{}:
      rev_livecaps(acc, Nil{})
    case Con{LiveCap{+p, b}, rest}:
      filter_pid_cap(rest, pid, push_lc_if(U32.is_eq(p, pid), LiveCap{p, b}, acc))

def filter_new_caps(is_first: Bool, prev_pid: U32, caps: List<&2, LiveCap>, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match is_first:
    case True{}:
      caps
    case False{}:
      filter_pid_cap(caps, prev_pid, acc)

def filter_held_caps(caps: List<&2, LiveCap>, +pos_map: C.IntTrie<U32>, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match caps:
    case Nil{}:
      rev_livecaps(acc, Nil{})
    case Con{LiveCap{+p, b}, rest}:
      has = C.maybe_is_some(U32, C.it_get(U32, pos_map, p))
      filter_held_caps(rest, pos_map, push_lc_if(has, LiveCap{p, b}, acc))

def mk_frame_at_one_if(is_lt: Bool, pj: U32, top: U32) -> FrameAt:
  match is_lt:
    case True{}:
      FrameAt{True{}, U32.sub(top, pj)}
    case False{}:
      FrameAt{False{}, U32.sub(pj, top)}

def mk_frame_at_ws(ws: List<&2, String>, +base_p: U32, +j: U32, +top: U32, acc: List<&2, FrameAt>) -> List<&2, FrameAt>:
  match ws:
    case Nil{}:
      acc
    case Con{_, rest}:
      +pj = U32.add(base_p, j)
      fa = mk_frame_at_one_if(U32.is_lt(pj, top), pj, top)
      mk_frame_at_ws(rest, base_p, U32.add(j, 1), top, Con{fa, acc})

def rev_frameats(xs: List<&2, FrameAt>, acc: List<&2, FrameAt>) -> List<&2, FrameAt>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_frameats(rest, Con{x, acc})

def build_frame_at(held: List<&2, LiveCap>, +pos_map: C.IntTrie<U32>, +top: U32, acc: List<&2, FrameAt>) -> List<&2, FrameAt>:
  match held:
    case Nil{}:
      rev_frameats(acc, Nil{})
    case Con{LiveCap{pid, Bind{v, _, _}}, rest}:
      base_p = IR.get_u32_0(C.it_get(U32, pos_map, pid))
      acc2 = mk_frame_at_ws(val_ws(v), base_p, 0, top, acc)
      build_frame_at(rest, pos_map, top, acc2)

def hold_terms(caps: List<&2, LiveCap>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match caps:
    case Nil{}:
      acc
    case Con{LiveCap{pid, _}, rest}:
      hold_terms(rest, Con{C.CVar{C.str_to_bytes("v"), pid, False{}, None{}}, acc})

def get_bind_or(mb: Maybe<&2, Bind>, fallback: Bind) -> Bind:
  match mb:
    case Some{bd}:
      bd
    case None{}:
      fallback

def join_live_caps_go(hold_caps: List<&2, LiveCap>, +us: C.IntTrie<Bind>, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match hold_caps:
    case Nil{}:
      rev_livecaps(acc, Nil{})
    case Con{LiveCap{+pid, fb}, rest}:
      b = get_bind_or(C.it_get(Bind, us, pid), fb)
      join_live_caps_go(rest, us, Con{LiveCap{pid, b}, acc})

def join_jump_ws_one(has: Bool, ws: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match has:
    case True{}:
      C.rev_strs(ws, acc)
    case False{}:
      C.rev_strs(repeat_str(len_strs(ws), "0"), acc)

def bind_is_live(mb: Maybe<&2, Bind>) -> Bool:
  match mb:
    case Some{Bind{_, n, _}}:
      U32.is_gt(n, 0)
    case None{}:
      False{}

def join_jump_ws_go2(live: List<&2, LiveCap>, +us: C.IntTrie<Bind>, acc: List<&2, String>) -> List<&2, String>:
  match live:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{LiveCap{+pid, Bind{v, _, _}}, rest}:
      join_jump_ws_go2(rest, us, join_jump_ws_one(bind_is_live(C.it_get(Bind, us, pid)), val_ws(v), acc))

def fis_to_live_caps2(fis: List<&2, ForkItem>, +us: C.IntTrie<Bind>, acc: List<&2, LiveCap>) -> List<&2, LiveCap>:
  match fis:
    case Nil{}:
      rev_livecaps(acc, Nil{})
    case Con{ForkItem{_, +pid, ty, _}, rest}:
      b = get_bind_or(C.it_get(Bind, us, pid), Bind{Val{Con{"0", Nil{}}, IR.lay_box(), False{}}, 0, ty})
      fis_to_live_caps2(rest, us, Con{LiveCap{pid, b}, acc})

def app_livecaps(xs: List<&2, LiveCap>, ys: List<&2, LiveCap>) -> List<&2, LiveCap>:
  rev_livecaps(rev_livecaps(xs, Nil{}), ys)

def start_fork_kind(is_fork: Bool, +fis: List<&2, ForkItem>, vs: List<&2, C.CTerm>, body: C.CTerm, jname: List<&2, U32>, jfid: String, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  match is_fork:
    case False{}:
      EMRun{EmForkSeqLoop{fis, body, 0, False{}, jname, jfid, Nil{}, C.ITEmp{}, 0, fis}, ks, sc, ce}
    case True{}:
      +sc0 = spare_flush(sc)
      +sc1 = sc_set_seg(sc0, seg_mark_fork(sc_seg(sc0), True{}))
      sc_par = sc_inc_tab(sc_push(sc1, "if (!seq) {"))
      EMRun{EmForkParArgs{fis, vs, body, 0, Nil{}, jname, jfid, sc1, fis}, ks, sc_par, ce}

def start_fork(lks: List<&2, List<&2, U32>>, +ids: List<&2, U32>, +vs: List<&2, C.CTerm>, +body: C.CTerm, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  +fis = build_fork_items(ids, vs, lks, ce_bk(ce), ce_intrs(ce), ce_fcache(ce), Nil{})
  +is_fork = U32.is_gt(C.len_u32(ids), 1)
  +_t1 = ce_seg_name(ce, sc_def_k(sc), "j")
  +jname = cn_name(_t1)
  +_t2 = ce_fid(cn_ce(_t1), jname)
  +jfid = ci_id(_t2)
  ce1 = ci_ce(_t2)
  start_fork_kind(is_fork, fis, vs, body, jname, jfid, ks, sc, ce1)

def list_without_idx_go(xs: List<&2, C.CTerm>, +cur: U32, +skip: U32, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match xs:
    case Nil{}:
      C.rev_cterms(acc, Nil{})
    case Con{x, rest}:
      list_without_idx_go(rest, U32.add(cur, 1), skip, IR.push_cterm_if(U32.is_ne(cur, skip), x, acc))

def rev_str_lists(xs: List<&2, List<&2, String>>, acc: List<&2, List<&2, String>>) -> List<&2, List<&2, String>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_str_lists(rest, Con{x, acc})

def emit_seq_else(is_fork: Bool, +ws: List<&2, String>, +kf: String, sc: Scope) -> Scope:
  match is_fork:
    case True{}:
      sc_push(sc, "}")
    case False{}:
      sc1 = sc_inc_tab(sc_push(sc, "} else {"))
      +_tmp = emit_task(sc1, kf, 1, ws, "WL_CONT", "WL_IDX")
      l1 = C.flatten_rev_chunks(Con{");", Con{lo_name(_tmp), Con{", ", Con{kf, Con{"WL_CONT = term_tsk(", Nil{}}}}}}, SNil{})
      l2 = C.flatten_rev_chunks(Con{";", Con{C.u32_show(len_strs(ws)), Con{"WL_IDX = ", Nil{}}}}, SNil{})
      sc_push(sc_dec_tab(sc_push(sc_push(lo_sc(_tmp), l1), l2)), "}")

def emit_seq_cont_chain(is_fork: Bool, +ws: List<&2, String>, +kf: String, sc: Scope) -> Scope:
  sc1 = sc_add_ref(sc, kf)
  +fr = app_strs(ws, Con{kf, Nil{}})
  +fn = len_strs(fr)
  sc2 = sc_inc_tab(sc_push(sc1, "if (seq) {"))
  sc3 = sc_push(sc2, C.flatten_rev_chunks(Con{");", Con{C.u32_show(fn), Con{"WL_ROOM(", Nil{}}}}, SNil{}))
  sc4 = emit_stk_stores(fr, 0, sc3)
  sc5 = sc_dec_tab(sc_push(sc4, C.flatten_rev_chunks(Con{");", Con{C.u32_show(fn), Con{"WL_PUSHN(", Nil{}}}}, SNil{})))
  emit_seq_else(is_fork, ws, kf, sc5)

def fi_pid_at(fuel: Nat, fis: List<&2, ForkItem>) -> U32:
  match fuel fis:
    case _ Nil{}:
      0
    case 0n Con{ForkItem{_, p, _, _}, _}:
      p
    case 1n+f Con{_, rest}:
      fi_pid_at(f, rest)

def prev_fi_pid_if(is_z: Bool, orig_fis: List<&2, ForkItem>, idx: U32) -> U32:
  match is_z:
    case True{}:
      0
    case False{}:
      fi_pid_at(U32.to_nat(U32.sub(idx, 1)), orig_fis)

def is_nil_fis(xs: List<&2, ForkItem>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case _:
      False{}

# ---- Main Emitter Step Function ----

def em_body_lam_wnf(w: C.CTerm, k: List<&2, U32>, i: U32, +body: C.CTerm, args: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match w args:
    case C.CAll{A.QNone{}, _, ai, _, tyB} _:
      +_t1 = IR.term_subst_one(tyB, ai, C.CVar{k, i, False{}, None{}}, ce_frs(ce))
      EMRun{EmBody{body, Some{IR.sub_tm(_t1)}, args}, ks, sc, ce_set_frs(ce, IR.sub_frs(_t1))}
    case C.CAll{_, _, ai, +tyA, tyB} Con{+a0, ar}:
      +bk = ce_bk(ce)
      +at = lay_at2(bk, tyA, a0)
      lay = pick_lazy_lay(lay_lazy(a0, at), at)
      +_t1 = val_to(ce, sc, a0, lay)
      +_t2 = val_hold_sc(vo_sc(_t1), vo_v(_t1), k)
      +ce1 = vo_ce(_t1)
      sc1 = bind_uses(ce1, svo_sc(_t2), i, svo_v(_t2), Con{body, Nil{}}, tyA)
      +_t3 = IR.term_subst_one(tyB, ai, IR.dummy_term(), ce_frs(ce1))
      EMRun{EmBody{body, Some{IR.sub_tm(_t3)}, ar}, ks, sc1, ce_set_frs(ce1, IR.sub_frs(_t3))}
    case _ Con{a0, ar}:
      +_t2 = val_hold_sc(sc, a0, k)
      sc1 = bind_uses(ce, svo_sc(_t2), i, svo_v(_t2), Con{body, Nil{}}, IR.mk_unit_ty())
      EMRun{EmBody{body, None{}, ar}, ks, sc1, ce}
    case _ Nil{}:
      EMRun{EmSegDone{}, ks, sc, ce}

def first_v_is_call(vs: List<&2, C.CTerm>, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, flats: C.NameMap<Unit>) -> Bool:
  match vs:
    case Con{v0, _}:
      anf_should_cut(term_spine(bk, intrs, fcache, v0), flats)
    case Nil{}:
      False{}

def em_body_let_kind(is_fk: Bool, lks: List<&2, List<&2, U32>>, ids: List<&2, U32>, vs: List<&2, C.CTerm>, +body: C.CTerm, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  match is_fk ids vs:
    case True{} _ _:
      start_fork(lks, ids, vs, body, ks, sc, ce)
    case False{} Con{pid, _} Con{+v0, _}:
      vty = IR.el_exp_or_unit(IR.ty_ann(v0))
      sc1 = sc_set_rest(sc, Con{body, Nil{}})
      EMRun{EmExpr{v0, None{}, None{}}, Con{EKLetBody{pid, IR.let_hd_nm(lks), vty, body}, ks}, sc1, ce}
    case False{} _ _:
      EMRun{EmBody{body, None{}, Nil{}}, ks, sc, ce}

def em_body_tail_wrap(need_wrap: Bool, dk: List<&2, U32>, bang: Bool, xs: List<&2, C.CTerm>, +lays: List<&2, IR.Lay>, x: C.CTerm, +mty: Maybe<&2, C.CTerm>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match need_wrap:
    case True{}:
      +rid = ce_frs(ce)
      ce1 = ce_set_frs(ce, U32.add(rid, 1))
      +rn = C.str_to_bytes("r")
      lt : C.CTerm = C.CLet{Con{rn, Nil{}}, Con{rid, Nil{}}, Con{A.QLone{}, Nil{}}, Con{C.CAnn{x, IR.el_exp_or_unit(mty)}, Nil{}}, C.CVar{rn, rid, False{}, None{}}}
      EMRun{EmBody{lt, mty, Nil{}}, ks, sc, ce1}
    case False{}:
      EMRun{EmList{xs, map_some_lays(lays, Nil{}), Nil{}, Nil{}, Nil{}}, Con{EKTailCall{dk, bang, lays}, ks}, sc_set_rest(sc, Nil{}), ce}

def em_body_tail_spin(do_spin: Bool, +dk: List<&2, U32>, bang: Bool, xs: List<&2, C.CTerm>, +lays: List<&2, IR.Lay>, +ret: IR.Lay, x: C.CTerm, mty: Maybe<&2, C.CTerm>, ks: List<&2, EmK>, +sc: Scope, ce: CEmit) -> EmMach:
  match do_spin:
    case True{}:
      EMRun{EmList{xs, map_some_lays(lays, Nil{}), Nil{}, Nil{}, Nil{}}, Con{EKSpinCall{dk, lays}, Con{EKPut{}, ks}}, sc_set_rest(sc, Nil{}), ce}
    case False{}:
      +seg_ret = seg_ret_of(sc_seg(sc))
      need_wrap = Bool.and(Bool.not(IR.lay_eq(seg_ret, ret)), Bool.or(IR.lay_has_arms(seg_ret), IR.lay_has_arms(ret)))
      em_body_tail_wrap(need_wrap, dk, bang, xs, lays, x, mty, ks, sc, ce)

def em_body_tail_call_m(mk: Maybe<&2, List<&2, U32>>, +ck: Spine, x: C.CTerm, mty: Maybe<&2, C.CTerm>, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  match mk:
    case None{}:
      ret_l = seg_ret_of(sc_seg(sc))
      EMRun{EmExpr{x, mty, Some{ret_l}}, Con{EKPut{}, ks}, sc_set_rest(sc, Nil{}), ce}
    case Some{+dk}:
      +_fi = get_fun_info(ce_bk(ce), ce_fcache(ce), dk)
      lays = fi_lays(_fi)
      ret = fi_ret(_fi)
      +bang = sp_bang(ck)
      do_spin = Bool.and(Bool.not(bang), Bool.and(ce_is_flat(ce, dk), Bool.not(C.u32_list_eq(seg_def_k(sc_seg(sc)), dk))))
      em_body_tail_spin(do_spin, dk, bang, sp_xs(ck), lays, ret, x, mty, ks, sc, ce)

def em_body_tail_call(+ck: Spine, x: C.CTerm, mty: Maybe<&2, C.CTerm>, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  em_body_tail_call_m(sp_k(ck), ck, x, mty, ks, sc, ce)

def em_default_ty_ref(bk: C.CBook, x: C.CTerm) -> C.CTerm:
  match x:
    case C.CRef{rk, _}:
      IR.el_tld_ty(C.nm_get(C.CTLD, IR.bk_tlds(bk), rk))
    case _:
      IR.mk_unit_ty()

def em_default_ty(bk: C.CBook, x: C.CTerm, mty: Maybe<&2, C.CTerm>) -> C.CTerm:
  match mty:
    case Some{T}:
      T
    case None{}:
      em_default_ty_ref(bk, x)

def is_clam_stripped(t: C.CTerm) -> Bool:
  match t:
    case C.CLam{_, _, _, _}:
      True{}
    case _:
      False{}

def em_default_eta_ok(t: C.CTerm) -> Bool:
  is_clam_stripped(IR.term_strip(t))

def em_default_eta_go(ok: Bool, tm: C.CTerm, mty: Maybe<&2, C.CTerm>, args: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  match ok:
    case True{}:
      EMRun{EmBody{tm, mty, args}, ks, sc, ce}
    case False{}:
      EMRun{EmSegDone{}, ks, sc, ce}

def em_body_default(has_args: Bool, x: C.CTerm, +mty: Maybe<&2, C.CTerm>, args: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match has_args:
    case True{}:
      +x0 = x
      +ty0 = em_default_ty(ce_bk(ce), x0, mty)
      +_t = term_eta_go(1n, ce_bk(ce), x0, ty0, ce_frs(ce))
      +etm = IR.sub_tm(_t)
      em_default_eta_go(em_default_eta_ok(etm), etm, Some{ty0}, args, ks, sc, ce_set_frs(ce, IR.sub_frs(_t)))
    case False{}:
      +x2 = x
      ck = term_spine(ce_bk(ce), ce_intrs(ce), ce_fcache(ce), x2)
      em_body_tail_call(ck, x2, mty, ks, sc, ce)

def len_vals_go(xs: List<&2, Val>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_vals_go(rest, U32.add(acc, 1))

def is_nil_vals(xs: List<&2, Val>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case _:
      False{}

def is_lam_or_let(x: C.CTerm) -> Bool:
  match x:
    case C.CLam{_, _, _, _}:
      True{}
    case _:
      False{}

def is_let_tm(x: C.CTerm) -> Bool:
  match x:
    case C.CLet{_, _, _, _, _}:
      True{}
    case _:
      False{}

def em_expr_ref_tld(mt: Maybe<&2, C.CTLD>, rk: List<&2, U32>, sp: Spine, mty: Maybe<&2, C.CTerm>, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  match mt:
    case Some{C.CDefDecl{_, _, _, _, _, _, Some{_}, _, _}}:
      +args = sp_args(sp)
      boxes = map_some_lays(IR.mk_boxes(C.len_cterms(args)), Nil{})
      EMRun{EmList{args, boxes, Nil{}, Nil{}, sc_rest(sc)}, Con{EKForClo{rk}, ks}, sc, ce}
    case _:
      +lay = IR.lay_of(ce_bk(ce), IR.el_exp_or_unit(mty))
      EMRun{EmRetVal{Val{repeat_str(IR.len_kinds(IR.lay_ks(lay)), "0ull"), lay, True{}}}, ks, sc, ce}

def em_expr_ref_intr(mi: Maybe<&2, IR.IntrC>, +rk: List<&2, U32>, +sp: Spine, mty: Maybe<&2, C.CTerm>, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  match mi:
    case Some{ic}:
      EMRun{EmList{sp_args(sp), Nil{}, Nil{}, Nil{}, sc_rest(sc)}, Con{EKIntr{rk, ic, sp, mty}, ks}, sc, ce}
    case None{}:
      mt = C.nm_get(C.CTLD, IR.bk_tlds(ce_bk(ce)), rk)
      em_expr_ref_tld(mt, rk, sp, mty, ks, sc, ce)

def em_expr_non_eta_t(t: C.CTerm, sp: Spine, mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match t:
    case C.CRef{+rk, _}:
      mi = IR.intr_of(ce_bk(ce), ce_intrs(ce), rk)
      em_expr_ref_intr(mi, rk, sp, mty, ks, sc, ce)
    case _:
      EMRun{EmExpr{sp_h(sp), mty, mat}, ks, sc, ce}

def em_expr_non_eta(+sp: Spine, mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  em_expr_non_eta_t(sp_t(sp), sp, mty, mat, ks, sc, ce)

def em_expr_eta_chk(meta: Maybe<&2, IR.SubOut>, sp: Spine, mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match meta:
    case Some{IR.SubOut{y, frs1}}:
      EMRun{EmExpr{y, mty, mat}, ks, sc, ce_set_frs(ce, frs1)}
    case None{}:
      em_expr_non_eta(sp, mty, mat, ks, sc, ce)

def em_expr_spin_chk(is_fl: Bool, mk: Maybe<&2, List<&2, U32>>, +sp: Spine, x: C.CTerm, mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  match is_fl mk:
    case True{} Some{+dk}:
      +lays = fi_lays(get_fun_info(ce_bk(ce), ce_fcache(ce), dk))
      EMRun{EmList{sp_xs(sp), map_some_lays(lays, Nil{}), Nil{}, Nil{}, sc_rest(sc)}, Con{EKSpinCall{dk, lays}, ks}, sc, ce}
    case _ _:
      meta = call_eta(ce_bk(ce), ce_fcache(ce), sp, x, ce_frs(ce))
      em_expr_eta_chk(meta, sp, mty, mat, ks, sc, ce)

def em_expr_ref_app(+x: C.CTerm, mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  +bk = ce_bk(ce)
  +sp = term_spine(bk, ce_intrs(ce), ce_fcache(ce), x)
  em_expr_spin_chk(sp_is_flat_call(sp, ce_flats(ce)), sp_k(sp), sp, x, mty, mat, ks, sc, ce)

def all_ty_b_dummy(w: C.CTerm) -> Maybe<&2, C.CTerm>:
  match w:
    case C.CAll{_, _, ai, _, tyB}:
      Some{IR.sub_tm(IR.term_subst_one(tyB, ai, IR.dummy_term(), 902000))}
    case _:
      None{}

def em_expr_lam_chk2(live: Bool, x: C.CTerm, i: U32, body: C.CTerm, mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match live:
    case True{}:
      start_clo(x, mty, ks, sc, ce)
    case False{}:
      +_t1 = IR.term_subst_one(body, i, IR.dummy_term(), ce_frs(ce))
      w = IR.sub_tm(IR.term_wnf(ce_bk(ce), IR.el_exp_or_unit(mty), False{}, 900000))
      EMRun{EmExpr{IR.sub_tm(_t1), all_ty_b_dummy(w), mat}, ks, sc, ce_set_frs(ce, IR.sub_frs(_t1))}

def em_expr_let_chk(used: Bool, lks: List<&2, List<&2, U32>>, pid: U32, v0: C.CTerm, body: C.CTerm, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  match used:
    case False{}:
      EMRun{EmExpr{body, None{}, mat}, ks, sc, ce}
    case True{}:
      +v0b = v0
      +body2 = body
      +sc0 = sc
      vty = IR.el_exp_or_unit(IR.ty_ann(v0b))
      +orig_r = sc_rest(sc0)
      sc1 = sc_set_rest(sc0, Con{body2, orig_r})
      EMRun{EmExpr{v0b, None{}, None{}}, Con{EKLetExpr{pid, IR.let_hd_nm(lks), vty, body2, mat, orig_r}, ks}, sc1, ce}

def em_expr_peeled(x: C.CTerm, +mty: Maybe<&2, C.CTerm>, mat: Maybe<&2, IR.Lay>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match x:
    case C.CVar{_, pid, _, _}:
      +_t = bind_pop(sc, pid)
      EMRun{EmRetVal{svo_v(_t)}, ks, svo_sc(_t), ce}
    case C.CLitU32{v}:
      EMRun{EmRetVal{Val{Con{IR.str_app(C.u32_show(v), "ull"), Nil{}}, IR.lay_w32(), True{}}}, ks, sc, ce}
    case C.CLitF32{v}:
      EMRun{EmRetVal{Val{Con{IR.str_app(C.u32_show(v), "ull"), Nil{}}, IR.lay_w32(), True{}}}, ks, sc, ce}
    case C.CLitNat{v}:
      EMRun{EmRetVal{Val{Con{IR.str_app(C.u32_show(v), "ull"), Nil{}}, IR.lay_w64(), True{}}}, ks, sc, ce}
    case C.CLitStr{cs}:
      +_t = emit_lit_str(ce, cs)
      EMRun{EmRetVal{Val{Con{ci_id(_t), Nil{}}, IR.lay_box(), True{}}}, ks, sc, ci_ce(_t)}
    case C.CRef{k, off}:
      em_expr_ref_app(C.CRef{k, off}, mty, mat, ks, sc, ce)
    case C.CApp{f, a}:
      em_expr_ref_app(C.CApp{f, a}, mty, mat, ks, sc, ce)
    case C.CCtr{ck, xs}:
      emit_ctr_start(ck, xs, mty, mat, ks, sc, ce)
    case C.CLet{lks, Con{+pid, _}, _, Con{v0, _}, +body}:
      used = U32.is_gt(term_use_of(ce_bk(ce), ce_intrs(ce), ce_fcache(ce), body, pid), 0)
      em_expr_let_chk(used, lks, pid, v0, body, mat, ks, sc, ce)
    case C.CLet{_, _, _, _, body}:
      EMRun{EmExpr{body, None{}, mat}, ks, sc, ce}
    case C.CLam{k, +i, q, +body}:
      lam : C.CTerm = C.CLam{k, i, q, body}
      live = fun_live_mty(ce_bk(ce), mty)
      em_expr_lam_chk2(live, lam, i, body, mty, mat, ks, sc, ce)
    case C.CMat{ck, h, m}:
      start_clo(C.CMat{ck, h, m}, mty, ks, sc, ce)
    case C.CEfq{}:
      start_clo(C.CEfq{}, mty, ks, sc, ce)
    case _:
      +lay = IR.lay_of(ce_bk(ce), IR.el_exp_or_unit(mty))
      EMRun{EmRetVal{Val{repeat_str(IR.len_kinds(IR.lay_ks(lay)), "0ull"), lay, True{}}}, ks, sc, ce}

def em_open_mb_cond(multi: Bool, idx: U32, is_last: Bool, cond: String, sc: Scope) -> Scope:
  match multi:
    case False{}:
      sc
    case True{}:
      vt_open_branch2(idx, is_last, cond, sc)

def em_close_mb_cond(multi: Bool, sc: Scope) -> Scope:
  match multi:
    case False{}:
      sc
    case True{}:
      sc_dec_tab(sc)

def em_close_chain(multi: Bool, sc: Scope) -> Scope:
  match multi:
    case False{}:
      sc
    case True{}:
      sc_push(sc, "}")

def em_mb_fields(mb: MatBranch, sc: Scope, ce: CEmit) -> FieldsOut:
  match mb:
    case MBWord{_, _, is_word, bits, val, +flds, sw, lay}:
      match is_word:
        case True{}:
          FieldsOut{word_row_vals2(sw, lay, bits, flds), sc, ce}
        case False{}:
          FieldsOut{nat_row_vals(U32.is_eq(flds, 0), sw, val, lay), sc, ce}
    case MBArr{_, _, is_leaf, +sw, el}:
      match is_leaf:
        case True{}:
          +_t = arr_leaf(sc, sw, el)
          FieldsOut{Con{svo_v(_t), Nil{}}, svo_sc(_t), ce}
        case False{}:
          e0 = C.flatten_rev_chunks(Con{", 0)", Con{sw, Con{"blk_half(e, ", Nil{}}}}, SNil{})
          e1 = C.flatten_rev_chunks(Con{", 1)", Con{sw, Con{"blk_half(e, ", Nil{}}}}, SNil{})
          +_t = emit_hold(Con{e0, Con{e1, Nil{}}}, Con{IR.KBox{}, Con{IR.KBox{}, Nil{}}}, C.str_to_bytes("h"), sc, Nil{})
          +hs = ho_names(_t)
          vs : List<&2, Val> = Con{Val{Con{str_at(hs, 0), Nil{}}, IR.lay_box(), False{}}, Con{Val{Con{str_at(hs, 1), Nil{}}, IR.lay_box(), False{}}, Nil{}}}
          FieldsOut{vs, ho_sc(_t), ce}
    case MBCtr{_, _, ck, is_def, is_box, u, sw}:
      match is_def is_box:
        case True{} _:
          FieldsOut{Con{u, Nil{}}, sc, ce}
        case False{} True{}:
          node_fields(ce, sc, sw, ck, True{})
        case False{} False{}:
          FieldsOut{val_arm(u, ck), sc, ce}

def mb_cond(mb: MatBranch) -> String:
  match mb:
    case MBWord{c, _, _, _, _, _, _, _}:
      c
    case MBArr{c, _, _, _, _}:
      c
    case MBCtr{c, _, _, _, _, _, _}:
      c

def mb_arm(mb: MatBranch) -> C.CTerm:
  match mb:
    case MBWord{_, a, _, _, _, _, _, _}:
      a
    case MBArr{_, a, _, _, _}:
      a
    case MBCtr{_, a, _, _, _, _, _}:
      a

def em_sc_branch(sc: Scope, us: C.IntTrie<Bind>, uk: List<&2, U32>, sp: List<&2, Spare>) -> Scope:
  match sc:
    case Scope{seg, fr, lo, _, _, _, re, dk}:
      Scope{seg, fr, lo, sp, us, uk, re, dk}

def lay_arms_list(l: IR.Lay) -> List<&2, IR.ArmLay>:
  match l:
    case IR.LPack{_, as}:
      as
    case _:
      Nil{}

def build_ctr_mbs_one(is_empty: Bool, is_us: Bool, is_box: Bool, +ck: List<&2, U32>, ah: C.CTerm, +u: Val, +sw: String, lay: IR.Lay, ce: CEmit) -> CeIdOut:
  match is_empty is_us is_box:
    case True{} _ _:
      CeIdOut{"", ce}
    case False{} True{} _:
      io_ops_cond(sw, ce)
    case False{} False{} True{}:
      +_tmp = ce_cid(ce, ck)
      cond = C.flatten_rev_chunks(Con{ci_id(_tmp), Con{" == ", Con{")", Con{sw, Con{"term_aux(", Nil{}}}}}}, SNil{})
      CeIdOut{cond, ci_ce(_tmp)}
    case False{} False{} False{}:
      idx = arm_index_go(lay_arms_list(lay), ck, 0)
      CeIdOut{C.flatten_rev_chunks(Con{C.u32_show(idx), Con{" == ", Con{sw, Nil{}}}}, SNil{}), ce}

def build_ctr_mbs_go(arms: List<&2, MatArm>, +is_box: Bool, +u: Val, +sw: String, +lay: IR.Lay, ce: CEmit, acc: List<&2, MatBranch>) -> CtrMbsOut:
  match arms:
    case Nil{}:
      CtrMbsOut{rev_mbs(acc, Nil{}), ce}
    case Con{MatArm{+ck, +ah}, rest}:
      +is_e = U32.is_eq(C.len_u32(ck), 0)
      +is_u = C.u32_list_eq(ck, C.str_to_bytes("_"))
      +_tmp = build_ctr_mbs_one(is_e, is_u, is_box, ck, ah, u, sw, lay, ce)
      mb : MatBranch = MBCtr{ci_id(_tmp), ah, ck, Bool.or(is_e, is_u), is_box, u, sw}
      build_ctr_mbs_go(rest, is_box, u, sw, lay, ci_ce(_tmp), Con{mb, acc})

def emit_match_dispatch(is_nat: Bool, is_w32: Bool, is_arr: Bool, +x: C.CTerm, +adt: C.CTerm, +ak: List<&2, U32>, +arg0: Val, rem_args: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match is_nat is_w32 is_arr:
    case True{} _ _:
      +bk = ce_bk(ce)
      +self_id = ce_frs(ce)
      ce1 = ce_set_frs(ce, U32.add(self_id, 1))
      self_tm : C.CTerm = C.CVar{C.str_to_bytes("s"), self_id, False{}, None{}}
      +rows = nat_rows_loop(10000n, NRCont{x, 0, Nil{}}, bk, ce_intrs(ce), ce_fcache(ce), self_tm)
      +_t1 = val_to(ce1, sc, arg0, IR.lay_w64())
      +_t2 = val_hold_sc(vo_sc(_t1), vo_v(_t1), C.str_to_bytes("s"))
      +u = svo_v(_t2)
      sc1 = bind_uses(vo_ce(_t1), svo_sc(_t2), self_id, u, rows_arms_list(rows, Nil{}), adt)
      +mbs = build_word_mbs(rows, False{}, hd_str_0(val_ws(u)), IR.lay_w64(), Nil{})
      multi = U32.is_gt(len_mbs_go(mbs, 0), 1)
      +sc1b = sc1
      EMRun{EmMatLoop{mbs, 0, multi, rem_args, sc_uses(sc1b), sc_use_keys(sc1b), sc_spares(sc1b)}, ks, sc_clear_spares(sc1b), vo_ce(_t1)}
    case False{} True{} _:
      +bk = ce_bk(ce)
      +self_id = ce_frs(ce)
      ce1 = ce_set_frs(ce, U32.add(self_id, 1))
      self_tm : C.CTerm = C.CVar{C.str_to_bytes("s"), self_id, False{}, None{}}
      +rows = mat_lits(x, bk, ce_intrs(ce), ce_fcache(ce), ak, self_tm)
      +_t0 = ce_lay_node(ce1, ak)
      node = cl_lay(_t0)
      +_t1 = val_to(cl_ce(_t0), sc, arg0, IR.lay_w32())
      +_t2 = val_hold_sc(vo_sc(_t1), vo_v(_t1), C.str_to_bytes("s"))
      +u = svo_v(_t2)
      sc1 = bind_uses(vo_ce(_t1), svo_sc(_t2), self_id, u, rows_arms_list(rows, Nil{}), adt)
      +mbs = build_word_mbs(rows, True{}, hd_str_0(val_ws(u)), node, Nil{})
      multi = U32.is_gt(len_mbs_go(mbs, 0), 1)
      +sc1b = sc1
      EMRun{EmMatLoop{mbs, 0, multi, rem_args, sc_uses(sc1b), sc_use_keys(sc1b), sc_spares(sc1b)}, ks, sc_clear_spares(sc1b), vo_ce(_t1)}
    case False{} False{} True{}:
      +bk = ce_bk(ce)
      ce0 = ce_mark_arr(ce)
      el = IR.lay_el(bk, hd_cterm_unit(adt_args_of(adt)))
      +_t1 = val_to(ce0, sc, arg0, IR.lay_box())
      +_t2 = val_hold_sc(vo_sc(_t1), vo_v(_t1), C.str_to_bytes("s"))
      +u = svo_v(_t2)
      +sc1 = svo_sc(_t2)
      +mbs = build_arr_mbs2(ma_arms(mat_arms(x)), hd_str_0(val_ws(u)), el, Nil{})
      multi = U32.is_gt(len_mbs_go(mbs, 0), 1)
      EMRun{EmMatLoop{mbs, 0, multi, rem_args, sc_uses(sc1), sc_use_keys(sc1), sc_spares(sc1)}, ks, sc_clear_spares(sc1), vo_ce(_t1)}
    case False{} False{} False{}:
      +bk = ce_bk(ce)
      +at = lay_at2(bk, adt, arg0)
      +lay = pick_lazy_lay(lay_lazy(arg0, at), at)
      +_t1 = val_to(ce, sc, arg0, lay)
      +_t2 = val_hold_sc(vo_sc(_t1), vo_v(_t1), C.str_to_bytes("s"))
      +u = svo_v(_t2)
      +sc1 = svo_sc(_t2)
      arms = mat_ctrs(bk, x, ak)
      +_t3 = build_ctr_mbs_go(arms, IR.lay_is_box(lay), u, hd_str_0(val_ws(u)), lay, vo_ce(_t1), Nil{})
      +mbs = cmo_mbs(_t3)
      multi = U32.is_gt(len_mbs_go(mbs, 0), 1)
      EMRun{EmMatLoop{mbs, 0, multi, rem_args, sc_uses(sc1), sc_use_keys(sc1), sc_spares(sc1)}, ks, sc_clear_spares(sc1), cmo_ce(_t3)}

def emit_match_start2(x: C.CTerm, mty: Maybe<&2, C.CTerm>, args: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match x args:
    case C.CEfq{} _:
      sc1 = sc_push(sc_push(spare_flush(sc), "err_post(e.mem, ERR_TAGS);"), "return 0;")
      EMRun{EmSegDone{}, ks, sc1, ce}
    case _ Con{a0, rem}:
      +bk = ce_bk(ce)
      w = IR.sub_tm(IR.term_wnf(bk, IR.el_exp_or_unit(mty), False{}, 900000))
      +adt = all_ty_a(bk, w)
      +ak = adt_k_of(adt)
      is_nat = C.u32_list_eq(ak, C.str_to_bytes("Nat"))
      is_w32 = Bool.or(C.u32_list_eq(ak, C.str_to_bytes("U32")), C.u32_list_eq(ak, C.str_to_bytes("F32")))
      is_arr = C.u32_list_eq(ak, C.str_to_bytes("Array"))
      emit_match_dispatch(is_nat, is_w32, is_arr, x, adt, ak, a0, rem, ks, sc, ce)
    case _ Nil{}:
      EMRun{EmSegDone{}, ks, sc, ce}

# Fork helpers

def em_body_peeled(x: C.CTerm, mty: Maybe<&2, C.CTerm>, +args: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match x:
    case C.CLam{k, i, _, body}:
      w = IR.sub_tm(IR.term_wnf(ce_bk(ce), IR.el_exp_or_unit(mty), False{}, 900000))
      em_body_lam_wnf(w, k, i, body, args, ks, sc, ce)
    case C.CMat{ck, h, m}:
      emit_match_start2(C.CMat{ck, h, m}, mty, args, ks, sc, ce)
    case C.CEfq{}:
      emit_match_start2(C.CEfq{}, mty, args, ks, sc, ce)
    case C.CLet{lks, +ids, _, +vs, +body}:
      is_fk = Bool.or(U32.is_ge(C.len_u32(ids), 2), first_v_is_call(vs, ce_bk(ce), ce_intrs(ce), ce_fcache(ce), ce_flats(ce)))
      em_body_let_kind(is_fk, lks, ids, vs, body, ks, sc, ce)
    case other:
      em_body_default(U32.is_gt(len_vals_go(args, 0), 0), other, mty, args, ks, sc, ce)

def em_body_anf_chk(do_anf: Bool, x: C.CTerm, +mty: Maybe<&2, C.CTerm>, args: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match do_anf:
    case False{}:
      em_body_peeled(x, mty, args, ks, sc, ce)
    case True{}:
      +_t = anf(ce_bk(ce), ce_intrs(ce), ce_fcache(ce), ce_flats(ce), x, mty, ce_frs(ce))
      +ce1 = ce_set_frs(ce, anf_out_frs(_t))
      +_p = IR.ty_peel(anf_out_tm(_t), mty)
      x2 = peel_tm(_p)
      mty2 = peel_ty(_p)
      em_body_peeled(x2, mty2, args, ks, sc, ce1)

def em_body_clo_chk(make_clo: Bool, +x: C.CTerm, mty: Maybe<&2, C.CTerm>, +args: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, +ce: CEmit) -> EmMach:
  match make_clo:
    case True{}:
      start_clo(x, mty, Con{EKPut{}, ks}, sc, ce)
    case False{}:
      do_anf = Bool.or(is_let_tm(x), Bool.and(is_nil_vals(args), Bool.not(is_lam_or_let(x))))
      em_body_anf_chk(do_anf, x, mty, args, ks, sc, ce)

def prepend_tag_if(has_tag: Bool, arms: List<&2, IR.ArmLay>, ck: List<&2, U32>, fws: List<&2, String>) -> List<&2, String>:
  match has_tag:
    case True{}:
      Con{C.u32_show(arm_index_go(arms, ck, 0)), fws}
    case False{}:
      fws

def em_ctr_adt_box(is_box_pos: Bool, ck: List<&2, U32>, ws_pad: List<&2, String>, lay: IR.Lay, +stat: Bool, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  match is_box_pos:
    case False{}:
      EMRun{EmRetVal{Val{ws_pad, lay, stat}}, ks, sc, ce}
    case True{}:
      +_t = ctr_build(ce, sc, ck, ws_pad, stat)
      EMRun{EmRetVal{Val{Con{so_s(_t), Nil{}}, IR.lay_box(), stat}}, ks, so_sc(_t), so_ce(_t)}

def em_ctr_adt_finish2(+ck: List<&2, U32>, +lay: IR.Lay, is_box_pos: Bool, +vs: List<&2, Val>, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  stat = all_vals_stat_go(vs, True{})
  arm_ls = lay_arm_lays_for(lay, ck)
  +_t1 = conv_vals_ws(vs, arm_ls, ce, sc, Nil{})
  fws = wo_ws(_t1)
  sc1 = wo_sc(_t1)
  ce1 = wo_ce(_t1)
  +arms = lay_arms_list(lay)
  ws0 = prepend_tag_if(U32.is_gt(IR.len_arms(arms), 1), arms, ck, fws)
  ws_pad = pad_ws_0_go(U32.to_nat(IR.len_kinds(IR.lay_ks(lay))), ws0, Nil{})
  em_ctr_adt_box(is_box_pos, ck, ws_pad, lay, stat, ks, sc1, ce1)

def em_ctr_arr_finish(is_leaf: Bool, vs: List<&2, Val>, el: IR.Lay, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  match is_leaf:
    case True{}:
      +_t = arr_new(ce, sc, "0", val_at(vs, 0), el)
      EMRun{EmRetVal{Val{Con{so_s(_t), Nil{}}, IR.lay_box(), False{}}}, ks, so_sc(_t), so_ce(_t)}
    case False{}:
      +vs2 = vs
      w0 = hd_str_0(val_ws(val_at(vs2, 0)))
      w1 = hd_str_0(val_ws(val_at(vs2, 1)))
      res = C.flatten_rev_chunks(Con{")", Con{w1, Con{", ", Con{w0, Con{"blk_node(e, ", Nil{}}}}}}, SNil{})
      EMRun{EmRetVal{Val{Con{res, Nil{}}, IR.lay_box(), False{}}}, ks, sc, ce}

def em_fork_seq_done(is_fork: Bool, +body: C.CTerm, +j_name: List<&2, U32>, +j_fid: String, hold_caps: List<&2, LiveCap>, orig_fis: List<&2, ForkItem>, ks: List<&2, EmK>, +sc: Scope, +ce: CEmit) -> EmMach:
  match is_fork:
    case False{}:
      EMRun{EmBody{body, None{}, Nil{}}, ks, sc, ce}
    case True{}:
      +us = sc_uses(sc)
      +live = app_livecaps(join_live_caps_go(hold_caps, us, Nil{}), fis_to_live_caps2(orig_fis, us, Nil{}))
      jws = join_jump_ws_go2(live, us, Nil{})
      +_t1 = emit_jump(ce, sc, jws, j_name, False{})
      +ce1b = sco_ce(_t1)
      +sc_old = sco_sc(_t1)
      ret_l = seg_ret_of(sc_seg(sc_old))
      +_t2 = seg_open(ce1b, sc_old, j_fid, j_name, ret_l, False{}, 0, Nil{}, live, C.str_to_bytes("u"), IR.lay_pack(Nil{}), Con{body, Nil{}})
      EMRun{EmBody{body, None{}, Nil{}}, Con{EKRestoreSeg{sc_old}, ks}, soo_sc(_t2), ce1b}

def mk_spin_o_ws(ks: List<&2, IR.WKind>, +o_nm: String, +j: U32, acc: List<&2, String>) -> List<&2, String>:
  match ks:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{IR.KW32{}, rest}:
      w = C.flatten_rev_chunks(Con{"]", Con{C.u32_show(j), Con{"[", Con{o_nm, Con{"(u32)", Nil{}}}}}}, SNil{})
      mk_spin_o_ws(rest, o_nm, U32.add(j, 1), Con{w, acc})
    case Con{_, rest}:
      w = C.flatten_rev_chunks(Con{"]", Con{C.u32_show(j), Con{"[", Con{o_nm, Nil{}}}}}, SNil{})
      mk_spin_o_ws(rest, o_nm, U32.add(j, 1), Con{w, acc})

def sc_reg_locals_go(ws: List<&2, String>, lo: C.NameMap<List<&2, U32>>) -> C.NameMap<List<&2, U32>>:
  match ws:
    case Nil{}:
      lo
    case Con{w, rest}:
      sc_reg_locals_go(rest, C.nm_set(List<&2, U32>, lo, C.str_to_bytes(w), C.str_to_bytes("o")))

def sc_reg_locals(sc: Scope, ws: List<&2, String>) -> Scope:
  match sc:
    case Scope{seg, fr, lo, sp, us, uk, re, dk}:
      Scope{seg, fr, sc_reg_locals_go(ws, lo), sp, us, uk, re, dk}

def emit_spin_finish(+dk: List<&2, U32>, lays: List<&2, IR.Lay>, vs: List<&2, Val>, kr: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  +_t1 = conv_vals_ws(vs, lays, ce, sc, Nil{})
  ws = wo_ws(_t1)
  sc1 = wo_sc(_t1)
  ce1 = wo_ce(_t1)
  +_t2 = ce_spin_fid(ce1, dk)
  +sname = ci_id(_t2)
  +ce2 = ci_ce(_t2)
  sc2 = sc_add_ref(sc1, sname)
  +ret = fi_ret(get_fun_info(ce_bk(ce2), ce_fcache(ce2), dk))
  +rks = IR.lay_ks(ret)
  +_t3 = name_local(sc2, C.str_to_bytes("o"))
  +o_nm = lo_name(_t3)
  sc3 = lo_sc(_t3)
  l_decl = C.flatten_rev_chunks(Con{"];", Con{C.u32_show(IR.len_kinds(rks)), Con{"[", Con{o_nm, Con{"Term ", Nil{}}}}}}, SNil{})
  args_s = join_strs(Con{"e", Con{o_nm, ws}}, ", ")
  l_if = C.flatten_rev_chunks(Con{") == 0) {", Con{args_s, Con{"(", Con{sname, Con{"if (", Nil{}}}}}}, SNil{})
  sc4 = sc_push(sc_dec_tab(sc_push(sc_inc_tab(sc_push(sc_push(sc3, l_decl), l_if)), "return 0;")), "}")
  +o_ws = mk_spin_o_ws(rks, o_nm, 0, Nil{})
  sc5 = sc_reg_locals(sc4, o_ws)
  EMRun{EmRetVal{Val{o_ws, ret, False{}}}, kr, sc5, ce2}

def em_step(st: EmSt, ks: List<&2, EmK>, sc: Scope, ce: CEmit) -> EmMach:
  match st:
    case EmBody{t, mty, +args}:
      +ce0 = ce
      +_p = IR.ty_peel(t, mty)
      +x = peel_tm(_p)
      +mty1 = peel_ty(_p)
      make_clo = Bool.and(is_nil_vals(args), fun_live_check(x, ce_bk(ce0), mty1))
      em_body_clo_chk(make_clo, x, mty1, args, ks, sc, ce0)
    case EmExpr{t, mty, mat}:
      +_p = IR.ty_peel(t, mty)
      x = peel_tm(_p)
      mty1 = peel_ty(_p)
      em_expr_peeled(x, mty1, mat, ks, sc, ce)
    case EmList{xs, +ats, +tys, acc, orig_rest}:
      match xs:
        case Nil{}:
          EMRun{EmRetVals{rev_vals(acc, Nil{})}, ks, sc_set_rest(sc, orig_rest), ce}
        case Con{x, +xr}:
          +or2 = orig_rest
          sc1 = sc_set_rest(sc, C.app_cterms(xr, or2))
          EMRun{EmExpr{x, hd_mty(tys), hd_mlay(ats)}, Con{EKList{xr, tl_mlay(ats), tl_mty(tys), acc, or2}, ks}, sc1, ce}
    case EmMatLoop{mbs, +idx, +multi, +rem_args, +saved_uses, +saved_uk, +saved_spares}:
      match mbs:
        case Nil{}:
          sc1 = em_close_chain(multi, sc)
          EMRun{EmSegDone{}, ks, sc_clear_spares(sc1), ce}
        case Con{+mb, +rem}:
          sc1 = em_open_mb_cond(multi, idx, is_nil_mbs(rem), mb_cond(mb), sc)
          sc_arm0 = em_sc_branch(sc1, saved_uses, saved_uk, saved_spares)
          +arm = mb_arm(mb)
          +ce0 = ce
          sc_arm1 = bind_dead(ce0, sc_arm0, Con{arm, Nil{}})
          +_tf = em_mb_fields(mb, sc_arm1, ce0)
          next_args = app_vals(fo_vs(_tf), rem_args)
          EMRun{EmBody{arm, None{}, next_args}, Con{EKMatArm{rem, idx, multi, rem_args, saved_uses, saved_uk, saved_spares}, ks}, fo_sc(_tf), fo_ce(_tf)}
    case EmForkParArgs{fis, +orig_vs, +body, +idx, acc_args, +j_name, +j_fid, +seq_sc, +all_fis}:
      match fis:
        case Nil{}:
          +ce0 = ce
          +sc0 = sc
          +hold_caps = collect_hold_caps(sc_use_keys(sc0), sc_uses(sc0), ce_bk(ce0), ce_intrs(ce0), ce_fcache(ce0), body, Nil{})
          +caps_ws = caps_ws_go(hold_caps, Nil{})
          +_t1 = emit_task(sc0, j_fid, C.len_cterms(orig_vs), caps_ws, "WL_CONT", "WL_IDX")
          +jn = lo_name(_t1)
          +jt = C.flatten_rev_chunks(Con{")", Con{jn, Con{", ", Con{j_fid, Con{"term_tsk(", Nil{}}}}}}, SNil{})
          +_t2 = emit_par_spawn_go2(all_fis, rev_str_lists(acc_args, Nil{}), jn, jt, len_strs(caps_ws), lo_sc(_t1), ce0)
          sc_after = sc_push(sc_dec_tab(sc_push(sco_sc(_t2), C.flatten_rev_chunks(Con{";", Con{jt, Con{"return ", Nil{}}}}, SNil{}))), "}")
          sc_seq_ready = sc_set_seg(seq_sc, sc_seg(sc_after))
          EMRun{EmForkSeqLoop{all_fis, body, 0, True{}, j_name, j_fid, hold_caps, C.ITEmp{}, 0, all_fis}, ks, sc_seq_ready, sco_ce(_t2)}
        case Con{ForkItem{_, _, _, +sp}, rem}:
          +ce0 = ce
          ck = sp_k_or_clo(sp)
          +lays = fi_lays(get_fun_info(ce_bk(ce0), ce_fcache(ce0), ck))
          rest_par = C.app_cterms(list_without_idx_go(orig_vs, 0, idx, Nil{}), Con{body, Nil{}})
          EMRun{EmList{sp_xs(sp), map_some_lays(lays, Nil{}), Nil{}, Nil{}, rest_par}, Con{EKForkParOne{rem, orig_vs, body, idx, acc_args, j_name, j_fid, seq_sc, all_fis, lays}, ks}, sc, ce0}
    case EmForkSeqLoop{fis, +body, +idx, +is_fork, +j_name, +j_fid, +hold_caps, pos_map, depth, +orig_fis}:
      match fis:
        case Nil{}:
          em_fork_seq_done(is_fork, body, j_name, j_fid, hold_caps, orig_fis, ks, sc, ce)
        case Con{ForkItem{pnm, pid, vty, +sp}, +rem}:
          +ce0 = ce
          fi : ForkItem = ForkItem{pnm, pid, vty, sp}
          ck = sp_k_or_clo(sp)
          +lays = fi_lays(get_fun_info(ce_bk(ce0), ce_fcache(ce0), ck))
          chain_t = fis_to_let(rem, body)
          EMRun{EmList{sp_xs(sp), map_some_lays(lays, Nil{}), Nil{}, Nil{}, Con{chain_t, Nil{}}}, Con{EKForkSeqOne{fi, rem, body, idx, is_fork, j_name, j_fid, hold_caps, pos_map, depth, orig_fis, lays}, ks}, sc, ce0}
    case EmRetVal{v}:
      match ks:
        case Nil{}:
          EMDone{ce_push_seg(ce, sc_seg(sc))}
        case Con{k, kr}:
          match k:
            case EKList{xr, ar, tr, acc, orig_rest}:
              EMRun{EmList{xr, ar, tr, Con{v, acc}, orig_rest}, kr, sc, ce}
            case EKPut{}:
              +_t = emit_put(ce, sc, v)
              EMRun{EmSegDone{}, kr, sco_sc(_t), sco_ce(_t)}
            case EKLetExpr{pid, pnm, vty, +body, mat, +orig_rest}:
              +_t = val_hold_sc(sc, v, pnm)
              +ce0 = ce
              sc1 = bind_uses(ce0, svo_sc(_t), pid, svo_v(_t), Con{body, orig_rest}, vty)
              EMRun{EmExpr{body, None{}, mat}, kr, sc_set_rest(sc1, orig_rest), ce0}
            case EKLetBody{pid, pnm, vty, +body}:
              +_t = val_hold_sc(sc, v, pnm)
              +ce0 = ce
              sc1 = bind_uses(ce0, svo_sc(_t), pid, svo_v(_t), Con{body, Nil{}}, vty)
              sc2 = bind_dead(ce0, sc1, Con{body, Nil{}})
              EMRun{EmBody{body, None{}, Nil{}}, kr, sc2, ce0}
            case EKCtrNat{n}:
              ex = C.flatten_rev_chunks(Con{")", Con{C.u32_show(n), Con{" + ", Con{hd_str_0(val_ws(v)), Con{"nat_chk(e, ", Nil{}}}}}}, SNil{})
              EMRun{EmRetVal{Val{Con{ex, Nil{}}, IR.lay_w64(), False{}}}, kr, sc, ce}
            case _:
              EMRun{EmSegDone{}, kr, sc, ce}
    case EmRetVals{vs}:
      match ks:
        case Nil{}:
          EMDone{ce_push_seg(ce, sc_seg(sc))}
        case Con{k, kr}:
          match k:
            case EKIntr{rk, ic, m, mty}:
              +_t = emit_intr_finish2(rk, ic, m, mty, vs, sc, ce)
              EMRun{EmRetVal{vo_v(_t)}, kr, vo_sc(_t), vo_ce(_t)}
            case EKForClo{rk}:
              +_t1 = conv_vals_box_ws(vs, ce, sc, Nil{})
              +_t2 = ce_fid(wo_ce(_t1), rk)
              +_t3 = seg_clo(ci_ce(_t2), wo_sc(_t1), ci_id(_t2), wo_ws(_t1))
              EMRun{EmRetVal{Val{Con{so_s(_t3), Nil{}}, IR.lay_box(), False{}}}, kr, so_sc(_t3), so_ce(_t3)}
            case EKCtrArr{ck, el}:
              em_ctr_arr_finish(C.u32_list_eq(ck, C.str_to_bytes("ALeaf")), vs, el, kr, sc, ce)
            case EKCtrWord{wlay}:
              v0 = val_at(vs, 0)
              +ws0 = val_ws(v0)
              res = pack_word_val_if(U32.is_gt(len_strs(ws0), 1), ws0)
              EMRun{EmRetVal{Val{Con{res, Nil{}}, wlay, False{}}}, kr, sc, ce}
            case EKCtrAdt{ck, _, lay, is_b}:
              em_ctr_adt_finish2(ck, lay, is_b, vs, kr, sc, ce)
            case EKSpinCall{dk, lays}:
              emit_spin_finish(dk, lays, vs, kr, sc, ce)
            case EKTailCall{dk, bang, lays}:
              +_t1 = conv_vals_ws(vs, lays, ce, sc, Nil{})
              sc1 = spare_flush(wo_sc(_t1))
              +_t2 = emit_jump(wo_ce(_t1), sc1, wo_ws(_t1), dk, bang)
              EMRun{EmSegDone{}, kr, sco_sc(_t2), sco_ce(_t2)}
            case EKForkParOne{rem, orig_vs, body, idx, acc_args, j_name, j_fid, seq_sc, all_fis, lays}:
              +_t1 = conv_vals_ws(vs, lays, ce, sc, Nil{})
              EMRun{EmForkParArgs{rem, orig_vs, body, U32.add(idx, 1), Con{wo_ws(_t1), acc_args}, j_name, j_fid, seq_sc, all_fis}, kr, wo_sc(_t1), wo_ce(_t1)}
            case EKForkSeqOne{fi, +rem, +body, +idx, +is_fork, j_name, j_fid, +hold_caps, pos_map, depth, +orig_fis, lays}:
              ForkItem{pnm, pid, vty, +sp} = fi
              +ck = sp_k_or_clo(sp)
              +_t1 = conv_vals_ws(vs, lays, ce, sc, Nil{})
              +sc1 = spare_flush(wo_sc(_t1))
              +_t2 = ce_seg_name(wo_ce(_t1), sc_def_k(sc1), "k")
              +kname = cn_name(_t2)
              +_t3 = ce_fid(cn_ce(_t2), kname)
              +kf = ci_id(_t3)
              +all_caps = collect_all_live_caps(sc_use_keys(sc1), sc_uses(sc1), Nil{})
              new_caps = filter_new_caps(U32.is_eq(idx, 0), prev_fi_pid_if(U32.is_eq(idx, 0), orig_fis, idx), all_caps, Nil{})
              +_tp = assign_stk_pos(new_caps, pos_map, depth, Nil{})
              +pos_map2 = po_pm(_tp)
              +depth2 = po_dep(_tp)
              sc2 = emit_seq_cont_chain(is_fork, po_ws(_tp), kf, sc1)
              jump_bang = Bool.and(Bool.not(is_fork), sp_bang(sp))
              +_tj = emit_jump(ci_ce(_t3), sc2, wo_ws(_t1), ck, jump_bang)
              +ce_after = sco_ce(_tj)
              +sc_done = sco_sc(_tj)
              +top = IR.pick_u32(is_nil_fis(rem), 0, depth2)
              +held = filter_held_caps(all_caps, pos_map2, Nil{})
              fa = build_frame_at(held, pos_map2, top, Nil{})
              ret_call = fi_ret(get_fun_info(ce_bk(ce_after), ce_fcache(ce_after), ck))
              +chain_rest : List<&2, C.CTerm> = Con{fis_to_let(rem, body), hold_terms(hold_caps, Nil{})}
              +_to = seg_open(ce_after, sc_done, kf, kname, seg_ret_of(sc_seg(sc_done)), True{}, U32.sub(depth2, top), fa, held, pnm, ret_call, chain_rest)
              sc_next = bind_uses(ce_after, soo_sc(_to), pid, soo_rv(_to), chain_rest, vty)
              EMRun{EmForkSeqLoop{rem, body, U32.add(idx, 1), is_fork, j_name, j_fid, hold_caps, pos_map2, depth2, orig_fis}, Con{EKRestoreSeg{sc_done}, kr}, sc_next, ce_after}
            case _:
              EMRun{EmSegDone{}, kr, sc, ce}
    case EmSegDone{}:
      match ks:
        case Nil{}:
          EMDone{ce_push_seg(ce, sc_seg(sc))}
        case Con{EKCloFinish{saved_sc, clo_str}, kr}:
          +sc0 = sc
          ce1 = ce_push_seg(ce, sc_seg(sc0))
          EMRun{EmRetVal{Val{Con{clo_str, Nil{}}, IR.lay_box(), False{}}}, kr, sc_restore_fresh(saved_sc, sc0), ce1}
        case Con{EKRestoreSeg{saved_sc}, kr}:
          +sc0 = sc
          ce1 = ce_push_seg(ce, sc_seg(sc0))
          EMRun{EmSegDone{}, kr, sc_restore_fresh(saved_sc, sc0), ce1}
        case Con{EKMatArm{rem, idx, +multi, rem_args, saved_uses, saved_uk, saved_spares}, kr}:
          sc1 = em_close_mb_cond(multi, spare_flush(sc))
          EMRun{EmMatLoop{rem, U32.add(idx, 1), multi, rem_args, saved_uses, saved_uk, saved_spares}, kr, sc1, ce}
        case Con{_, kr}:
          EMRun{EmSegDone{}, kr, sc, ce}

def em_loop(fuel: Nat, mach: EmMach) -> CEmit:
  match fuel mach:
    case _ EMDone{ce}:
      ce
    case 0n EMRun{_, _, sc, ce}:
      ce_push_seg(ce, sc_seg(sc))
    case 1n+f EMRun{st, ks, sc, ce}:
      em_loop(f, em_step(st, ks, sc, ce))

# ---- Def Emitter Entry Point ----

def dom_hd_nm(ds: List<&2, IR.Dom>) -> List<&2, U32>:
  match ds:
    case Con{IR.Dom{_, k, _, _}, _}:
      k
    case Nil{}:
      C.str_to_bytes("k")

def dom_tl(ds: List<&2, IR.Dom>) -> List<&2, IR.Dom>:
  match ds:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

def open_def_params2(lays: List<&2, IR.Lay>, +live: List<&2, IR.Dom>, sc: Scope, av: List<&2, Val>, ap: List<&2, String>, ak: List<&2, IR.WKind>) -> FreshCapsOut:
  match lays:
    case Nil{}:
      FreshCapsOut{rev_vals(av, Nil{}), C.rev_strs(ap, Nil{}), IR.rev_kinds(ak, Nil{}), sc}
    case Con{+l, lr}:
      +_t = fresh_ws_for_lay(IR.lay_ks(l), dom_hd_nm(live), sc, Nil{})
      +ws = ho_names(_t)
      open_def_params2(lr, dom_tl(live), ho_sc(_t), Con{Val{ws, l, False{}}, av}, C.rev_strs(ws, ap), IR.rev_kinds(IR.lay_ks(l), ak))

def emit_def_kind(mf: Maybe<&2, List<&2, List<&2, U32>>>, mv: Maybe<&2, C.CTerm>, k: List<&2, U32>, dT: C.CTerm, ps: List<&2, String>, vals: List<&2, Val>, sc1: Scope, ce1: CEmit) -> CEmit:
  match mf mv:
    case Some{_} _:
      +_t1 = ctr_build(ce1, sc1, k, ps, False{})
      +_t2 = emit_put(so_ce(_t1), so_sc(_t1), Val{Con{so_s(_t1), Nil{}}, IR.lay_box(), False{}})
      ce_push_seg(sco_ce(_t2), sc_seg(sco_sc(_t2)))
    case None{} Some{body}:
      em_loop(2000000n, EMRun{EmBody{body, Some{dT}, vals}, Nil{}, sc1, ce1})
    case None{} None{}:
      ce1

def emit_one_def(ce: CEmit, +k: List<&2, U32>, tld: C.CTLD) -> CEmit:
  match tld:
    case C.CDefDecl{_, _, dT, mv, _, _, mf, _, _}:
      +ce0 = ce
      +_fi = get_fun_info(ce_bk(ce0), ce_fcache(ce0), k)
      live = fi_live(_fi)
      lays = fi_lays(_fi)
      +ret = fi_ret(_fi)
      +_tf = ce_fid(ce0, k)
      +fid = ci_id(_tf)
      ce1 = ci_ce(_tf)
      sc0 : Scope = Scope{seg_new(fid, k, ret, Nil{}, Nil{}, False{}, 0, Nil{}), C.nm_emp(U32), C.nm_emp(List<&2, U32>), Nil{}, C.ITEmp{}, Nil{}, Nil{}, k}
      +_tp = open_def_params2(lays, live, sc0, Nil{}, Nil{}, Nil{})
      +ps = fco_ps(_tp)
      real_seg = seg_new(fid, k, ret, ps, fco_ks(_tp), False{}, 0, Nil{})
      sc1 = sc_set_seg(fco_sc(_tp), real_seg)
      emit_def_kind(mf, mv, k, dT, ps, fco_vals(_tp), sc1, ce1)
    case _:
      ce

def build_fcache_one(mt: Maybe<&2, C.CTLD>, bk: C.CBook, +k: List<&2, U32>, fc: C.NameMap<IR.FunInfo>) -> C.NameMap<IR.FunInfo>:
  match mt:
    case Some{C.CDefDecl{dn, dx, dT, mv, ib, iu, mf, ns, il}}:
      +bk2 = bk
      C.nm_set(IR.FunInfo, fc, k, IR.fun_of_def(bk2, dn, dT, mv, mf))
    case _:
      fc

def build_fcache_go(srcs: List<&2, List<&2, U32>>, +bk: C.CBook, fc: C.NameMap<IR.FunInfo>) -> C.NameMap<IR.FunInfo>:
  match srcs:
    case Nil{}:
      fc
    case Con{+k, rest}:
      fc2 = build_fcache_one(C.nm_get(C.CTLD, IR.bk_tlds(bk), k), bk, k, fc)
      build_fcache_go(rest, bk, fc2)

def emit_one_def_got(mt: Maybe<&2, C.CTLD>, ce: CEmit, k: List<&2, U32>) -> CEmit:
  match mt:
    case Some{tld}:
      emit_one_def(ce, k, tld)
    case None{}:
      ce

def emit_one_spin_body(mv: Maybe<&2, C.CTerm>, dT: C.CTerm, vals: List<&2, Val>, sc1: Scope, ce1: CEmit) -> CEmit:
  match mv:
    case Some{body}:
      em_loop(2000000n, EMRun{EmBody{body, Some{dT}, vals}, Nil{}, sc1, ce1})
    case None{}:
      ce1

def emit_one_spin(ce: CEmit, +k: List<&2, U32>, tld: C.CTLD) -> CEmit:
  match tld:
    case C.CDefDecl{_, _, dT, mv, _, _, None{}, _, _}:
      +ce0 = ce
      +_fi = get_fun_info(ce_bk(ce0), ce_fcache(ce0), k)
      live = fi_live(_fi)
      lays = fi_lays(_fi)
      +ret = fi_ret(_fi)
      +_tf = ce_spin_fid(ce0, k)
      +sname = ci_id(_tf)
      ce1 = ci_ce(_tf)
      sc0 : Scope = Scope{seg_new_kind(sname, k, ret, Nil{}, Nil{}, False{}, 0, Nil{}, SKNative{}), C.nm_emp(U32), C.nm_emp(List<&2, U32>), Nil{}, C.ITEmp{}, Nil{}, Nil{}, k}
      +_tp = open_def_params2(lays, live, sc0, Nil{}, Nil{}, Nil{})
      +ps = fco_ps(_tp)
      real_seg = seg_new_kind(sname, k, ret, ps, fco_ks(_tp), False{}, 0, Nil{}, SKNative{})
      sc1 = sc_set_seg(fco_sc(_tp), real_seg)
      emit_one_spin_body(mv, dT, fco_vals(_tp), sc1, ce1)
    case _:
      ce

def emit_one_spin_got(mt: Maybe<&2, C.CTLD>, ce: CEmit, k: List<&2, U32>) -> CEmit:
  match mt:
    case Some{tld}:
      emit_one_spin(ce, k, tld)
    case None{}:
      ce

type DrainSt is Data:
  DRRun{ce: CEmit, wq: WorkQ}
  DRDone{ce: CEmit}

def drain_workq_step(+ce0: CEmit, wq: WorkQ) -> DrainSt:
  match wq:
    case WorkQ{ws, Con{+k, wqr}, ss, sq}:
      ce1 = ce_set_wq(ce0, WorkQ{ws, wqr, ss, sq})
      +ce2 = emit_one_def_got(C.nm_get(C.CTLD, IR.bk_tlds(ce_bk(ce0)), k), ce1, k)
      DRRun{ce2, ce_wq(ce2)}
    case WorkQ{ws, Nil{}, ss, Con{+k, sqr}}:
      ce1 = ce_set_wq(ce0, WorkQ{ws, Nil{}, ss, sqr})
      +ce2 = emit_one_spin_got(C.nm_get(C.CTLD, IR.bk_tlds(ce_bk(ce0)), k), ce1, k)
      DRRun{ce2, ce_wq(ce2)}
    case WorkQ{_, Nil{}, _, Nil{}}:
      DRDone{ce0}

def drain_workq_go(fuel: Nat, st: DrainSt) -> CEmit:
  match fuel st:
    case _ DRDone{ce}:
      ce
    case 0n DRRun{ce, _}:
      ce
    case 1n+f DRRun{ce0, wq}:
      drain_workq_go(f, drain_workq_step(ce0, wq))

def drain_workq_loop(fuel: Nat, +ce: CEmit) -> CEmit:
  drain_workq_go(fuel, DRRun{ce, ce_wq(ce)})

def queue_wl_list(xs: List<&2, List<&2, U32>>, ce: CEmit) -> CEmit:
  match xs:
    case Nil{}:
      ce
    case Con{k, rest}:
      queue_wl_list(rest, ci_ce(ce_fid(ce, k)))

# ---- OptInfo Pre-Pass: Flat Functions, Forky Defs, Exact Hot ADTs ----

type OptScanOut is Data:
  OptScanOut{
    ok_flat: Bool,
    has_fork: Bool,
    deps: List<&2, List<&2, U32>>,
    dup_tys: List<&2, C.CTerm>,
    open_dup: Bool
  }

type OSSt is Data:
  OSTerm{t: C.CTerm, tail: Bool, seen: C.IntTrie<Unit>, added: List<&2, U32>}
  OSList{xs: List<&2, C.CTerm>, seen: C.IntTrie<Unit>, added: List<&2, U32>}
  OSRet{seen: C.IntTrie<Unit>, added: List<&2, U32>}

type OSK is Data:
  OKList{rest: List<&2, C.CTerm>}
  OKMatM{m: C.CTerm, base_seen: C.IntTrie<Unit>, base_added: List<&2, U32>, tail: Bool}
  OKMatJoin{added_h: List<&2, U32>}
  OKLetBody{body: C.CTerm, tail: Bool}

type OSMach is Data:
  OSRun{st: OSSt, ks: List<&2, OSK>, ok: Bool, fk: Bool, deps: List<&2, List<&2, U32>>, dtys: List<&2, C.CTerm>, od: Bool}
  OSDone{out: OptScanOut}

def it_set_all_u32(ids: List<&2, U32>, t: C.IntTrie<Unit>) -> C.IntTrie<Unit>:
  match ids:
    case Nil{}:
      t
    case Con{i, rest}:
      it_set_all_u32(rest, C.it_set(Unit, t, i, Unit{}))

def os_var_dup(is_dup: Bool, +i: U32, mty: Maybe<&2, C.CTerm>, seen: C.IntTrie<Unit>, added: List<&2, U32>, ks: List<&2, OSK>, ok: Bool, fk: Bool, deps: List<&2, List<&2, U32>>, dtys: List<&2, C.CTerm>, od: Bool) -> OSMach:
  match is_dup mty:
    case False{} _:
      OSRun{OSRet{C.it_set(Unit, seen, i, Unit{}), Con{i, added}}, ks, ok, fk, deps, dtys, od}
    case True{} Some{T}:
      OSRun{OSRet{seen, added}, ks, ok, fk, deps, Con{T, dtys}, od}
    case True{} None{}:
      OSRun{OSRet{seen, added}, ks, ok, fk, deps, dtys, True{}}

def os_is_arr_hot_op(+rk: List<&2, U32>) -> Bool:
  Bool.or(
    Bool.or(C.u32_list_eq(rk, C.str_to_bytes("Array.new")), C.u32_list_eq(rk, C.str_to_bytes("Array.get"))),
    Bool.or(C.u32_list_eq(rk, C.str_to_bytes("Array.get_unchecked")), C.u32_list_eq(rk, C.str_to_bytes("Array.clone")))
  )

def os_push_arr_hot(is_arr: Bool, all: List<&2, C.CTerm>, dtys: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match is_arr all:
    case True{} Con{el_ty, _}:
      Con{el_ty, dtys}
    case _ _:
      dtys

def os_arr_hot_t(t: C.CTerm, all: List<&2, C.CTerm>, dtys: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match t:
    case C.CRef{rk, _}:
      os_push_arr_hot(os_is_arr_hot_op(rk), all, dtys)
    case _:
      dtys

def push_nm_if(keep: Bool, nm: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match keep:
    case True{}:
      Con{nm, acc}
    case False{}:
      acc

def os_call_update(mk: Maybe<&2, List<&2, U32>>, +bang: Bool, +tail: Bool, +def_k: List<&2, U32>, ok: Bool, fk: Bool, deps: List<&2, List<&2, U32>>) -> OptScanOut:
  match mk:
    case None{}:
      OptScanOut{ok, fk, deps, Nil{}, False{}}
    case Some{+ck}:
      +is_self = C.u32_list_eq(ck, def_k)
      ok2 = Bool.and(ok, Bool.and(Bool.not(bang), Bool.or(Bool.not(is_self), tail)))
      fk2 = Bool.or(fk, bang)
      deps2 = push_nm_if(Bool.not(is_self), ck, deps)
      OptScanOut{ok2, fk2, deps2, Nil{}, False{}}

def os_opt_ok(o: OptScanOut) -> Bool:
  match o:
    case OptScanOut{ok, _, _, _, _}:
      ok

def os_opt_fk(o: OptScanOut) -> Bool:
  match o:
    case OptScanOut{_, fk, _, _, _}:
      fk

def os_opt_deps(o: OptScanOut) -> List<&2, List<&2, U32>>:
  match o:
    case OptScanOut{_, _, ds, _, _}:
      ds

def os_app_kids(is_ref: Bool, h: C.CTerm, args: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match is_ref:
    case True{}:
      args
    case False{}:
      Con{h, args}

def os_ctr_const(is_c: Bool, bk: C.CBook, ck: List<&2, U32>, xs: List<&2, C.CTerm>, seen: C.IntTrie<Unit>, added: List<&2, U32>, ks: List<&2, OSK>, ok: Bool, fk: Bool, deps: List<&2, List<&2, U32>>, dtys: List<&2, C.CTerm>, od: Bool) -> OSMach:
  match is_c:
    case True{}:
      OSRun{OSRet{seen, added}, ks, ok, fk, deps, dtys, od}
    case False{}:
      OSRun{OSList{IR.ctr_flds(bk, ck, xs), seen, added}, ks, ok, fk, deps, dtys, od}

def os_step(+bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, +def_k: List<&2, U32>, st: OSSt, ks: List<&2, OSK>, ok: Bool, fk: Bool, deps: List<&2, List<&2, U32>>, dtys: List<&2, C.CTerm>, od: Bool) -> OSMach:
  match st:
    case OSTerm{t, +tail, +seen, added}:
      match t:
        case C.CAnn{C.CVar{_, +i, False{}, None{}}, T}:
          os_var_dup(C.maybe_is_some(Unit, C.it_get(Unit, seen, i)), i, Some{T}, seen, added, ks, ok, fk, deps, dtys, od)
        case C.CAnn{x, _}:
          OSRun{OSTerm{x, tail, seen, added}, ks, ok, fk, deps, dtys, od}
        case C.CRwt{_, _, f}:
          OSRun{OSTerm{f, tail, seen, added}, ks, ok, fk, deps, dtys, od}
        case C.CVar{_, +i, False{}, None{}}:
          os_var_dup(C.maybe_is_some(Unit, C.it_get(Unit, seen, i)), i, None{}, seen, added, ks, ok, fk, deps, dtys, od)
        case C.CVar{_, _, _, Some{rv}}:
          OSRun{OSTerm{rv, tail, seen, added}, ks, ok, fk, deps, dtys, od}
        case C.CLam{_, _, _, body}:
          OSRun{OSTerm{body, tail, seen, added}, ks, ok, fk, deps, dtys, od}
        case C.CMat{_, h, m}:
          OSRun{OSTerm{h, tail, seen, Nil{}}, Con{OKMatM{m, seen, added, tail}, ks}, ok, fk, deps, dtys, od}
        case C.CLet{_, ids, _, vs, body}:
          +is_par = U32.is_ge(C.len_u32(ids), 2)
          ok2 = Bool.and(ok, Bool.not(is_par))
          fk2 = Bool.or(fk, is_par)
          OSRun{OSList{vs, seen, added}, Con{OKLetBody{body, tail}, ks}, ok2, fk2, deps, dtys, od}
        case C.CCtr{+ck, +xs}:
          os_ctr_const(IR.term_const(C.CCtr{ck, xs}), bk, ck, xs, seen, added, ks, ok, fk, deps, dtys, od)
        case C.CRef{rk, off}:
          +sp = term_spine(bk, intrs, fcache, C.CRef{rk, off})
          +_cu = os_call_update(sp_k(sp), sp_bang(sp), tail, def_k, ok, fk, deps)
          OSRun{OSRet{seen, added}, ks, os_opt_ok(_cu), os_opt_fk(_cu), os_opt_deps(_cu), dtys, od}
        case C.CApp{f, x}:
          +sp = term_spine(bk, intrs, fcache, C.CApp{f, x})
          +_cu = os_call_update(sp_k(sp), sp_bang(sp), tail, def_k, ok, fk, deps)
          dtys2 = os_arr_hot_t(sp_t(sp), sp_all(sp), dtys)
          kids = os_app_kids(sp_is_ref(sp_t(sp)), sp_h(sp), sp_args(sp))
          OSRun{OSList{kids, seen, added}, ks, os_opt_ok(_cu), os_opt_fk(_cu), os_opt_deps(_cu), dtys2, od}
        case _:
          OSRun{OSRet{seen, added}, ks, ok, fk, deps, dtys, od}
    case OSList{xs, seen, added}:
      match xs:
        case Nil{}:
          OSRun{OSRet{seen, added}, ks, ok, fk, deps, dtys, od}
        case Con{x, rest}:
          OSRun{OSTerm{x, False{}, seen, added}, Con{OKList{rest}, ks}, ok, fk, deps, dtys, od}
    case OSRet{seen, added}:
      match ks:
        case Nil{}:
          OSDone{OptScanOut{ok, fk, deps, dtys, od}}
        case Con{k, kr}:
          match k:
            case OKList{rest}:
              OSRun{OSList{rest, seen, added}, kr, ok, fk, deps, dtys, od}
            case OKLetBody{body, tail}:
              OSRun{OSTerm{body, tail, seen, added}, kr, ok, fk, deps, dtys, od}
            case OKMatM{m, base_seen, base_added, tail}:
              OSRun{OSTerm{m, tail, base_seen, base_added}, Con{OKMatJoin{added}, kr}, ok, fk, deps, dtys, od}
            case OKMatJoin{+added_h}:
              OSRun{OSRet{it_set_all_u32(added_h, seen), C.rev_u32(added_h, added)}, kr, ok, fk, deps, dtys, od}

def os_loop(fuel: Nat, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, +def_k: List<&2, U32>, mach: OSMach) -> OptScanOut:
  match fuel mach:
    case _ OSDone{o}:
      o
    case 0n OSRun{_, _, _, fk, deps, dtys, _}:
      OptScanOut{False{}, fk, deps, dtys, True{}}
    case 1n+f OSRun{st, ks, ok, fk, deps, dtys, od}:
      os_loop(f, bk, intrs, fcache, def_k, os_step(bk, intrs, fcache, def_k, st, ks, ok, fk, deps, dtys, od))

type FlatCand is Data:
  FlatCand{k: List<&2, U32>, deps: List<&2, List<&2, U32>>}

type ScanAllAcc is Data:
  ScanAllAcc{
    cands: List<&2, FlatCand>,
    fork_seeds: List<&2, List<&2, U32>>,
    rev_edges: List<&2, Edge>,
    dup_tys: List<&2, C.CTerm>,
    open_dup: Bool
  }

def push_rev_deps(deps: List<&2, List<&2, U32>>, +src: List<&2, U32>, acc: List<&2, Edge>) -> List<&2, Edge>:
  match deps:
    case Nil{}:
      acc
    case Con{d, rest}:
      push_rev_deps(rest, src, Con{Edge{d, src}, acc})

def push_cand_if(ok: Bool, k: List<&2, U32>, deps: List<&2, List<&2, U32>>, cands: List<&2, FlatCand>) -> List<&2, FlatCand>:
  match ok:
    case True{}:
      Con{FlatCand{k, deps}, cands}
    case False{}:
      cands

def scan_def_merge(out: OptScanOut, +k: List<&2, U32>, acc: ScanAllAcc) -> ScanAllAcc:
  match out acc:
    case OptScanOut{ok, fk, +deps, dtys, od} ScanAllAcc{cands, fseeds, redges, all_dtys, all_od}:
      cands2 = push_cand_if(ok, k, deps, cands)
      fseeds2 = push_nm_if(fk, k, fseeds)
      redges2 = push_rev_deps(deps, k, redges)
      ScanAllAcc{cands2, fseeds2, redges2, C.app_cterms(dtys, all_dtys), Bool.or(all_od, od)}

def scan_one_tld(mt: Maybe<&2, C.CTLD>, bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, +k: List<&2, U32>, acc: ScanAllAcc) -> ScanAllAcc:
  match mt:
    case Some{C.CDefDecl{_, _, _, Some{body}, _, _, None{}, _, _}}:
      out = os_loop(500000n, bk, intrs, fcache, k, OSRun{OSTerm{body, True{}, C.ITEmp{}, Nil{}}, Nil{}, True{}, False{}, Nil{}, Nil{}, False{}})
      scan_def_merge(out, k, acc)
    case _:
      acc

def scan_all_defs(srcs: List<&2, List<&2, U32>>, +bk: C.CBook, +intrs: C.NameMap<IR.IntrC>, +fcache: C.NameMap<IR.FunInfo>, acc: ScanAllAcc) -> ScanAllAcc:
  match srcs:
    case Nil{}:
      acc
    case Con{+k, rest}:
      acc2 = scan_one_tld(C.nm_get(C.CTLD, IR.bk_tlds(bk), k), bk, intrs, fcache, k, acc)
      scan_all_defs(rest, bk, intrs, fcache, acc2)

def all_in_set_step(rest: List<&2, List<&2, U32>>, hit: Bool, +s: C.NameMap<Unit>) -> Bool:
  match rest hit:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{d2, r2} True{}:
      all_in_set_step(r2, C.nm_has(Unit, s, d2), s)

def all_in_set(ds: List<&2, List<&2, U32>>, +s: C.NameMap<Unit>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, rest}:
      all_in_set_step(rest, C.nm_has(Unit, s, d), s)

type FlatPassOut is Data:
  FlatPassOut{flats: C.NameMap<Unit>, rem: List<&2, FlatCand>, changed: Bool}

def flat_pass_one(ready: Bool, k: List<&2, U32>, deps: List<&2, List<&2, U32>>, flats: C.NameMap<Unit>, rem: List<&2, FlatCand>, changed: Bool) -> FlatPassOut:
  match ready:
    case True{}:
      FlatPassOut{C.nm_set(Unit, flats, k, Unit{}), rem, True{}}
    case False{}:
      FlatPassOut{flats, Con{FlatCand{k, deps}, rem}, changed}

def flat_pass_step(rest: List<&2, FlatCand>, fp: FlatPassOut) -> FlatPassOut:
  match rest fp:
    case Nil{} _:
      fp
    case Con{FlatCand{k, +deps}, more} FlatPassOut{+fl0, rem, changed}:
      flat_pass_step(more, flat_pass_one(all_in_set(deps, fl0), k, deps, fl0, rem, changed))

def flat_pass_go(cs: List<&2, FlatCand>, flats: C.NameMap<Unit>, rem: List<&2, FlatCand>, changed: Bool) -> FlatPassOut:
  flat_pass_step(cs, FlatPassOut{flats, rem, changed})

def flat_fix_go(fuel: Nat, st: FlatPassOut) -> C.NameMap<Unit>:
  match fuel st:
    case _ FlatPassOut{fl, _, False{}}:
      fl
    case 0n FlatPassOut{fl, _, True{}}:
      fl
    case 1n+f FlatPassOut{fl, rem, True{}}:
      flat_fix_go(f, flat_pass_go(rem, fl, Nil{}, False{}))

def flat_fix_loop(fuel: Nat, cands: List<&2, FlatCand>, flats: C.NameMap<Unit>) -> C.NameMap<Unit>:
  flat_fix_go(fuel, FlatPassOut{flats, cands, True{}})

type HotExpOut is Data:
  HotExpOut{any_open: Bool, hot_adts: C.NameMap<Unit>}

type HotStepSt is Data:
  HSCont{q: List<&2, C.CTerm>, hot: C.NameMap<Unit>}
  HSDone{out: HotExpOut}

def collect_adt_ctr_flds(cs: List<&2, C.CCtrInfo>, +bk: C.CBook, +xs: List<&2, C.CTerm>, acc: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match cs:
    case Nil{}:
      acc
    case Con{c, rest}:
      flds = IR.ctr_doms(bk, c, Some{xs}, 900000)
      collect_adt_ctr_flds(rest, bk, xs, C.app_cterms(flds, acc))

def hot_expand_adt_tld(mt: Maybe<&2, C.CTLD>, bk: C.CBook, xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>) -> List<&2, C.CTerm>:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      collect_adt_ctr_flds(ctrs, bk, xs, rest)
    case _:
      rest

def hot_expand_adt_seen(seen: Bool, bk: C.CBook, +k: List<&2, U32>, +xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, hot: C.NameMap<Unit>) -> HotStepSt:
  match seen:
    case True{}:
      HSCont{C.app_cterms(xs, rest), hot}
    case False{}:
      +bk2 = bk
      hot2 = C.nm_set(Unit, hot, k, Unit{})
      q2 = hot_expand_adt_tld(C.nm_get(C.CTLD, IR.bk_tlds(bk2), k), bk2, xs, C.app_cterms(xs, rest))
      HSCont{q2, hot2}

def hot_expand_adt_word(is_w: Bool, bk: C.CBook, +k: List<&2, U32>, xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, +hot: C.NameMap<Unit>) -> HotStepSt:
  match is_w:
    case True{}:
      HSCont{rest, hot}
    case False{}:
      hot_expand_adt_seen(C.nm_has(Unit, hot, k), bk, k, xs, rest, hot)

def hot_expand_wnf(w: C.CTerm, bk: C.CBook, rest: List<&2, C.CTerm>, hot: C.NameMap<Unit>) -> HotStepSt:
  match w:
    case C.CADT{+k, xs, _}:
      is_w = C.maybe_is_some(IR.Lay, IR.is_word_adt(k))
      hot_expand_adt_word(is_w, bk, k, xs, rest, hot)
    case C.CLam{_, i, _, body}:
      b2 = IR.sub_tm(IR.term_subst_one(body, i, IR.dummy_term(), 901000))
      HSCont{Con{b2, rest}, hot}
    case C.CRwt{_, _, g}:
      HSCont{Con{g, rest}, hot}
    case C.CAll{_, _, _, _, _}:
      HSDone{HotExpOut{True{}, hot}}
    case C.CVar{_, _, _, _}:
      HSDone{HotExpOut{True{}, hot}}
    case C.CApp{_, _}:
      HSDone{HotExpOut{True{}, hot}}
    case C.CMat{_, _, _}:
      HSDone{HotExpOut{True{}, hot}}
    case _:
      HSCont{rest, hot}

def hot_expand_go(fuel: Nat, +bk: C.CBook, st: HotStepSt) -> HotExpOut:
  match fuel st:
    case _ HSDone{o}:
      o
    case _ HSCont{Nil{}, hot}:
      HotExpOut{False{}, hot}
    case 0n HSCont{_, hot}:
      HotExpOut{True{}, hot}
    case 1n+f HSCont{Con{ty, rest}, hot}:
      w = IR.sub_tm(IR.term_wnf(bk, ty, False{}, 900000))
      hot_expand_go(f, bk, hot_expand_wnf(w, bk, rest, hot))

def is_nil_names(xs: List<&2, List<&2, U32>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case _:
      False{}

def opt_build_hot(open_dup: Bool, bk: C.CBook, dup_tys: List<&2, C.CTerm>) -> HotExpOut:
  match open_dup:
    case True{}:
      HotExpOut{True{}, C.nm_emp(Unit)}
    case False{}:
      hot_expand_go(200000n, bk, HSCont{dup_tys, C.nm_emp(Unit)})

def nm_get_names_got(mo: Maybe<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, U32>>:
  match mo:
    case Some{xs}:
      xs
    case None{}:
      Nil{}

def nm_get_names(m: C.NameMap<List<&2, List<&2, U32>>>, k: List<&2, U32>) -> List<&2, List<&2, U32>>:
  nm_get_names_got(C.nm_get(List<&2, List<&2, U32>>, m, k))

def add_adj2(+m: C.NameMap<List<&2, List<&2, U32>>>, +a: List<&2, U32>, b: List<&2, U32>) -> C.NameMap<List<&2, List<&2, U32>>>:
  C.nm_set(List<&2, List<&2, U32>>, m, a, Con{b, nm_get_names(m, a)})

def build_adj_edges(es: List<&2, Edge>, acc: C.NameMap<List<&2, List<&2, U32>>>) -> C.NameMap<List<&2, List<&2, U32>>>:
  match es:
    case Nil{}:
      acc
    case Con{Edge{a, b}, rest}:
      build_adj_edges(rest, add_adj2(acc, a, b))

def gco_set(o: GCloseOut) -> C.NameMap<Unit>:
  match o:
    case GCloseOut{s, _}:
      s

def gco_q(o: GCloseOut) -> List<&2, List<&2, U32>>:
  match o:
    case GCloseOut{_, q}:
      q

def gc_push_one(has: Bool, +x: List<&2, U32>, set: C.NameMap<Unit>, q: List<&2, List<&2, U32>>) -> GCloseOut:
  match has:
    case True{}:
      GCloseOut{set, q}
    case False{}:
      GCloseOut{C.nm_set(Unit, set, x, Unit{}), Con{x, q}}

def gc_push_list(xs: List<&2, List<&2, U32>>, set: C.NameMap<Unit>, q: List<&2, List<&2, U32>>) -> GCloseOut:
  match xs:
    case Nil{}:
      GCloseOut{set, q}
    case Con{+x, rest}:
      +set0 = set
      +_t = gc_push_one(C.nm_has(Unit, set0, x), x, set0, q)
      gc_push_list(rest, gco_set(_t), gco_q(_t))

def gc_loop(fuel: Nat, q: List<&2, List<&2, U32>>, set: C.NameMap<Unit>, +adj: C.NameMap<List<&2, List<&2, U32>>>) -> C.NameMap<Unit>:
  match fuel q:
    case 0n _:
      set
    case _ Nil{}:
      set
    case 1n+f Con{u, rest}:
      +_t = gc_push_list(nm_get_names(adj, u), set, rest)
      gc_loop(f, gco_q(_t), gco_set(_t), adj)

def graph_close(seeds: List<&2, List<&2, U32>>, es: List<&2, Edge>) -> C.NameMap<Unit>:
  adj = build_adj_edges(es, C.nm_emp(List<&2, List<&2, U32>>))
  +_t = gc_push_list(seeds, C.nm_emp(Unit), Nil{})
  gc_loop(200000n, gco_q(_t), gco_set(_t), adj)

def opt_build_forkys(has_any: Bool, fseeds: List<&2, List<&2, U32>>, redges: List<&2, Edge>) -> C.NameMap<Unit>:
  match has_any:
    case False{}:
      C.nm_emp(Unit)
    case True{}:
      graph_close(Con{C.str_to_bytes("Clo~apply"), fseeds}, redges)

def opt_finish(flats: C.NameMap<Unit>, forkys: C.NameMap<Unit>, has_any_fork: Bool, ho: HotExpOut) -> OptInfo:
  match ho:
    case HotExpOut{any_open, hot_adts}:
      OptInfo{flats, forkys, has_any_fork, any_open, hot_adts}

def build_opt_from_scan(sa: ScanAllAcc, bk: C.CBook, bang_cnt: U32) -> OptInfo:
  match sa:
    case ScanAllAcc{cands, +fseeds, redges, dup_tys, open_dup}:
      flats = flat_fix_loop(128n, cands, C.nm_emp(Unit))
      +has_any_fork = Bool.or(U32.is_gt(bang_cnt, 0), Bool.not(is_nil_names(fseeds)))
      forkys = opt_build_forkys(has_any_fork, fseeds, redges)
      opt_finish(flats, forkys, has_any_fork, opt_build_hot(open_dup, bk, dup_tys))

def build_opt_info(srcs: List<&2, List<&2, U32>>, +bk: C.CBook, intrs: C.NameMap<IR.IntrC>, fcache: C.NameMap<IR.FunInfo>, bang_cnt: U32) -> OptInfo:
  build_opt_from_scan(scan_all_defs(srcs, bk, intrs, fcache, ScanAllAcc{Nil{}, Nil{}, Nil{}, Nil{}, False{}}), bk, bang_cnt)

def seg_refs_fwd(refs: List<&2, String>, +src_fid: List<&2, U32>, acc: List<&2, Edge>) -> List<&2, Edge>:
  match refs:
    case Nil{}:
      acc
    case Con{r, rest}:
      seg_refs_fwd(rest, src_fid, Con{Edge{src_fid, C.str_to_bytes(r)}, acc})

def seg_refs_rev(refs: List<&2, String>, +src_fid: List<&2, U32>, acc: List<&2, Edge>) -> List<&2, Edge>:
  match refs:
    case Nil{}:
      acc
    case Con{r, rest}:
      seg_refs_rev(rest, src_fid, Con{Edge{C.str_to_bytes(r), src_fid}, acc})

def all_seg_edges_fwd(segs: List<&2, Seg>, acc: List<&2, Edge>) -> List<&2, Edge>:
  match segs:
    case Nil{}:
      acc
    case Con{Seg{fid, _, _, _, _, _, _, _, _, refs, _, _, _, _}, rest}:
      all_seg_edges_fwd(rest, seg_refs_fwd(refs, C.str_to_bytes(fid), acc))

def all_seg_edges_rev(segs: List<&2, Seg>, acc: List<&2, Edge>) -> List<&2, Edge>:
  match segs:
    case Nil{}:
      acc
    case Con{Seg{fid, _, _, _, _, _, _, _, _, refs, _, _, _, _}, rest}:
      all_seg_edges_rev(rest, seg_refs_rev(refs, C.str_to_bytes(fid), acc))

def clo_fork_edges(clos: List<&2, String>, +clo_apply_fid: List<&2, U32>, acc: List<&2, Edge>) -> List<&2, Edge>:
  match clos:
    case Nil{}:
      acc
    case Con{c, rest}:
      clo_fork_edges(rest, clo_apply_fid, Con{Edge{C.str_to_bytes(c), clo_apply_fid}, acc})

def rev_segs(xs: List<&2, Seg>, acc: List<&2, Seg>) -> List<&2, Seg>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_segs(rest, Con{x, acc})

def push_seg_if(keep: Bool, s: Seg, acc: List<&2, Seg>) -> List<&2, Seg>:
  match keep:
    case True{}:
      Con{s, acc}
    case False{}:
      acc

def filter_live_segs(segs: List<&2, Seg>, +live: C.NameMap<Unit>, acc: List<&2, Seg>) -> List<&2, Seg>:
  match segs:
    case Nil{}:
      rev_segs(acc, Nil{})
    case Con{Seg{+fid, dk, r, l, p, k, hf, fp, fa, rf, t, sp, fk, kd}, rest}:
      keep = C.nm_has(Unit, live, C.str_to_bytes(fid))
      s : Seg = Seg{fid, dk, r, l, p, k, hf, fp, fa, rf, t, sp, fk, kd}
      filter_live_segs(rest, live, push_seg_if(keep, s, acc))

def filter_wl_segs(segs: List<&2, Seg>, acc: List<&2, Seg>) -> List<&2, Seg>:
  match segs:
    case Nil{}:
      rev_segs(acc, Nil{})
    case Con{Seg{fid, dk, r, l, p, k, hf, fp, fa, rf, t, sp, fk, SKNative{}}, rest}:
      filter_wl_segs(rest, acc)
    case Con{s, rest}:
      filter_wl_segs(rest, Con{s, acc})

def filter_spin_segs(segs: List<&2, Seg>, acc: List<&2, Seg>) -> List<&2, Seg>:
  match segs:
    case Nil{}:
      rev_segs(acc, Nil{})
    case Con{Seg{fid, dk, r, l, p, k, hf, fp, fa, rf, t, sp, fk, SKNative{}}, rest}:
      filter_spin_segs(rest, Con{Seg{fid, dk, r, l, p, k, hf, fp, fa, rf, t, sp, fk, SKNative{}}, acc})
    case Con{_, rest}:
      filter_spin_segs(rest, acc)

def forky_seeds(segs: List<&2, Seg>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match segs:
    case Nil{}:
      acc
    case Con{Seg{fid, _, _, _, _, _, _, _, _, _, _, _, True{}, _}, rest}:
      forky_seeds(rest, Con{C.str_to_bytes(fid), acc})
    case Con{_, rest}:
      forky_seeds(rest, acc)

def names_to_fids(xs: List<&2, List<&2, U32>>, ce: CEmit, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      acc
    case Con{k, rest}:
      +_t = ce_fid(ce, k)
      names_to_fids(rest, ci_ce(_t), Con{C.str_to_bytes(ci_id(_t)), acc})

def strs_to_names(xs: List<&2, String>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      acc
    case Con{s, rest}:
      strs_to_names(rest, Con{C.str_to_bytes(s), acc})

# ---- CID Table Entry Collection ----

def rev_cids(xs: List<&2, CidEntry>, acc: List<&2, CidEntry>) -> List<&2, CidEntry>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_cids(rest, Con{x, acc})

def cco2_es(o: CidColOut) -> List<&2, CidEntry>:
  match o:
    case CidColOut{e, _}:
      e

def cco2_ce(o: CidColOut) -> CEmit:
  match o:
    case CidColOut{_, c}:
      c

def cid_ar_enc(+n: U32) -> U32:
  IR.pick_u32(U32.is_gt(n, 247), U32.add(240, U32.from_nat(U32.log2(n))), n)

def collect_adt_cids(cs: List<&2, C.CCtrInfo>, +fam: List<&2, U32>, ce: CEmit, acc: List<&2, CidEntry>) -> CidColOut:
  match cs:
    case Nil{}:
      CidColOut{acc, ce}
    case Con{C.CCtrInfo{+ck, cn, cT, cf}, rest}:
      +_t1 = ce_cid(ce, ck)
      mac = ci_id(_t1)
      +_t2 = ce_lay_node(ci_ce(_t1), ck)
      +node = cl_lay(_t2)
      +ce2 = cl_ce(_t2)
      n = IR.len_kinds(IR.lay_ks(node))
      sp = IR.lay_spine(ce_bk(ce2), C.CCtrInfo{ck, cn, cT, cf}, fam, node)
      hot = Bool.and(adt_is_hot(ce_opt(ce2), fam), IR.lay_has_box(node))
      collect_adt_cids(rest, fam, ce2, Con{CidEntry{mac, cid_ar_enc(n), hot, sp}, acc})

def collect_src_cids_tld(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, ce: CEmit, acc: List<&2, CidEntry>) -> CidColOut:
  match mt:
    case Some{C.CADTDecl{_, _, _, ctrs, _}}:
      collect_adt_cids(ctrs, k, ce, acc)
    case _:
      CidColOut{acc, ce}

def collect_all_adt_cids(srcs: List<&2, List<&2, U32>>, ce: CEmit, acc: List<&2, CidEntry>) -> CidColOut:
  match srcs:
    case Nil{}:
      CidColOut{acc, ce}
    case Con{+k, rest}:
      +ce0 = ce
      +_t = collect_src_cids_tld(C.nm_get(C.CTLD, IR.bk_tlds(ce_bk(ce0)), k), k, ce0, acc)
      collect_all_adt_cids(rest, cco2_ce(_t), cco2_es(_t))

def collect_for_cids_tld(mt: Maybe<&2, C.CTLD>, +k: List<&2, U32>, +ce: CEmit, acc: List<&2, CidEntry>) -> CidColOut:
  match mt:
    case Some{C.CDefDecl{_, _, _, _, _, _, Some{_}, _, _}}:
      +_t = ce_cid(ce, k)
      lays = fi_lays(get_fun_info(ce_bk(ce), ce_fcache(ce), k))
      CidColOut{Con{CidEntry{ci_id(_t), cid_ar_enc(IR.len_lays(lays)), False{}, 0}, acc}, ci_ce(_t)}
    case _:
      CidColOut{acc, ce}

def collect_all_for_cids(srcs: List<&2, List<&2, U32>>, ce: CEmit, acc: List<&2, CidEntry>) -> CidColOut:
  match srcs:
    case Nil{}:
      CidColOut{rev_cids(acc, Nil{}), ce}
    case Con{+k, rest}:
      +ce0 = ce
      +_t = collect_for_cids_tld(C.nm_get(C.CTLD, IR.bk_tlds(ce_bk(ce0)), k), k, ce0, acc)
      collect_all_for_cids(rest, cco2_ce(_t), cco2_es(_t))

# ---- Header Table String Builders ----

def emit_cid_defines(es: List<&2, CidEntry>, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match es:
    case Nil{}:
      acc
    case Con{CidEntry{mac, _, _, _}, rest}:
      l = C.flatten_rev_chunks(Con{C.u32_show(i), Con{" ", Con{mac, Con{"#define ", Nil{}}}}}, SNil{})
      emit_cid_defines(rest, U32.add(i, 1), Con{l, acc})

def emit_fid_defines(fids: List<&2, String>, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match fids:
    case Nil{}:
      acc
    case Con{f, rest}:
      l = C.flatten_rev_chunks(Con{C.u32_show(i), Con{" ", Con{f, Con{"#define ", Nil{}}}}}, SNil{})
      emit_fid_defines(rest, U32.add(i, 1), Con{l, acc})

def segs_fids_list(segs: List<&2, Seg>, acc: List<&2, String>) -> List<&2, String>:
  match segs:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{Seg{fid, _, _, _, _, _, _, _, _, _, _, _, _, _}, rest}:
      segs_fids_list(rest, Con{fid, acc})

def max_resw_go(segs: List<&2, Seg>, acc: U32) -> U32:
  match segs:
    case Nil{}:
      acc
    case Con{Seg{_, _, ret, _, _, _, _, _, _, _, _, _, _, _}, rest}:
      max_resw_go(rest, IR.u32_max(acc, IR.len_kinds(IR.lay_ks(ret))))

def max_regn_go(segs: List<&2, Seg>, acc: U32) -> U32:
  match segs:
    case Nil{}:
      acc
    case Con{Seg{_, _, _, _, ps, _, False{}, _, _, _, _, _, _, _}, rest}:
      max_regn_go(rest, IR.u32_max(acc, len_strs(ps)))
    case Con{_, rest}:
      max_regn_go(rest, acc)

def len_fas_go(xs: List<&2, FrameAt>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, rest}:
      len_fas_go(rest, U32.add(acc, 1))

def emit_fid_t_items(segs: List<&2, Seg>, +bangs: C.NameMap<Unit>, +forky: C.NameMap<Unit>, acc: List<&2, String>) -> List<&2, String>:
  match segs:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{Seg{fid, dk, _, _, ps, _, hf, _, fa, _, _, _, _, _}, rest}:
      +ar = len_strs(ps)
      rw = IR.pick_u32(hf, U32.sub(ar, len_fas_go(fa, 0)), 0)
      b_bit = C.bool_bit(C.nm_has(Unit, bangs, dk))
      nf_bit = C.bool_bit(Bool.not(C.nm_has(Unit, forky, C.str_to_bytes(fid))))
      item = C.flatten_rev_chunks(Con{" }", Con{nf_bit, Con{", ", Con{b_bit, Con{", ", Con{C.u32_show(rw), Con{", ", Con{C.u32_show(ar), Con{"{ ", Nil{}}}}}}}}}}, SNil{})
      emit_fid_t_items(rest, bangs, forky, Con{item, acc})

def emit_cid_t_items(es: List<&2, CidEntry>, acc: List<&2, String>) -> List<&2, String>:
  match es:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{CidEntry{_, ar, hot, sp}, rest}:
      item = C.flatten_rev_chunks(Con{" }", Con{C.u32_show(sp), Con{", ", Con{C.bool_bit(hot), Con{", ", Con{C.u32_show(ar), Con{"{ ", Nil{}}}}}}}}, SNil{})
      emit_cid_t_items(rest, Con{item, acc})

def mk_reg_list(fuel: Nat, +i: U32, +pfx: String, +sfx: String, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      C.rev_strs(acc, Nil{})
    case 1n+f:
      s = C.flatten_rev_chunks(Con{sfx, Con{C.u32_show(i), Con{pfx, Nil{}}}}, SNil{})
      mk_reg_list(f, U32.add(i, 1), pfx, sfx, Con{s, acc})

def insert_at_go(fuel: Nat, xs: List<&2, String>, s: String, acc: List<&2, String>) -> List<&2, String>:
  match fuel xs:
    case 0n _:
      C.rev_strs(acc, Con{s, xs})
    case _ Nil{}:
      C.rev_strs(acc, Nil{})
    case 1n+f Con{x, rest}:
      insert_at_go(f, rest, s, Con{x, acc})

def insert_pad_if(gt: Bool, idx: U32, s: String, ws: List<&2, String>) -> List<&2, String>:
  match gt:
    case True{}:
      insert_at_go(U32.to_nat(idx), ws, s, Nil{})
    case False{}:
      ws

def mk_wl_load(fuel: Nat, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      C.rev_strs(acc, Nil{})
    case 1n+f:
      +is_s = C.u32_show(i)
      s = C.flatten_rev_chunks(Con{"];", Con{is_s, Con{" + ", Con{"(A)", Con{" = e.mem[", Con{is_s, Con{") break; r", Con{is_s, Con{"if ((N) <= ", Nil{}}}}}}}}}}, SNil{})
      mk_wl_load(f, U32.add(i, 1), Con{s, acc})

def mk_wl_last(fuel: Nat, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      C.rev_strs(acc, Nil{})
    case 1n+f:
      +is_s = C.u32_show(i)
      s = C.flatten_rev_chunks(Con{" = (X); break;", Con{is_s, Con{": r", Con{is_s, Con{"case ", Nil{}}}}}}, SNil{})
      mk_wl_last(f, U32.add(i, 1), Con{s, acc})

def mk_wl_save(fuel: Nat, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      C.rev_strs(acc, Nil{})
    case 1n+f:
      +is_s = C.u32_show(i)
      s = C.flatten_rev_chunks(Con{";", Con{is_s, Con{"] = r", Con{is_s, Con{"(V)[", Nil{}}}}}}, SNil{})
      mk_wl_save(f, U32.add(i, 1), Con{s, acc})

def mk_wl_take(fuel: Nat, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match fuel:
    case 0n:
      C.rev_strs(acc, Nil{})
    case 1n+f:
      +is_s = C.u32_show(i)
      s = C.flatten_rev_chunks(Con{"];", Con{is_s, Con{" = (V)[", Con{is_s, Con{"r", Nil{}}}}}}, SNil{})
      mk_wl_take(f, U32.add(i, 1), Con{s, acc})

def mk_wl_table(fids: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match fids:
    case Nil{}:
      C.rev_strs(Con{"WL_X(FID_EXIT)", acc}, Nil{})
    case Con{f, rest}:
      mk_wl_table(rest, Con{C.flatten_rev_chunks(Con{")", Con{f, Con{"WL_X(", Nil{}}}}, SNil{}), acc})

def seg_take_rhs(fas: List<&2, FrameAt>, i: U32, fa_len: U32) -> String:
  match fas:
    case Con{fa, _}:
      C.flatten_rev_chunks(Con{")", Con{frame_at_str(fa), Con{"STK(", Nil{}}}}, SNil{})
    case Nil{}:
      IR.str_app("r", C.u32_show(U32.sub(i, fa_len)))

def seg_take_tl(fas: List<&2, FrameAt>) -> List<&2, FrameAt>:
  match fas:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

def emit_seg_take_params2(ps: List<&2, String>, ks: List<&2, IR.WKind>, fas: List<&2, FrameAt>, +i: U32, +fa_len: U32, acc: List<&2, String>) -> List<&2, String>:
  match ps ks:
    case Con{p, pr} Con{kd, kr}:
      +fas2 = fas
      rhs = seg_take_rhs(fas2, i, fa_len)
      line = C.flatten_rev_chunks(Con{";", Con{rhs, Con{" = ", Con{p, Con{" ", Con{IR.kind_c(kd), Con{"    ", Nil{}}}}}}}}, SNil{})
      emit_seg_take_params2(pr, kr, seg_take_tl(fas2), U32.add(i, 1), fa_len, Con{line, acc})
    case _ _:
      C.rev_strs(acc, Nil{})

def indent_lines_4(ls: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match ls:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{l, rest}:
      indent_lines_4(rest, Con{IR.str_app("    ", l), acc})

def emit_pop_if(gt0: Bool, fp: U32) -> List<&2, String>:
  match gt0:
    case True{}:
      Con{C.flatten_rev_chunks(Con{");", Con{C.u32_show(fp), Con{"    WL_POPN(", Nil{}}}}, SNil{}), Nil{}}
    case False{}:
      Nil{}

def emit_spin_if(spin: Bool, body_ls: List<&2, String>) -> List<&2, String>:
  match spin:
    case True{}:
      app_strs(Con{"    WL_SPIN", body_ls}, Con{"    WL_SPUN", Nil{}})
    case False{}:
      body_ls

def emit_seg_wrap(is_dev: Bool, ls: List<&2, String>) -> String:
  match is_dev:
    case True{}:
      join_strs(ls, "\n")
    case False{}:
      join_strs(Con{"#if !DEVICE", app_strs(ls, Con{"#endif", Nil{}})}, "\n")

def emit_seg_text2(seg: Seg, +dev: C.NameMap<Unit>) -> String:
  Seg{+fid, _, _, lines_rev, ps, ks, _, +fp, +fa, _, _, spin, _, _} = seg
  pop_ls = emit_pop_if(U32.is_gt(fp, 0), fp)
  take_ls = emit_seg_take_params2(ps, ks, fa, 0, len_fas_go(fa, 0), Nil{})
  body_ls = indent_lines_4(C.rev_strs(lines_rev, Nil{}), Nil{})
  mid_ls = emit_spin_if(spin, body_ls)
  hdr = C.flatten_rev_chunks(Con{")", Con{fid, Con{"  WL_CASE(", Nil{}}}}, SNil{})
  all_ls : List<&2, String> = Con{hdr, app_strs(pop_ls, app_strs(take_ls, Con{"    WL_OPEN", app_strs(mid_ls, Con{"  }}", Nil{}})}))}
  emit_seg_wrap(C.nm_has(Unit, dev, C.str_to_bytes(fid)), all_ls)

def spin_param_list(ks: List<&2, IR.WKind>, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match ks:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{kd, rest}:
      s = C.flatten_rev_chunks(Con{C.u32_show(i), Con{" r", Con{IR.kind_c(kd), Con{", ", Nil{}}}}}, SNil{})
      spin_param_list(rest, U32.add(i, 1), Con{s, acc})

def spin_qual(is_small: Bool) -> String:
  match is_small:
    case True{}:
      "INLINE"
    case False{}:
      "FAR"

def spin_head_of(fid: String, ks: List<&2, IR.WKind>, nlines: U32) -> String:
  q = spin_qual(U32.is_le(nlines, 160))
  ps_s = C.flatten_rev_chunks(C.rev_strs(spin_param_list(ks, 0, Nil{}), Nil{}), SNil{})
  C.flatten_rev_chunks(Con{")", Con{ps_s, Con{"(Env e, THR Term* o", Con{fid, Con{" Term ", Con{q, Nil{}}}}}}}, SNil{})

def emit_spin_take(ps: List<&2, String>, ks: List<&2, IR.WKind>, +i: U32, acc: List<&2, String>) -> List<&2, String>:
  match ps ks:
    case Con{p, pr} Con{kd, kr}:
      line = C.flatten_rev_chunks(Con{";", Con{C.u32_show(i), Con{" = r", Con{p, Con{" ", Con{IR.kind_c(kd), Con{"  ", Nil{}}}}}}}}, SNil{})
      emit_spin_take(pr, kr, U32.add(i, 1), Con{line, acc})
    case _ _:
      C.rev_strs(acc, Nil{})

def emit_spin_body_wrap(spin: Bool, body_ls: List<&2, String>) -> List<&2, String>:
  match spin:
    case True{}:
      Con{"  WL_SPIN", app_strs(body_ls, Con{"  break;", Con{"  }", Con{"  return 1;", Con{"}", Nil{}}}}})}
    case False{}:
      app_strs(body_ls, Con{"  return 1;", Con{"}", Nil{}}})

def emit_spin_protos(segs: List<&2, Seg>, acc: List<&2, String>) -> List<&2, String>:
  match segs:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{Seg{fid, _, _, lines_rev, _, ks, _, _, _, _, _, _, _, _}, rest}:
      proto = IR.str_app(spin_head_of(fid, ks, len_strs(lines_rev)), ";")
      emit_spin_protos(rest, Con{proto, acc})

def emit_spin_def_text(seg: Seg) -> String:
  Seg{fid, _, _, +lines_rev, ps, +ks, _, _, _, _, _, spin, _, _} = seg
  hdr = IR.str_app(spin_head_of(fid, ks, len_strs(lines_rev)), " {")
  take_ls = emit_spin_take(ps, ks, 0, Nil{})
  body_ls = indent_lines_4(C.rev_strs(lines_rev, Nil{}), Nil{})
  mid_ls = emit_spin_body_wrap(spin, body_ls)
  join_strs(Con{hdr, app_strs(take_ls, mid_ls)}, "\n")

def emit_all_spin_defs(segs: List<&2, Seg>, acc: List<&2, String>) -> List<&2, String>:
  match segs:
    case Nil{}:
      C.rev_strs(acc, Nil{})
    case Con{s, rest}:
      emit_all_spin_defs(rest, Con{emit_spin_def_text(s), acc})

def emit_all_segs(segs: List<&2, Seg>, +dev: C.NameMap<Unit>, acc: List<&2, String>) -> String:
  match segs:
    case Nil{}:
      join_strs(C.rev_strs(acc, Nil{}), "\n\n")
    case Con{s, rest}:
      emit_all_segs(rest, dev, Con{emit_seg_text2(s, dev), acc})

def emit_reqs_go(effs: List<&2, EffFile>, +bk: C.CBook, ig: IR.IdGen, acc: List<&2, String>) -> String:
  match effs:
    case Nil{}:
      C.flatten_rev_chunks(acc, SNil{})
    case Con{EffFile{_, ns, raw}, rest}:
      +_t = process_c_src(bk, ns, raw, ig)
      emit_reqs_go(rest, bk, cid_out_ig(_t), Con{C.bytes_to_str(cid_out_src(_t)), acc})

# ---- Runtime Template Splicer (on /*@@BEND_*@@*/ markers) ----

def match_prefix_go(pat: List<&2, U32>, xs: List<&2, U32>, ok: Bool) -> Maybe<&2, List<&2, U32>>:
  match pat xs ok:
    case _ _ False{}:
      None{}
    case Nil{} _ True{}:
      Some{xs}
    case Con{p, pr} Con{x, xr} True{}:
      match_prefix_go(pr, xr, U32.is_eq(p, x))
    case _ _ True{}:
      None{}

def match_prefix_step(pat: List<&2, U32>, xs: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match_prefix_go(pat, xs, True{})

def sp_hit(rest: List<&2, U32>, rep: String, cur_rev: List<&2, U32>, chunks_rev: List<&2, String>) -> SpliceSt:
  c1 : List<&2, String> = Con{C.bytes_to_str(C.rev_u32(cur_rev, Nil{})), chunks_rev}
  SpCont{rest, Nil{}, Con{rep, c1}}

def sp_t4(m4: Maybe<&2, List<&2, U32>>, xs: List<&2, U32>, cur_rev: List<&2, U32>, chunks_rev: List<&2, String>, reqs: String) -> SpliceSt:
  match m4 xs:
    case Some{rest} _:
      sp_hit(rest, reqs, cur_rev, chunks_rev)
    case None{} Con{b, rest}:
      SpCont{rest, Con{b, cur_rev}, chunks_rev}
    case None{} Nil{}:
      SpDone{C.flatten_rev_chunks(Con{C.bytes_to_str(C.rev_u32(cur_rev, Nil{})), chunks_rev}, SNil{})}

def sp_t3(m3: Maybe<&2, List<&2, U32>>, +xs: List<&2, U32>, cur_rev: List<&2, U32>, chunks_rev: List<&2, String>, segs: String, reqs: String) -> SpliceSt:
  match m3:
    case Some{rest}:
      sp_hit(rest, segs, cur_rev, chunks_rev)
    case None{}:
      sp_t4(match_prefix_step(C.str_to_bytes("/*@@BEND_REQS@@*/"), xs), xs, cur_rev, chunks_rev, reqs)

def sp_t2(m2: Maybe<&2, List<&2, U32>>, +xs: List<&2, U32>, cur_rev: List<&2, U32>, chunks_rev: List<&2, String>, spins: String, segs: String, reqs: String) -> SpliceSt:
  match m2:
    case Some{rest}:
      sp_hit(rest, spins, cur_rev, chunks_rev)
    case None{}:
      sp_t3(match_prefix_step(C.str_to_bytes("/*@@BEND_SEGS@@*/"), xs), xs, cur_rev, chunks_rev, segs, reqs)

def sp_t1(m1: Maybe<&2, List<&2, U32>>, +xs: List<&2, U32>, cur_rev: List<&2, U32>, chunks_rev: List<&2, String>, tabs: String, spins: String, segs: String, reqs: String) -> SpliceSt:
  match m1:
    case Some{rest}:
      sp_hit(rest, tabs, cur_rev, chunks_rev)
    case None{}:
      sp_t2(match_prefix_step(C.str_to_bytes("/*@@BEND_SPINS@@*/"), xs), xs, cur_rev, chunks_rev, spins, segs, reqs)

def sp_try_4(xs: List<&2, U32>, cur_rev: List<&2, U32>, chunks_rev: List<&2, String>, tabs: String, spins: String, segs: String, reqs: String) -> SpliceSt:
  +xs0 = xs
  m1 = match_prefix_step(C.str_to_bytes("/*@@BEND_TABS@@*/"), xs0)
  sp_t1(m1, xs0, cur_rev, chunks_rev, tabs, spins, segs, reqs)

def sp_fast(is_sl: Bool, b: U32, rest: List<&2, U32>, cur_rev: List<&2, U32>, chunks_rev: List<&2, String>, tabs: String, spins: String, segs: String, reqs: String) -> SpliceSt:
  match is_sl:
    case False{}:
      SpCont{rest, Con{b, cur_rev}, chunks_rev}
    case True{}:
      sp_try_4(Con{b, rest}, cur_rev, chunks_rev, tabs, spins, segs, reqs)

def splice_loop(fuel: Nat, st: SpliceSt, +tabs: String, +spins: String, +segs: String, +reqs: String) -> String:
  match fuel st:
    case _ SpDone{o}:
      o
    case 0n SpCont{_, cur_rev, chunks_rev}:
      C.flatten_rev_chunks(Con{C.bytes_to_str(C.rev_u32(cur_rev, Nil{})), chunks_rev}, SNil{})
    case 1n+f SpCont{Nil{}, cur_rev, chunks_rev}:
      C.flatten_rev_chunks(Con{C.bytes_to_str(C.rev_u32(cur_rev, Nil{})), chunks_rev}, SNil{})
    case 1n+f SpCont{Con{+b, rest}, cur_rev, chunks_rev}:
      splice_loop(f, sp_fast(U32.is_eq(b, 47), b, rest, cur_rev, chunks_rev, tabs, spins, segs, reqs), tabs, spins, segs, reqs)

# ---- Top-Level compile_to_c ----

def img_body_or_0(img_rev: List<&2, String>) -> String:
  match img_rev:
    case Nil{}:
      "0"
    case _:
      join_strs(C.rev_strs(img_rev, Nil{}), ", ")

def emit_stat_img2(img_rev: List<&2, String>) -> String:
  C.flatten_rev_chunks(Con{" };", Con{img_body_or_0(img_rev), Con{"CONSTV u64 STAT_IMG[] = { ", Nil{}}}}, SNil{})

def emit_spins_section(img_rev: List<&2, String>, +spin_segs: List<&2, Seg>) -> String:
  match spin_segs:
    case Nil{}:
      emit_stat_img2(img_rev)
    case _:
      img_s = emit_stat_img2(img_rev)
      protos = join_strs(emit_spin_protos(spin_segs, Nil{}), "\n")
      defs_s = join_strs(emit_all_spin_defs(spin_segs, Nil{}), "\n\n")
      join_strs(Con{img_s, Con{protos, Con{defs_s, Nil{}}}}, "\n\n")

def ce_ig(ce: CEmit) -> IR.IdGen:
  match ce:
    case CEmit{_, _, g, _, _, _, _, _, _, _, _, _, _, _, _}:
      g

def collect_bang_step(is_b: Bool, k: List<&2, U32>, ce: CEmit, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match is_b:
    case True{}:
      Con{C.str_to_bytes(ci_id(ce_fid(ce, k))), acc}
    case False{}:
      acc

def collect_bang_fids(srcs: List<&2, List<&2, U32>>, +bangs: C.NameMap<Unit>, +ce: CEmit, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match srcs:
    case Nil{}:
      acc
    case Con{+k, rest}:
      collect_bang_fids(rest, bangs, ce, collect_bang_step(C.nm_has(Unit, bangs, k), k, ce, acc))

def compile_to_c(eb: IR.ElabBook, intrs: C.NameMap<IR.IntrC>, effs: List<&2, EffFile>, rt_bytes: List<&2, U32>) -> String:
  IR.ElabBook{+bk, +srcs, _, +bangs, +bang_cnt, _, _, _, _, _, +extra_fids, frs} = eb
  +intrs2 = intrs
  +fcache = build_fcache_go(srcs, bk, C.nm_emp(IR.FunInfo))
  opt = build_opt_info(srcs, bk, intrs2, fcache, bang_cnt)
  ig0 = IR.idgen_init()
  wq0 : WorkQ = WorkQ{C.nm_emp(Unit), Nil{}, C.nm_emp(Unit), Nil{}}
  ce0 : CEmit = CEmit{bk, intrs2, ig0, fcache, C.nm_emp(IR.Lay), Nil{}, Nil{}, Nil{}, 0, C.nm_emp(U32), 0, frs, False{}, opt, wq0}
  ce_seeded = queue_wl_list(Con{C.str_to_bytes("main"), extra_fids}, ce0)
  +ce1b = drain_workq_loop(200000n, ce_seeded)
  segs_rev = ce_segs_rev(ce1b)
  +clos_rev = ce_clos_rev(ce1b)
  img_rev = ce_img_rev(ce1b)
  img_len = ce_img_len(ce1b)
  has_arr = ce_has_arr(ce1b)
  +all_segs = rev_segs(segs_rev, Nil{})
  +edges_fwd = all_seg_edges_fwd(all_segs, Nil{})
  live_roots = names_to_fids(Con{C.str_to_bytes("main"), extra_fids}, ce1b, Nil{})
  +live_set = graph_close(live_roots, edges_fwd)
  +live_all = filter_live_segs(all_segs, live_set, Nil{})
  +live_segs = filter_wl_segs(live_all, Nil{})
  spin_segs = filter_spin_segs(live_all, Nil{})
  bang_roots = collect_bang_fids(srcs, bangs, ce1b, Nil{})
  +dev_set = graph_close(C.rev_names(bang_roots, strs_to_names(clos_rev, Nil{})), edges_fwd)
  +_t_io = ce_fid(ce1b, C.str_to_bytes("IO~emit"))
  io_fid = ci_id(_t_io)
  +_t_cl = ce_fid(ci_ce(_t_io), C.str_to_bytes("Clo~apply"))
  +cl_fid = ci_id(_t_cl)
  ce2 = ci_ce(_t_cl)
  io_seg = seg_new(io_fid, C.str_to_bytes("IO~emit"), IR.lay_box(), Con{"", Nil{}}, Con{IR.KW64{}, Nil{}}, False{}, 0, Nil{})
  cl_seg = seg_new(cl_fid, C.str_to_bytes("Clo~apply"), IR.lay_box(), Con{"", Con{"", Nil{}}}, Con{IR.KW64{}, Con{IR.KW64{}, Nil{}}}, False{}, 0, Nil{})
  +entries = rev_segs(Con{cl_seg, Con{io_seg, rev_segs(live_segs, Nil{})}}, Nil{})
  +_tc1 = collect_all_adt_cids(srcs, ce2, Nil{})
  +_tc2 = collect_all_for_cids(srcs, cco2_ce(_tc1), cco2_es(_tc1))
  +cids = cco2_es(_tc2)
  +ce3 = cco2_ce(_tc2)
  edges_rev = clo_fork_edges(clos_rev, C.str_to_bytes(cl_fid), all_seg_edges_rev(live_segs, Nil{}))
  forky = graph_close(forky_seeds(live_segs, Nil{}), edges_rev)
  +entry_fids = segs_fids_list(entries, Nil{})
  all_fids = app_strs(entry_fids, Con{"FID_EXIT", Con{"FID_ENTER", Nil{}}})
  defs1 = emit_cid_defines(cids, 0, Nil{})
  defs2 = emit_fid_defines(all_fids, 0, defs1)
  +resw = max_resw_go(entries, 1)
  +regn = max_regn_go(entries, resw)
  ws0 = mk_reg_list(U32.to_nat(regn), 0, "r", "", Nil{})
  ws1 = insert_pad_if(U32.is_gt(regn, 6), 6, "rp", ws0)
  +ws2 = insert_pad_if(U32.is_gt(regn, 16), 17, "rq", ws1)
  fid_t_s = C.flatten_rev_chunks(Con{" };", Con{join_strs(emit_fid_t_items(entries, bangs, forky, Nil{}), ", "), Con{"CONSTV Fid FID_T[] = { ", Nil{}}}}, SNil{})
  cid_t_s = C.flatten_rev_chunks(Con{" };", Con{join_strs(emit_cid_t_items(cids, Nil{}), ", "), Con{"CONSTV Cid CID_T[] = { ", Nil{}}}}, SNil{})
  stat_len_s = IR.str_app("#define STAT_LEN ", C.u32_show(img_len))
  wl_resw_s = IR.str_app("#define WL_RESW ", C.u32_show(resw))
  bangs_s = IR.str_app("#define BANGS ", C.u32_show(bang_cnt))
  wl_bank_s = C.flatten_rev_chunks(Con{";", Con{join_strs(ws2, ", "), Con{"#define WL_BANK Term ", Nil{}}}}, SNil{})
  wl_load_s = C.flatten_rev_chunks(Con{" } while (0);", Con{join_strs(mk_wl_load(U32.to_nat(regn), 0, Nil{}), " "), Con{"#define WL_LOAD(A, N) do { ", Nil{}}}}, SNil{})
  wl_last_s = C.flatten_rev_chunks(Con{" }", Con{join_strs(mk_wl_last(U32.to_nat(regn), 0, Nil{}), " "), Con{"#define WL_LAST(X) switch (war) { ", Nil{}}}}, SNil{})
  wl_save_s = IR.str_app("#define WL_SAVE(V) ", join_strs(mk_wl_save(U32.to_nat(resw), 0, Nil{}), " "))
  wl_take_s = IR.str_app("#define WL_TAKE(V) ", join_strs(mk_wl_take(U32.to_nat(resw), 0, Nil{}), " "))
  wl_sig_s = IR.str_app("#define WL_SIG Env e, DEV Term* sp, u32 seq, u32 rn, Term ", join_strs(ws2, ", Term "))
  wl_all_s = IR.str_app("#define WL_ALL e, sp, seq, rn, ", join_strs(ws2, ", "))
  wl_tab_s = IR.str_app("#define WL_TABLE ", join_strs(mk_wl_table(entry_fids, Nil{}), " "))
  main_fid_s = IR.str_app("#define MAIN_FID ", ci_id(ce_fid(ce3, C.str_to_bytes("main"))))
  blk_shr_s = IR.str_app("#define BLK_SHR ", C.bool_bit(has_arr))
  tail_defs : List<&2, String> = Con{fid_t_s, Con{cid_t_s, Con{stat_len_s, Con{wl_resw_s, Con{bangs_s, Con{wl_bank_s, Con{wl_load_s, Con{wl_last_s, Con{wl_save_s, Con{wl_take_s, Con{wl_sig_s, Con{wl_all_s, Con{wl_tab_s, Con{main_fid_s, Con{blk_shr_s, Nil{}}}}}}}}}}}}}}}}
  tabs = join_strs(app_strs(C.rev_strs(defs2, Nil{}), tail_defs), "\n")
  spins = emit_spins_section(img_rev, spin_segs)
  segs = emit_all_segs(live_segs, dev_set, Nil{})
  reqs = emit_reqs_go(effs, bk, ce_ig(ce3), Nil{})
  splice_loop(2000000n, SpCont{rt_bytes, Nil{}, Nil{}}, tabs, spins, segs, reqs)
