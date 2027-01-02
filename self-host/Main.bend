# Native Pure Bend 2 Self-Hosted Compiler CLI (proto/self-host)
# Modes:
#   bend-self <file.bend>                                                   (Pass 1 surface AST summary)
#   bend-self --ast <file.bend>                                             (Pass 1 surface AST summary)
#   bend-self --flatten [--base <base.bend>] <file>                         (Pass 1.5 + Pass 2 import + resolve + flatten)
#   bend-self --core [--base <base.bend>] <file>                            (alias for --flatten)
#   bend-self --check [--base <base.bend>] <file>                           (Pass 3A+B surface WNF/conversion/typecheck)
#   bend-self --emit-bendtt [--base <base.bend>] <file>                     (Pass 3C .bendtt core elaborator)
#   bend-self --to-js [--base <base.bend>] <file>                           (Pass 4B standalone JS backend)
#   bend-self --to-c [--base <p>] [--runtime-c <p>] [-o <out.c>] <file>     (Pass 4A native BendRT C backend)
import Base
import ./Ast.bend as A
import ./Parser.bend as P
import ./Core.bend as C
import ./Loader.bend as LD
import ./Check.bend as CK
import ./Safe.bend as SF
import ./EmitJS.bend as EJS
import ./CompIR.bend as IR
import ./EmitC.bend as EC
import ./EmitWasm.bend as EW

# ---- Pass 1 Mode (--ast / default) ----

def report_parse(r: P.ParseBookRes) -> IO(Unit):
  match r:
    case P.PBOk{bk}:
      IO.print(A.emit_summary(bk))
    case P.PBErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)

def handle_read(r: Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case Done{bs}:
      report_parse(P.parse_file(bs))

def handle_read_pair(p: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  (f2, res) = p
  do IO<Unit>:
    _ : Unit <- File.close(f2)
    handle_read(res)

def handle_open(r: Result<&1, &1, U32 & String, File>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case Done{f}:
      do IO<Unit>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 33554432)
        handle_read_pair(pair)

def run_ast(path: String) -> IO(Unit):
  do IO<Unit>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    handle_open(res)

# ---- Pass 2 Mode (--flatten / --core) ----

def print_lines(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{line, rest}:
      do IO<Unit>:
        _ : Unit <- IO.print(line)
        print_lines(rest)

def report_flatten(r: LD.LoadRes) -> IO(Unit):
  match r:
    case LD.LoadErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case LD.LoadOk{bk, n0}:
      print_lines(C.emit_book_lines(bk, n0))

def run_flatten(path: String, base_path: String) -> IO(Unit):
  do IO<Unit>:
    res : LD.LoadRes <- LD.load_book(C.str_to_bytes(path), C.str_to_bytes(base_path))
    report_flatten(res)

# ---- Pass 3A+B Mode (--check) ----

def report_surf_todo_flag(has_todo: Bool) -> IO(Unit):
  match has_todo:
    case True{}:
      do IO<Unit>:
        _ : Unit <- IO.print("ERR: TODO(s) found: proof is incomplete")
        IO.exit(1)
    case False{}:
      IO.print("OK")

def report_surf_todo_parse(pr: P.ParseBookRes) -> IO(Unit):
  match pr:
    case P.PBOk{sb}:
      report_surf_todo_flag(CK.surf_has_todo(sb))
    case P.PBErr{_}:
      IO.print("OK")

def report_surf_todo_if(maybe_todo: Bool, bs: List<&2, U32>) -> IO(Unit):
  match maybe_todo:
    case False{}:
      IO.print("OK")
    case True{}:
      report_surf_todo_parse(P.parse_file(bs))

def report_surf_todo_read(rr: Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  match rr:
    case Fail{_}:
      IO.print("OK")
    case Done{+bs}:
      report_surf_todo_if(CK.bytes_has_todo(bs), bs)

def report_check_res(cr: CK.CheckRes, path: String) -> IO(Unit):
  match cr:
    case CK.CheckOk{}:
      do IO<Unit>:
        rr : Result<&1, &1, U32 & String, List<&2, U32>> <- LD.read_file_bytes(C.str_to_bytes(path))
        report_surf_todo_read(rr)
    case CK.CheckErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(String.append("ERR: ", msg))
        IO.exit(1)

def report_check(r: LD.LoadRes, path: String) -> IO(Unit):
  match r:
    case LD.LoadErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(String.append("ERR: ", msg))
        IO.exit(1)
    case LD.LoadOk{bk, _}:
      report_check_res(CK.check_book(bk), path)

def run_check(+path: String, base_path: String) -> IO(Unit):
  do IO<Unit>:
    res : LD.LoadRes <- LD.load_book(C.str_to_bytes(path), C.str_to_bytes(base_path))
    report_check(res, path)

# ---- Pass 3C Mode (--emit-bendtt) ----

def report_safe_res(r: SF.SafeEmitRes) -> IO(Unit):
  match r:
    case SF.SafeOk{text}:
      IO.print(text)
    case SF.SafeSkip{reason}:
      do IO<Unit>:
        _ : Unit <- IO.print(C.flatten_rev_chunks(Con{reason, Con{"SKIP: ", Nil{}}}, SNil{}))
        IO.exit(2)

def report_safe(r: LD.LoadRes) -> IO(Unit):
  match r:
    case LD.LoadErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case LD.LoadOk{bk, _}:
      report_safe_res(SF.safe_emit_book(bk))

def run_safe(path: String, base_path: String) -> IO(Unit):
  do IO<Unit>:
    res : LD.LoadRes <- LD.load_book(C.str_to_bytes(path), C.str_to_bytes(base_path))
    report_safe(res)

# ---- Pass 4B Mode (--to-js) ----

def report_to_js(r: LD.LoadRes) -> IO(Unit):
  match r:
    case LD.LoadErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print_err(msg)
        IO.exit(1)
    case LD.LoadOk{bk, _}:
      EJS.emit_book_js_io(bk)

def run_to_js(path: String, base_path: String) -> IO(Unit):
  do IO<Unit>:
    res : LD.LoadRes <- LD.load_book(C.str_to_bytes(path), C.str_to_bytes(base_path))
    report_to_js(res)

# ---- Pass 4A Mode (--to-c) ----

type ReadFileRes is Data:
  RFOk{bs: List<&2, U32>}
  RFErr{msg: String}

def rf_handle_res(r: Result<&1, &1, U32 & String, String>) -> IO(ReadFileRes):
  match r:
    case Fail{(_, msg)}:
      IO.pure(ReadFileRes, RFErr{msg})
    case Done{s}:
      IO.pure(ReadFileRes, RFOk{C.str_to_bytes(s)})

def rf_handle_pair(p: File & Result<&1, &1, U32 & String, String>) -> IO(ReadFileRes):
  (f2, res) = p
  do IO<ReadFileRes>:
    _ : Unit <- File.close(f2)
    rf_handle_res(res)

def rf_handle_open(r: Result<&1, &1, U32 & String, File>) -> IO(ReadFileRes):
  match r:
    case Fail{(_, msg)}:
      IO.pure(ReadFileRes, RFErr{msg})
    case Done{f}:
      do IO<ReadFileRes>:
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(f, 33554432)
        rf_handle_pair(pair)

def read_file_bytes(path: String) -> IO(ReadFileRes):
  do IO<ReadFileRes>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    rf_handle_open(res)

def wf_handle_res(r: Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case Done{_}:
      IO.pure(Unit, Unit{})

def wf_handle_pair(p: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (f2, res) = p
  do IO<Unit>:
    _ : Unit <- File.close(f2)
    wf_handle_res(res)

def wf_handle_open(r: Result<&1, &1, U32 & String, File>, data: String) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case Done{f}:
      do IO<Unit>:
        pair : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, data)
        wf_handle_pair(pair)

def emit_output(out_path: Maybe<&2, String>, data: String) -> IO(Unit):
  match out_path:
    case None{}:
      IO.write(data)
    case Some{op}:
      do IO<Unit>:
        res : Result<&1, &1, U32 & String, File> <- File.open(op, "w")
        wf_handle_open(res, data)

def find_unloaded_eff_step(rest: List<&2, IR.EffReq>, has: Bool, req: IR.EffReq, +loaded: C.NameMap<Unit>) -> Maybe<&2, IR.EffReq>:
  match rest has:
    case _ False{}:
      Some{req}
    case Nil{} True{}:
      None{}
    case Con{IR.EffReq{+p2, ns2}, r2} True{}:
      find_unloaded_eff_step(r2, C.nm_has(Unit, loaded, p2), IR.EffReq{p2, ns2}, loaded)

def find_unloaded_eff(reqs: List<&2, IR.EffReq>, +loaded: C.NameMap<Unit>) -> Maybe<&2, IR.EffReq>:
  match reqs:
    case Nil{}:
      None{}
    case Con{IR.EffReq{+p, ns}, rest}:
      find_unloaded_eff_step(rest, C.nm_has(Unit, loaded, p), IR.EffReq{p, ns}, loaded)

def rev_eff_files(xs: List<&2, EC.EffFile>, acc: List<&2, EC.EffFile>) -> List<&2, EC.EffFile>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_eff_files(rest, Con{x, acc})

type EffLoadSt is Data:
  ELCheck{eb: IR.ElabBook, loaded: C.NameMap<Unit>, effs_rev: List<&2, EC.EffFile>}
  ELRead{req: IR.EffReq, eb: IR.ElabBook, loaded: C.NameMap<Unit>, effs_rev: List<&2, EC.EffFile>}
  ELDone{eb: IR.ElabBook, effs: List<&2, EC.EffFile>}
  ELErr{msg: String}

def el_pick_next(mreq: Maybe<&2, IR.EffReq>, eb: IR.ElabBook, loaded: C.NameMap<Unit>, effs_rev: List<&2, EC.EffFile>) -> EffLoadSt:
  match mreq:
    case None{}:
      ELDone{eb, rev_eff_files(effs_rev, Nil{})}
    case Some{req}:
      ELRead{req, eb, loaded, effs_rev}

def el_handle_read(rf: ReadFileRes, +epath: List<&2, U32>, +ns: List<&2, U32>, +eb: IR.ElabBook, loaded: C.NameMap<Unit>, effs_rev: List<&2, EC.EffFile>, intrs: C.NameMap<IR.IntrC>) -> EffLoadSt:
  match rf:
    case RFErr{msg}:
      ELErr{msg}
    case RFOk{+raw}:
      +_sc = EC.process_c_src(IR.eb_bk(eb), ns, raw, IR.idgen_init())
      eb2 = IR.elab_add_more(eb, EC.cid_out_cids(_sc), EC.cid_out_fids(_sc), intrs)
      loaded2 = C.nm_set(Unit, loaded, epath, Unit{})
      ELCheck{eb2, loaded2, Con{EC.EffFile{epath, ns, raw}, effs_rev}}

def load_effs_step(fuel: Nat, st: EffLoadSt, +intrs: C.NameMap<IR.IntrC>, rt_bytes: List<&2, U32>, out_path: Maybe<&2, String>) -> IO(Unit):
  match fuel st:
    case _ ELErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case _ ELDone{eb, effs}:
      emit_output(out_path, EC.compile_to_c(eb, intrs, effs, rt_bytes))
    case 0n ELCheck{eb, _, effs_rev}:
      emit_output(out_path, EC.compile_to_c(eb, intrs, rev_eff_files(effs_rev, Nil{}), rt_bytes))
    case 0n ELRead{_, eb, _, effs_rev}:
      emit_output(out_path, EC.compile_to_c(eb, intrs, rev_eff_files(effs_rev, Nil{}), rt_bytes))
    case 1n+f ELCheck{+eb, +loaded, effs_rev}:
      load_effs_step(f, el_pick_next(find_unloaded_eff(IR.eb_effs(eb), loaded), eb, loaded, effs_rev), intrs, rt_bytes, out_path)
    case 1n+f ELRead{IR.EffReq{+epath, ns}, eb, loaded, effs_rev}:
      do IO<Unit>:
        rf : ReadFileRes <- read_file_bytes(C.bytes_to_str(epath))
        load_effs_step(f, el_handle_read(rf, epath, ns, eb, loaded, effs_rev, intrs), intrs, rt_bytes, out_path)

def toc_after_show(sr: IR.ShowRes, rt_bytes: List<&2, U32>, out_path: Maybe<&2, String>) -> IO(Unit):
  match sr:
    case IR.ShowErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case IR.ShowOk{bk2}:
      +intrs = IR.intr_map_init()
      eb0 = IR.elab_init(bk2, intrs)
      load_effs_step(512n, ELCheck{eb0, C.nm_emp(Unit), Nil{}}, intrs, rt_bytes, out_path)

def toc_after_rt(rf: ReadFileRes, bk: C.CBook, out_path: Maybe<&2, String>) -> IO(Unit):
  match rf:
    case RFErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case RFOk{rt_bytes}:
      toc_after_show(IR.main_pure(bk), rt_bytes, out_path)

def toc_after_load(r: LD.LoadRes, rt_path: String, out_path: Maybe<&2, String>) -> IO(Unit):
  match r:
    case LD.LoadErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case LD.LoadOk{bk, _}:
      do IO<Unit>:
        rf : ReadFileRes <- read_file_bytes(rt_path)
        toc_after_rt(rf, bk, out_path)

def run_to_c(path: String, base_path: String, rt_path: String, out_path: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    res : LD.LoadRes <- LD.load_book(C.str_to_bytes(path), C.str_to_bytes(base_path))
    toc_after_load(res, rt_path, out_path)

# ---- Pass 4C Mode (--to-wasm) ----

def wfb_handle_open(r: Result<&1, &1, U32 & String, File>, data: List<&2, U32>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print_err(msg)
        IO.exit(1)
    case Done{f}:
      do IO<Unit>:
        pair : File & Result<&1, &1, U32 & String, Unit> <- File.write_bytes(f, data)
        wf_handle_pair(pair)

def wasm_out_target(out_path: Maybe<&2, String>) -> String:
  match out_path:
    case None{}: "/dev/stdout"
    case Some{op}: op

def emit_wasm_out(out_path: Maybe<&2, String>, data: List<&2, U32>) -> IO(Unit):
  do IO<Unit>:
    res : Result<&1, &1, U32 & String, File> <- File.open(wasm_out_target(out_path), "w")
    wfb_handle_open(res, data)

def report_wasm_res(cw: EW.CompileWasmRes, out_path: Maybe<&2, String>) -> IO(Unit):
  match cw:
    case EW.CWErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print_err(msg)
        IO.exit(1)
    case EW.CWOk{bs}:
      emit_wasm_out(out_path, bs)

def report_to_wasm(r: LD.LoadRes, out_path: Maybe<&2, String>) -> IO(Unit):
  match r:
    case LD.LoadErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print_err(msg)
        IO.exit(1)
    case LD.LoadOk{bk, _}:
      report_wasm_res(EW.compile_book_wasm(bk), out_path)

def run_to_wasm(path: String, base_path: String, out_path: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    res : LD.LoadRes <- LD.load_book(C.str_to_bytes(path), C.str_to_bytes(base_path))
    report_to_wasm(res, out_path)

# ---- Unified CLI Argument Dispatch ----

type CliMode is Data:
  MFlatten{}
  MCheck{}
  MSafe{}
  MToJs{}

def usage_err() -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- IO.print("usage: bend-self [--ast|--flatten|--check|--emit-bendtt|--to-js|--to-c|--to-wasm] [--base <base.bend>] [--runtime-c <runtime.c>] [-o <out>] <file.bend>")
    IO.exit(2)

def run_mode(m: CliMode, fp: String, bp: String) -> IO(Unit):
  match m:
    case MFlatten{}:
      run_flatten(fp, bp)
    case MCheck{}:
      run_check(fp, bp)
    case MSafe{}:
      run_safe(fp, bp)
    case MToJs{}:
      run_to_js(fp, bp)

def run_mode_base_if(is_base: Bool, m: CliMode, fp: String, bp: String) -> IO(Unit):
  match is_base:
    case True{}:
      run_mode(m, fp, bp)
    case False{}:
      usage_err()

def run_mode_three(is_first_base: Bool, m: CliMode, a1: String, a2: String, a3: String) -> IO(Unit):
  match is_first_base:
    case True{}:
      run_mode(m, a3, a2)
    case False{}:
      run_mode_base_if(String.eq(a2, "--base"), m, a1, a3)

def run_mode_args(m: CliMode, rest: List<String>) -> IO(Unit):
  match rest:
    case Con{+a1, Con{+a2, Con{a3, _}}}:
      run_mode_three(String.eq(a1, "--base"), m, a1, a2, a3)
    case Con{fp, Nil{}}:
      run_mode(m, fp, "bend2/base.bend")
    case _:
      usage_err()

type TocArgSt is Type:
  TACont{xs: List<String>, bp: String, rt: String, op: Maybe<&2, String>, mfp: Maybe<&2, String>}
  TADone{fp: String, bp: String, rt: String, op: Maybe<&2, String>}
  TAErr{}

def ta_step_flag(is_base: Bool, is_rt: Bool, is_out: Bool, a: String, rest: List<String>, bp: String, rt: String, op: Maybe<&2, String>, mfp: Maybe<&2, String>) -> TocArgSt:
  match is_base is_rt is_out rest:
    case True{} _ _ Con{v, r2}:
      TACont{r2, v, rt, op, mfp}
    case False{} True{} _ Con{v, r2}:
      TACont{r2, bp, v, op, mfp}
    case False{} False{} True{} Con{v, r2}:
      TACont{r2, bp, rt, Some{v}, mfp}
    case False{} False{} False{} r:
      TACont{r, bp, rt, op, Some{a}}
    case _ _ _ Nil{}:
      TAErr{}

def ta_loop(fuel: Nat, st: TocArgSt) -> IO(Unit):
  match fuel st:
    case _ TAErr{}:
      usage_err()
    case _ TADone{fp, bp, rt, op}:
      run_to_c(fp, bp, rt, op)
    case 0n _:
      usage_err()
    case 1n+f TACont{Nil{}, bp, rt, op, Some{fp}}:
      run_to_c(fp, bp, rt, op)
    case 1n+f TACont{Nil{}, _, _, _, None{}}:
      usage_err()
    case 1n+f TACont{Con{+a, rest}, bp, rt, op, mfp}:
      ta_loop(f, ta_step_flag(String.eq(a, "--base"), String.eq(a, "--runtime-c"), String.eq(a, "-o"), a, rest, bp, rt, op, mfp))

def parse_toc_args(xs: List<String>, bp: String, rt: String, op: Maybe<&2, String>, mfp: Maybe<&2, String>) -> IO(Unit):
  ta_loop(64n, TACont{xs, bp, rt, op, mfp})

def tw_step_flag(is_base: Bool, is_out: Bool, a: String, rest: List<String>, bp: String, op: Maybe<&2, String>, mfp: Maybe<&2, String>) -> TocArgSt:
  match is_base is_out rest:
    case True{} _ Con{v, r2}:
      TACont{r2, v, "", op, mfp}
    case False{} True{} Con{v, r2}:
      TACont{r2, bp, "", Some{v}, mfp}
    case False{} False{} r:
      TACont{r, bp, "", op, Some{a}}
    case _ _ Nil{}:
      TAErr{}

def tw_loop(fuel: Nat, st: TocArgSt) -> IO(Unit):
  match fuel st:
    case _ TAErr{}:
      usage_err()
    case _ TADone{fp, bp, _, op}:
      run_to_wasm(fp, bp, op)
    case 0n _:
      usage_err()
    case 1n+f TACont{Nil{}, bp, _, op, Some{fp}}:
      run_to_wasm(fp, bp, op)
    case 1n+f TACont{Nil{}, _, _, _, None{}}:
      usage_err()
    case 1n+f TACont{Con{+a, rest}, bp, _, op, mfp}:
      tw_loop(f, tw_step_flag(String.eq(a, "--base"), String.eq(a, "-o"), a, rest, bp, op, mfp))

def run_flag_dispatch(is_ast: Bool, is_flat: Bool, is_chk: Bool, is_safe: Bool, is_js: Bool, is_toc: Bool, is_wasm: Bool, a1: String, rest: List<String>) -> IO(Unit):
  match is_ast is_flat is_chk is_safe is_js is_toc is_wasm:
    case True{} _ _ _ _ _ _:
      match rest:
        case Con{fp, _}:
          run_ast(fp)
        case Nil{}:
          usage_err()
    case False{} True{} _ _ _ _ _:
      run_mode_args(MFlatten{}, rest)
    case False{} False{} True{} _ _ _ _:
      run_mode_args(MCheck{}, rest)
    case False{} False{} False{} True{} _ _ _:
      run_mode_args(MSafe{}, rest)
    case False{} False{} False{} False{} True{} _ _:
      run_mode_args(MToJs{}, rest)
    case False{} False{} False{} False{} False{} True{} _:
      parse_toc_args(rest, "bend2/base.bend", "self-host/runtime.c", None{}, None{})
    case False{} False{} False{} False{} False{} False{} True{}:
      tw_loop(64n, TACont{rest, "bend2/base.bend", "", None{}, None{}})
    case False{} False{} False{} False{} False{} False{} False{}:
      run_ast(a1)

def run_path(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+a1, rest}}:
      is_ast = String.eq(a1, "--ast")
      is_flat = Bool.or(String.eq(a1, "--flatten"), String.eq(a1, "--core"))
      is_chk = String.eq(a1, "--check")
      is_safe = String.eq(a1, "--emit-bendtt")
      is_js = String.eq(a1, "--to-js")
      is_toc = String.eq(a1, "--to-c")
      is_wasm = String.eq(a1, "--to-wasm")
      run_flag_dispatch(is_ast, is_flat, is_chk, is_safe, is_js, is_toc, is_wasm, a1, rest)
    case _:
      usage_err()

law main:
  IO(Unit)

def main():
  do IO<Unit>:
    args : List<String> <- IO.args()
    run_path(args)
