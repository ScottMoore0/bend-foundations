# Native Pure Bend 2 Self-Hosted Compiler CLI (proto/self-host)
# Modes:
#   bend-self <file.bend>                                  (Pass 1 surface AST summary)
#   bend-self --ast <file.bend>                            (Pass 1 surface AST summary)
#   bend-self --flatten [--base <base.bend>] <file>        (Pass 1.5 + Pass 2 import + resolve + flatten)
#   bend-self --core [--base <base.bend>] <file>           (alias for --flatten)
#   bend-self --check [--base <base.bend>] <file>          (Pass 3A+B surface WNF/conversion/typecheck)
#   bend-self --emit-bendtt [--base <base.bend>] <file>    (Pass 3C .bendtt core elaborator)
#   bend-self --to-js [--base <base.bend>] <file>          (Pass 4B standalone JS backend)
import Base
import ./Ast.bend as A
import ./Parser.bend as P
import ./Core.bend as C
import ./Loader.bend as LD
import ./Check.bend as CK
import ./Safe.bend as SF
import ./EmitJS.bend as EJS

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

# ---- Unified CLI Argument Dispatch ----

type CliMode is Data:
  MFlatten{}
  MCheck{}
  MSafe{}
  MToJs{}

def usage_err() -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- IO.print("usage: bend-self [--ast|--flatten|--check|--emit-bendtt|--to-js [--base <base.bend>]] <file.bend>")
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

def run_flag_dispatch(is_ast: Bool, is_flat: Bool, is_chk: Bool, is_safe: Bool, is_js: Bool, a1: String, rest: List<String>) -> IO(Unit):
  match is_ast is_flat is_chk is_safe is_js:
    case True{} _ _ _ _:
      match rest:
        case Con{fp, _}:
          run_ast(fp)
        case Nil{}:
          usage_err()
    case False{} True{} _ _ _:
      run_mode_args(MFlatten{}, rest)
    case False{} False{} True{} _ _:
      run_mode_args(MCheck{}, rest)
    case False{} False{} False{} True{} _:
      run_mode_args(MSafe{}, rest)
    case False{} False{} False{} False{} True{}:
      run_mode_args(MToJs{}, rest)
    case False{} False{} False{} False{} False{}:
      run_ast(a1)

def run_path(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+a1, rest}}:
      is_ast = String.eq(a1, "--ast")
      is_flat = Bool.or(String.eq(a1, "--flatten"), String.eq(a1, "--core"))
      is_chk = String.eq(a1, "--check")
      is_safe = String.eq(a1, "--emit-bendtt")
      is_js = String.eq(a1, "--to-js")
      run_flag_dispatch(is_ast, is_flat, is_chk, is_safe, is_js, a1, rest)
    case _:
      usage_err()

law main:
  IO(Unit)

def main():
  do IO<Unit>:
    args : List<String> <- IO.args()
    run_path(args)
