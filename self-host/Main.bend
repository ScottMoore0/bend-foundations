# Native Pure Bend 2 Surface Parser & Core Flattener CLI (proto/self-host)
# Modes:
#   bend-parse <file.bend>                             (Pass 1 surface AST summary)
#   bend-parse --ast <file.bend>                       (Pass 1 surface AST summary)
#   bend-parse --flatten [--base <base.bend>] <file>   (Pass 1.5 + Pass 2 full import + resolve + flatten)
#   bend-parse --core [--base <base.bend>] <file>      (alias for --flatten)
import Base
import ./Ast.bend as A
import ./Parser.bend as P
import ./Core.bend as C
import ./Loader.bend as LD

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

# ---- CLI Argument Dispatch ----

def run_flatten_base_if(is_base: Bool, bp: String, fp: String) -> IO(Unit):
  match is_base:
    case True{}:
      run_flatten(fp, bp)
    case False{}:
      do IO<Unit>:
        _ : Unit <- IO.print("usage: bend-parse [--ast|--flatten [--base <base.bend>]] <file.bend>")
        IO.exit(2)

def run_flatten_args(rest: List<String>) -> IO(Unit):
  match rest:
    case Con{f1, Con{bp, Con{fp, _}}}:
      run_flatten_base_if(String.eq(f1, "--base"), bp, fp)
    case Con{fp, Nil{}}:
      run_flatten(fp, "bend2/base.bend")
    case _:
      do IO<Unit>:
        _ : Unit <- IO.print("usage: bend-parse [--ast|--flatten [--base <base.bend>]] <file.bend>")
        IO.exit(2)

def run_flag_dispatch(is_ast: Bool, is_flat: Bool, a1: String, rest: List<String>) -> IO(Unit):
  match is_ast is_flat:
    case True{} _:
      match rest:
        case Con{fp, _}:
          run_ast(fp)
        case Nil{}:
          do IO<Unit>:
            _ : Unit <- IO.print("usage: bend-parse --ast <file.bend>")
            IO.exit(2)
    case False{} True{}:
      run_flatten_args(rest)
    case False{} False{}:
      run_ast(a1)

def run_path(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+a1, rest}}:
      is_ast = String.eq(a1, "--ast")
      is_flat = Bool.or(String.eq(a1, "--flatten"), String.eq(a1, "--core"))
      run_flag_dispatch(is_ast, is_flat, a1, rest)
    case _:
      do IO<Unit>:
        _ : Unit <- IO.print("usage: bend-parse [--ast|--flatten [--base <base.bend>]] <file.bend>")
        IO.exit(2)

law main:
  IO(Unit)

def main():
  do IO<Unit>:
    args : List<String> <- IO.args()
    run_path(args)
