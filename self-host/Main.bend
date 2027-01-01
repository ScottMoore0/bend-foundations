# Native Pure Bend 2 Surface Parser CLI (proto/self-host)
# Reads a .bend file, runs the pure Bend 2 Lexer + CEK Surface Parser,
# and prints the canonical declaration summary (matching self-host/oracle.ts).
import Base
import ./Ast.bend as A
import ./Parser.bend as P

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

def run_path(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{path, _}}:
      do IO<Unit>:
        res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
        handle_open(res)
    case _:
      do IO<Unit>:
        _ : Unit <- IO.print("usage: bend-parse <file.bend>")
        IO.exit(2)

law main:
  IO(Unit)

def main():
  do IO<Unit>:
    args : List<String> <- IO.args()
    run_path(args)
