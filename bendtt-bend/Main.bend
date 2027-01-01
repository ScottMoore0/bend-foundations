# Native Bend-in-Bend Core Checker CLI (Phase B)
# Reads a .bendttb v2 binary book, runs the pure Bend 2 BendTT bidirectional checker
# + Size-Change Termination (SCT) validator, and prints:
#   ALL PROOFS CHECK   (exit 0)
#   SOME PROOFS FAIL   (exit 1)
import Base
import ./Syntax.bend as S
import ./Checker.bend as C

def report_chk(r: C.ChkRes) -> IO(Unit):
  match r:
    case C.Ok{}:
      IO.print("ALL PROOFS CHECK")
    case C.Err{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print("SOME PROOFS FAIL")
        _ : Unit <- IO.print(msg)
        IO.exit(1)

def run_decoded(m: Maybe<&2, List<&2, S.Def>>) -> IO(Unit):
  match m:
    case None{}:
      do IO<Unit>:
        _ : Unit <- IO.print("SOME PROOFS FAIL")
        _ : Unit <- IO.print("decode error")
        IO.exit(1)
    case Some{bk}:
      report_chk(C.check_book(bk))

def handle_read(r: Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print("SOME PROOFS FAIL")
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case Done{bs}:
      run_decoded(S.dec_book(bs))

def handle_read_pair(p: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  (f2, res) = p
  do IO<Unit>:
    _ : Unit <- File.close(f2)
    handle_read(res)

def handle_open(r: Result<&1, &1, U32 & String, File>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print("SOME PROOFS FAIL")
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case Done{f}:
      do IO<Unit>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 16777216)
        handle_read_pair(pair)

def run_path(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{path, _}}:
      do IO<Unit>:
        res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
        handle_open(res)
    case _:
      do IO<Unit>:
        _ : Unit <- IO.print("usage: bendtt-bend <file.bendttb>")
        IO.exit(2)

law main:
  IO(Unit)

def main():
  do IO<Unit>:
    args : List<String> <- IO.args()
    run_path(args)
