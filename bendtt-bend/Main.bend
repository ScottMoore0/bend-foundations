# Native Bend-in-Bend Core Checker CLI (Phase B — Drop-In BENDTT Binary)
# Auto-detects raw .bendtt text OR .bendttb v2 binary books, runs the pure Bend 2
# BendTT bidirectional checker + Size-Change Termination (SCT) validator, and prints:
#   ALL PROOFS CHECK                  (exit 0)
#   SOME PROOFS FAIL\nIn <def>:\n...  (exit 1)
# Drop-in compatible with upstream `BENDTT=./bendtt-bend bun bend2/main.ts <f> --verdict`
# and `gates/safe.ts`.
import Base
import ./Syntax.bend as S
import ./Parser.bend as P
import ./Checker.bend as C

def report_chk(r: C.ChkRes, tbl: Maybe<&2, P.Intern>) -> IO(Unit):
  match r:
    case C.Ok{}:
      IO.print("ALL PROOFS CHECK")
    case C.Err{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print("SOME PROOFS FAIL")
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case C.ErrDef{id, msg}:
      match tbl:
        case None{}:
          do IO<Unit>:
            _ : Unit <- IO.print("SOME PROOFS FAIL")
            _ : Unit <- IO.print(msg)
            IO.exit(1)
        case Some{it}:
          hdr = String.concat(Con{"In ", Con{P.intern_name(it, id), Con{":", Nil{}}}})
          do IO<Unit>:
            _ : Unit <- IO.print("SOME PROOFS FAIL")
            _ : Unit <- IO.print(hdr)
            _ : Unit <- IO.print(msg)
            IO.exit(1)

def run_decoded_bin(m: Maybe<&2, List<&2, S.Def>>) -> IO(Unit):
  match m:
    case None{}:
      do IO<Unit>:
        _ : Unit <- IO.print("SOME PROOFS FAIL")
        _ : Unit <- IO.print("decode error")
        IO.exit(1)
    case Some{bk}:
      report_chk(C.check_book(bk), None{})

def run_parsed_txt(po: P.ParseOut) -> IO(Unit):
  match po:
    case P.ParseErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print("SOME PROOFS FAIL")
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case P.ParseOk{P.ParsedBook{bk, tbl}}:
      report_chk(C.check_book(bk), Some{tbl})

def is_bttb_magic(bs: List<&2, U32>) -> Bool:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{ver, _}}}}}:
      Bool.and(U32.is_eq(b0, 66), Bool.and(U32.is_eq(b1, 84), Bool.and(U32.is_eq(b2, 84), Bool.and(U32.is_eq(b3, 66), U32.is_eq(ver, 2)))))
    case _:
      False{}

def dispatch_bytes(is_bin: Bool, bs: List<&2, U32>) -> IO(Unit):
  match is_bin:
    case True{}:
      run_decoded_bin(S.dec_book(bs))
    case False{}:
      run_parsed_txt(P.parse_book(bs))

def handle_read(r: Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print("SOME PROOFS FAIL")
        _ : Unit <- IO.print(msg)
        IO.exit(1)
    case Done{+bs}:
      dispatch_bytes(is_bttb_magic(bs), bs)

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
        _ : Unit <- IO.print("usage: bendtt-bend <file.bendtt|file.bendttb>")
        IO.exit(2)

law main:
  IO(Unit)

def main():
  do IO<Unit>:
    args : List<String> <- IO.args()
    run_path(args)
