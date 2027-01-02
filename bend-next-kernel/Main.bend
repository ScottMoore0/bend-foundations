import Base
import ./Syntax.bend as S
import ./EAL.bend as E
import ./Check.bend as C
def print_lines(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Nil{}: IO.pure(Unit, Unit{})
    case Con{s, rest}:
      do IO<Unit>:
        _ : Unit <- IO.print(s)
        print_lines(rest)
def print_evals(es: List<&2, S.Term>, +names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>) -> IO(Unit):
  match es:
    case Nil{}: IO.pure(Unit, Unit{})
    case Con{e, rest}:
      v = C.nf(5000n, defs, e)
      line = String.append("EVAL: ", S.pp_term(names, v))
      do IO<Unit>:
        _ : Unit <- IO.print(line)
        print_evals(rest, names, defs)
def print_accepted(verbose: Bool, hdr: String, logs: List<&2, String>, names: List<&2, S.NameEnt>, defs: List<&2, S.Def>, evals: List<&2, S.Term>) -> IO(Unit):
  match verbose:
    case True{}:
      do IO<Unit>:
        _ : Unit <- IO.print(hdr)
        _ : Unit <- print_lines(logs)
        print_evals(evals, names, defs)
    case False{}:
      do IO<Unit>:
        _ : Unit <- IO.print(hdr)
        print_evals(evals, names, defs)
def run_after_hott(hr: Maybe<&2, String>, verbose: Bool, logs: List<&2, String>, names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, evals: List<&2, S.Term>) -> IO(Unit):
  match hr:
    case Some{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(String.append("REJECT [HOTT]: ", msg))
        IO.exit(1)
    case None{}:
      hdr = String.concat(Con{"ACCEPT: ", Con{S.u32_to_str(S.list_len_defs(defs)), Con{" defs verified (EAL + SCT + HOTT)", Nil{}}}})
      print_accepted(verbose, hdr, logs, names, defs, evals)
def run_after_sct(sr: Maybe<&2, String>, verbose: Bool, logs: List<&2, String>, +names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, +evals: List<&2, S.Term>) -> IO(Unit):
  match sr:
    case Some{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(String.append("REJECT [SCT]: ", msg))
        IO.exit(1)
    case None{}: run_after_hott(C.check_hott_prog(S.Prog{defs, evals, names}), verbose, logs, names, defs, evals)
def run_after_eal(er: E.EalRes, verbose: Bool, +names: List<&2, S.NameEnt>, +defs: List<&2, S.Def>, +evals: List<&2, S.Term>) -> IO(Unit):
  match er:
    case E.EalErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(String.append("REJECT [EAL]: ", msg))
        IO.exit(1)
    case E.EalOk{logs}: run_after_sct(C.check_sct_prog(S.Prog{defs, evals, names}), verbose, logs, names, defs, evals)
def run_checked(verbose: Bool, p: S.Prog) -> IO(Unit):
  match p:
    case S.Prog{+defs, +evals, +names}: run_after_eal(E.check_eal_prog(S.Prog{defs, evals, names}), verbose, names, defs, evals)
def run_parsed(verbose: Bool, pr: S.ProgRes) -> IO(Unit):
  match pr:
    case S.ProgErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print(String.append("REJECT [PARSE]: ", msg))
        IO.exit(1)
    case S.ProgOk{p}: run_checked(verbose, p)
def run_bytes(verbose: Bool, bs: List<&2, U32>) -> IO(Unit):
  run_parsed(verbose, S.parse_prog(bs))
def handle_read(verbose: Bool, r: Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print(String.append("ERROR: ", msg))
        IO.exit(1)
    case Done{bs}: run_bytes(verbose, bs)
def handle_read_pair(verbose: Bool, p: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Unit):
  (f2, res) = p
  do IO<Unit>:
    _ : Unit <- File.close(f2)
    handle_read(verbose, res)
def handle_open(verbose: Bool, r: Result<&1, &1, U32 & String, File>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      do IO<Unit>:
        _ : Unit <- IO.print(String.append("ERROR: ", msg))
        IO.exit(1)
    case Done{f}:
      do IO<Unit>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 4194304)
        handle_read_pair(verbose, pair)
def open_and_run(verbose: Bool, path: String) -> IO(Unit):
  do IO<Unit>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    handle_open(verbose, res)
def is_verbose_flag(+s: String) -> Bool:
  Bool.or(String.eq(s, "--verbose"), String.eq(s, "-v"))
def run_two_args(v1: Bool, a1: String, a2: String) -> IO(Unit):
  match v1:
    case True{}: open_and_run(True{}, a2)
    case False{}: open_and_run(is_verbose_flag(a2), a1)
def run_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+a1, Con{a2, _}}}: run_two_args(is_verbose_flag(a1), a1, a2)
    case Con{_, Con{path, Nil{}}}: open_and_run(False{}, path)
    case _:
      do IO<Unit>:
        _ : Unit <- IO.print("usage: bnx-kernel [--verbose|-v] <file.bnx>")
        IO.exit(2)

law main:
  IO(Unit)
def main():
  do IO<Unit>:
    args : List<String> <- IO.args()
    run_args(args)
