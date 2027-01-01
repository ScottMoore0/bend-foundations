# Pure Bend 2 Surface AST & Canonical S-Expr / Declaration Summary Printer (proto/self-host)
# Mirrors every syntactic construct of bend2/bend.ts (lines 11-78).
import Base

type Quan is Data:
  QNone{}
  QLone{}
  QMany{}

type NumKind is Data:
  NKNat{}
  NKU32{}
  NKF32{}

type BinOp is Data:
  OpArrow{}
  OpAnd{}
  OpOr{}
  OpOrOr{}
  OpAndAnd{}
  OpLt{}
  OpLe{}
  OpGt{}
  OpGe{}
  OpCons{}
  OpAppend{}
  OpMin{}
  OpBitOr{}
  OpBitXor{}
  OpBitAnd{}
  OpShl{}
  OpShr{}
  OpAdd{}
  OpSub{}
  OpMul{}
  OpDiv{}
  OpMod{}

type Bind is Data:
  Bind{is_tmpl: Bool, q: Quan, name: List<&2, U32>, has_ty: Bool, ty: Term}

type CtrDecl is Data:
  CtrDecl{name: List<&2, U32>, fields: List<&2, Bind>}

type LawClause is Data:
  LawClause{is_all: Bool, is_tmpl: Bool, q: Quan, name: List<&2, U32>, ty: Term, wh: Maybe<&2, Term>}

type MatArm is Data:
  MatArm{name: List<&2, U32>, rhs: Term}

type DoStmt is Data:
  DoReturn{e: Term}
  DoFinal{e: Term}
  DoLet{q: Quan, name: List<&2, U32>, ty: Term, val: Term}
  DoBind{q: Quan, name: List<&2, U32>, ty: Term, val: Term}
  DoExec{ty: Term, val: Term}
  DoStep{val: Term}

type CaseRow is Data:
  CaseRow{pats: List<&2, Term>, body: Body}

type Body is Data:
  BMatch{scruts: List<&2, Term>, rows: List<&2, CaseRow>}
  BLocal{q: Quan, lhs: List<&2, Term>, ty: Maybe<&2, Term>, rhs: List<&2, Term>, next: Body}
  BReply{t: Term}

type Term is Data:
  TVar{name: List<&2, U32>}
  TTyp{g: Term}
  TQnt{}
  TQua{q: Quan}
  TAll{q: Quan, name: List<&2, U32>, A: Term, B: Term}
  TExi{name: List<&2, U32>, A: Term, B: Term}
  TLam{q: Quan, name: List<&2, U32>, body: Body}
  TApp{f: Term, x: Term}
  TOffload{f: Term}
  TTmplArg{x: Term}
  TAdt{name: List<&2, U32>, args: List<&2, Term>}
  TCtr{name: List<&2, U32>, args: List<&2, Term>}
  TMat{arms: List<&2, MatArm>, tail: Term}
  TEfq{}
  TAnn{x: Term, T: Term}
  TEql{a: Term, b: Term, T: Term, is_neq: Bool}
  TRfl{}
  TRwt{var_name: List<&2, U32>, e: Term, P: Term, f: Body}
  THol{name: List<&2, U32>}
  TNum{kind: NumKind, raw: List<&2, U32>}
  TStr{cs: List<&2, U32>}
  TChr{c: U32}
  TList{xs: List<&2, Term>}
  TArrNew{val: Term, ty: Term, is_mul: Bool, n: Term}
  TIdxGet{x: Term, i: Term}
  TIdxSet{x: Term, i: Term, v: Term}
  TTup{a: Term, b: Term}
  TGrp{b: Body}
  TOpAnn{b: Body, T: Term}
  TPlus{t: Term}
  TDo{m: List<&2, U32>, args: List<&2, Term>, stmts: List<&2, DoStmt>}
  TBin{op: BinOp, a: Term, b: Term}
  TNatSucc{n_raw: List<&2, U32>, rest: Term}

type ImpDecl is Data:
  ImpDecl{path: List<&2, U32>, alias: Maybe<&2, List<&2, U32>>}

type Tld is Data:
  TType{name: List<&2, U32>, params: List<&2, Bind>, kind: Term, ctrs: List<&2, CtrDecl>}
  TLaw{name: List<&2, U32>, clauses: List<&2, LawClause>, ntmpl: U32, body: Body}
  TDef{name: List<&2, U32>, params: List<&2, Bind>, ntmpl: U32, has_ret: Bool, ret: Term, is_unsafe: Bool, is_foreign: Bool, body: Maybe<&2, Body>, foreign_paths: List<&2, List<&2, U32>>}

type SurfBook is Data:
  SurfBook{imports: List<&2, ImpDecl>, tlds: List<&2, Tld>}

# ---- Helpers & Canonical Summary Printer (exact 1-to-1 match with self-host/oracle.ts) ----

def bytes_to_str(bs: List<&2, U32>) -> String:
  match bs:
    case Nil{}:
      SNil{}
    case Con{b, rest}:
      SCon{Char.from_u32(b), bytes_to_str(rest)}

def list_len_bind(xs: List<&2, Bind>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{_, rest}:
      U32.add(1, list_len_bind(rest))

def u32_str(n: U32) -> String:
  Nat.show(U32.to_nat(n))

def bool_bit(b: Bool) -> String:
  match b:
    case True{}:
      "1"
    case False{}:
      "0"

def emit_ctrs(cs: List<&2, CtrDecl>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{CtrDecl{nm, fs}, Nil{}}:
      String.concat(Con{bytes_to_str(nm), Con{"/", Con{u32_str(list_len_bind(fs)), Nil{}}}})
    case Con{CtrDecl{nm, fs}, rest}:
      String.concat(Con{bytes_to_str(nm), Con{"/", Con{u32_str(list_len_bind(fs)), Con{",", Con{emit_ctrs(rest), Nil{}}}}}})

def emit_imp(im: ImpDecl) -> String:
  match im:
    case ImpDecl{p, None{}}:
      String.concat(Con{"IMP:", Con{bytes_to_str(p), Nil{}}})
    case ImpDecl{p, Some{al}}:
      String.concat(Con{"IMP:", Con{bytes_to_str(p), Con{":", Con{bytes_to_str(al), Nil{}}}}})

def emit_tld(d: Tld) -> String:
  match d:
    case TType{nm, ps, _, cs}:
      String.concat(Con{"TYPE:", Con{bytes_to_str(nm), Con{":", Con{u32_str(list_len_bind(ps)), Con{":", Con{emit_ctrs(cs), Nil{}}}}}}})
    case TLaw{nm, _, nt, _}:
      String.concat(Con{"LAW:", Con{bytes_to_str(nm), Con{":", Con{u32_str(nt), Nil{}}}}})
    case TDef{nm, ps, nt, has_ret, _, is_un, is_for, _, _}:
      match has_ret:
        case True{}:
          String.concat(Con{"DEF:", Con{bytes_to_str(nm), Con{":", Con{u32_str(list_len_bind(ps)), Con{":", Con{u32_str(nt), Con{":", Con{bool_bit(is_un), Con{":", Con{bool_bit(is_for), Nil{}}}}}}}}}}})
        case False{}:
          String.concat(Con{"FILL:", Con{bytes_to_str(nm), Con{":", Con{u32_str(list_len_bind(ps)), Con{":", Con{bool_bit(is_un), Con{":", Con{bool_bit(is_for), Nil{}}}}}}}}})

def join_lines(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{s, Nil{}}:
      s
    case Con{s, rest}:
      String.concat(Con{s, Con{"\n", Con{join_lines(rest), Nil{}}}})

def map_imps(xs: List<&2, ImpDecl>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{emit_imp(x), map_imps(rest)}

def map_tlds(xs: List<&2, Tld>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{emit_tld(x), map_tlds(rest)}

def append_strs(xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      ys
    case Con{x, rest}:
      Con{x, append_strs(rest, ys)}

def emit_summary(bk: SurfBook) -> String:
  match bk:
    case SurfBook{imps, tlds}:
      join_lines(append_strs(map_imps(imps), map_tlds(tlds)))
