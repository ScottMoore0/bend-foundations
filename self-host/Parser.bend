# Pure Bend 2 Surface Parser for .bend Files (proto/self-host)
# Exact 1-to-1 mirror of bend2/bend.ts lines 985-1000 (imports) + 1557-2660 (parser).
# Single tail-recursive CEK Pratt + recursive-descent parser (zero mutual recursion,
# zero C stack overflow, O(1) backtracking on immutable token lists, zero @unsafe).
import Base
import ./Ast.bend as A
import ./Lexer.bend as L

# ---- Phase 0: Leading Import Header Parser (mirrors book_load lines 985-1000) ----

type BSkipSt is Data:
  BSCont{bs: List<&2, U32>}
  BSDone{bs: List<&2, U32>}

def is_hws(+b: U32) -> Bool:
  Bool.or(U32.is_eq(b, 32), Bool.or(U32.is_eq(b, 9), U32.is_eq(b, 13)))

def bskip_hws_if(ok: Bool, b: U32, rest: List<&2, U32>) -> BSkipSt:
  match ok:
    case True{}:
      BSCont{rest}
    case False{}:
      BSDone{Con{b, rest}}

def bskip_hws_step(bs: List<&2, U32>) -> BSkipSt:
  match bs:
    case Nil{}:
      BSDone{Nil{}}
    case Con{+b, rest}:
      bskip_hws_if(is_hws(b), b, rest)

def bskip_hws_loop(fuel: Nat, st: BSkipSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match st:
        case BSDone{bs}:
          bs
        case BSCont{bs}:
          bskip_hws_loop(f, bskip_hws_step(bs))

def skip_hws(bs: List<&2, U32>) -> List<&2, U32>:
  bskip_hws_loop(65536n, BSCont{bs})

def bskip_line_if(is_nl: Bool, rest: List<&2, U32>) -> BSkipSt:
  match is_nl:
    case True{}:
      BSDone{rest}
    case False{}:
      BSCont{rest}

def bskip_line_step(bs: List<&2, U32>) -> BSkipSt:
  match bs:
    case Nil{}:
      BSDone{Nil{}}
    case Con{b, rest}:
      bskip_line_if(U32.is_eq(b, 10), rest)

def bskip_line_loop(fuel: Nat, st: BSkipSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match st:
        case BSDone{bs}:
          bs
        case BSCont{bs}:
          bskip_line_loop(f, bskip_line_step(bs))

def skip_to_eol(bs: List<&2, U32>) -> List<&2, U32>:
  bskip_line_loop(65536n, BSCont{bs})

type WordOut is Data:
  WordOut{w: List<&2, U32>, rest: List<&2, U32>}

type WordSt is Data:
  WCont{bs: List<&2, U32>, acc: List<&2, U32>}
  WDone{out: WordOut}

def word_nonws_if(stop: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>) -> WordSt:
  match stop:
    case True{}:
      WDone{WordOut{L.rev_u32(acc, Nil{}), Con{b, rest}}}
    case False{}:
      WCont{rest, Con{b, acc}}

def word_step(bs: List<&2, U32>, acc: List<&2, U32>) -> WordSt:
  match bs:
    case Nil{}:
      WDone{WordOut{L.rev_u32(acc, Nil{}), Nil{}}}
    case Con{+b, rest}:
      word_nonws_if(Bool.or(L.is_ws(b), U32.is_eq(b, 35)), b, rest, acc)

def word_loop(fuel: Nat, st: WordSt) -> WordOut:
  match fuel:
    case 0n:
      WordOut{Nil{}, Nil{}}
    case 1n+f:
      match st:
        case WDone{o}:
          o
        case WCont{bs, acc}:
          word_loop(f, word_step(bs, acc))

def read_nonws(bs: List<&2, U32>) -> WordOut:
  word_loop(4096n, WCont{bs, Nil{}})

def is_import_kw(bs: List<&2, U32>) -> Bool:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Nil{}}}}}}}:
      Bool.and(U32.is_eq(b0, 105), Bool.and(U32.is_eq(b1, 109), Bool.and(U32.is_eq(b2, 112),
      Bool.and(U32.is_eq(b3, 111), Bool.and(U32.is_eq(b4, 114), U32.is_eq(b5, 116))))))
    case _:
      False{}

def is_as_kw(bs: List<&2, U32>) -> Bool:
  match bs:
    case Con{b0, Con{b1, Nil{}}}:
      Bool.and(U32.is_eq(b0, 97), U32.is_eq(b1, 115))
    case _:
      False{}

def is_base_kw(bs: List<&2, U32>) -> Bool:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Nil{}}}}}:
      Bool.and(U32.is_eq(b0, 66), Bool.and(U32.is_eq(b1, 97), Bool.and(U32.is_eq(b2, 115), U32.is_eq(b3, 101))))
    case _:
      False{}

def is_unsafe_bytes(bs: List<&2, U32>) -> Bool:
  match bs:
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Nil{}}}}}}}:
      Bool.and(U32.is_eq(b0, 117), Bool.and(U32.is_eq(b1, 110), Bool.and(U32.is_eq(b2, 115),
      Bool.and(U32.is_eq(b3, 97), Bool.and(U32.is_eq(b4, 102), U32.is_eq(b5, 101))))))
    case _:
      False{}

type ImpRes is Data:
  ImpOk{imps: List<&2, A.ImpDecl>, rest: List<&2, U32>}
  ImpErr{msg: String}

type ImpSt is Data:
  IMCont{bs: List<&2, U32>, acc: List<&2, A.ImpDecl>}
  IMDone{imps: List<&2, A.ImpDecl>, rest: List<&2, U32>}
  IMErr{msg: String}

def rev_imps(xs: List<&2, A.ImpDecl>, acc: List<&2, A.ImpDecl>) -> List<&2, A.ImpDecl>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_imps(rest, Con{x, acc})

def imp_alias_word(wo: WordOut, pth: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match wo:
    case WordOut{Nil{}, _}:
      IMErr{"parse error: expected alias after 'as'"}
    case WordOut{al, r}:
      IMCont{skip_to_eol(r), Con{A.ImpDecl{pth, Some{al}}, acc}}

def imp_check_as(is_as: Bool, r: List<&2, U32>, pth: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match is_as:
    case True{}:
      imp_alias_word(read_nonws(skip_hws(r)), pth, acc)
    case False{}:
      IMErr{"parse error: expected 'as' in import"}

def imp_after_path_as(wo: WordOut, pth: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match wo:
    case WordOut{w, r}:
      imp_check_as(is_as_kw(w), r, pth, acc)

def imp_base_or_err(is_base: Bool, pth: List<&2, U32>, r: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match is_base:
    case True{}:
      IMCont{skip_to_eol(r), Con{A.ImpDecl{pth, None{}}, acc}}
    case False{}:
      IMErr{"parse error: expected 'import Base' or 'import <path> as <Name>'"}

def imp_after_path_nl(at_eol: Bool, +pth: List<&2, U32>, r: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match at_eol:
    case True{}:
      imp_base_or_err(is_base_kw(pth), pth, r, acc)
    case False{}:
      imp_after_path_as(read_nonws(r), pth, acc)

def peek_eol(bs: List<&2, U32>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, _}:
      Bool.or(U32.is_eq(b, 10), U32.is_eq(b, 35))

def imp_path_word(wo: WordOut, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match wo:
    case WordOut{Nil{}, _}:
      IMErr{"parse error: expected import target"}
    case WordOut{pth, r}:
      +r2 = skip_hws(r)
      imp_after_path_nl(peek_eol(r2), pth, r2, acc)

def imp_kw_if(is_imp: Bool, r: List<&2, U32>, orig: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match is_imp:
    case True{}:
      imp_path_word(read_nonws(skip_hws(r)), acc)
    case False{}:
      IMDone{rev_imps(acc, Nil{}), orig}

def imp_line_word(wo: WordOut, orig: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match wo:
    case WordOut{w, r}:
      imp_kw_if(is_import_kw(w), r, orig, acc)

def imp_line_nonblank(is_cmt_or_nl: Bool, bs: List<&2, U32>, orig: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match is_cmt_or_nl:
    case True{}:
      IMCont{skip_to_eol(bs), acc}
    case False{}:
      imp_line_word(read_nonws(bs), orig, acc)

def imp_step_trimmed(tr: List<&2, U32>, orig: List<&2, U32>, acc: List<&2, A.ImpDecl>) -> ImpSt:
  match tr:
    case Nil{}:
      IMDone{rev_imps(acc, Nil{}), orig}
    case Con{+b, rest}:
      imp_line_nonblank(Bool.or(U32.is_eq(b, 10), U32.is_eq(b, 35)), Con{b, rest}, orig, acc)

def imp_loop(fuel: Nat, st: ImpSt) -> ImpRes:
  match fuel:
    case 0n:
      ImpErr{"parse error: too many import lines"}
    case 1n+f:
      match st:
        case IMDone{imps, rest}:
          ImpOk{imps, rest}
        case IMErr{msg}:
          ImpErr{msg}
        case IMCont{+bs, acc}:
          imp_loop(f, imp_step_trimmed(skip_hws(bs), bs, acc))

def parse_imports(bs: List<&2, U32>) -> ImpRes:
  imp_loop(100000n, IMCont{bs, Nil{}})

# ---- Reversal Helpers for AST Lists ----

def rev_tlds(xs: List<&2, A.Tld>, acc: List<&2, A.Tld>) -> List<&2, A.Tld>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_tlds(rest, Con{x, acc})

def rev_binds(xs: List<&2, A.Bind>, acc: List<&2, A.Bind>) -> List<&2, A.Bind>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_binds(rest, Con{x, acc})

def rev_ctrs(xs: List<&2, A.CtrDecl>, acc: List<&2, A.CtrDecl>) -> List<&2, A.CtrDecl>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_ctrs(rest, Con{x, acc})

def rev_clauses(xs: List<&2, A.LawClause>, acc: List<&2, A.LawClause>) -> List<&2, A.LawClause>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_clauses(rest, Con{x, acc})

def rev_terms(xs: List<&2, A.Term>, acc: List<&2, A.Term>) -> List<&2, A.Term>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_terms(rest, Con{x, acc})

def rev_rows(xs: List<&2, A.CaseRow>, acc: List<&2, A.CaseRow>) -> List<&2, A.CaseRow>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_rows(rest, Con{x, acc})

def rev_arms(xs: List<&2, A.MatArm>, acc: List<&2, A.MatArm>) -> List<&2, A.MatArm>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_arms(rest, Con{x, acc})

def rev_dostmts(xs: List<&2, A.DoStmt>, acc: List<&2, A.DoStmt>) -> List<&2, A.DoStmt>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_dostmts(rest, Con{x, acc})

def rev_paths(xs: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_paths(rest, Con{x, acc})

def list_len_terms(xs: List<&2, A.Term>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{_, rest}:
      U32.add(1, list_len_terms(rest))

def apply_args(xs: List<&2, A.Term>, f: A.Term) -> A.Term:
  match xs:
    case Nil{}:
      f
    case Con{x, rest}:
      apply_args(rest, A.TApp{f, x})

# ---- Token Stream Inspection Helpers ----

def tok_col(ts: List<&2, L.Tok>) -> U32:
  match ts:
    case Nil{}:
      0
    case Con{L.Tok{_, _, c, _, _}, _}:
      c

def tok_after_nl(ts: List<&2, L.Tok>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{L.Tok{_, _, _, anl, _}, _}:
      anl

def tok_is_eof(ts: List<&2, L.Tok>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{L.Tok{L.TKEof{}, _, _, _, _}, _}:
      True{}
    case _:
      False{}

def parse_more_toks(ts: List<&2, L.Tok>, +col: U32) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{L.Tok{k, _, tc, _, _}, _}:
      match k:
        case L.TKSemi{}:
          True{}
        case L.TKEof{}:
          False{}
        case _:
          U32.is_eq(tc, col)

def is_idx_set_var(t: A.Term) -> Bool:
  match t:
    case A.TIdxSet{A.TVar{_}, _, _}:
      True{}
    case _:
      False{}

def can_start_par_k(anl: Bool, k: L.TokKind, q: A.Quan) -> Bool:
  match anl:
    case True{}:
      False{}
    case False{}:
      match k:
        case L.TKIdent{_}:
          True{}
        case L.TKPlus{}:
          match q:
            case A.QLone{}:
              True{}
            case _:
              False{}
        case _:
          False{}

def can_start_par_lhs(ts: List<&2, L.Tok>, q: A.Quan) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{L.Tok{k, _, _, anl, _}, _}:
      can_start_par_k(anl, k, q)

def glued_k_is_id_gt(gl: Bool, k: L.TokKind) -> Bool:
  match gl:
    case False{}:
      False{}
    case True{}:
      match k:
        case L.TKGt{}:
          True{}
        case L.TKIdent{_}:
          True{}
        case L.TKTypeKw{}:
          True{}
        case L.TKDataKw{}:
          True{}
        case L.TKKindKw{}:
          True{}
        case L.TKQuantKw{}:
          True{}
        case _:
          False{}

def next_is_glued_ident_or_gt(ts: List<&2, L.Tok>) -> Bool:
  match ts:
    case Con{L.Tok{k, _, _, _, gl}, _}:
      glued_k_is_id_gt(gl, k)
    case Nil{}:
      False{}

def next_is_glued(ts: List<&2, L.Tok>) -> Bool:
  match ts:
    case Con{L.Tok{_, _, _, _, gl}, _}:
      gl
    case Nil{}:
      False{}

def next_is_lp_glued(ts: List<&2, L.Tok>) -> Bool:
  match ts:
    case Con{L.Tok{L.TKLPar{}, _, _, _, True{}}, _}:
      True{}
    case _:
      False{}

# ---- Infix Precedence Table (exact match to INFIX in bend2/bend.ts lines 2050-2075) ----

type OpInfo is Data:
  OpInfo{op: A.BinOp, prc: U32, right: Bool, is_lt: Bool, is_gt_head: Bool, is_pm: Bool, is_pct: Bool}

def tok_infix(k: L.TokKind) -> Maybe<&2, OpInfo>:
  match k:
    case L.TKArrow{}:
      Some{OpInfo{A.OpArrow{}, 0, True{}, False{}, False{}, False{}, False{}}}
    case L.TKAmp{}:
      Some{OpInfo{A.OpAnd{}, 1, True{}, False{}, False{}, False{}, False{}}}
    case L.TKPipe{}:
      Some{OpInfo{A.OpOr{}, 1, True{}, False{}, False{}, False{}, False{}}}
    case L.TKOrOr{}:
      Some{OpInfo{A.OpOrOr{}, 2, False{}, False{}, False{}, False{}, False{}}}
    case L.TKAndAnd{}:
      Some{OpInfo{A.OpAndAnd{}, 3, False{}, False{}, False{}, False{}, False{}}}
    case L.TKLt{}:
      Some{OpInfo{A.OpLt{}, 4, False{}, True{}, False{}, False{}, False{}}}
    case L.TKLe{}:
      Some{OpInfo{A.OpLe{}, 4, False{}, False{}, False{}, False{}, False{}}}
    case L.TKGt{}:
      Some{OpInfo{A.OpGt{}, 4, False{}, False{}, True{}, False{}, False{}}}
    case L.TKGe{}:
      Some{OpInfo{A.OpGe{}, 4, False{}, False{}, True{}, False{}, False{}}}
    case L.TKCons{}:
      Some{OpInfo{A.OpCons{}, 5, True{}, False{}, False{}, False{}, False{}}}
    case L.TKPlusPlus{}:
      Some{OpInfo{A.OpAppend{}, 5, True{}, False{}, False{}, False{}, False{}}}
    case L.TKMin{}:
      Some{OpInfo{A.OpMin{}, 5, True{}, False{}, False{}, False{}, False{}}}
    case L.TKBitOr{}:
      Some{OpInfo{A.OpBitOr{}, 6, False{}, False{}, False{}, False{}, False{}}}
    case L.TKBitXor{}:
      Some{OpInfo{A.OpBitXor{}, 7, False{}, False{}, False{}, False{}, False{}}}
    case L.TKBitAnd{}:
      Some{OpInfo{A.OpBitAnd{}, 8, False{}, False{}, False{}, False{}, False{}}}
    case L.TKShl{}:
      Some{OpInfo{A.OpShl{}, 9, False{}, False{}, False{}, False{}, False{}}}
    case L.TKShr{}:
      Some{OpInfo{A.OpShr{}, 9, False{}, False{}, True{}, False{}, False{}}}
    case L.TKPlus{}:
      Some{OpInfo{A.OpAdd{}, 10, False{}, False{}, False{}, True{}, False{}}}
    case L.TKMinus{}:
      Some{OpInfo{A.OpSub{}, 10, False{}, False{}, False{}, True{}, False{}}}
    case L.TKStar{}:
      Some{OpInfo{A.OpMul{}, 11, False{}, False{}, False{}, False{}, False{}}}
    case L.TKSlash{}:
      Some{OpInfo{A.OpDiv{}, 11, False{}, False{}, False{}, False{}, False{}}}
    case L.TKPercent{}:
      Some{OpInfo{A.OpMod{}, 11, False{}, False{}, False{}, False{}, True{}}}
    case _:
      None{}

# ---- Single Tail-Recursive CEK Surface Parser ----

type CloseKind is Data:
  CKPar{}
  CKGt{}
  CKBrace{}
  CKBrack{}

def tok_matches_close(ck: CloseKind, k: L.TokKind) -> Bool:
  match ck:
    case CKPar{}:
      match k:
        case L.TKRPar{}:
          True{}
        case _:
          False{}
    case CKGt{}:
      match k:
        case L.TKGt{}:
          True{}
        case _:
          False{}
    case CKBrace{}:
      match k:
        case L.TKRBrace{}:
          True{}
        case _:
          False{}
    case CKBrack{}:
      match k:
        case L.TKRBrack{}:
          True{}
        case _:
          False{}

type PVal is Data:
  PVTerm{t: A.Term}
  PVBody{b: A.Body}
  PVTerms{xs: List<&2, A.Term>}
  PVTele{bs: List<&2, A.Bind>, ntmpl: U32}
  PVDo{stmts: List<&2, A.DoStmt>}

type PState is Data:
  PSBook{tlds: List<&2, A.Tld>}
  PSDef{is_unsafe: Bool, tlds: List<&2, A.Tld>}
  PSType{tlds: List<&2, A.Tld>}
  PSTypeCtrs{name: List<&2, U32>, params: List<&2, A.Bind>, kind: A.Term, ctrs: List<&2, A.CtrDecl>, tlds: List<&2, A.Tld>}
  PSLaw{tlds: List<&2, A.Tld>}
  PSLawClauses{name: List<&2, U32>, clauses: List<&2, A.LawClause>, ntmpl: U32, tlds: List<&2, A.Tld>}
  PSTele{close: CloseKind, allow_tmpl: Bool, acc: List<&2, A.Bind>, ntmpl: U32}
  PSArgs{close: CloseKind, allow_tmpl: Bool, acc: List<&2, A.Term>}
  PSColonTerms{acc: List<&2, A.Term>}
  PSBody{col: U32}
  PSMatchCases{scruts: List<&2, A.Term>, col: U32, ccol: U32, rows: List<&2, A.CaseRow>}
  PSLocalLhs{col: U32, beg_col: U32, q: A.Quan, acc: List<&2, A.Term>}
  PSLocalRhs{col: U32, q: A.Quan, lhs: List<&2, A.Term>, ty: Maybe<&2, A.Term>, need: U32, acc: List<&2, A.Term>}
  PSParTup{}
  PSDoStmts{m: List<&2, U32>, args: List<&2, A.Term>, col: U32, acc: List<&2, A.DoStmt>}
  PSTerm{lvl: U32}
  PSOps{tm: A.Term, lvl: U32}
  PSMatArms{arms: List<&2, A.MatArm>}
  PSRet{v: PVal}

type PK is Data:
  # Top-level continuations
  PKDefTele{name: List<&2, U32>, is_unsafe: Bool, tlds: List<&2, A.Tld>}
  PKDefRet{name: List<&2, U32>, params: List<&2, A.Bind>, ntmpl: U32, is_unsafe: Bool, tlds: List<&2, A.Tld>}
  PKDefBody{name: List<&2, U32>, params: List<&2, A.Bind>, ntmpl: U32, has_ret: Bool, ret: A.Term, is_unsafe: Bool, tlds: List<&2, A.Tld>}
  PKTypeParams{name: List<&2, U32>, tlds: List<&2, A.Tld>}
  PKTypeKind{name: List<&2, U32>, params: List<&2, A.Bind>, tlds: List<&2, A.Tld>}
  PKCtrFields{cname: List<&2, U32>, tname: List<&2, U32>, params: List<&2, A.Bind>, kind: A.Term, ctrs: List<&2, A.CtrDecl>, tlds: List<&2, A.Tld>}
  PKLawClauseTy{is_all: Bool, is_tmpl: Bool, q: A.Quan, cname: List<&2, U32>, lname: List<&2, U32>, clauses: List<&2, A.LawClause>, ntmpl: U32, tlds: List<&2, A.Tld>}
  PKLawClauseWh{is_all: Bool, is_tmpl: Bool, q: A.Quan, cname: List<&2, U32>, ty: A.Term, lname: List<&2, U32>, clauses: List<&2, A.LawClause>, ntmpl: U32, tlds: List<&2, A.Tld>}
  PKLawBody{lname: List<&2, U32>, clauses: List<&2, A.LawClause>, ntmpl: U32, tlds: List<&2, A.Tld>}
  # Telescope & Arg list continuations
  PKTeleTy{close: CloseKind, allow_tmpl: Bool, is_tmpl: Bool, q: A.Quan, name: List<&2, U32>, acc: List<&2, A.Bind>, ntmpl: U32}
  PKArgItem{close: CloseKind, allow_tmpl: Bool, is_tmpl: Bool, acc: List<&2, A.Term>}
  PKColonItem{acc: List<&2, A.Term>}
  # Body / Match / Local continuations
  PKMatchScruts{col: U32}
  PKCasePats{scruts: List<&2, A.Term>, col: U32, ccol: U32, rcol: U32, rows: List<&2, A.CaseRow>}
  PKCaseBody{pats: List<&2, A.Term>, scruts: List<&2, A.Term>, col: U32, ccol: U32, rows: List<&2, A.CaseRow>}
  PKLocalLhsItem{col: U32, beg_col: U32, q: A.Quan, acc: List<&2, A.Term>}
  PKLocalTy{col: U32, beg_col: U32, q: A.Quan, lhs: List<&2, A.Term>, saved_ts: List<&2, L.Tok>, col_key: U32}
  PKLocalRhsItem{col: U32, q: A.Quan, lhs: List<&2, A.Term>, ty: Maybe<&2, A.Term>, need: U32, acc: List<&2, A.Term>}
  PKLocalNext{q: A.Quan, lhs: List<&2, A.Term>, ty: Maybe<&2, A.Term>, rhs: List<&2, A.Term>}
  # Expression continuations
  PKOps{lvl: U32}
  PKKindArg{}
  PKCtrArgs{name: List<&2, U32>}
  PKNatSucc{raw: List<&2, U32>}
  PKAllA{exi: Bool, q: A.Quan, name: List<&2, U32>}
  PKAllB{exi: Bool, q: A.Quan, name: List<&2, U32>, A: A.Term}
  PKPlus{}
  PKMatItem{arms: List<&2, A.MatArm>}
  PKMatRhs{name: List<&2, U32>, arms: List<&2, A.MatArm>}
  PKRwtE0{}
  PKRwtE1{vname: List<&2, U32>}
  PKRwtP{vname: List<&2, U32>, e: A.Term}
  PKRwtF{vname: List<&2, U32>, e: A.Term, P: A.Term}
  PKBraceA{}
  PKBraceB{a: A.Term, is_neq: Bool}
  PKBraceT{a: A.Term, b: Maybe<&2, A.Term>, is_neq: Bool}
  PKParBody{}
  PKParTupRest{a: A.Term}
  PKParAnn{b: A.Body}
  PKBrackFirst{}
  PKArrTy{val: A.Term}
  PKArrN{val: A.Term, ty: A.Term, is_mul: Bool}
  PKListRest{first: A.Term}
  PKCallArgs{f: A.Term, lvl: U32}
  PKIdx{x: A.Term, lvl: U32}
  PKIdxSet{x: A.Term, ix: A.Term, lvl: U32}
  PKLamBody{q: A.Quan, name: List<&2, U32>, lvl: U32}
  PKInfixR{lhs: A.Term, op: A.BinOp, is_lt: Bool, lvl: U32}
  PKAdtRest{name: List<&2, U32>, first: A.Term, lvl: U32}
  PKDoArgs{m: List<&2, U32>}
  PKDoFinish{m: List<&2, U32>, args: List<&2, A.Term>}
  PKDoRet{acc: List<&2, A.DoStmt>}
  PKDoHead{m: List<&2, U32>, args: List<&2, A.Term>, col: U32, acc: List<&2, A.DoStmt>}
  PKDoTy{m: List<&2, U32>, args: List<&2, A.Term>, col: U32, acc: List<&2, A.DoStmt>, q: A.Quan, name: List<&2, U32>}
  PKDoVal{m: List<&2, U32>, args: List<&2, A.Term>, col: U32, acc: List<&2, A.DoStmt>, kind: U32, q: A.Quan, name: List<&2, U32>, ty: A.Term}

type PMach is Data:
  PMRun{ts: List<&2, L.Tok>, st: PState, ks: List<&2, PK>}
  PMAnnAdd{ts: List<&2, L.Tok>, st: PState, ks: List<&2, PK>, key: U32}
  PMAnnClr{ts: List<&2, L.Tok>, st: PState, ks: List<&2, PK>}
  PMDone{tlds: List<&2, A.Tld>}
  PMErr{msg: String}

def pos_key(l: U32, c: U32) -> U32:
  U32.or(U32.shln(l, 12n), c)

def u32_has_go(xs: List<&2, U32>, found: Bool, +k: U32) -> Bool:
  match xs:
    case Nil{}:
      found
    case Con{x, rest}:
      match found:
        case True{}:
          True{}
        case False{}:
          u32_has_go(rest, U32.is_eq(x, k), k)

def u32_has(xs: List<&2, U32>, k: U32) -> Bool:
  u32_has_go(xs, False{}, k)

type ParseBookRes is Data:
  PBOk{book: A.SurfBook}
  PBErr{msg: String}

# ---- Small Pure Token Helpers ----

def skip_opt_comma(ts: List<&2, L.Tok>) -> List<&2, L.Tok>:
  match ts:
    case Con{L.Tok{L.TKComma{}, _, _, _, _}, rest}:
      rest
    case other:
      other

def skip_opt_semi(ts: List<&2, L.Tok>) -> List<&2, L.Tok>:
  match ts:
    case Con{L.Tok{L.TKSemi{}, _, _, _, _}, rest}:
      rest
    case other:
      other

type BindInfo is Data:
  BindInfo{q: A.Quan, name: List<&2, U32>}

def term_bind_info(t: A.Term) -> Maybe<&2, BindInfo>:
  match t:
    case A.TVar{nm}:
      Some{BindInfo{A.QLone{}, nm}}
    case A.TPlus{A.TVar{nm}}:
      Some{BindInfo{A.QMany{}, nm}}
    case A.TGrp{A.BReply{inner}}:
      term_bind_info(inner)
    case A.TOpAnn{A.BReply{inner}, _}:
      term_bind_info(inner)
    case _:
      None{}

def term_head_name(t: A.Term) -> Maybe<&2, List<&2, U32>>:
  match t:
    case A.TVar{nm}:
      Some{nm}
    case _:
      None{}

type ForeignOut is Data:
  ForeignOk{paths: List<&2, List<&2, U32>>, rest: List<&2, L.Tok>}
  ForeignErr{msg: String}

def read_foreign_go(ts: List<&2, L.Tok>, acc: List<&2, List<&2, U32>>) -> ForeignOut:
  match ts:
    case Con{L.Tok{L.TKImport{}, _, _, _, _}, Con{L.Tok{L.TKStr{p}, _, _, _, _}, rest}}:
      read_foreign_go(rest, Con{p, acc})
    case Con{L.Tok{L.TKImport{}, _, _, _, _}, _}:
      ForeignErr{"parse error: expected string path after foreign import"}
    case rest:
      ForeignOk{rev_paths(acc, Nil{}), rest}

# ---- Step: Book / Def / Type / Law ----

def step_book_at(is_un: Bool, rest: List<&2, L.Tok>, tlds: List<&2, A.Tld>) -> PMach:
  match is_un:
    case True{}:
      match rest:
        case Con{L.Tok{L.TKDef{}, _, _, _, _}, r2}:
          PMRun{r2, PSDef{True{}, tlds}, Nil{}}
        case _:
          PMErr{"parse error: expected 'def' after '@unsafe'"}
    case False{}:
      PMErr{"parse error: expected 'unsafe' after '@'"}

def step_book(ts: List<&2, L.Tok>, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Nil{}:
      PMDone{rev_tlds(tlds, Nil{})}
    case Con{L.Tok{k, _, _, _, _}, rest}:
      match k:
        case L.TKEof{}:
          PMDone{rev_tlds(tlds, Nil{})}
        case L.TKAt{}:
          match rest:
            case Con{L.Tok{L.TKIdent{w}, _, _, _, _}, r2}:
              step_book_at(is_unsafe_bytes(w), r2, tlds)
            case _:
              PMErr{"parse error: expected 'unsafe' after '@'"}
        case L.TKDef{}:
          PMRun{rest, PSDef{False{}, tlds}, Nil{}}
        case L.TKType{}:
          PMRun{rest, PSType{tlds}, Nil{}}
        case L.TKLaw{}:
          PMRun{rest, PSLaw{tlds}, Nil{}}
        case _:
          PMErr{"parse error: expected 'def', 'type' or 'law'"}

def step_def(ts: List<&2, L.Tok>, is_un: Bool, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKIdent{nm}, _, _, _, _}, rest}:
      match rest:
        case Con{L.Tok{L.TKQuest{}, _, _, _, _}, Con{L.Tok{L.TKLPar{}, _, _, _, _}, r2}}:
          PMRun{r2, PSTele{CKPar{}, True{}, Nil{}, 0}, Con{PKDefTele{nm, True{}, tlds}, Nil{}}}
        case Con{L.Tok{L.TKLPar{}, _, _, _, _}, r2}:
          PMRun{r2, PSTele{CKPar{}, True{}, Nil{}, 0}, Con{PKDefTele{nm, is_un, tlds}, Nil{}}}
        case _:
          PMErr{"parse error: expected '(' after def name"}
    case _:
      PMErr{"parse error: expected def name"}

def step_type(ts: List<&2, L.Tok>, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKIdent{nm}, _, _, _, _}, rest}:
      match rest:
        case Con{L.Tok{L.TKLt{}, _, _, _, _}, r2}:
          PMRun{r2, PSTele{CKGt{}, False{}, Nil{}, 0}, Con{PKTypeParams{nm, tlds}, Nil{}}}
        case Con{L.Tok{L.TKBind{}, l, c, _, _}, r2}:
          # Split glued `type Foo<-x: T>` into `<` followed by `-`
          PMRun{Con{L.Tok{L.TKMinus{}, l, U32.add(c, 1), False{}, True{}}, r2}, PSTele{CKGt{}, False{}, Nil{}, 0}, Con{PKTypeParams{nm, tlds}, Nil{}}}
        case Con{L.Tok{L.TKCons{}, _, _, _, _}, r2}:
          # Empty type params `type Foo<> is ...`
          PMRun{r2, PSRet{PVTele{Nil{}, 0}}, Con{PKTypeParams{nm, tlds}, Nil{}}}
        case Con{L.Tok{L.TKIs{}, _, _, _, _}, r2}:
          PMRun{r2, PSTerm{0}, Con{PKTypeKind{nm, Nil{}, tlds}, Nil{}}}
        case _:
          PMErr{"parse error: expected '<' or 'is' in type"}
    case _:
      PMErr{"parse error: expected type name"}

def step_type_ctrs(ts: List<&2, L.Tok>, nm: List<&2, U32>, ps: List<&2, A.Bind>, kind: A.Term, ctrs: List<&2, A.CtrDecl>, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKIdent{cnm}, _, _, _, _}, Con{L.Tok{L.TKLBrace{}, _, _, _, _}, r2}}:
      PMRun{r2, PSTele{CKBrace{}, False{}, Nil{}, 0}, Con{PKCtrFields{cnm, nm, ps, kind, ctrs, tlds}, Nil{}}}
    case rest:
      PMRun{rest, PSBook{Con{A.TType{nm, ps, kind, rev_ctrs(ctrs, Nil{})}, tlds}}, Nil{}}

def step_law(ts: List<&2, L.Tok>, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKIdent{nm}, _, _, _, _}, Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}}:
      PMRun{r2, PSLawClauses{nm, Nil{}, 0, tlds}, Nil{}}
    case _:
      PMErr{"parse error: expected 'law Name:'"}

def step_law_clause_rest(ts: List<&2, L.Tok>, is_all: Bool, is_tmpl: Bool, q: A.Quan, lname: List<&2, U32>, cls: List<&2, A.LawClause>, ntmpl: U32, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKIdent{cnm}, _, _, _, _}, Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}}:
      PMRun{r2, PSTerm{0}, Con{PKLawClauseTy{is_all, is_tmpl, q, cnm, lname, cls, ntmpl, tlds}, Nil{}}}
    case _:
      PMErr{"parse error: expected 'name : Type' in law clause"}

def step_law_for(ts: List<&2, L.Tok>, lname: List<&2, U32>, cls: List<&2, A.LawClause>, ntmpl: U32, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKTilde{}, _, _, _, _}, r2}:
      step_law_clause_rest(r2, True{}, True{}, A.QNone{}, lname, cls, U32.add(ntmpl, 1), tlds)
    case Con{L.Tok{L.TKMinus{}, _, _, _, _}, r2}:
      step_law_clause_rest(r2, True{}, False{}, A.QNone{}, lname, cls, ntmpl, tlds)
    case Con{L.Tok{L.TKPlus{}, _, _, _, _}, r2}:
      step_law_clause_rest(r2, True{}, False{}, A.QMany{}, lname, cls, ntmpl, tlds)
    case other:
      step_law_clause_rest(other, True{}, False{}, A.QLone{}, lname, cls, ntmpl, tlds)

def step_law_clauses(ts: List<&2, L.Tok>, lname: List<&2, U32>, cls: List<&2, A.LawClause>, ntmpl: U32, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKFor{}, _, _, _, _}, r2}:
      step_law_for(r2, lname, cls, ntmpl, tlds)
    case Con{L.Tok{L.TKExs{}, _, _, _, _}, r2}:
      step_law_clause_rest(r2, False{}, False{}, A.QLone{}, lname, cls, ntmpl, tlds)
    case other:
      +o2 : List<&2, L.Tok> = other
      bcol = tok_col(o2)
      PMRun{o2, PSBody{U32.sub(bcol, 1)}, Con{PKLawBody{lname, rev_clauses(cls, Nil{}), ntmpl, tlds}, Nil{}}}

# ---- Step: Telescopes, Args, Colon-Terms ----

def step_tele_name(ts: List<&2, L.Tok>, ck: CloseKind, allow_tmpl: Bool, is_tmpl: Bool, q: A.Quan, acc: List<&2, A.Bind>, ntmpl: U32, ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKIdent{nm}, _, _, _, _}, rest}:
      match rest:
        case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
          PMRun{r2, PSTerm{0}, Con{PKTeleTy{ck, allow_tmpl, is_tmpl, q, nm, acc, ntmpl}, ks}}
        case other:
          b : A.Bind = A.Bind{is_tmpl, A.QNone{}, nm, False{}, A.TQnt{}}
          PMRun{skip_opt_comma(other), PSTele{ck, allow_tmpl, Con{b, acc}, ntmpl}, ks}
    case _:
      PMErr{"parse error: expected binder name in telescope"}

def step_tele_q(ts: List<&2, L.Tok>, ck: CloseKind, allow_tmpl: Bool, acc: List<&2, A.Bind>, ntmpl: U32, ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKTilde{}, _, _, _, _}, r2}:
      match allow_tmpl:
        case True{}:
          step_tele_name(r2, ck, allow_tmpl, True{}, A.QNone{}, acc, U32.add(ntmpl, 1), ks)
        case False{}:
          PMErr{"parse error: '~' not allowed here"}
    case Con{L.Tok{L.TKMinus{}, _, _, _, _}, r2}:
      step_tele_name(r2, ck, allow_tmpl, False{}, A.QNone{}, acc, ntmpl, ks)
    case Con{L.Tok{L.TKPlus{}, _, _, _, _}, r2}:
      step_tele_name(r2, ck, allow_tmpl, False{}, A.QMany{}, acc, ntmpl, ks)
    case other:
      step_tele_name(other, ck, allow_tmpl, False{}, A.QLone{}, acc, ntmpl, ks)

def split_close_gt(k: L.TokKind, l: U32, c: U32, rest: List<&2, L.Tok>) -> Maybe<&2, List<&2, L.Tok>>:
  match k:
    case L.TKGt{}:
      Some{rest}
    case L.TKShr{}:
      Some{Con{L.Tok{L.TKGt{}, l, U32.add(c, 1), False{}, True{}}, rest}}
    case L.TKGe{}:
      Some{Con{L.Tok{L.TKEq{}, l, U32.add(c, 1), False{}, True{}}, rest}}
    case _:
      None{}

def split_close(ck: CloseKind, k: L.TokKind, l: U32, c: U32, rest: List<&2, L.Tok>) -> Maybe<&2, List<&2, L.Tok>>:
  match ck:
    case CKPar{}:
      match k:
        case L.TKRPar{}:
          Some{rest}
        case _:
          None{}
    case CKGt{}:
      split_close_gt(k, l, c, rest)
    case CKBrace{}:
      match k:
        case L.TKRBrace{}:
          Some{rest}
        case _:
          None{}
    case CKBrack{}:
      match k:
        case L.TKRBrack{}:
          Some{rest}
        case _:
          None{}

def step_tele_close_m(m: Maybe<&2, List<&2, L.Tok>>, orig: List<&2, L.Tok>, ck: CloseKind, allow_tmpl: Bool, acc: List<&2, A.Bind>, ntmpl: U32, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{rest}:
      PMRun{rest, PSRet{PVTele{rev_binds(acc, Nil{}), ntmpl}}, ks}
    case None{}:
      step_tele_q(orig, ck, allow_tmpl, acc, ntmpl, ks)

def step_tele(ts: List<&2, L.Tok>, +ck: CloseKind, allow_tmpl: Bool, acc: List<&2, A.Bind>, ntmpl: U32, ks: List<&2, PK>) -> PMach:
  match ts:
    case Nil{}:
      PMErr{"parse error: unexpected EOF in telescope"}
    case Con{L.Tok{+k, +l, +c, anl, gl}, +rest}:
      step_tele_close_m(split_close(ck, k, l, c, rest), Con{L.Tok{k, l, c, anl, gl}, rest}, ck, allow_tmpl, acc, ntmpl, ks)

def step_args_item(ts: List<&2, L.Tok>, ck: CloseKind, allow_tmpl: Bool, acc: List<&2, A.Term>, ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKTilde{}, _, _, _, _}, r2}:
      match allow_tmpl:
        case True{}:
          PMRun{r2, PSTerm{0}, Con{PKArgItem{ck, allow_tmpl, True{}, acc}, ks}}
        case False{}:
          PMErr{"parse error: unexpected '~' in args"}
    case other:
      PMRun{other, PSTerm{0}, Con{PKArgItem{ck, allow_tmpl, False{}, acc}, ks}}

def step_args_close_m(m: Maybe<&2, List<&2, L.Tok>>, orig: List<&2, L.Tok>, ck: CloseKind, allow_tmpl: Bool, acc: List<&2, A.Term>, ks: List<&2, PK>) -> PMach:
  match m:
    case Some{rest}:
      PMRun{rest, PSRet{PVTerms{rev_terms(acc, Nil{})}}, ks}
    case None{}:
      step_args_item(orig, ck, allow_tmpl, acc, ks)

def step_args(ts: List<&2, L.Tok>, +ck: CloseKind, allow_tmpl: Bool, acc: List<&2, A.Term>, ks: List<&2, PK>) -> PMach:
  match ts:
    case Nil{}:
      PMErr{"parse error: unexpected EOF in argument list"}
    case Con{L.Tok{+k, +l, +c, anl, gl}, +rest}:
      step_args_close_m(split_close(ck, k, l, c, rest), Con{L.Tok{k, l, c, anl, gl}, rest}, ck, allow_tmpl, acc, ks)

# ---- Step: Body / Match / Local ----

def step_body(ts: List<&2, L.Tok>, col: U32, ks: List<&2, PK>) -> PMach:
  match ts:
    case Nil{}:
      PMErr{"parse error: unexpected EOF in body"}
    case Con{L.Tok{L.TKMatch{}, _, _, _, _}, r2}:
      PMRun{r2, PSColonTerms{Nil{}}, Con{PKMatchScruts{col}, ks}}
    case Con{L.Tok{L.TKMinus{}, _, bcol, _, _}, Con{L.Tok{L.TKIdent{nm}, _, _, _, _}, r2}}:
      PMRun{r2, PSLocalLhs{col, bcol, A.QNone{}, Con{A.TVar{nm}, Nil{}}}, ks}
    case Con{L.Tok{k, l, +bcol, anl, gl}, rest}:
      PMRun{Con{L.Tok{k, l, bcol, anl, gl}, rest}, PSTerm{0}, Con{PKLocalLhsItem{col, bcol, A.QLone{}, Nil{}}, ks}}

def step_match_case_if(ok: Bool, r2: List<&2, L.Tok>, rcol: U32, orig: List<&2, L.Tok>, scruts: List<&2, A.Term>, col: U32, ccol: U32, rows: List<&2, A.CaseRow>, ks: List<&2, PK>) -> PMach:
  match ok:
    case True{}:
      PMRun{r2, PSColonTerms{Nil{}}, Con{PKCasePats{scruts, col, ccol, rcol, rows}, ks}}
    case False{}:
      PMRun{orig, PSRet{PVBody{A.BMatch{scruts, rev_rows(rows, Nil{})}}}, ks}

def step_match_cases(ts: List<&2, L.Tok>, scruts: List<&2, A.Term>, +col: U32, +ccol: U32, rows: List<&2, A.CaseRow>, ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKCase{}, l, +rcol, anl, gl}, +r2}:
      ok = Bool.and(U32.is_gt(ccol, col), U32.is_ge(rcol, ccol))
      step_match_case_if(ok, r2, rcol, Con{L.Tok{L.TKCase{}, l, rcol, anl, gl}, r2}, scruts, col, ccol, rows, ks)
    case other:
      PMRun{other, PSRet{PVBody{A.BMatch{scruts, rev_rows(rows, Nil{})}}}, ks}

def step_local_after_eq(ts: List<&2, L.Tok>, col: U32, q: A.Quan, +lhs: List<&2, A.Term>, ty: Maybe<&2, A.Term>, ks: List<&2, PK>) -> PMach:
  PMRun{ts, PSLocalRhs{col, q, lhs, ty, list_len_terms(lhs), Nil{}}, ks}

def step_local_check_write(is_wr: Bool, ts: List<&2, L.Tok>, col: U32, lhs_item: A.Term, ks: List<&2, PK>) -> PMach:
  match is_wr:
    case True{}:
      match lhs_item:
        case A.TIdxSet{+v, i, val}:
          PMRun{skip_opt_semi(ts), PSBody{col}, Con{PKLocalNext{A.QLone{}, Con{v, Nil{}}, None{}, Con{A.TIdxSet{v, i, val}, Nil{}}}, ks}}
        case other:
          PMRun{ts, PSRet{PVBody{A.BReply{other}}}, ks}
    case False{}:
      PMRun{ts, PSRet{PVBody{A.BReply{lhs_item}}}, ks}

def step_local_try_colon(skip: Bool, x0: A.Term, q: A.Quan, col: U32, beg_col: U32, key: U32, r2: List<&2, L.Tok>, saved: List<&2, L.Tok>, ks: List<&2, PK>) -> PMach:
  match skip:
    case True{}:
      match q:
        case A.QLone{}:
          PMRun{saved, PSRet{PVBody{A.BReply{x0}}}, ks}
        case _:
          PMErr{"parse error: expected '=' after erased let binder"}
    case False{}:
      PMRun{r2, PSTerm{0}, Con{PKLocalTy{col, beg_col, q, Con{x0, Nil{}}, saved, key}, ks}}

def step_local_finish_lhs(lhs: List<&2, A.Term>, ts: List<&2, L.Tok>, +q: A.Quan, col: U32, +beg_col: U32, ks: List<&2, PK>, ann_bad: List<&2, U32>) -> PMach:
  match lhs:
    case Con{+x0, Nil{}}:
      match ts:
        case Con{L.Tok{L.TKColon{}, +l, +c, anl, gl}, +r2}:
          +key = pos_key(l, c)
          step_local_try_colon(u32_has(ann_bad, key), x0, q, col, beg_col, key, r2, Con{L.Tok{L.TKColon{}, l, c, anl, gl}, r2}, ks)
        case Con{L.Tok{L.TKEq{}, _, _, _, _}, r2}:
          step_local_after_eq(r2, col, q, Con{x0, Nil{}}, None{}, ks)
        case other:
          match q:
            case A.QLone{}:
              +o2 : List<&2, L.Tok> = other
              step_local_check_write(Bool.and(is_idx_set_var(x0), parse_more_toks(o2, beg_col)), o2, col, x0, ks)
            case _:
              PMErr{"parse error: expected '=' after erased let binder"}
    case multi:
      match ts:
        case Con{L.Tok{L.TKEq{}, _, _, _, _}, r2}:
          step_local_after_eq(r2, col, q, multi, None{}, ks)
        case _:
          PMErr{"parse error: expected '=' in parallel let"}

def step_local_lhs_if(more: Bool, ts: List<&2, L.Tok>, col: U32, beg_col: U32, q: A.Quan, acc: List<&2, A.Term>, ks: List<&2, PK>, ann_bad: List<&2, U32>) -> PMach:
  match more:
    case True{}:
      PMRun{ts, PSTerm{0}, Con{PKLocalLhsItem{col, beg_col, q, acc}, ks}}
    case False{}:
      step_local_finish_lhs(rev_terms(acc, Nil{}), ts, q, col, beg_col, ks, ann_bad)

def step_local_lhs(+ts: List<&2, L.Tok>, col: U32, beg_col: U32, +q: A.Quan, acc: List<&2, A.Term>, ks: List<&2, PK>, ann_bad: List<&2, U32>) -> PMach:
  step_local_lhs_if(can_start_par_lhs(ts, q), ts, col, beg_col, q, acc, ks, ann_bad)

def step_local_rhs_if(done: Bool, ts: List<&2, L.Tok>, col: U32, q: A.Quan, lhs: List<&2, A.Term>, ty: Maybe<&2, A.Term>, need: U32, acc: List<&2, A.Term>, ks: List<&2, PK>) -> PMach:
  match done:
    case True{}:
      PMRun{skip_opt_semi(ts), PSBody{col}, Con{PKLocalNext{q, lhs, ty, rev_terms(acc, Nil{})}, ks}}
    case False{}:
      PMRun{ts, PSTerm{0}, Con{PKLocalRhsItem{col, q, lhs, ty, need, acc}, ks}}

def step_local_rhs(ts: List<&2, L.Tok>, col: U32, q: A.Quan, lhs: List<&2, A.Term>, ty: Maybe<&2, A.Term>, +need: U32, acc: List<&2, A.Term>, ks: List<&2, PK>) -> PMach:
  step_local_rhs_if(U32.is_eq(need, 0), ts, col, q, lhs, ty, need, acc, ks)

# ---- Step: Do Statements ----

def step_do_stmts(ts: List<&2, L.Tok>, m: List<&2, U32>, args: List<&2, A.Term>, col: U32, acc: List<&2, A.DoStmt>, ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKReturn{}, _, _, _, _}, r2}:
      PMRun{r2, PSTerm{0}, Con{PKDoRet{acc}, ks}}
    case other:
      PMRun{other, PSTerm{0}, Con{PKDoHead{m, args, col, acc}, ks}}

# ---- Step: Base Term & Postfix/Infix Ops ----

def step_all_name(ts: List<&2, L.Tok>, exi: Bool, q: A.Quan, ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKIdent{nm}, _, _, _, _}, Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}}:
      PMRun{r2, PSTerm{1}, Con{PKAllA{exi, q, nm}, ks}}
    case _:
      PMErr{"parse error: expected 'name : Type' in binder"}

def step_all_q(ts: List<&2, L.Tok>, ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKMinus{}, _, _, _, _}, r2}:
      step_all_name(r2, False{}, A.QNone{}, ks)
    case Con{L.Tok{L.TKPlus{}, _, _, _, _}, r2}:
      step_all_name(r2, False{}, A.QMany{}, ks)
    case other:
      step_all_name(other, False{}, A.QLone{}, ks)

def step_term_go(ts: List<&2, L.Tok>, ks2: List<&2, PK>) -> PMach:
  match ts:
    case Nil{}:
      PMErr{"parse error: expected a term (got EOF)"}
    case Con{L.Tok{k, _, _, _, _}, rest}:
      match k:
        case L.TKTypeKw{}:
          PMRun{rest, PSRet{PVTerm{A.TTyp{A.TQua{A.QLone{}}}}}, ks2}
        case L.TKDataKw{}:
          PMRun{rest, PSRet{PVTerm{A.TTyp{A.TQua{A.QMany{}}}}}, ks2}
        case L.TKQuantKw{}:
          PMRun{rest, PSRet{PVTerm{A.TQnt{}}}, ks2}
        case L.TKKindKw{}:
          match rest:
            case Con{L.Tok{L.TKLPar{}, _, _, _, _}, r2}:
              PMRun{r2, PSTerm{0}, Con{PKKindArg{}, ks2}}
            case _:
              PMErr{"parse error: expected '(' after Kind"}
        case L.TKDo{}:
          match rest:
            case Con{L.Tok{L.TKIdent{m}, _, _, _, _}, Con{L.Tok{L.TKLt{}, _, _, _, _}, r2}}:
              PMRun{r2, PSArgs{CKGt{}, False{}, Nil{}}, Con{PKDoArgs{m}, ks2}}
            case Con{L.Tok{L.TKIdent{m}, _, _, _, _}, Con{L.Tok{L.TKCons{}, _, _, _, _}, r2}}:
              # Empty `do M<>:` where `<>` was lexed as TKCons
              PMRun{r2, PSRet{PVTerms{Nil{}}}, Con{PKDoArgs{m}, ks2}}
            case _:
              PMErr{"parse error: expected 'do M<...>:'"}
        case L.TKIdent{nm}:
          match rest:
            case Con{L.Tok{L.TKLBrace{}, _, _, _, True{}}, r2}:
              PMRun{r2, PSArgs{CKBrace{}, False{}, Nil{}}, Con{PKCtrArgs{nm}, ks2}}
            case other:
              PMRun{other, PSRet{PVTerm{A.TVar{nm}}}, ks2}
        case L.TKU32{raw}:
          PMRun{rest, PSRet{PVTerm{A.TNum{A.NKU32{}, raw}}}, ks2}
        case L.TKF32{raw}:
          PMRun{rest, PSRet{PVTerm{A.TNum{A.NKF32{}, raw}}}, ks2}
        case L.TKNat{raw}:
          match rest:
            case Con{L.Tok{L.TKPlus{}, _, _, _, True{}}, r2}:
              PMRun{r2, PSTerm{0}, Con{PKNatSucc{raw}, ks2}}
            case Con{L.Tok{L.TKPlusPlus{}, l, c, _, True{}}, r2}:
              PMRun{Con{L.Tok{L.TKPlus{}, l, U32.add(c, 1), False{}, True{}}, r2}, PSTerm{0}, Con{PKNatSucc{raw}, ks2}}
            case other:
              PMRun{other, PSRet{PVTerm{A.TNum{A.NKNat{}, raw}}}, ks2}
        case L.TKChr{v}:
          PMRun{rest, PSRet{PVTerm{A.TChr{v}}}, ks2}
        case L.TKStr{cs}:
          PMRun{rest, PSRet{PVTerm{A.TStr{cs}}}, ks2}
        case L.TKQua0{}:
          PMRun{rest, PSRet{PVTerm{A.TQua{A.QNone{}}}}, ks2}
        case L.TKQua1{}:
          PMRun{rest, PSRet{PVTerm{A.TQua{A.QLone{}}}}, ks2}
        case L.TKQua2{}:
          PMRun{rest, PSRet{PVTerm{A.TQua{A.QMany{}}}}, ks2}
        case L.TKAt{}:
          step_all_q(rest, ks2)
        case L.TKAmp{}:
          step_all_name(rest, True{}, A.QLone{}, ks2)
        case L.TKPlus{}:
          PMRun{rest, PSTerm{12}, Con{PKPlus{}, ks2}}
        case L.TKBackslash{}:
          match rest:
            case Con{L.Tok{L.TKLBrace{}, _, _, _, _}, r2}:
              PMRun{r2, PSMatArms{Nil{}}, ks2}
            case _:
              PMErr{"parse error: expected '{' after '\\'"}
        case L.TKPercent{}:
          PMRun{rest, PSTerm{0}, Con{PKRwtE0{}, ks2}}
        case L.TKLBrace{}:
          match rest:
            case Con{L.Tok{L.TKEqEq{}, _, _, _, _}, Con{L.Tok{L.TKRBrace{}, _, _, _, _}, r2}}:
              PMRun{r2, PSRet{PVTerm{A.TRfl{}}}, ks2}
            case other:
              PMRun{other, PSTerm{0}, Con{PKBraceA{}, ks2}}
        case L.TKLPar{}:
          PMRun{rest, PSParTup{}, ks2}
        case L.TKLBrack{}:
          match rest:
            case Con{L.Tok{L.TKRBrack{}, _, _, _, _}, r2}:
              PMRun{r2, PSRet{PVTerm{A.TList{Nil{}}}}, ks2}
            case other:
              PMRun{other, PSTerm{0}, Con{PKBrackFirst{}, ks2}}
        case L.TKQuest{}:
          match rest:
            case Con{L.Tok{L.TKIdent{nm}, _, _, _, _}, r2}:
              PMRun{r2, PSRet{PVTerm{A.THol{nm}}}, ks2}
            case _:
              PMErr{"parse error: expected hole name after '?'"}
        case _:
          PMErr{"parse error: expected a term"}

def step_term(ts: List<&2, L.Tok>, lvl: U32, ks: List<&2, PK>) -> PMach:
  step_term_go(ts, Con{PKOps{lvl}, ks})

def step_mat_arms(ts: List<&2, L.Tok>, arms: List<&2, A.MatArm>, ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKRBrace{}, _, _, _, _}, r2}:
      match arms:
        case Nil{}:
          PMRun{r2, PSRet{PVTerm{A.TEfq{}}}, ks}
        case non_empty:
          PMRun{r2, PSRet{PVTerm{A.TMat{rev_arms(non_empty, Nil{}), A.TEfq{}}}}, ks}
    case other:
      PMRun{other, PSTerm{0}, Con{PKMatItem{arms}, ks}}

def step_ops_infix_ok(allow: Bool, r2: List<&2, L.Tok>, orig: List<&2, L.Tok>, tm: A.Term, op: A.BinOp, +prc: U32, right: Bool, is_lt: Bool, lvl: U32, ks: List<&2, PK>) -> PMach:
  match allow:
    case True{}:
      next_lvl = L.pick_u32(right, prc, U32.add(prc, 1))
      PMRun{r2, PSTerm{next_lvl}, Con{PKInfixR{tm, op, is_lt, lvl}, ks}}
    case False{}:
      PMRun{orig, PSRet{PVTerm{tm}}, ks}

def step_ops_infix_opt(m: Maybe<&2, OpInfo>, +gl: Bool, r2: List<&2, L.Tok>, orig: List<&2, L.Tok>, tm: A.Term, +lvl: U32, ks: List<&2, PK>) -> PMach:
  match m:
    case None{}:
      PMRun{orig, PSRet{PVTerm{tm}}, ks}
    case Some{OpInfo{op, +prc, right, +is_lt, is_gt_head, is_pm, is_pct}}:
      +r3 = r2
      bad_prc = Bool.and(U32.is_lt(prc, lvl), Bool.not(Bool.and(is_lt, gl)))
      bad_pm = Bool.and(is_pm, next_is_glued_ident_or_gt(r3))
      bad_gt = Bool.and(is_gt_head, gl)
      bad_pct = Bool.and(is_pct, next_is_glued(r3))
      bad = Bool.or(bad_prc, Bool.or(bad_pm, Bool.or(bad_gt, bad_pct)))
      step_ops_infix_ok(Bool.not(bad), r3, orig, tm, op, prc, right, is_lt, lvl, ks)

def step_ops_lam(bi: Maybe<&2, BindInfo>, r2: List<&2, L.Tok>, lvl: U32, ks: List<&2, PK>) -> PMach:
  match bi:
    case None{}:
      PMErr{"parse error: expected lambda binder before '=>'"}
    case Some{BindInfo{q, nm}}:
      +r3 = r2
      bcol = tok_col(r3)
      PMRun{r3, PSBody{U32.sub(bcol, 1)}, Con{PKLamBody{q, nm, lvl}, ks}}

def step_ops_bang_if(is_lp: Bool, l: U32, c: U32, anl: Bool, gl: Bool, rest: List<&2, L.Tok>, tm: A.Term, lvl: U32, ks: List<&2, PK>) -> PMach:
  match is_lp:
    case True{}:
      PMRun{rest, PSOps{A.TOffload{tm}, lvl}, ks}
    case False{}:
      PMRun{Con{L.Tok{L.TKBang{}, l, c, anl, gl}, rest}, PSRet{PVTerm{tm}}, ks}

def step_ops_arrow_if(is_z: Bool, l: U32, c: U32, anl: Bool, gl: Bool, rest: List<&2, L.Tok>, tm: A.Term, lvl: U32, ks: List<&2, PK>) -> PMach:
  match is_z:
    case True{}:
      step_ops_lam(term_bind_info(tm), rest, lvl, ks)
    case False{}:
      PMRun{Con{L.Tok{L.TKFatArrow{}, l, c, anl, gl}, rest}, PSRet{PVTerm{tm}}, ks}

def step_ops_after_nl_no(k: L.TokKind, l: U32, c: U32, +gl: Bool, rest: List<&2, L.Tok>, tm: A.Term, +lvl: U32, ks: List<&2, PK>) -> PMach:
  match k:
    case L.TKLPar{}:
      PMRun{rest, PSArgs{CKPar{}, True{}, Nil{}}, Con{PKCallArgs{tm, lvl}, ks}}
    case L.TKBang{}:
      +r2 = rest
      step_ops_bang_if(next_is_lp_glued(r2), l, c, False{}, gl, r2, tm, lvl, ks)
    case L.TKLBrack{}:
      PMRun{rest, PSTerm{0}, Con{PKIdx{tm, lvl}, ks}}
    case L.TKFatArrow{}:
      step_ops_arrow_if(U32.is_eq(lvl, 0), l, c, False{}, gl, rest, tm, lvl, ks)
    case other:
      +k2 : L.TokKind = other
      +r2 = rest
      step_ops_infix_opt(tok_infix(k2), gl, r2, Con{L.Tok{k2, l, c, False{}, gl}, r2}, tm, lvl, ks)

def step_ops_after_nl_yes(k: L.TokKind, l: U32, c: U32, +gl: Bool, rest: List<&2, L.Tok>, tm: A.Term, +lvl: U32, ks: List<&2, PK>) -> PMach:
  match k:
    case L.TKLPar{}:
      PMRun{Con{L.Tok{L.TKLPar{}, l, c, True{}, gl}, rest}, PSRet{PVTerm{tm}}, ks}
    case L.TKLBrack{}:
      PMRun{Con{L.Tok{L.TKLBrack{}, l, c, True{}, gl}, rest}, PSRet{PVTerm{tm}}, ks}
    case L.TKBang{}:
      +r2 = rest
      step_ops_bang_if(next_is_lp_glued(r2), l, c, True{}, gl, r2, tm, lvl, ks)
    case L.TKFatArrow{}:
      step_ops_arrow_if(U32.is_eq(lvl, 0), l, c, True{}, gl, rest, tm, lvl, ks)
    case other:
      +k2 : L.TokKind = other
      +r2 = rest
      step_ops_infix_opt(tok_infix(k2), gl, r2, Con{L.Tok{k2, l, c, True{}, gl}, r2}, tm, lvl, ks)

def step_ops(ts: List<&2, L.Tok>, tm: A.Term, lvl: U32, ks: List<&2, PK>) -> PMach:
  match ts:
    case Nil{}:
      PMRun{Nil{}, PSRet{PVTerm{tm}}, ks}
    case Con{L.Tok{k, l, c, anl, gl}, rest}:
      match anl:
        case True{}:
          step_ops_after_nl_yes(k, l, c, gl, rest, tm, lvl, ks)
        case False{}:
          step_ops_after_nl_no(k, l, c, gl, rest, tm, lvl, ks)

# ---- Return Continuation Dispatcher ----

def ret_def_foreign(fo: ForeignOut, nm: List<&2, U32>, ps: List<&2, A.Bind>, nt: U32, has_ret: Bool, ret: A.Term, is_un: Bool, tlds: List<&2, A.Tld>) -> PMach:
  match fo:
    case ForeignErr{msg}:
      PMErr{msg}
    case ForeignOk{paths, rest}:
      d : A.Tld = A.TDef{nm, ps, nt, has_ret, ret, is_un, True{}, None{}, paths}
      PMRun{rest, PSBook{Con{d, tlds}}, Nil{}}

def ret_def_start_body(ts: List<&2, L.Tok>, nm: List<&2, U32>, ps: List<&2, A.Bind>, nt: U32, has_ret: Bool, ret: A.Term, is_un: Bool, tlds: List<&2, A.Tld>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
      match r2:
        case Con{L.Tok{L.TKImport{}, l, c, anl, gl}, r3}:
          ret_def_foreign(read_foreign_go(Con{L.Tok{L.TKImport{}, l, c, anl, gl}, r3}, Nil{}), nm, ps, nt, has_ret, ret, is_un, tlds)
        case body_ts:
          PMRun{body_ts, PSBody{0}, Con{PKDefBody{nm, ps, nt, has_ret, ret, is_un, tlds}, Nil{}}}
    case _:
      PMErr{"parse error: expected ':' after def header"}

def ret_do_head_more(more: Bool, ts: List<&2, L.Tok>, m: List<&2, U32>, args: List<&2, A.Term>, col: U32, acc: List<&2, A.DoStmt>, t: A.Term, rest_ks: List<&2, PK>) -> PMach:
  match more:
    case True{}:
      PMRun{skip_opt_semi(ts), PSDoStmts{m, args, col, Con{A.DoStep{t}, acc}}, rest_ks}
    case False{}:
      PMRun{ts, PSRet{PVDo{rev_dostmts(Con{A.DoFinal{t}, acc}, Nil{})}}, rest_ks}

def ret_do_head_colon(bi: Maybe<&2, BindInfo>, r2: List<&2, L.Tok>, m: List<&2, U32>, args: List<&2, A.Term>, col: U32, acc: List<&2, A.DoStmt>, rest_ks: List<&2, PK>) -> PMach:
  match bi:
    case None{}:
      PMErr{"parse error: expected binder name before ':' in do block"}
    case Some{BindInfo{q, nm}}:
      PMRun{r2, PSTerm{1}, Con{PKDoTy{m, args, col, acc, q, nm}, rest_ks}}

def pick_dostmt(c: Bool, a: A.DoStmt, b: A.DoStmt) -> A.DoStmt:
  match c:
    case True{}:
      a
    case False{}:
      b

def ret_do_val_step(+kind: U32, +q: A.Quan, +nm: List<&2, U32>, +ty: A.Term, +val: A.Term) -> A.DoStmt:
  pick_dostmt(U32.is_eq(kind, 0), A.DoLet{q, nm, ty, val},
  pick_dostmt(U32.is_eq(kind, 1), A.DoBind{q, nm, ty, val},
  A.DoExec{ty, val}))

def ret_mat_item_colon(m: Maybe<&2, List<&2, U32>>, r2: List<&2, L.Tok>, arms: List<&2, A.MatArm>, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case Some{nm}:
      PMRun{r2, PSTerm{0}, Con{PKMatRhs{nm, arms}, rest_ks}}
    case None{}:
      PMErr{"parse error: expected constructor name before ':' in lambda-match"}

def ret_rwt_e0_at(m: Maybe<&2, List<&2, U32>>, r2: List<&2, L.Tok>, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case Some{nm}:
      PMRun{r2, PSTerm{0}, Con{PKRwtE1{nm}, rest_ks}}
    case None{}:
      PMErr{"parse error: expected variable name before '@' in rewrite"}

def ret_infix_adt_name(m: Maybe<&2, List<&2, U32>>, r2: List<&2, L.Tok>, b: A.Term, lvl: U32, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case Some{nm}:
      PMRun{r2, PSArgs{CKGt{}, False{}, Nil{}}, Con{PKAdtRest{nm, b, lvl}, rest_ks}}
    case None{}:
      PMErr{"parse error: expected family name before '<...>'"}

def ret_infix_adt1(m: Maybe<&2, List<&2, U32>>, r2: List<&2, L.Tok>, b: A.Term, lvl: U32, rest_ks: List<&2, PK>) -> PMach:
  match m:
    case Some{nm}:
      PMRun{r2, PSOps{A.TAdt{nm, Con{b, Nil{}}}, lvl}, rest_ks}
    case None{}:
      PMErr{"parse error: expected family name before '<...>'"}

def ret_infix_lt(is_lt: Bool, ts: List<&2, L.Tok>, lhs: A.Term, op: A.BinOp, b: A.Term, lvl: U32, rest_ks: List<&2, PK>) -> PMach:
  match is_lt:
    case False{}:
      PMRun{ts, PSOps{A.TBin{op, lhs, b}, lvl}, rest_ks}
    case True{}:
      match ts:
        case Con{L.Tok{L.TKGt{}, _, _, _, _}, r2}:
          ret_infix_adt1(term_head_name(lhs), r2, b, lvl, rest_ks)
        case Con{L.Tok{L.TKShr{}, l, c, _, _}, r2}:
          ret_infix_adt1(term_head_name(lhs), Con{L.Tok{L.TKGt{}, l, U32.add(c, 1), False{}, True{}}, r2}, b, lvl, rest_ks)
        case Con{L.Tok{L.TKGe{}, l, c, _, _}, r2}:
          ret_infix_adt1(term_head_name(lhs), Con{L.Tok{L.TKEq{}, l, U32.add(c, 1), False{}, True{}}, r2}, b, lvl, rest_ks)
        case Con{L.Tok{L.TKComma{}, _, _, _, _}, r2}:
          ret_infix_adt_name(term_head_name(lhs), r2, b, lvl, rest_ks)
        case other:
          PMRun{other, PSOps{A.TBin{op, lhs, b}, lvl}, rest_ks}

def ret_par_body(b: A.Body, ts: List<&2, L.Tok>, rest_ks: List<&2, PK>) -> PMach:
  match b:
    case A.BReply{a}:
      match ts:
        case Con{L.Tok{L.TKComma{}, _, _, _, _}, r2}:
          PMRun{r2, PSParTup{}, Con{PKParTupRest{a}, rest_ks}}
        case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
          PMRun{r2, PSTerm{0}, Con{PKParAnn{A.BReply{a}}, rest_ks}}
        case Con{L.Tok{L.TKRPar{}, _, _, _, _}, r2}:
          PMRun{r2, PSRet{PVTerm{A.TGrp{A.BReply{a}}}}, rest_ks}
        case _:
          PMErr{"parse error: expected ')', ',' or ':' in parens"}
    case other_b:
      match ts:
        case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
          PMRun{r2, PSTerm{0}, Con{PKParAnn{other_b}, rest_ks}}
        case Con{L.Tok{L.TKRPar{}, _, _, _, _}, r2}:
          PMRun{r2, PSRet{PVTerm{A.TGrp{other_b}}}, rest_ks}
        case _:
          PMErr{"parse error: expected ')' or ':' after parenthesized body"}

def mk_arg_item(is_tmpl: Bool, t: A.Term) -> A.Term:
  match is_tmpl:
    case True{}:
      A.TTmplArg{t}
    case False{}:
      t

def ret_mat_default(ts: List<&2, L.Tok>, arms: List<&2, A.MatArm>, t: A.Term, rest_ks: List<&2, PK>) -> PMach:
  match ts:
    case Con{L.Tok{L.TKRBrace{}, _, _, _, _}, r2}:
      PMRun{r2, PSRet{PVTerm{A.TMat{rev_arms(arms, Nil{}), t}}}, rest_ks}
    case _:
      PMErr{"parse error: expected '}' after lambda-match default"}

def ret_local_ty_rewind(lhs: List<&2, A.Term>, q: A.Quan, saved_ts: List<&2, L.Tok>, col_key: U32, rest: List<&2, PK>) -> PMach:
  match lhs:
    case Con{x0, Nil{}}:
      match q:
        case A.QLone{}:
          PMAnnAdd{saved_ts, PSRet{PVBody{A.BReply{x0}}}, rest, col_key}
        case _:
          PMErr{"parse error: expected '=' after typed erased let"}
    case _:
      PMErr{"parse error: expected '='"}

def ret_all_b(exi: Bool, q: A.Quan, nm: List<&2, U32>, tyA: A.Term, tyB: A.Term, ts: List<&2, L.Tok>, rest: List<&2, PK>) -> PMach:
  match exi:
    case True{}:
      PMRun{ts, PSRet{PVTerm{A.TExi{nm, tyA, tyB}}}, rest}
    case False{}:
      PMRun{ts, PSRet{PVTerm{A.TAll{q, nm, tyA, tyB}}}, rest}

def ret_brace_t(mb: Maybe<&2, A.Term>, a: A.Term, T: A.Term, is_neq: Bool, r2: List<&2, L.Tok>, rest: List<&2, PK>) -> PMach:
  match mb:
    case None{}:
      PMRun{r2, PSRet{PVTerm{A.TAnn{a, T}}}, rest}
    case Some{b}:
      PMRun{r2, PSRet{PVTerm{A.TEql{a, b, T, is_neq}}}, rest}

def step_ret(ks: List<&2, PK>, v: PVal, ts: List<&2, L.Tok>) -> PMach:
  match ks:
    case Nil{}:
      PMErr{"parse error: internal empty continuation"}
    case Con{k, rest}:
      match k:
        case PKDefTele{nm, is_un, tlds}:
          match v:
            case PVTele{ps, nt}:
              match ts:
                case Con{L.Tok{L.TKArrow{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKDefRet{nm, ps, nt, is_un, tlds}, rest}}
                case other:
                  ret_def_start_body(other, nm, ps, nt, False{}, A.TQnt{}, is_un, tlds)
            case _:
              PMErr{"parse error: internal expected tele"}
        case PKDefRet{nm, ps, nt, is_un, tlds}:
          match v:
            case PVTerm{rty}:
              ret_def_start_body(ts, nm, ps, nt, True{}, rty, is_un, tlds)
            case _:
              PMErr{"parse error: internal expected ret term"}
        case PKDefBody{nm, ps, nt, has_ret, rty, is_un, tlds}:
          match v:
            case PVBody{body}:
              d : A.Tld = A.TDef{nm, ps, nt, has_ret, rty, is_un, False{}, Some{body}, Nil{}}
              PMRun{ts, PSBook{Con{d, tlds}}, Nil{}}
            case _:
              PMErr{"parse error: internal expected body"}
        case PKTypeParams{nm, tlds}:
          match v:
            case PVTele{ps, _}:
              match ts:
                case Con{L.Tok{L.TKIs{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKTypeKind{nm, ps, tlds}, rest}}
                case _:
                  PMErr{"parse error: expected 'is' after type params"}
            case _:
              PMErr{"parse error: internal expected type params"}
        case PKTypeKind{nm, ps, tlds}:
          match v:
            case PVTerm{kind}:
              match ts:
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTypeCtrs{nm, ps, kind, Nil{}, tlds}, Nil{}}
                case _:
                  PMErr{"parse error: expected ':' after type kind"}
            case _:
              PMErr{"parse error: internal expected type kind"}
        case PKCtrFields{cnm, tnm, ps, kind, ctrs, tlds}:
          match v:
            case PVTele{fs, _}:
              PMRun{ts, PSTypeCtrs{tnm, ps, kind, Con{A.CtrDecl{cnm, fs}, ctrs}, tlds}, Nil{}}
            case _:
              PMErr{"parse error: internal expected ctr fields"}
        case PKLawClauseTy{is_all, is_tmpl, q, cnm, lnm, cls, nt, tlds}:
          match v:
            case PVTerm{ty}:
              match ts:
                case Con{L.Tok{L.TKWhere{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKLawClauseWh{is_all, is_tmpl, q, cnm, ty, lnm, cls, nt, tlds}, rest}}
                case other:
                  cl : A.LawClause = A.LawClause{is_all, is_tmpl, q, cnm, ty, None{}}
                  PMRun{other, PSLawClauses{lnm, Con{cl, cls}, nt, tlds}, Nil{}}
            case _:
              PMErr{"parse error: internal expected clause ty"}
        case PKLawClauseWh{is_all, is_tmpl, q, cnm, ty, lnm, cls, nt, tlds}:
          match v:
            case PVTerm{wh}:
              cl : A.LawClause = A.LawClause{is_all, is_tmpl, q, cnm, ty, Some{wh}}
              PMRun{ts, PSLawClauses{lnm, Con{cl, cls}, nt, tlds}, Nil{}}
            case _:
              PMErr{"parse error: internal expected where term"}
        case PKLawBody{lnm, cls, nt, tlds}:
          match v:
            case PVBody{body}:
              d : A.Tld = A.TLaw{lnm, cls, nt, body}
              PMRun{ts, PSBook{Con{d, tlds}}, Nil{}}
            case _:
              PMErr{"parse error: internal expected law body"}
        case PKTeleTy{ck, allow_tmpl, is_tmpl, q, nm, acc, nt}:
          match v:
            case PVTerm{ty}:
              b : A.Bind = A.Bind{is_tmpl, q, nm, True{}, ty}
              PMRun{skip_opt_comma(ts), PSTele{ck, allow_tmpl, Con{b, acc}, nt}, rest}
            case _:
              PMErr{"parse error: internal expected binder ty"}
        case PKArgItem{ck, allow_tmpl, is_tmpl, acc}:
          match v:
            case PVTerm{t}:
              PMRun{skip_opt_comma(ts), PSArgs{ck, allow_tmpl, Con{mk_arg_item(is_tmpl, t), acc}}, rest}
            case _:
              PMErr{"parse error: internal expected arg term"}
        case PKColonItem{acc}:
          match v:
            case PVTerm{t}:
              match ts:
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  PMRun{r2, PSRet{PVTerms{rev_terms(Con{t, acc}, Nil{})}}, rest}
                case other:
                  PMRun{skip_opt_comma(other), PSColonTerms{Con{t, acc}}, rest}
            case _:
              PMErr{"parse error: internal expected colon item"}
        case PKMatchScruts{col}:
          match v:
            case PVTerms{scruts}:
              +ts2 = ts
              PMRun{ts2, PSMatchCases{scruts, col, tok_col(ts2), Nil{}}, rest}
            case _:
              PMErr{"parse error: internal expected match scruts"}
        case PKCasePats{scruts, col, ccol, rcol, rows}:
          match v:
            case PVTerms{pats}:
              PMRun{ts, PSBody{rcol}, Con{PKCaseBody{pats, scruts, col, ccol, rows}, rest}}
            case _:
              PMErr{"parse error: internal expected case pats"}
        case PKCaseBody{pats, scruts, col, ccol, rows}:
          match v:
            case PVBody{body}:
              PMRun{ts, PSMatchCases{scruts, col, ccol, Con{A.CaseRow{pats, body}, rows}}, rest}
            case _:
              PMErr{"parse error: internal expected case body"}
        case PKLocalLhsItem{col, beg_col, q, acc}:
          match v:
            case PVTerm{t}:
              PMRun{ts, PSLocalLhs{col, beg_col, q, Con{t, acc}}, rest}
            case _:
              PMErr{"parse error: internal expected lhs term"}
        case PKLocalTy{col, beg_col, q, lhs, saved_ts, col_key}:
          match v:
            case PVTerm{ty}:
              match ts:
                case Con{L.Tok{L.TKEq{}, _, _, _, _}, r2}:
                  step_local_after_eq(r2, col, q, lhs, Some{ty}, rest)
                case _:
                  ret_local_ty_rewind(lhs, q, saved_ts, col_key, rest)
            case _:
              PMErr{"parse error: internal expected local ty"}
        case PKLocalRhsItem{col, q, lhs, ty, need, acc}:
          match v:
            case PVTerm{t}:
              PMRun{ts, PSLocalRhs{col, q, lhs, ty, U32.sub(need, 1), Con{t, acc}}, rest}
            case _:
              PMErr{"parse error: internal expected rhs term"}
        case PKLocalNext{q, lhs, ty, rhs}:
          match v:
            case PVBody{next}:
              PMRun{ts, PSRet{PVBody{A.BLocal{q, lhs, ty, rhs, next}}}, rest}
            case _:
              PMErr{"parse error: internal expected next body"}
        case PKOps{lvl}:
          match v:
            case PVTerm{tm}:
              PMRun{ts, PSOps{tm, lvl}, rest}
            case _:
              PMErr{"parse error: internal expected term for ops"}
        case PKKindArg{}:
          match v:
            case PVTerm{g}:
              match ts:
                case Con{L.Tok{L.TKRPar{}, _, _, _, _}, r2}:
                  PMRun{r2, PSRet{PVTerm{A.TTyp{g}}}, rest}
                case _:
                  PMErr{"parse error: expected ')' after Kind(...)"}
            case _:
              PMErr{"parse error: internal expected kind arg"}
        case PKCtrArgs{nm}:
          match v:
            case PVTerms{xs}:
              PMRun{ts, PSRet{PVTerm{A.TCtr{nm, xs}}}, rest}
            case _:
              PMErr{"parse error: internal expected ctr args"}
        case PKNatSucc{raw}:
          match v:
            case PVTerm{t}:
              PMRun{ts, PSRet{PVTerm{A.TNatSucc{raw, t}}}, rest}
            case _:
              PMErr{"parse error: internal expected nat succ"}
        case PKAllA{exi, q, nm}:
          match v:
            case PVTerm{tyA}:
              match ts:
                case Con{L.Tok{L.TKArrow{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKAllB{exi, q, nm, tyA}, rest}}
                case _:
                  PMErr{"parse error: expected '->' in binder"}
            case _:
              PMErr{"parse error: internal expected binder domain"}
        case PKAllB{exi, q, nm, tyA}:
          match v:
            case PVTerm{tyB}:
              ret_all_b(exi, q, nm, tyA, tyB, ts, rest)
            case _:
              PMErr{"parse error: internal expected binder codomain"}
        case PKPlus{}:
          match v:
            case PVTerm{t}:
              PMRun{ts, PSRet{PVTerm{A.TPlus{t}}}, rest}
            case _:
              PMErr{"parse error: internal expected + term"}
        case PKMatItem{arms}:
          match v:
            case PVTerm{t}:
              match ts:
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  ret_mat_item_colon(term_head_name(t), r2, arms, rest)
                case other:
                  ret_mat_default(skip_opt_semi(other), arms, t, rest)
            case _:
              PMErr{"parse error: internal expected mat item"}
        case PKMatRhs{nm, arms}:
          match v:
            case PVTerm{h}:
              PMRun{skip_opt_semi(ts), PSMatArms{Con{A.MatArm{nm, h}, arms}}, rest}
            case _:
              PMErr{"parse error: internal expected mat arm rhs"}
        case PKRwtE0{}:
          match v:
            case PVTerm{e0}:
              match ts:
                case Con{L.Tok{L.TKAt{}, _, _, _, _}, r2}:
                  ret_rwt_e0_at(term_head_name(e0), r2, rest)
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKRwtP{Nil{}, e0}, rest}}
                case _:
                  PMErr{"parse error: expected '@' or ':' in rewrite"}
            case _:
              PMErr{"parse error: internal expected rwt e0"}
        case PKRwtE1{vnm}:
          match v:
            case PVTerm{e}:
              match ts:
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKRwtP{vnm, e}, rest}}
                case _:
                  PMErr{"parse error: expected ':' in rewrite"}
            case _:
              PMErr{"parse error: internal expected rwt e1"}
        case PKRwtP{vnm, e}:
          match v:
            case PVTerm{P}:
              +ts2 = skip_opt_semi(ts)
              bcol = tok_col(ts2)
              PMRun{ts2, PSBody{U32.sub(bcol, 1)}, Con{PKRwtF{vnm, e, P}, rest}}
            case _:
              PMErr{"parse error: internal expected rwt P"}
        case PKRwtF{vnm, e, P}:
          match v:
            case PVBody{f}:
              PMRun{ts, PSRet{PVTerm{A.TRwt{vnm, e, P, f}}}, rest}
            case _:
              PMErr{"parse error: internal expected rwt body"}
        case PKBraceA{}:
          match v:
            case PVTerm{a}:
              match ts:
                case Con{L.Tok{L.TKEqEq{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKBraceB{a, False{}}, rest}}
                case Con{L.Tok{L.TKNeq{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKBraceB{a, True{}}, rest}}
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKBraceT{a, None{}, False{}}, rest}}
                case _:
                  PMErr{"parse error: expected ':', '==' or '!=' inside '{...}'"}
            case _:
              PMErr{"parse error: internal expected brace a"}
        case PKBraceB{a, is_neq}:
          match v:
            case PVTerm{b}:
              match ts:
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKBraceT{a, Some{b}, is_neq}, rest}}
                case _:
                  PMErr{"parse error: expected ':' in equality type"}
            case _:
              PMErr{"parse error: internal expected brace b"}
        case PKBraceT{a, mb, is_neq}:
          match v:
            case PVTerm{T}:
              match ts:
                case Con{L.Tok{L.TKRBrace{}, _, _, _, _}, r2}:
                  ret_brace_t(mb, a, T, is_neq, r2, rest)
                case _:
                  PMErr{"parse error: expected '}'"}
            case _:
              PMErr{"parse error: internal expected brace T"}
        case PKParBody{}:
          match v:
            case PVBody{b}:
              ret_par_body(b, ts, rest)
            case _:
              PMErr{"parse error: internal expected paren body"}
        case PKParTupRest{a}:
          match v:
            case PVTerm{b}:
              PMRun{ts, PSRet{PVTerm{A.TTup{a, b}}}, rest}
            case _:
              PMErr{"parse error: internal expected tuple tail"}
        case PKParAnn{b}:
          match v:
            case PVTerm{T}:
              match ts:
                case Con{L.Tok{L.TKRPar{}, _, _, _, _}, r2}:
                  PMRun{r2, PSRet{PVTerm{A.TOpAnn{b, T}}}, rest}
                case _:
                  PMErr{"parse error: expected ')' after ': T'"}
            case _:
              PMErr{"parse error: internal expected op-ann T"}
        case PKBrackFirst{}:
          match v:
            case PVTerm{x0}:
              match ts:
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{12}, Con{PKArrTy{x0}, rest}}
                case other:
                  PMRun{skip_opt_comma(other), PSArgs{CKBrack{}, False{}, Nil{}}, Con{PKListRest{x0}, rest}}
            case _:
              PMErr{"parse error: internal expected list/array first elem"}
        case PKArrTy{val}:
          match v:
            case PVTerm{ty}:
              match ts:
                case Con{L.Tok{L.TKStar{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKArrN{val, ty, True{}}, rest}}
                case Con{L.Tok{L.TKCaret{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKArrN{val, ty, False{}}, rest}}
                case _:
                  PMErr{"parse error: expected '*' or '^' in array literal"}
            case _:
              PMErr{"parse error: internal expected array ty"}
        case PKArrN{val, ty, is_mul}:
          match v:
            case PVTerm{n}:
              match ts:
                case Con{L.Tok{L.TKRBrack{}, _, _, _, _}, r2}:
                  PMRun{r2, PSRet{PVTerm{A.TArrNew{val, ty, is_mul, n}}}, rest}
                case _:
                  PMErr{"parse error: expected ']' after array literal"}
            case _:
              PMErr{"parse error: internal expected array len"}
        case PKListRest{x0}:
          match v:
            case PVTerms{ys}:
              PMRun{ts, PSRet{PVTerm{A.TList{Con{x0, ys}}}}, rest}
            case _:
              PMErr{"parse error: internal expected list tail"}
        case PKCallArgs{f, lvl}:
          match v:
            case PVTerms{xs}:
              PMRun{ts, PSOps{apply_args(xs, f), lvl}, rest}
            case _:
              PMErr{"parse error: internal expected call args"}
        case PKIdx{x, lvl}:
          match v:
            case PVTerm{ix}:
              match ts:
                case Con{L.Tok{L.TKRBrack{}, _, _, _, _}, r2}:
                  match r2:
                    case Con{L.Tok{L.TKBind{}, _, _, False{}, _}, r3}:
                      PMRun{r3, PSTerm{2}, Con{PKIdxSet{x, ix, lvl}, rest}}
                    case other:
                      PMRun{other, PSOps{A.TIdxGet{x, ix}, lvl}, rest}
                case _:
                  PMErr{"parse error: expected ']' after index"}
            case _:
              PMErr{"parse error: internal expected index"}
        case PKIdxSet{x, ix, lvl}:
          match v:
            case PVTerm{val}:
              PMRun{ts, PSOps{A.TIdxSet{x, ix, val}, lvl}, rest}
            case _:
              PMErr{"parse error: internal expected index set val"}
        case PKLamBody{q, nm, lvl}:
          match v:
            case PVBody{body}:
              PMRun{ts, PSOps{A.TLam{q, nm, body}, lvl}, rest}
            case _:
              PMErr{"parse error: internal expected lambda body"}
        case PKInfixR{lhs, op, is_lt, lvl}:
          match v:
            case PVTerm{b}:
              ret_infix_lt(is_lt, ts, lhs, op, b, lvl, rest)
            case _:
              PMErr{"parse error: internal expected infix rhs"}
        case PKAdtRest{nm, first, lvl}:
          match v:
            case PVTerms{ys}:
              PMRun{ts, PSOps{A.TAdt{nm, Con{first, ys}}, lvl}, rest}
            case _:
              PMErr{"parse error: internal expected adt args"}
        case PKDoArgs{m}:
          match v:
            case PVTerms{args}:
              match ts:
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  +r3 = r2
                  +m2 = m
                  +a2 = args
                  PMRun{r3, PSDoStmts{m2, a2, tok_col(r3), Nil{}}, Con{PKDoFinish{m2, a2}, rest}}
                case _:
                  PMErr{"parse error: expected ':' after do M<...>"}
            case _:
              PMErr{"parse error: internal expected do args"}
        case PKDoFinish{m, args}:
          match v:
            case PVDo{stmts}:
              PMRun{ts, PSRet{PVTerm{A.TDo{m, args, stmts}}}, rest}
            case _:
              PMErr{"parse error: internal expected do stmts"}
        case PKDoRet{acc}:
          match v:
            case PVTerm{e}:
              PMRun{ts, PSRet{PVDo{rev_dostmts(Con{A.DoReturn{e}, acc}, Nil{})}}, rest}
            case _:
              PMErr{"parse error: internal expected return expr"}
        case PKDoHead{m, args, col, acc}:
          match v:
            case PVTerm{t}:
              match ts:
                case Con{L.Tok{L.TKColon{}, _, _, _, _}, r2}:
                  ret_do_head_colon(term_bind_info(t), r2, m, args, col, acc, rest)
                case Con{L.Tok{L.TKBind{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKDoVal{m, args, col, acc, 2, A.QLone{}, Nil{}, t}, rest}}
                case other:
                  +o2 : List<&2, L.Tok> = other
                  +c2 = col
                  ret_do_head_more(parse_more_toks(o2, c2), o2, m, args, c2, acc, t, rest)
            case _:
              PMErr{"parse error: internal expected do head"}
        case PKDoTy{m, args, col, acc, q, nm}:
          match v:
            case PVTerm{ty}:
              match ts:
                case Con{L.Tok{L.TKEq{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKDoVal{m, args, col, acc, 0, q, nm, ty}, rest}}
                case Con{L.Tok{L.TKBind{}, _, _, _, _}, r2}:
                  PMRun{r2, PSTerm{0}, Con{PKDoVal{m, args, col, acc, 1, q, nm, ty}, rest}}
                case _:
                  PMErr{"parse error: expected '=' or '<-' in do statement"}
            case _:
              PMErr{"parse error: internal expected do ty"}
        case PKDoVal{m, args, col, acc, kind, q, nm, ty}:
          match v:
            case PVTerm{val}:
              st_item = ret_do_val_step(kind, q, nm, ty, val)
              PMRun{skip_opt_semi(ts), PSDoStmts{m, args, col, Con{st_item, acc}}, rest}
            case _:
              PMErr{"parse error: internal expected do val"}

def step_all(ts: List<&2, L.Tok>, st: PState, ks: List<&2, PK>, ann_bad: List<&2, U32>) -> PMach:
  match st:
    case PSBook{tlds}:
      step_book(ts, tlds)
    case PSDef{is_un, tlds}:
      step_def(ts, is_un, tlds)
    case PSType{tlds}:
      step_type(ts, tlds)
    case PSTypeCtrs{nm, ps, kind, ctrs, tlds}:
      step_type_ctrs(ts, nm, ps, kind, ctrs, tlds)
    case PSLaw{tlds}:
      step_law(ts, tlds)
    case PSLawClauses{lnm, cls, nt, tlds}:
      step_law_clauses(ts, lnm, cls, nt, tlds)
    case PSTele{ck, allow_tmpl, acc, nt}:
      step_tele(ts, ck, allow_tmpl, acc, nt, ks)
    case PSArgs{ck, allow_tmpl, acc}:
      step_args(ts, ck, allow_tmpl, acc, ks)
    case PSColonTerms{acc}:
      PMRun{ts, PSTerm{0}, Con{PKColonItem{acc}, ks}}
    case PSBody{col}:
      step_body(ts, col, ks)
    case PSMatchCases{scruts, col, ccol, rows}:
      step_match_cases(ts, scruts, col, ccol, rows, ks)
    case PSLocalLhs{col, beg_col, q, acc}:
      step_local_lhs(ts, col, beg_col, q, acc, ks, ann_bad)
    case PSLocalRhs{col, q, lhs, ty, need, acc}:
      step_local_rhs(ts, col, q, lhs, ty, need, acc, ks)
    case PSParTup{}:
      +ts2 = ts
      bcol = tok_col(ts2)
      PMRun{ts2, PSBody{U32.sub(bcol, 1)}, Con{PKParBody{}, ks}}
    case PSDoStmts{m, args, col, acc}:
      step_do_stmts(ts, m, args, col, acc, ks)
    case PSTerm{lvl}:
      step_term(ts, lvl, ks)
    case PSOps{tm, lvl}:
      step_ops(ts, tm, lvl, ks)
    case PSMatArms{arms}:
      step_mat_arms(ts, arms, ks)
    case PSRet{v}:
      step_ret(ks, v, ts)

def parse_go(fuel: Nat, mach: PMach, imps: List<&2, A.ImpDecl>, +ann_bad: List<&2, U32>) -> ParseBookRes:
  match fuel:
    case 0n:
      PBErr{"parse error: out of fuel"}
    case 1n+f:
      match mach:
        case PMDone{tlds}:
          PBOk{A.SurfBook{imps, tlds}}
        case PMErr{msg}:
          PBErr{msg}
        case PMRun{ts, st, ks}:
          parse_go(f, step_all(ts, st, ks, ann_bad), imps, ann_bad)
        case PMAnnAdd{ts, st, ks, key}:
          +ab2 : List<&2, U32> = Con{key, ann_bad}
          parse_go(f, step_all(ts, st, ks, ab2), imps, ab2)
        case PMAnnClr{ts, st, ks}:
          parse_go(f, step_all(ts, st, ks, Nil{}), imps, Nil{})

def parse_after_lex(lr: L.LexRes, imps: List<&2, A.ImpDecl>) -> ParseBookRes:
  match lr:
    case L.LexErr{msg}:
      PBErr{msg}
    case L.LexOk{toks}:
      parse_go(20000000n, PMRun{toks, PSBook{Nil{}}, Nil{}}, imps, Nil{})

def parse_after_imps(ir: ImpRes) -> ParseBookRes:
  match ir:
    case ImpErr{msg}:
      PBErr{msg}
    case ImpOk{imps, rest}:
      parse_after_lex(L.lex_bytes(rest), imps)

def parse_file(bs: List<&2, U32>) -> ParseBookRes:
  parse_after_imps(parse_imports(bs))





