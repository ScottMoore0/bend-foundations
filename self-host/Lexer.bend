# Pure Bend 2 Streaming Surface Lexer for .bend Files (proto/self-host)
# Single tail-recursive byte scanner emitting Tokens annotated with:
#   - col      : 1-based column number (for match/case, do, and Array.set continuation)
#   - after_nl : whether a newline preceded this token (ends call/index/parallel-let spines)
#   - glued    : whether NO whitespace/comment immediately preceded this token
# Zero mutual recursion, zero @unsafe, zero literal U32 case-tree blowups, 100% pure Bend 2.
import Base

type TokKind is Data:
  TKIdent{bs: List<&2, U32>}
  TKDef{}
  TKType{}
  TKLaw{}
  TKMatch{}
  TKCase{}
  TKDo{}
  TKReturn{}
  TKFor{}
  TKExs{}
  TKWhere{}
  TKIs{}
  TKImport{}
  TKTypeKw{}
  TKDataKw{}
  TKKindKw{}
  TKQuantKw{}
  TKU32{raw: List<&2, U32>}
  TKNat{raw: List<&2, U32>}
  TKF32{raw: List<&2, U32>}
  TKChr{val: U32}
  TKStr{cs: List<&2, U32>}
  TKLPar{}
  TKRPar{}
  TKLBrace{}
  TKRBrace{}
  TKLBrack{}
  TKRBrack{}
  TKColon{}
  TKSemi{}
  TKComma{}
  TKAt{}
  TKTilde{}
  TKBackslash{}
  TKQuest{}
  TKBang{}
  TKQua0{}
  TKQua1{}
  TKQua2{}
  TKArrow{}
  TKFatArrow{}
  TKBind{}
  TKMin{}
  TKEqEq{}
  TKNeq{}
  TKEq{}
  TKLe{}
  TKGe{}
  TKCons{}
  TKShl{}
  TKShr{}
  TKOrOr{}
  TKAndAnd{}
  TKPlusPlus{}
  TKBitOr{}
  TKBitXor{}
  TKBitAnd{}
  TKPlus{}
  TKMinus{}
  TKStar{}
  TKSlash{}
  TKPercent{}
  TKAmp{}
  TKPipe{}
  TKLt{}
  TKGt{}
  TKCaret{}
  TKEof{}

type Tok is Data:
  Tok{kind: TokKind, line: U32, col: U32, after_nl: Bool, glued: Bool}

type LexRes is Data:
  LexOk{toks: List<&2, Tok>}
  LexErr{msg: String}

# ---- Byte predicates ----

def is_digit(+c: U32) -> Bool:
  Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57))

def is_hex(+c: U32) -> Bool:
  d = is_digit(c)
  lo = Bool.and(U32.is_ge(c, 97), U32.is_le(c, 102))
  hi = Bool.and(U32.is_ge(c, 65), U32.is_le(c, 70))
  Bool.or(d, Bool.or(lo, hi))

def is_head(+c: U32) -> Bool:
  u = Bool.and(U32.is_ge(c, 65), U32.is_le(c, 90))
  l = Bool.and(U32.is_ge(c, 97), U32.is_le(c, 122))
  Bool.or(u, Bool.or(l, U32.is_eq(c, 95)))

def is_name(+c: U32) -> Bool:
  Bool.or(is_head(c), Bool.or(is_digit(c), U32.is_eq(c, 46)))

def is_ws(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 32), Bool.or(U32.is_eq(c, 9), Bool.or(U32.is_eq(c, 10), U32.is_eq(c, 13))))

def rev_u32(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_u32(rest, Con{x, acc})

def rev_toks(xs: List<&2, Tok>, acc: List<&2, Tok>) -> List<&2, Tok>:
  match xs:
    case Nil{}:
      acc
    case Con{t, rest}:
      rev_toks(rest, Con{t, acc})

def bytes_eq(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          True{}
        case Con{_, _}:
          False{}
    case Con{x, rx}:
      match b:
        case Nil{}:
          False{}
        case Con{y, ry}:
          Bool.and(U32.is_eq(x, y), bytes_eq(rx, ry))

# ---- Fast Keyword Classification (no literal U32 case trees!) ----

def pick_tk(c: Bool, a: TokKind, b: TokKind) -> TokKind:
  match c:
    case True{}:
      a
    case False{}:
      b

def kw2(+a: U32, +b: U32, bs: List<&2, U32>) -> TokKind:
  pick_tk(Bool.and(U32.is_eq(a, 100), U32.is_eq(b, 111)), TKDo{},
  pick_tk(Bool.and(U32.is_eq(a, 105), U32.is_eq(b, 115)), TKIs{},
  TKIdent{bs}))

def kw3(+a: U32, +b: U32, +c: U32, bs: List<&2, U32>) -> TokKind:
  pick_tk(Bool.and(U32.is_eq(a, 100), Bool.and(U32.is_eq(b, 101), U32.is_eq(c, 102))), TKDef{},
  pick_tk(Bool.and(U32.is_eq(a, 108), Bool.and(U32.is_eq(b, 97), U32.is_eq(c, 119))), TKLaw{},
  pick_tk(Bool.and(U32.is_eq(a, 102), Bool.and(U32.is_eq(b, 111), U32.is_eq(c, 114))), TKFor{},
  pick_tk(Bool.and(U32.is_eq(a, 101), Bool.and(U32.is_eq(b, 120), U32.is_eq(c, 115))), TKExs{},
  TKIdent{bs}))))

def kw4(+a: U32, +b: U32, +c: U32, +d: U32, bs: List<&2, U32>) -> TokKind:
  pick_tk(Bool.and(U32.is_eq(a, 116), Bool.and(U32.is_eq(b, 121), Bool.and(U32.is_eq(c, 112), U32.is_eq(d, 101)))), TKType{},
  pick_tk(Bool.and(U32.is_eq(a, 99), Bool.and(U32.is_eq(b, 97), Bool.and(U32.is_eq(c, 115), U32.is_eq(d, 101)))), TKCase{},
  pick_tk(Bool.and(U32.is_eq(a, 84), Bool.and(U32.is_eq(b, 121), Bool.and(U32.is_eq(c, 112), U32.is_eq(d, 101)))), TKTypeKw{},
  pick_tk(Bool.and(U32.is_eq(a, 68), Bool.and(U32.is_eq(b, 97), Bool.and(U32.is_eq(c, 116), U32.is_eq(d, 97)))), TKDataKw{},
  pick_tk(Bool.and(U32.is_eq(a, 75), Bool.and(U32.is_eq(b, 105), Bool.and(U32.is_eq(c, 110), U32.is_eq(d, 100)))), TKKindKw{},
  TKIdent{bs})))))

def kw5(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, bs: List<&2, U32>) -> TokKind:
  pick_tk(Bool.and(U32.is_eq(a, 109), Bool.and(U32.is_eq(b, 97), Bool.and(U32.is_eq(c, 116), Bool.and(U32.is_eq(d, 99), U32.is_eq(e, 104))))), TKMatch{},
  pick_tk(Bool.and(U32.is_eq(a, 119), Bool.and(U32.is_eq(b, 104), Bool.and(U32.is_eq(c, 101), Bool.and(U32.is_eq(d, 114), U32.is_eq(e, 101))))), TKWhere{},
  pick_tk(Bool.and(U32.is_eq(a, 81), Bool.and(U32.is_eq(b, 117), Bool.and(U32.is_eq(c, 97), Bool.and(U32.is_eq(d, 110), U32.is_eq(e, 116))))), TKQuantKw{},
  TKIdent{bs})))

def kw6(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32, bs: List<&2, U32>) -> TokKind:
  pick_tk(Bool.and(U32.is_eq(a, 114), Bool.and(U32.is_eq(b, 101), Bool.and(U32.is_eq(c, 116), Bool.and(U32.is_eq(d, 117), Bool.and(U32.is_eq(e, 114), U32.is_eq(f, 110)))))), TKReturn{},
  pick_tk(Bool.and(U32.is_eq(a, 105), Bool.and(U32.is_eq(b, 109), Bool.and(U32.is_eq(c, 112), Bool.and(U32.is_eq(d, 111), Bool.and(U32.is_eq(e, 114), U32.is_eq(f, 116)))))), TKImport{},
  TKIdent{bs}))

def classify_kw(bs: List<&2, U32>) -> TokKind:
  match bs:
    case Con{+a, Con{+b, Nil{}}}:
      kw2(a, b, Con{a, Con{b, Nil{}}})
    case Con{+a, Con{+b, Con{+c, Nil{}}}}:
      kw3(a, b, c, Con{a, Con{b, Con{c, Nil{}}}})
    case Con{+a, Con{+b, Con{+c, Con{+d, Nil{}}}}}:
      kw4(a, b, c, d, Con{a, Con{b, Con{c, Con{d, Nil{}}}}})
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Nil{}}}}}}:
      kw5(a, b, c, d, e, Con{a, Con{b, Con{c, Con{d, Con{e, Nil{}}}}}})
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Nil{}}}}}}}:
      kw6(a, b, c, d, e, f, Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Nil{}}}}}}})
    case other:
      TKIdent{other}

# ---- Whitespace & comment skipper tracking (line, col, after_nl, glued) ----

type SkipOut is Data:
  SkipOut{bs: List<&2, U32>, line: U32, col: U32, after_nl: Bool, glued: Bool}

type SkipSt is Data:
  SKCont{bs: List<&2, U32>, line: U32, col: U32, after_nl: Bool, glued: Bool, cmt: Bool}
  SKDone{out: SkipOut}

def skip_nl_if(is_nl: Bool, rest: List<&2, U32>, line: U32, col: U32, after_nl: Bool) -> SkipSt:
  match is_nl:
    case True{}:
      SKCont{rest, U32.add(line, 1), 1, True{}, False{}, False{}}
    case False{}:
      SKCont{rest, line, U32.add(col, 1), after_nl, False{}, False{}}

def skip_ws_if(ws: Bool, b: U32, rest: List<&2, U32>, line: U32, col: U32, after_nl: Bool, glued: Bool) -> SkipSt:
  match ws:
    case True{}:
      skip_nl_if(U32.is_eq(b, 10), rest, line, col, after_nl)
    case False{}:
      SKDone{SkipOut{Con{b, rest}, line, col, after_nl, glued}}

def skip_hash_if(is_hash: Bool, +b: U32, rest: List<&2, U32>, line: U32, col: U32, after_nl: Bool, glued: Bool) -> SkipSt:
  match is_hash:
    case True{}:
      SKCont{rest, line, U32.add(col, 1), after_nl, False{}, True{}}
    case False{}:
      skip_ws_if(is_ws(b), b, rest, line, col, after_nl, glued)

def skip_cmt_nl(is_nl: Bool, rest: List<&2, U32>, line: U32, col: U32, after_nl: Bool) -> SkipSt:
  match is_nl:
    case True{}:
      SKCont{rest, U32.add(line, 1), 1, True{}, False{}, False{}}
    case False{}:
      SKCont{rest, line, U32.add(col, 1), after_nl, False{}, True{}}

def skip_step(bs: List<&2, U32>, line: U32, col: U32, after_nl: Bool, glued: Bool, cmt: Bool) -> SkipSt:
  match bs:
    case Nil{}:
      SKDone{SkipOut{Nil{}, line, col, after_nl, glued}}
    case Con{+b, rest}:
      match cmt:
        case True{}:
          skip_cmt_nl(U32.is_eq(b, 10), rest, line, col, after_nl)
        case False{}:
          skip_hash_if(U32.is_eq(b, 35), b, rest, line, col, after_nl, glued)

def skip_loop(fuel: Nat, st: SkipSt) -> SkipOut:
  match fuel:
    case 0n:
      SkipOut{Nil{}, 1, 1, True{}, False{}}
    case 1n+f:
      match st:
        case SKDone{o}:
          o
        case SKCont{bs, line, col, anl, gl, cmt}:
          skip_loop(f, skip_step(bs, line, col, anl, gl, cmt))

def skip_ws(bs: List<&2, U32>, line: U32, col: U32, after_nl: Bool) -> SkipOut:
  skip_loop(33554432n, SKCont{bs, line, col, after_nl, True{}, False{}})

# ---- Identifier Scanner (stops before .|., .^., .&.) ----

type ScanOut is Data:
  ScanOut{bytes: List<&2, U32>, rest: List<&2, U32>, col: U32}

type ScanSt is Data:
  SCCont{bs: List<&2, U32>, acc: List<&2, U32>, col: U32}
  SCDone{out: ScanOut}

def is_bitop_start(rest: List<&2, U32>) -> Bool:
  match rest:
    case Con{+b1, Con{b2, _}}:
      Bool.and(U32.is_eq(b2, 46), Bool.or(U32.is_eq(b1, 124), Bool.or(U32.is_eq(b1, 94), U32.is_eq(b1, 38))))
    case _:
      False{}

def ident_bitop_if(is_bitop: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>, col: U32) -> ScanSt:
  match is_bitop:
    case True{}:
      SCDone{ScanOut{rev_u32(acc, Nil{}), Con{b, rest}, col}}
    case False{}:
      SCCont{rest, Con{b, acc}, U32.add(col, 1)}

def ident_dot_if(is_dot: Bool, b: U32, +rest: List<&2, U32>, acc: List<&2, U32>, col: U32) -> ScanSt:
  match is_dot:
    case True{}:
      ident_bitop_if(is_bitop_start(rest), b, rest, acc, col)
    case False{}:
      SCCont{rest, Con{b, acc}, U32.add(col, 1)}

def ident_char_if(ok: Bool, +b: U32, rest: List<&2, U32>, acc: List<&2, U32>, col: U32) -> ScanSt:
  match ok:
    case True{}:
      ident_dot_if(U32.is_eq(b, 46), b, rest, acc, col)
    case False{}:
      SCDone{ScanOut{rev_u32(acc, Nil{}), Con{b, rest}, col}}

def ident_step(bs: List<&2, U32>, acc: List<&2, U32>, col: U32) -> ScanSt:
  match bs:
    case Nil{}:
      SCDone{ScanOut{rev_u32(acc, Nil{}), Nil{}, col}}
    case Con{+b, rest}:
      ident_char_if(is_name(b), b, rest, acc, col)

def ident_loop(fuel: Nat, st: ScanSt) -> ScanOut:
  match fuel:
    case 0n:
      ScanOut{Nil{}, Nil{}, 1}
    case 1n+f:
      match st:
        case SCDone{o}:
          o
        case SCCont{bs, acc, col}:
          ident_loop(f, ident_step(bs, acc, col))

def scan_ident(bs: List<&2, U32>, col: U32) -> ScanOut:
  ident_loop(4096n, SCCont{bs, Nil{}, col})

# ---- Number Scanner (U32, Nat <digits>n, F32 <digits>.<digits>[eE[+-]?<digits>]) ----

def digits_if(ok: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>, col: U32) -> ScanSt:
  match ok:
    case True{}:
      SCCont{rest, Con{b, acc}, U32.add(col, 1)}
    case False{}:
      SCDone{ScanOut{acc, Con{b, rest}, col}}

def digits_step(bs: List<&2, U32>, acc: List<&2, U32>, col: U32) -> ScanSt:
  match bs:
    case Nil{}:
      SCDone{ScanOut{acc, Nil{}, col}}
    case Con{+b, rest}:
      digits_if(is_digit(b), b, rest, acc, col)

def digits_loop(fuel: Nat, st: ScanSt) -> ScanOut:
  match fuel:
    case 0n:
      ScanOut{Nil{}, Nil{}, 1}
    case 1n+f:
      match st:
        case SCDone{o}:
          o
        case SCCont{bs, acc, col}:
          digits_loop(f, digits_step(bs, acc, col))

def scan_digits(bs: List<&2, U32>, acc: List<&2, U32>, col: U32) -> ScanOut:
  digits_loop(256n, SCCont{bs, acc, col})

type NumRes is Data:
  NumOk{kind: TokKind, rest: List<&2, U32>, col: U32}
  NumErr{msg: String}

def num_exp_digits(o: ScanOut) -> NumRes:
  match o:
    case ScanOut{acc, rest, col}:
      NumOk{TKF32{rev_u32(acc, Nil{})}, rest, col}

def num_exp_sign(is_s: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>, col: U32) -> NumRes:
  match is_s:
    case True{}:
      num_exp_digits(scan_digits(rest, Con{b, acc}, U32.add(col, 1)))
    case False{}:
      num_exp_digits(scan_digits(Con{b, rest}, acc, col))

def num_exp_check(is_e: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>, col: U32) -> NumRes:
  match is_e:
    case True{}:
      match rest:
        case Nil{}:
          NumErr{"lex error: incomplete float exponent"}
        case Con{+s, r2}:
          num_exp_sign(Bool.or(U32.is_eq(s, 43), U32.is_eq(s, 45)), s, r2, Con{b, acc}, U32.add(col, 1))
    case False{}:
      NumOk{TKF32{rev_u32(acc, Nil{})}, Con{b, rest}, col}

def num_after_frac(o: ScanOut) -> NumRes:
  match o:
    case ScanOut{acc, rest, col}:
      match rest:
        case Nil{}:
          NumOk{TKF32{rev_u32(acc, Nil{})}, Nil{}, col}
        case Con{+b, r2}:
          num_exp_check(Bool.or(U32.is_eq(b, 101), U32.is_eq(b, 69)), b, r2, acc, col)

def num_after_dot(ok: Bool, dot: U32, d0: U32, r2: List<&2, U32>, acc: List<&2, U32>, col: U32) -> NumRes:
  match ok:
    case True{}:
      num_after_frac(scan_digits(r2, Con{d0, Con{dot, acc}}, U32.add(col, 2)))
    case False{}:
      NumOk{TKU32{rev_u32(acc, Nil{})}, Con{dot, Con{d0, r2}}, col}

def num_after_int_n(is_n: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>, col: U32) -> NumRes:
  match is_n:
    case True{}:
      NumOk{TKNat{rev_u32(acc, Nil{})}, rest, U32.add(col, 1)}
    case False{}:
      NumOk{TKU32{rev_u32(acc, Nil{})}, Con{b, rest}, col}

def num_after_int_dot(is_dot: Bool, +b: U32, +d0: U32, r2: List<&2, U32>, acc: List<&2, U32>, col: U32) -> NumRes:
  match is_dot:
    case True{}:
      num_after_dot(is_digit(d0), b, d0, r2, acc, col)
    case False{}:
      num_after_int_n(U32.is_eq(b, 110), b, Con{d0, r2}, acc, col)

def num_after_int(o: ScanOut) -> NumRes:
  match o:
    case ScanOut{acc, rest, col}:
      match rest:
        case Nil{}:
          NumOk{TKU32{rev_u32(acc, Nil{})}, Nil{}, col}
        case Con{+b, Nil{}}:
          num_after_int_n(U32.is_eq(b, 110), b, Nil{}, acc, col)
        case Con{+b, Con{+d0, r2}}:
          num_after_int_dot(U32.is_eq(b, 46), b, d0, r2, acc, col)

def scan_num(bs: List<&2, U32>, col: U32) -> NumRes:
  num_after_int(scan_digits(bs, Nil{}, col))

# ---- Char & String Literal Scanner (with \n \t \r \0 \\ \' \" \u{HEX} + UTF-8) ----

type CharOut is Data:
  CharOk{cp: U32, rest: List<&2, U32>, col: U32}
  CharErr{msg: String}

def pick_u32(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

def hex_val(+c: U32) -> U32:
  pick_u32(U32.is_ge(c, 97), U32.sub(c, 87), pick_u32(U32.is_ge(c, 65), U32.sub(c, 55), U32.sub(c, 48)))

type HexSt is Data:
  HXCont{bs: List<&2, U32>, acc: U32, col: U32, got: Bool}
  HXDone{out: CharOut}

def hex_close_if(is_rb: Bool, got: Bool, acc: U32, rest: List<&2, U32>, col: U32) -> HexSt:
  match is_rb:
    case True{}:
      match got:
        case True{}:
          HXDone{CharOk{acc, rest, U32.add(col, 1)}}
        case False{}:
          HXDone{CharErr{"lex error: empty \\u{} escape"}}
    case False{}:
      HXDone{CharErr{"lex error: invalid \\u{...} escape"}}

def hex_digit_if(ok: Bool, +b: U32, rest: List<&2, U32>, acc: U32, col: U32, got: Bool) -> HexSt:
  match ok:
    case True{}:
      HXCont{rest, U32.or(U32.shln(acc, 4n), hex_val(b)), U32.add(col, 1), True{}}
    case False{}:
      hex_close_if(U32.is_eq(b, 125), got, acc, rest, col)

def hex_step(bs: List<&2, U32>, acc: U32, col: U32, got: Bool) -> HexSt:
  match bs:
    case Nil{}:
      HXDone{CharErr{"lex error: unterminated \\u{...}"}}
    case Con{+b, rest}:
      hex_digit_if(is_hex(b), b, rest, acc, col, got)

def hex_loop(fuel: Nat, st: HexSt) -> CharOut:
  match fuel:
    case 0n:
      CharErr{"lex error: \\u{...} too long"}
    case 1n+f:
      match st:
        case HXDone{o}:
          o
        case HXCont{bs, acc, col, got}:
          hex_loop(f, hex_step(bs, acc, col, got))

def scan_esc_u_lb(ok: Bool, rest: List<&2, U32>, col: U32) -> CharOut:
  match ok:
    case True{}:
      hex_loop(16n, HXCont{rest, 0, U32.add(col, 1), False{}})
    case False{}:
      CharErr{"lex error: expected '{' after \\u"}

def pick_co(c: Bool, a: CharOut, b: CharOut) -> CharOut:
  match c:
    case True{}:
      a
    case False{}:
      b

def scan_esc_simple(+c: U32, +rest: List<&2, U32>, +col: U32) -> CharOut:
  +c1 = U32.add(col, 1)
  pick_co(U32.is_eq(c, 110), CharOk{10, rest, c1},
  pick_co(U32.is_eq(c, 116), CharOk{9, rest, c1},
  pick_co(U32.is_eq(c, 114), CharOk{13, rest, c1},
  pick_co(U32.is_eq(c, 48), CharOk{0, rest, c1},
  pick_co(U32.is_eq(c, 92), CharOk{92, rest, c1},
  pick_co(U32.is_eq(c, 39), CharOk{39, rest, c1},
  pick_co(U32.is_eq(c, 34), CharOk{34, rest, c1},
  CharErr{"lex error: unknown escape"})))))))

def scan_esc_u(is_u: Bool, c: U32, rest: List<&2, U32>, col: U32) -> CharOut:
  match is_u:
    case True{}:
      match rest:
        case Con{lb, r2}:
          scan_esc_u_lb(U32.is_eq(lb, 123), r2, U32.add(col, 1))
        case Nil{}:
          CharErr{"lex error: unterminated \\u"}
    case False{}:
      scan_esc_simple(c, rest, col)

def scan_utf8_4(b0: U32, rest: List<&2, U32>, col: U32) -> CharOut:
  match rest:
    case Con{b1, Con{b2, Con{b3, r2}}}:
      cp = U32.or(U32.shln(U32.and(b0, 7), 18n),
           U32.or(U32.shln(U32.and(b1, 63), 12n),
           U32.or(U32.shln(U32.and(b2, 63), 6n), U32.and(b3, 63))))
      CharOk{cp, r2, U32.add(col, 2)}
    case _:
      CharErr{"lex error: invalid utf-8"}

def scan_utf8_3(is3: Bool, b0: U32, rest: List<&2, U32>, col: U32) -> CharOut:
  match is3:
    case True{}:
      match rest:
        case Con{b1, Con{b2, r2}}:
          cp = U32.or(U32.shln(U32.and(b0, 15), 12n),
               U32.or(U32.shln(U32.and(b1, 63), 6n), U32.and(b2, 63)))
          CharOk{cp, r2, U32.add(col, 1)}
        case _:
          CharErr{"lex error: invalid utf-8"}
    case False{}:
      scan_utf8_4(b0, rest, col)

def scan_utf8_2(is2: Bool, +b0: U32, rest: List<&2, U32>, col: U32) -> CharOut:
  match is2:
    case True{}:
      match rest:
        case Con{b1, r2}:
          cp = U32.or(U32.shln(U32.and(b0, 31), 6n), U32.and(b1, 63))
          CharOk{cp, r2, U32.add(col, 1)}
        case _:
          CharErr{"lex error: invalid utf-8"}
    case False{}:
      scan_utf8_3(U32.is_lt(b0, 240), b0, rest, col)

def scan_utf8_ascii(is_a: Bool, +b0: U32, rest: List<&2, U32>, col: U32) -> CharOut:
  match is_a:
    case True{}:
      CharOk{b0, rest, U32.add(col, 1)}
    case False{}:
      scan_utf8_2(U32.is_lt(b0, 224), b0, rest, col)

def scan_char_esc(is_bs: Bool, +b: U32, rest: List<&2, U32>, col: U32) -> CharOut:
  match is_bs:
    case True{}:
      match rest:
        case Nil{}:
          CharErr{"lex error: unterminated escape"}
        case Con{+c, r2}:
          scan_esc_u(U32.is_eq(c, 117), c, r2, U32.add(col, 1))
    case False{}:
      scan_utf8_ascii(U32.is_lt(b, 128), b, rest, col)

def scan_char(bs: List<&2, U32>, col: U32) -> CharOut:
  match bs:
    case Nil{}:
      CharErr{"lex error: expected character"}
    case Con{+b, rest}:
      scan_char_esc(U32.is_eq(b, 92), b, rest, col)

type StrOut is Data:
  StrOk{cs: List<&2, U32>, rest: List<&2, U32>, col: U32}
  StrErr{msg: String}

type StrSt is Data:
  STCont{bs: List<&2, U32>, acc: List<&2, U32>, col: U32}
  STDone{out: StrOut}

def str_after_char(co: CharOut, acc: List<&2, U32>) -> StrSt:
  match co:
    case CharErr{msg}:
      STDone{StrErr{msg}}
    case CharOk{cp, rest, col}:
      STCont{rest, Con{cp, acc}, col}

def str_quote_if(is_q: Bool, b: U32, rest: List<&2, U32>, acc: List<&2, U32>, col: U32) -> StrSt:
  match is_q:
    case True{}:
      STDone{StrOk{rev_u32(acc, Nil{}), rest, U32.add(col, 1)}}
    case False{}:
      str_after_char(scan_char(Con{b, rest}, col), acc)

def str_step(bs: List<&2, U32>, acc: List<&2, U32>, col: U32) -> StrSt:
  match bs:
    case Nil{}:
      STDone{StrErr{"lex error: unterminated string"}}
    case Con{+b, rest}:
      str_quote_if(U32.is_eq(b, 34), b, rest, acc, col)

def str_loop(fuel: Nat, st: StrSt) -> StrOut:
  match fuel:
    case 0n:
      StrErr{"lex error: string too long"}
    case 1n+f:
      match st:
        case STDone{o}:
          o
        case STCont{bs, acc, col}:
          str_loop(f, str_step(bs, acc, col))

# ---- Main Lexer Step & Loop ----

type OneTok is Data:
  OTOk{kind: TokKind, rest: List<&2, U32>, next_col: U32}
  OTErr{msg: String}

def ot_after_char_close(ok: Bool, cp: U32, rest: List<&2, U32>, col: U32) -> OneTok:
  match ok:
    case True{}:
      OTOk{TKChr{cp}, rest, U32.add(col, 1)}
    case False{}:
      OTErr{"lex error: expected closing single quote"}

def ot_after_char(co: CharOut) -> OneTok:
  match co:
    case CharErr{msg}:
      OTErr{msg}
    case CharOk{cp, rest, col}:
      match rest:
        case Con{q, r2}:
          ot_after_char_close(U32.is_eq(q, 39), cp, r2, col)
        case Nil{}:
          OTErr{"lex error: unterminated char literal"}

def ot_after_str(so: StrOut) -> OneTok:
  match so:
    case StrErr{msg}:
      OTErr{msg}
    case StrOk{cs, rest, col}:
      OTOk{TKStr{cs}, rest, col}

def ot_after_num(nr: NumRes) -> OneTok:
  match nr:
    case NumErr{msg}:
      OTErr{msg}
    case NumOk{k, rest, col}:
      OTOk{k, rest, col}

def ident_dots_ok_go(xs: List<&2, U32>, after_dot: Bool, ok: Bool) -> Bool:
  match xs after_dot ok:
    case _ _ False{}:
      False{}
    case Nil{} True{} True{}:
      False{}
    case Nil{} False{} True{}:
      True{}
    case Con{b, rest} True{} True{}:
      ident_dots_ok_go(rest, False{}, is_head(b))
    case Con{b, rest} False{} True{}:
      ident_dots_ok_go(rest, U32.is_eq(b, 46), True{})

def ot_after_ident_ok(ok: Bool, bs: List<&2, U32>, rest: List<&2, U32>, col: U32) -> OneTok:
  match ok:
    case True{}:
      OTOk{classify_kw(bs), rest, col}
    case False{}:
      OTErr{"lex error: invalid dotted name (each segment must start with a letter or _)"}

def ot_after_ident(o: ScanOut) -> OneTok:
  match o:
    case ScanOut{+bs, rest, col}:
      ot_after_ident_ok(ident_dots_ok_go(bs, False{}, True{}), bs, rest, col)

def pick_ot(c: Bool, a: OneTok, b: OneTok) -> OneTok:
  match c:
    case True{}:
      a
    case False{}:
      b

def lex_lt(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, Con{+b2, +r3}}:
      +c2 = U32.add(col, 2)
      +r2 : List<&2, U32> = Con{b2, r3}
      pick_ot(Bool.and(U32.is_eq(b1, 38), U32.is_eq(b2, 62)), OTOk{TKMin{}, r3, U32.add(col, 3)},
      pick_ot(U32.is_eq(b1, 45), OTOk{TKBind{}, r2, c2},
      pick_ot(U32.is_eq(b1, 61), OTOk{TKLe{}, r2, c2},
      pick_ot(U32.is_eq(b1, 62), OTOk{TKCons{}, r2, c2},
      pick_ot(U32.is_eq(b1, 60), OTOk{TKShl{}, r2, c2},
      OTOk{TKLt{}, Con{b1, r2}, U32.add(col, 1)})))))
    case Con{+b1, +r2}:
      +c2 = U32.add(col, 2)
      pick_ot(U32.is_eq(b1, 45), OTOk{TKBind{}, r2, c2},
      pick_ot(U32.is_eq(b1, 61), OTOk{TKLe{}, r2, c2},
      pick_ot(U32.is_eq(b1, 62), OTOk{TKCons{}, r2, c2},
      pick_ot(U32.is_eq(b1, 60), OTOk{TKShl{}, r2, c2},
      OTOk{TKLt{}, Con{b1, r2}, U32.add(col, 1)}))))
    case Nil{}:
      OTOk{TKLt{}, Nil{}, U32.add(col, 1)}

def lex_gt(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, +r2}:
      +c2 = U32.add(col, 2)
      pick_ot(U32.is_eq(b1, 61), OTOk{TKGe{}, r2, c2},
      pick_ot(U32.is_eq(b1, 62), OTOk{TKShr{}, r2, c2},
      OTOk{TKGt{}, Con{b1, r2}, U32.add(col, 1)}))
    case Nil{}:
      OTOk{TKGt{}, Nil{}, U32.add(col, 1)}

def lex_eq(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, +r2}:
      +c2 = U32.add(col, 2)
      pick_ot(U32.is_eq(b1, 61), OTOk{TKEqEq{}, r2, c2},
      pick_ot(U32.is_eq(b1, 62), OTOk{TKFatArrow{}, r2, c2},
      OTOk{TKEq{}, Con{b1, r2}, U32.add(col, 1)}))
    case Nil{}:
      OTOk{TKEq{}, Nil{}, U32.add(col, 1)}

def lex_bang(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, +r2}:
      pick_ot(U32.is_eq(b1, 61), OTOk{TKNeq{}, r2, U32.add(col, 2)},
      OTOk{TKBang{}, Con{b1, r2}, U32.add(col, 1)})
    case Nil{}:
      OTOk{TKBang{}, Nil{}, U32.add(col, 1)}

def lex_minus(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, +r2}:
      pick_ot(U32.is_eq(b1, 62), OTOk{TKArrow{}, r2, U32.add(col, 2)},
      OTOk{TKMinus{}, Con{b1, r2}, U32.add(col, 1)})
    case Nil{}:
      OTOk{TKMinus{}, Nil{}, U32.add(col, 1)}

def lex_plus(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, +r2}:
      pick_ot(U32.is_eq(b1, 43), OTOk{TKPlusPlus{}, r2, U32.add(col, 2)},
      OTOk{TKPlus{}, Con{b1, r2}, U32.add(col, 1)})
    case Nil{}:
      OTOk{TKPlus{}, Nil{}, U32.add(col, 1)}

def lex_amp(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, +r2}:
      +c2 = U32.add(col, 2)
      pick_ot(U32.is_eq(b1, 38), OTOk{TKAndAnd{}, r2, c2},
      pick_ot(U32.is_eq(b1, 48), OTOk{TKQua0{}, r2, c2},
      pick_ot(U32.is_eq(b1, 49), OTOk{TKQua1{}, r2, c2},
      pick_ot(U32.is_eq(b1, 50), OTOk{TKQua2{}, r2, c2},
      OTOk{TKAmp{}, Con{b1, r2}, U32.add(col, 1)}))))
    case Nil{}:
      OTOk{TKAmp{}, Nil{}, U32.add(col, 1)}

def lex_pipe(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, +r2}:
      pick_ot(U32.is_eq(b1, 124), OTOk{TKOrOr{}, r2, U32.add(col, 2)},
      OTOk{TKPipe{}, Con{b1, r2}, U32.add(col, 1)})
    case Nil{}:
      OTOk{TKPipe{}, Nil{}, U32.add(col, 1)}

def lex_dot(rest: List<&2, U32>, +col: U32) -> OneTok:
  match rest:
    case Con{+b1, Con{+b2, +r3}}:
      +c3 = U32.add(col, 3)
      pick_ot(Bool.and(U32.is_eq(b2, 46), U32.is_eq(b1, 124)), OTOk{TKBitOr{}, r3, c3},
      pick_ot(Bool.and(U32.is_eq(b2, 46), U32.is_eq(b1, 94)), OTOk{TKBitXor{}, r3, c3},
      pick_ot(Bool.and(U32.is_eq(b2, 46), U32.is_eq(b1, 38)), OTOk{TKBitAnd{}, r3, c3},
      OTErr{"lex error: unexpected '.'"})))
    case _:
      OTErr{"lex error: unexpected '.'"}

# Lazy binary ASCII dispatch for single/multi-char punctuators & literals
def lex_punct_hi(+b: U32, +rest: List<&2, U32>, +col: U32) -> OneTok:
  +c1 = U32.add(col, 1)
  pick_ot(U32.is_eq(b, 91), OTOk{TKLBrack{}, rest, c1},
  pick_ot(U32.is_eq(b, 92), OTOk{TKBackslash{}, rest, c1},
  pick_ot(U32.is_eq(b, 93), OTOk{TKRBrack{}, rest, c1},
  pick_ot(U32.is_eq(b, 94), OTOk{TKCaret{}, rest, c1},
  pick_ot(U32.is_eq(b, 123), OTOk{TKLBrace{}, rest, c1},
  pick_ot(U32.is_eq(b, 124), lex_pipe(rest, col),
  pick_ot(U32.is_eq(b, 125), OTOk{TKRBrace{}, rest, c1},
  pick_ot(U32.is_eq(b, 126), OTOk{TKTilde{}, rest, c1},
  OTErr{"lex error: unexpected character"}))))))))

def lex_punct_mid(+b: U32, +rest: List<&2, U32>, +col: U32) -> OneTok:
  +c1 = U32.add(col, 1)
  pick_ot(U32.is_eq(b, 58), OTOk{TKColon{}, rest, c1},
  pick_ot(U32.is_eq(b, 59), OTOk{TKSemi{}, rest, c1},
  pick_ot(U32.is_eq(b, 60), lex_lt(rest, col),
  pick_ot(U32.is_eq(b, 61), lex_eq(rest, col),
  pick_ot(U32.is_eq(b, 62), lex_gt(rest, col),
  pick_ot(U32.is_eq(b, 63), OTOk{TKQuest{}, rest, c1},
  pick_ot(U32.is_eq(b, 64), OTOk{TKAt{}, rest, c1},
  OTErr{"lex error: unexpected character"})))))))

def lex_punct_lo(+b: U32, +rest: List<&2, U32>, +col: U32) -> OneTok:
  +c1 = U32.add(col, 1)
  pick_ot(U32.is_eq(b, 33), lex_bang(rest, col),
  pick_ot(U32.is_eq(b, 37), OTOk{TKPercent{}, rest, c1},
  pick_ot(U32.is_eq(b, 38), lex_amp(rest, col),
  pick_ot(U32.is_eq(b, 40), OTOk{TKLPar{}, rest, c1},
  pick_ot(U32.is_eq(b, 41), OTOk{TKRPar{}, rest, c1},
  pick_ot(U32.is_eq(b, 42), OTOk{TKStar{}, rest, c1},
  pick_ot(U32.is_eq(b, 43), lex_plus(rest, col),
  pick_ot(U32.is_eq(b, 44), OTOk{TKComma{}, rest, c1},
  pick_ot(U32.is_eq(b, 45), lex_minus(rest, col),
  pick_ot(U32.is_eq(b, 46), lex_dot(rest, col),
  pick_ot(U32.is_eq(b, 47), OTOk{TKSlash{}, rest, c1},
  OTErr{"lex error: unexpected character"})))))))))))

def lex_punct_band2(is_mid: Bool, b: U32, rest: List<&2, U32>, col: U32) -> OneTok:
  match is_mid:
    case True{}:
      lex_punct_mid(b, rest, col)
    case False{}:
      lex_punct_hi(b, rest, col)

def lex_punct_band1(is_lo: Bool, +b: U32, rest: List<&2, U32>, col: U32) -> OneTok:
  match is_lo:
    case True{}:
      lex_punct_lo(b, rest, col)
    case False{}:
      lex_punct_band2(U32.is_lt(b, 65), b, rest, col)

def lex_quote_s(is_sq: Bool, +b: U32, rest: List<&2, U32>, +col: U32) -> OneTok:
  match is_sq:
    case True{}:
      ot_after_char(scan_char(rest, U32.add(col, 1)))
    case False{}:
      lex_punct_band1(U32.is_lt(b, 58), b, rest, col)

def lex_quote_d(is_dq: Bool, +b: U32, rest: List<&2, U32>, +col: U32) -> OneTok:
  match is_dq:
    case True{}:
      ot_after_str(str_loop(1000000n, STCont{rest, Nil{}, U32.add(col, 1)}))
    case False{}:
      lex_quote_s(U32.is_eq(b, 39), b, rest, col)

def lex_digit_if(is_d: Bool, +b: U32, rest: List<&2, U32>, col: U32) -> OneTok:
  match is_d:
    case True{}:
      ot_after_num(scan_num(Con{b, rest}, col))
    case False{}:
      lex_quote_d(U32.is_eq(b, 34), b, rest, col)

def lex_head_if(is_h: Bool, +b: U32, rest: List<&2, U32>, col: U32) -> OneTok:
  match is_h:
    case True{}:
      ot_after_ident(scan_ident(Con{b, rest}, col))
    case False{}:
      lex_digit_if(is_digit(b), b, rest, col)

# ---- Top-level Lexer Machine ----

type LexSt is Data:
  LXRun{bs: List<&2, U32>, line: U32, col: U32, after_nl: Bool, acc: List<&2, Tok>}
  LXDone{toks: List<&2, Tok>}
  LXErr{msg: String}

def lex_after_one(ot: OneTok, +line: U32, col: U32, anl: Bool, gl: Bool, acc: List<&2, Tok>) -> LexSt:
  match ot:
    case OTErr{msg}:
      LXErr{msg}
    case OTOk{kind, rest, next_col}:
      LXRun{rest, line, next_col, False{}, Con{Tok{kind, line, col, anl, gl}, acc}}

def lex_after_skip(so: SkipOut, acc: List<&2, Tok>) -> LexSt:
  match so:
    case SkipOut{Nil{}, line, col, anl, gl}:
      LXDone{rev_toks(Con{Tok{TKEof{}, line, col, anl, gl}, acc}, Nil{})}
    case SkipOut{Con{+b, rest}, +line, +col, anl, gl}:
      lex_after_one(lex_head_if(is_head(b), b, rest, col), line, col, anl, gl, acc)

def lex_go(fuel: Nat, st: LexSt) -> LexRes:
  match fuel:
    case 0n:
      LexErr{"lex error: out of fuel"}
    case 1n+f:
      match st:
        case LXDone{toks}:
          LexOk{toks}
        case LXErr{msg}:
          LexErr{msg}
        case LXRun{bs, line, col, anl, acc}:
          lex_go(f, lex_after_skip(skip_ws(bs, line, col, anl), acc))

def lex_bytes(bs: List<&2, U32>) -> LexRes:
  lex_go(10000000n, LXRun{bs, 1, 1, True{}, Nil{}})



