import Base

type NameEnt is Data:
  NameEnt{id: U32, bs: List<&2, U32>}

type Term is Data:
  TVar{i: U32}
  TRef{id: U32}
  TUniv{}
  TEmpty{}
  TUnit{}
  TUnitV{}
  TBool{}
  TBoolV{b: Bool}
  TIf{c: Term, t: Term, e: Term}
  TNat{}
  TZ{}
  TS{n: Term}
  TNatMat{s: Term, z: Term, sc: Term}
  TList{a: Term}
  TNil{}
  TCons{h: Term, t: Term}
  TListMat{s: Term, n: Term, c: Term}
  TPi{a: Term, b: Term}
  TLam{a: Maybe<&2, Term>, b: Term}
  TApp{f: Term, x: Term}
  TSig{a: Term, b: Term}
  TPair{a: Term, b: Term}
  TFst{t: Term}
  TSnd{t: Term}
  TAbsurd{t: Term}
  TLet{ty: Maybe<&2, Term>, v: Term, b: Term}
  TEq{ty: Term, a: Term, b: Term}
  TRefl{}
  TSym{p: Term}
  TTrans{p: Term, q: Term}
  TFunExt{h: Term}
  TUa{f: Term, g: Term, s: Term, r: Term}
  THCast{p: Term, x: Term}
  TAp{f: Term, p: Term}

type Def is Data:
  Def{id: U32, arity: U32, ty: Term, body: Term}

type Prog is Data:
  Prog{defs: List<&2, Def>, evals: List<&2, Term>, names: List<&2, NameEnt>}
def pick_u32(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}: a
    case False{}: b
def pick_term(c: Bool, a: Term, b: Term) -> Term:
  match c:
    case True{}: a
    case False{}: b
def pick_str(c: Bool, a: String, b: String) -> String:
  match c:
    case True{}: a
    case False{}: b
def pick_opt_u32(c: Bool, a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match c:
    case True{}: a
    case False{}: b
def pick_opt_def(c: Bool, a: Maybe<&2, Def>, b: Maybe<&2, Def>) -> Maybe<&2, Def>:
  match c:
    case True{}: a
    case False{}: b
def u32_max(+a: U32, +b: U32) -> U32:
  pick_u32(U32.is_ge(a, b), a, b)
def bytes_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Con{a, rs} Con{b, qs}: Bool.and(U32.is_eq(a, b), bytes_eq(rs, qs))
    case _ _: False{}
def bytes_to_chars(bs: List<&2, U32>) -> List<&2, Char>:
  match bs:
    case Nil{}: Nil{}
    case Con{b, rest}: Con{Char.from_u32(b), bytes_to_chars(rest)}
def bytes_to_str(bs: List<&2, U32>) -> String:
  String.from_list(bytes_to_chars(bs))
def str_to_bytes_go(cs: List<&2, Char>) -> List<&2, U32>:
  match cs:
    case Nil{}: Nil{}
    case Con{c, rest}: Con{Char.to_u32(c), str_to_bytes_go(rest)}
def str_to_bytes(s: String) -> List<&2, U32>:
  str_to_bytes_go(String.to_list(s))
def bytes_is(bs: List<&2, U32>, s: String) -> Bool:
  bytes_eq(bs, str_to_bytes(s))
def u32_to_str_go(fuel: Nat, +n: U32, +acc: List<&2, Char>) -> String:
  match fuel:
    case 0n: String.from_list(acc)
    case 1n+f:
      pick_str(U32.is_zero(n), String.from_list(acc),
        u32_to_str_go(f, U32.div(n, 10), Con{Char.from_u32(U32.add(48, U32.mod(n, 10))), acc}))
def u32_to_str(+n: U32) -> String:
  pick_str(U32.is_zero(n), "0", u32_to_str_go(12n, n, Nil{}))
def name_of(names: List<&2, NameEnt>, +id: U32) -> String:
  match names:
    case Nil{}: String.append("#", u32_to_str(id))
    case Con{NameEnt{nid, bs}, rest}: pick_str(U32.is_eq(nid, id), bytes_to_str(bs), name_of(rest, id))
def find_name(names: List<&2, NameEnt>, +bs: List<&2, U32>) -> Maybe<&2, U32>:
  match names:
    case Nil{}: None{}
    case Con{NameEnt{nid, nbs}, rest}: pick_opt_u32(bytes_eq(nbs, bs), Some{nid}, find_name(rest, bs))
def find_def(defs: List<&2, Def>, +id: U32) -> Maybe<&2, Def>:
  match defs:
    case Nil{}: None{}
    case Con{+d, rest}:
      Def{did, _, _, _} = d
      pick_opt_def(U32.is_eq(did, id), Some{d}, find_def(rest, id))
def list_len_defs(ds: List<&2, Def>) -> U32:
  match ds:
    case Nil{}: 0
    case Con{_, rest}: U32.add(1, list_len_defs(rest))

# ---- De Bruijn shift & substitution (unified single traversal) ----

type VarOp is Data:
  VOShift{d: U32}
  VOSub{s: Term}
  VOKeep{s: Term}
def apply_var_op(+i: U32, +c: U32, op: VarOp) -> Term:
  match op:
    case VOShift{d}: TVar{pick_u32(U32.is_lt(i, c), i, U32.add(i, d))}
    case VOSub{s}: pick_term(U32.is_lt(i, c), TVar{i}, pick_term(U32.is_eq(i, c), s, TVar{U32.sub(i, 1)}))
    case VOKeep{s}: pick_term(U32.is_eq(i, c), s, TVar{i})
def shift_raw(t: Term, +d: U32, +c: U32) -> Term:
  match t:
    case TVar{+i}: TVar{pick_u32(U32.is_lt(i, c), i, U32.add(i, d))}
    case TIf{k, th, el}: TIf{shift_raw(k, d, c), shift_raw(th, d, c), shift_raw(el, d, c)}
    case TS{n}: TS{shift_raw(n, d, c)}
    case TNatMat{s, z, sc}: TNatMat{shift_raw(s, d, c), shift_raw(z, d, c), shift_raw(sc, d, U32.add(c, 1))}
    case TList{a}: TList{shift_raw(a, d, c)}
    case TCons{h, tl}: TCons{shift_raw(h, d, c), shift_raw(tl, d, c)}
    case TListMat{s, n, cl}: TListMat{shift_raw(s, d, c), shift_raw(n, d, c), shift_raw(cl, d, U32.add(c, 2))}
    case TPi{a, b}: TPi{shift_raw(a, d, c), shift_raw(b, d, U32.add(c, 1))}
    case TLam{ma, b}:
      match ma:
        case None{}: TLam{None{}, shift_raw(b, d, U32.add(c, 1))}
        case Some{at}: TLam{Some{shift_raw(at, d, c)}, shift_raw(b, d, U32.add(c, 1))}
    case TApp{f, x}: TApp{shift_raw(f, d, c), shift_raw(x, d, c)}
    case TSig{a, b}: TSig{shift_raw(a, d, c), shift_raw(b, d, U32.add(c, 1))}
    case TPair{a, b}: TPair{shift_raw(a, d, c), shift_raw(b, d, c)}
    case TFst{x}: TFst{shift_raw(x, d, c)}
    case TSnd{x}: TSnd{shift_raw(x, d, c)}
    case TAbsurd{x}: TAbsurd{shift_raw(x, d, c)}
    case TLet{mt, v, b}:
      match mt:
        case None{}: TLet{None{}, shift_raw(v, d, c), shift_raw(b, d, U32.add(c, 1))}
        case Some{lt}: TLet{Some{shift_raw(lt, d, c)}, shift_raw(v, d, c), shift_raw(b, d, U32.add(c, 1))}
    case TEq{ty, a, b}: TEq{shift_raw(ty, d, c), shift_raw(a, d, c), shift_raw(b, d, c)}
    case TSym{p}: TSym{shift_raw(p, d, c)}
    case TTrans{p, q}: TTrans{shift_raw(p, d, c), shift_raw(q, d, c)}
    case TFunExt{h}: TFunExt{shift_raw(h, d, c)}
    case TUa{f, g, s, r}: TUa{shift_raw(f, d, c), shift_raw(g, d, c), shift_raw(s, d, c), shift_raw(r, d, c)}
    case THCast{p, x}: THCast{shift_raw(p, d, c), shift_raw(x, d, c)}
    case TAp{f, p}: TAp{shift_raw(f, d, c), shift_raw(p, d, c)}
    case other: other
def bump_op(k: U32, op: VarOp) -> VarOp:
  match op:
    case VOShift{d}: VOShift{d}
    case VOSub{s}: VOSub{shift_raw(s, k, 0)}
    case VOKeep{s}: VOKeep{shift_raw(s, k, 0)}
def walk_var(t: Term, +c: U32, +op: VarOp) -> Term:
  match t:
    case TVar{i}: apply_var_op(i, c, op)
    case TIf{k, th, el}: TIf{walk_var(k, c, op), walk_var(th, c, op), walk_var(el, c, op)}
    case TS{n}: TS{walk_var(n, c, op)}
    case TNatMat{s, z, sc}: TNatMat{walk_var(s, c, op), walk_var(z, c, op), walk_var(sc, U32.add(c, 1), bump_op(1, op))}
    case TList{a}: TList{walk_var(a, c, op)}
    case TCons{h, tl}: TCons{walk_var(h, c, op), walk_var(tl, c, op)}
    case TListMat{s, n, cl}: TListMat{walk_var(s, c, op), walk_var(n, c, op), walk_var(cl, U32.add(c, 2), bump_op(2, op))}
    case TPi{a, b}: TPi{walk_var(a, c, op), walk_var(b, U32.add(c, 1), bump_op(1, op))}
    case TLam{ma, b}:
      match ma:
        case None{}: TLam{None{}, walk_var(b, U32.add(c, 1), bump_op(1, op))}
        case Some{at}: TLam{Some{walk_var(at, c, op)}, walk_var(b, U32.add(c, 1), bump_op(1, op))}
    case TApp{f, x}: TApp{walk_var(f, c, op), walk_var(x, c, op)}
    case TSig{a, b}: TSig{walk_var(a, c, op), walk_var(b, U32.add(c, 1), bump_op(1, op))}
    case TPair{a, b}: TPair{walk_var(a, c, op), walk_var(b, c, op)}
    case TFst{x}: TFst{walk_var(x, c, op)}
    case TSnd{x}: TSnd{walk_var(x, c, op)}
    case TAbsurd{x}: TAbsurd{walk_var(x, c, op)}
    case TLet{mt, v, b}:
      match mt:
        case None{}: TLet{None{}, walk_var(v, c, op), walk_var(b, U32.add(c, 1), bump_op(1, op))}
        case Some{lt}: TLet{Some{walk_var(lt, c, op)}, walk_var(v, c, op), walk_var(b, U32.add(c, 1), bump_op(1, op))}
    case TEq{ty, a, b}: TEq{walk_var(ty, c, op), walk_var(a, c, op), walk_var(b, c, op)}
    case TSym{p}: TSym{walk_var(p, c, op)}
    case TTrans{p, q}: TTrans{walk_var(p, c, op), walk_var(q, c, op)}
    case TFunExt{h}: TFunExt{walk_var(h, c, op)}
    case TUa{f, g, s, r}: TUa{walk_var(f, c, op), walk_var(g, c, op), walk_var(s, c, op), walk_var(r, c, op)}
    case THCast{p, x}: THCast{walk_var(p, c, op), walk_var(x, c, op)}
    case TAp{f, p}: TAp{walk_var(f, c, op), walk_var(p, c, op)}
    case other: other
def shift(t: Term, d: U32, c: U32) -> Term:
  shift_raw(t, d, c)
def subst(t: Term, j: U32, s: Term) -> Term:
  walk_var(t, j, VOSub{s})
def subst_keep(t: Term, j: U32, s: Term) -> Term:
  walk_var(t, j, VOKeep{s})
def inst1(body: Term, arg: Term) -> Term:
  subst(body, 0, arg)
def inst2(body: Term, h: Term, t: Term) -> Term:
  inst1(inst1(body, shift(t, 1, 0)), h)

# ---- Pretty Printer ----
def nat_val_go(t: Term, acc: U32) -> Maybe<&2, U32>:
  match t:
    case TZ{}: Some{acc}
    case TS{n}: nat_val_go(n, U32.add(acc, 1))
    case _: None{}
def is_proper_list(t: Term) -> Bool:
  match t:
    case TNil{}: True{}
    case TCons{_, tl}: is_proper_list(tl)
    case _: False{}
def pp_nat_or(m: Maybe<&2, U32>, fallback: String) -> String:
  match m:
    case Some{k}: u32_to_str(k)
    case None{}: fallback
def pp_go(+fuel: Nat, +names: List<&2, NameEnt>, in_list: Bool, t: Term) -> String:
  match fuel:
    case 0n: "..."
    case 1n+f:
      match in_list:
        case True{}:
          match t:
            case TNil{}: ""
            case TCons{h, tl}:
              match tl:
                case TNil{}: pp_go(f, names, False{}, h)
                case tl2: String.concat(Con{pp_go(f, names, False{}, h), Con{", ", Con{pp_go(f, names, True{}, tl2), Nil{}}}})
            case other: pp_go(f, names, False{}, other)
        case False{}:
          match t:
            case TVar{i}: String.append("$", u32_to_str(i))
            case TRef{id}: name_of(names, id)
            case TUniv{}: "Univ"
            case TEmpty{}: "Empty"
            case TUnit{}: "Unit"
            case TUnitV{}: "()"
            case TBool{}: "Bool"
            case TBoolV{True{}}: "True"
            case TBoolV{False{}}: "False"
            case TIf{c, th, el}:
              String.concat(Con{"if ", Con{pp_go(f, names, False{}, c), Con{" then ", Con{pp_go(f, names, False{}, th), Con{" else ", Con{pp_go(f, names, False{}, el), Nil{}}}}}}})
            case TNat{}: "Nat"
            case TZ{}: "0"
            case TS{+n}: pp_nat_or(nat_val_go(n, 1), String.concat(Con{"S(", Con{pp_go(f, names, False{}, n), Con{")", Nil{}}}}))
            case TNatMat{s, _, _}: String.concat(Con{"match(", Con{pp_go(f, names, False{}, s), Con{")", Nil{}}}})
            case TList{a}: String.concat(Con{"List(", Con{pp_go(f, names, False{}, a), Con{")", Nil{}}}})
            case TNil{}: "[]"
            case TCons{+h, +tl}:
              pick_str(is_proper_list(tl),
                String.concat(Con{"[", Con{pp_go(f, names, True{}, TCons{h, tl}), Con{"]", Nil{}}}}),
                String.concat(Con{"Cons(", Con{pp_go(f, names, False{}, h), Con{", ", Con{pp_go(f, names, False{}, tl), Con{")", Nil{}}}}}}))
            case TListMat{s, _, _}: String.concat(Con{"match(", Con{pp_go(f, names, False{}, s), Con{")", Nil{}}}})
            case TPi{a, b}:
              String.concat(Con{"(", Con{pp_go(f, names, False{}, a), Con{" -> ", Con{pp_go(f, names, False{}, b), Con{")", Nil{}}}}}})
            case TLam{_, b}: String.concat(Con{"(\\_ => ", Con{pp_go(f, names, False{}, b), Con{")", Nil{}}}})
            case TApp{fn_t, x}:
              String.concat(Con{pp_go(f, names, False{}, fn_t), Con{"(", Con{pp_go(f, names, False{}, x), Con{")", Nil{}}}}})
            case TSig{a, b}:
              String.concat(Con{"Sigma(", Con{pp_go(f, names, False{}, a), Con{", ", Con{pp_go(f, names, False{}, b), Con{")", Nil{}}}}}})
            case TPair{a, b}:
              String.concat(Con{"(", Con{pp_go(f, names, False{}, a), Con{", ", Con{pp_go(f, names, False{}, b), Con{")", Nil{}}}}}})
            case TFst{x}: String.concat(Con{"fst(", Con{pp_go(f, names, False{}, x), Con{")", Nil{}}}})
            case TSnd{x}: String.concat(Con{"snd(", Con{pp_go(f, names, False{}, x), Con{")", Nil{}}}})
            case TAbsurd{x}: String.concat(Con{"absurd(", Con{pp_go(f, names, False{}, x), Con{")", Nil{}}}})
            case TLet{_, v, b}:
              String.concat(Con{"let ", Con{pp_go(f, names, False{}, v), Con{"; ", Con{pp_go(f, names, False{}, b), Nil{}}}}})
            case TEq{ty, a, b}:
              String.concat(Con{"Eq(", Con{pp_go(f, names, False{}, ty), Con{", ", Con{pp_go(f, names, False{}, a), Con{", ", Con{pp_go(f, names, False{}, b), Con{")", Nil{}}}}}}}})
            case TRefl{}: "refl"
            case TSym{p}: String.concat(Con{"sym(", Con{pp_go(f, names, False{}, p), Con{")", Nil{}}}})
            case TTrans{p, q}:
              String.concat(Con{"trans(", Con{pp_go(f, names, False{}, p), Con{", ", Con{pp_go(f, names, False{}, q), Con{")", Nil{}}}}}})
            case TFunExt{h}: String.concat(Con{"funext(", Con{pp_go(f, names, False{}, h), Con{")", Nil{}}}})
            case TUa{fn1, fn2, _, _}:
              String.concat(Con{"ua(", Con{pp_go(f, names, False{}, fn1), Con{", ", Con{pp_go(f, names, False{}, fn2), Con{", ...)", Nil{}}}}}})
            case THCast{p, x}:
              String.concat(Con{"hcast(", Con{pp_go(f, names, False{}, p), Con{", ", Con{pp_go(f, names, False{}, x), Con{")", Nil{}}}}}})
            case TAp{fn_t, p}:
              String.concat(Con{"ap(", Con{pp_go(f, names, False{}, fn_t), Con{", ", Con{pp_go(f, names, False{}, p), Con{")", Nil{}}}}}})
def pp_term(names: List<&2, NameEnt>, t: Term) -> String:
  pp_go(500n, names, False{}, t)

# ---- Lexer ----

type Tok is Data:
  TkId{bs: List<&2, U32>}
  TkNum{n: U32}
  TkLP{}
  TkRP{}
  TkLB{}
  TkRB{}
  TkLC{}
  TkRC{}
  TkCol{}
  TkSemi{}
  TkCom{}
  TkEq{}
  TkArr{}
  TkFat{}
  TkStar{}
  TkLam{}
  TkEOF{}
def is_ws(+b: U32) -> Bool:
  Bool.or(U32.is_eq(b, 32), Bool.or(U32.is_eq(b, 9), Bool.or(U32.is_eq(b, 10), U32.is_eq(b, 13))))
def is_dig(+b: U32) -> Bool:
  Bool.and(U32.is_ge(b, 48), U32.is_le(b, 57))
def is_id0(+b: U32) -> Bool:
  Bool.or(Bool.and(U32.is_ge(b, 65), U32.is_le(b, 90)),
    Bool.or(Bool.and(U32.is_ge(b, 97), U32.is_le(b, 122)), U32.is_eq(b, 95)))
def is_idc(+b: U32) -> Bool:
  Bool.or(is_id0(b), is_dig(b))
def skip_line_if(nl: Bool, rest: List<&2, U32>, go_rest: List<&2, U32>) -> List<&2, U32>:
  match nl:
    case True{}: rest
    case False{}: go_rest
def skip_line(bs: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}: Nil{}
    case Con{b, +rest}: skip_line_if(U32.is_eq(b, 10), rest, skip_line(rest))

type IdScan is Data:
  IdScan{id: List<&2, U32>, rest: List<&2, U32>}
def scan_id_if(ok: Bool, b: U32, rest: List<&2, U32>, sub: IdScan) -> IdScan:
  match ok:
    case True{}:
      match sub:
        case IdScan{cs, rem}: IdScan{Con{b, cs}, rem}
    case False{}: IdScan{Nil{}, Con{b, rest}}
def scan_id(bs: List<&2, U32>) -> IdScan:
  match bs:
    case Nil{}: IdScan{Nil{}, Nil{}}
    case Con{+b, +rest}: scan_id_if(is_idc(b), b, rest, scan_id(rest))

type NumScan is Data:
  NumScan{n: U32, rest: List<&2, U32>}
def scan_num_if(ok: Bool, b: U32, rest: List<&2, U32>, acc: U32, sub: NumScan) -> NumScan:
  match ok:
    case True{}: sub
    case False{}: NumScan{acc, Con{b, rest}}
def scan_num(bs: List<&2, U32>, +acc: U32) -> NumScan:
  match bs:
    case Nil{}: NumScan{acc, Nil{}}
    case Con{+b, +rest}: scan_num_if(is_dig(b), b, rest, acc, scan_num(rest, U32.add(U32.mul(acc, 10), U32.sub(b, 48))))

type LexStep is Data:
  LSkip{rem: List<&2, U32>}
  LEmit{tok: Tok, rem: List<&2, U32>}
def pick_ls(c: Bool, a: LexStep, b: LexStep) -> LexStep:
  match c:
    case True{}: a
    case False{}: b
def lex_after_eq(rest: List<&2, U32>) -> LexStep:
  match rest:
    case Con{62, r2}: LEmit{TkFat{}, r2}
    case r: LEmit{TkEq{}, r}
def lex_after_dash(rest: List<&2, U32>) -> LexStep:
  match rest:
    case Con{62, r2}: LEmit{TkArr{}, r2}
    case r: LSkip{r}
def lex_punct(+b: U32, +rest: List<&2, U32>) -> LexStep:
  pick_ls(U32.is_eq(b, 40), LEmit{TkLP{}, rest},
  pick_ls(U32.is_eq(b, 41), LEmit{TkRP{}, rest},
  pick_ls(U32.is_eq(b, 91), LEmit{TkLB{}, rest},
  pick_ls(U32.is_eq(b, 93), LEmit{TkRB{}, rest},
  pick_ls(U32.is_eq(b, 123), LEmit{TkLC{}, rest},
  pick_ls(U32.is_eq(b, 125), LEmit{TkRC{}, rest},
  pick_ls(U32.is_eq(b, 58), LEmit{TkCol{}, rest},
  pick_ls(U32.is_eq(b, 59), LEmit{TkSemi{}, rest},
  pick_ls(U32.is_eq(b, 44), LEmit{TkCom{}, rest},
  pick_ls(U32.is_eq(b, 42), LEmit{TkStar{}, rest},
  pick_ls(U32.is_eq(b, 92), LEmit{TkLam{}, rest},
  pick_ls(U32.is_eq(b, 61), lex_after_eq(rest),
  pick_ls(U32.is_eq(b, 45), lex_after_dash(rest), LSkip{rest})))))))))))))
def lex_id_emit(b: U32, sc: IdScan) -> LexStep:
  match sc:
    case IdScan{cs, rem}: LEmit{TkId{Con{b, cs}}, rem}
def lex_num_emit(sc: NumScan) -> LexStep:
  match sc:
    case NumScan{n, rem}: LEmit{TkNum{n}, rem}
def lex_one(+b: U32, +rest: List<&2, U32>) -> LexStep:
  pick_ls(is_ws(b), LSkip{rest},
  pick_ls(U32.is_eq(b, 35), LSkip{skip_line(rest)},
  pick_ls(is_id0(b), lex_id_emit(b, scan_id(rest)),
  pick_ls(is_dig(b), lex_num_emit(scan_num(rest, U32.sub(b, 48))),
    lex_punct(b, rest)))))

type LexMach is Data:
  LMRun{bs: List<&2, U32>, acc: List<&2, Tok>}
def rev_toks(xs: List<&2, Tok>, acc: List<&2, Tok>) -> List<&2, Tok>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: rev_toks(rest, Con{x, acc})
def lex_apply_step(st: LexStep, acc: List<&2, Tok>) -> LexMach:
  match st:
    case LSkip{rem}: LMRun{rem, acc}
    case LEmit{tok, rem}: LMRun{rem, Con{tok, acc}}
def lex_loop(fuel: Nat, st: LexMach) -> List<&2, Tok>:
  match fuel:
    case 0n:
      LMRun{_, acc} = st
      rev_toks(Con{TkEOF{}, acc}, Nil{})
    case 1n+f:
      match st:
        case LMRun{Nil{}, acc}: rev_toks(Con{TkEOF{}, acc}, Nil{})
        case LMRun{Con{b, rest}, acc}: lex_loop(f, lex_apply_step(lex_one(b, rest), acc))

# ---- CEK Expression Parser ----
def mk_nat_go(fuel: Nat, +n: U32) -> Term:
  match fuel:
    case 0n: TZ{}
    case 1n+f: pick_term(U32.is_zero(n), TZ{}, TS{mk_nat_go(f, U32.sub(n, 1))})
def mk_nat(+n: U32) -> Term:
  mk_nat_go(U32.to_nat(n), n)
def find_local(env: List<&2, List<&2, U32>>, +bs: List<&2, U32>, +idx: U32) -> Maybe<&2, U32>:
  match env:
    case Nil{}: None{}
    case Con{v, rest}: pick_opt_u32(bytes_eq(v, bs), Some{idx}, find_local(rest, bs, U32.add(idx, 1)))

type PK is Data:
  PKLam{env: List<&2, List<&2, U32>>, ma: Maybe<&2, Term>}
  PKLamTy{v: List<&2, U32>, env: List<&2, List<&2, U32>>}
  PKPiA{v: List<&2, U32>, env: List<&2, List<&2, U32>>}
  PKPiB{a: Term}
  PKArr{env: List<&2, List<&2, U32>>}
  PKArrB{a: Term}
  PKIfC{env: List<&2, List<&2, U32>>}
  PKIfT{c: Term, env: List<&2, List<&2, U32>>}
  PKIfE{c: Term, th: Term}
  PKLetTy{v: List<&2, U32>, env: List<&2, List<&2, U32>>}
  PKLetV{v: List<&2, U32>, mt: Maybe<&2, Term>, env: List<&2, List<&2, U32>>}
  PKLetB{mt: Maybe<&2, Term>, val: Term}
  PKMatS{env: List<&2, List<&2, U32>>}
  PKNatZ{s: Term, env: List<&2, List<&2, U32>>}
  PKNatS{s: Term, z: Term}
  PKListN{s: Term, env: List<&2, List<&2, U32>>}
  PKListC{s: Term, n: Term}
  PKAppTail{env: List<&2, List<&2, U32>>}
  PKCallArg{hd: Term, env: List<&2, List<&2, U32>>}
  PKListItem{acc: List<&2, Term>, env: List<&2, List<&2, U32>>}
  PKParen{env: List<&2, List<&2, U32>>}
  PKPairB{a: Term}
  PKBuiltin{tag: U32, rem_args: U32, acc: List<&2, Term>, env: List<&2, List<&2, U32>>}
  PKSigA{v: List<&2, U32>, env: List<&2, List<&2, U32>>}
  PKSigB{a: Term}
  PKReflArg{}

type PSt is Data:
  PExpr{env: List<&2, List<&2, U32>>, toks: List<&2, Tok>, ks: List<&2, PK>}
  PAtom{env: List<&2, List<&2, U32>>, toks: List<&2, Tok>, ks: List<&2, PK>}
  PRet{t: Term, toks: List<&2, Tok>, ks: List<&2, PK>}
  PDone{t: Term, rem: List<&2, Tok>}
  PFail{msg: String}
def pick_pst(c: Bool, a: PSt, b: PSt) -> PSt:
  match c:
    case True{}: a
    case False{}: b
def build_list_rev(xs: List<&2, Term>, acc: Term) -> Term:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: build_list_rev(rest, TCons{x, acc})
def mk_builtin(+tag: U32, rev_args: List<&2, Term>) -> Term:
  match rev_args:
    case Con{+x, Nil{}}:
      pick_term(U32.is_eq(tag, 1), TS{x},
      pick_term(U32.is_eq(tag, 2), TList{x},
      pick_term(U32.is_eq(tag, 3), TFst{x},
      pick_term(U32.is_eq(tag, 4), TSnd{x},
      pick_term(U32.is_eq(tag, 5), TAbsurd{x},
      pick_term(U32.is_eq(tag, 6), TSym{x}, TFunExt{x}))))))
    case Con{+b, Con{+a, Nil{}}}:
      pick_term(U32.is_eq(tag, 8), TCons{a, b},
      pick_term(U32.is_eq(tag, 9), TTrans{a, b},
      pick_term(U32.is_eq(tag, 10), THCast{a, b}, TAp{a, b})))
    case Con{b, Con{a, Con{ty, Nil{}}}}: TEq{ty, a, b}
    case Con{r, Con{sv, Con{g, Con{f, Nil{}}}}}: TUa{f, g, sv, r}
    case _: TUnitV{}
def expect_lp_bi(tag: U32, arity: U32, +env: List<&2, List<&2, U32>>, rest: List<&2, Tok>, ks: List<&2, PK>) -> PSt:
  match rest:
    case Con{TkLP{}, r2}: PExpr{env, r2, Con{PKBuiltin{tag, arity, Nil{}, env}, ks}}
    case _: PFail{"expected '(' after builtin"}
def expect_lp_sigma(+env: List<&2, List<&2, U32>>, rest: List<&2, Tok>, ks: List<&2, PK>) -> PSt:
  match rest:
    case Con{TkLP{}, Con{TkId{v}, Con{TkCol{}, r2}}}: PExpr{env, r2, Con{PKSigA{v, env}, ks}}
    case _: PFail{"expected 'Sigma(x: A, B)'"}
def handle_refl(env: List<&2, List<&2, U32>>, rest: List<&2, Tok>, ks: List<&2, PK>) -> PSt:
  match rest:
    case Con{TkLP{}, r2}: PExpr{env, r2, Con{PKReflArg{}, ks}}
    case r: PRet{TRefl{}, r, ks}
def resolve_ref(m: Maybe<&2, U32>, bs: List<&2, U32>, rest: List<&2, Tok>, ks: List<&2, PK>) -> PSt:
  match m:
    case Some{did}: PRet{TRef{did}, rest, ks}
    case None{}: PFail{String.append("unbound identifier: ", bytes_to_str(bs))}
def resolve_local(m: Maybe<&2, U32>, names: List<&2, NameEnt>, +bs: List<&2, U32>, rest: List<&2, Tok>, ks: List<&2, PK>) -> PSt:
  match m:
    case Some{idx}: PRet{TVar{idx}, rest, ks}
    case None{}: resolve_ref(find_name(names, bs), bs, rest, ks)
def step_atom_id(+names: List<&2, NameEnt>, +env: List<&2, List<&2, U32>>, +bs: List<&2, U32>, +rest: List<&2, Tok>, +ks: List<&2, PK>) -> PSt:
  pick_pst(Bool.or(bytes_is(bs, "Type"), bytes_is(bs, "Univ")), PRet{TUniv{}, rest, ks},
  pick_pst(bytes_is(bs, "Empty"), PRet{TEmpty{}, rest, ks},
  pick_pst(bytes_is(bs, "Unit"), PRet{TUnit{}, rest, ks},
  pick_pst(bytes_is(bs, "Bool"), PRet{TBool{}, rest, ks},
  pick_pst(bytes_is(bs, "True"), PRet{TBoolV{True{}}, rest, ks},
  pick_pst(bytes_is(bs, "False"), PRet{TBoolV{False{}}, rest, ks},
  pick_pst(bytes_is(bs, "Nat"), PRet{TNat{}, rest, ks},
  pick_pst(bytes_is(bs, "Z"), PRet{TZ{}, rest, ks},
  pick_pst(bytes_is(bs, "Nil"), PRet{TNil{}, rest, ks},
  pick_pst(bytes_is(bs, "refl"), handle_refl(env, rest, ks),
  pick_pst(bytes_is(bs, "S"), expect_lp_bi(1, 1, env, rest, ks),
  pick_pst(bytes_is(bs, "List"), expect_lp_bi(2, 1, env, rest, ks),
  pick_pst(bytes_is(bs, "fst"), expect_lp_bi(3, 1, env, rest, ks),
  pick_pst(bytes_is(bs, "snd"), expect_lp_bi(4, 1, env, rest, ks),
  pick_pst(bytes_is(bs, "absurd"), expect_lp_bi(5, 1, env, rest, ks),
  pick_pst(bytes_is(bs, "sym"), expect_lp_bi(6, 1, env, rest, ks),
  pick_pst(bytes_is(bs, "funext"), expect_lp_bi(7, 1, env, rest, ks),
  pick_pst(bytes_is(bs, "Cons"), expect_lp_bi(8, 2, env, rest, ks),
  pick_pst(bytes_is(bs, "trans"), expect_lp_bi(9, 2, env, rest, ks),
  pick_pst(bytes_is(bs, "hcast"), expect_lp_bi(10, 2, env, rest, ks),
  pick_pst(bytes_is(bs, "ap"), expect_lp_bi(11, 2, env, rest, ks),
  pick_pst(bytes_is(bs, "Sigma"), expect_lp_sigma(env, rest, ks),
  pick_pst(bytes_is(bs, "Eq"), expect_lp_bi(12, 3, env, rest, ks),
  pick_pst(bytes_is(bs, "ua"), expect_lp_bi(13, 4, env, rest, ks),
    resolve_local(find_local(env, bs, 0), names, bs, rest, ks)))))))))))))))))))))))))
def step_fun_kw(+env: List<&2, List<&2, U32>>, rest: List<&2, Tok>, ks: List<&2, PK>) -> PSt:
  match rest:
    case Con{TkLP{}, Con{TkId{v}, Con{TkRP{}, Con{TkFat{}, r2}}}}: PExpr{Con{v, env}, r2, Con{PKLam{env, None{}}, ks}}
    case Con{TkLP{}, Con{TkId{v}, Con{TkCol{}, r2}}}: PExpr{env, r2, Con{PKLamTy{v, env}, ks}}
    case _: PFail{"invalid fun syntax"}
def step_pi_kw(+env: List<&2, List<&2, U32>>, rest: List<&2, Tok>, ks: List<&2, PK>) -> PSt:
  match rest:
    case Con{TkLP{}, Con{TkId{v}, Con{TkCol{}, r2}}}: PExpr{env, r2, Con{PKPiA{v, env}, ks}}
    case _: PFail{"expected 'Pi(x: A) -> B'"}
def step_let_kw(+env: List<&2, List<&2, U32>>, rest: List<&2, Tok>, ks: List<&2, PK>) -> PSt:
  match rest:
    case Con{TkId{v}, Con{TkEq{}, r2}}: PExpr{env, r2, Con{PKLetV{v, None{}, env}, ks}}
    case Con{TkId{v}, Con{TkCol{}, r2}}: PExpr{env, r2, Con{PKLetTy{v, env}, ks}}
    case _: PFail{"invalid let syntax"}
def step_expr_id(+env: List<&2, List<&2, U32>>, +bs: List<&2, U32>, +rest: List<&2, Tok>, +ks: List<&2, PK>) -> PSt:
  pick_pst(bytes_is(bs, "fun"), step_fun_kw(env, rest, ks),
  pick_pst(Bool.or(bytes_is(bs, "Pi"), bytes_is(bs, "forall")), step_pi_kw(env, rest, ks),
  pick_pst(bytes_is(bs, "if"), PExpr{env, rest, Con{PKIfC{env}, ks}},
  pick_pst(bytes_is(bs, "let"), step_let_kw(env, rest, ks),
  pick_pst(bytes_is(bs, "match"), PExpr{env, rest, Con{PKMatS{env}, ks}},
    PAtom{env, Con{TkId{bs}, rest}, Con{PKAppTail{env}, Con{PKArr{env}, ks}}})))))
def step_ret_k(k: PK, toks: List<&2, Tok>, +t: Term, +ks: List<&2, PK>) -> PSt:
  match k:
    case PKLam{_, ma}: PRet{TLam{ma, t}, toks, ks}
    case PKLamTy{v, +env}:
      match toks:
        case Con{TkRP{}, Con{TkFat{}, r2}}: PExpr{Con{v, env}, r2, Con{PKLam{env, Some{t}}, ks}}
        case _: PFail{"expected ') =>' after lambda param type"}
    case PKPiA{v, env}:
      match toks:
        case Con{TkRP{}, Con{TkArr{}, r2}}: PExpr{Con{v, env}, r2, Con{PKPiB{t}, ks}}
        case _: PFail{"expected ') ->' in Pi"}
    case PKPiB{a}: PRet{TPi{a, t}, toks, ks}
    case PKArr{env}:
      match toks:
        case Con{TkArr{}, r2}: PExpr{env, r2, Con{PKArrB{t}, ks}}
        case r: PRet{t, r, ks}
    case PKArrB{a}: PRet{TPi{a, shift(t, 1, 0)}, toks, ks}
    case PKIfC{+env}:
      match toks:
        case Con{TkId{kw}, r2}: pick_pst(bytes_is(kw, "then"), PExpr{env, r2, Con{PKIfT{t, env}, ks}}, PFail{"expected 'then'"})
        case _: PFail{"expected 'then'"}
    case PKIfT{c, env}:
      match toks:
        case Con{TkId{kw}, r2}: pick_pst(bytes_is(kw, "else"), PExpr{env, r2, Con{PKIfE{c, t}, ks}}, PFail{"expected 'else'"})
        case _: PFail{"expected 'else'"}
    case PKIfE{c, th}: PRet{TIf{c, th, t}, toks, ks}
    case PKLetTy{v, +env}:
      match toks:
        case Con{TkEq{}, r2}: PExpr{env, r2, Con{PKLetV{v, Some{t}, env}, ks}}
        case _: PFail{"expected '=' in let"}
    case PKLetV{v, mt, env}:
      match toks:
        case Con{TkSemi{}, r2}: PExpr{Con{v, env}, r2, Con{PKLetB{mt, t}, ks}}
        case _: PFail{"expected ';' in let"}
    case PKLetB{mt, val}: PRet{TLet{mt, val, t}, toks, ks}
    case PKMatS{+env}:
      match toks:
        case Con{TkLC{}, Con{TkNum{0}, Con{TkFat{}, r2}}}: PExpr{env, r2, Con{PKNatZ{t, env}, ks}}
        case Con{TkLC{}, Con{TkId{nk}, Con{TkFat{}, r2}}}:
          pick_pst(bytes_is(nk, "Nil"), PExpr{env, r2, Con{PKListN{t, env}, ks}}, PFail{"expected '0 =>' or 'Nil =>'"})
        case _: PFail{"expected '{ 0 => ...' or '{ Nil => ...'"}
    case PKNatZ{s, env}:
      match toks:
        case Con{TkCom{}, Con{TkId{sk}, Con{TkLP{}, Con{TkId{kn}, Con{TkRP{}, Con{TkFat{}, r2}}}}}}:
          pick_pst(bytes_is(sk, "S"), PExpr{Con{kn, env}, r2, Con{PKNatS{s, t}, ks}}, PFail{"expected 'S(k) =>'"})
        case _: PFail{"expected ', S(k) =>'"}
    case PKNatS{s, z}:
      match toks:
        case Con{TkRC{}, r2}: PRet{TNatMat{s, z, t}, r2, ks}
        case _: PFail{"expected '}' after Nat match"}
    case PKListN{s, env}:
      match toks:
        case Con{TkCom{}, Con{TkId{ck}, Con{TkLP{}, Con{TkId{hn}, Con{TkCom{}, Con{TkId{tn}, Con{TkRP{}, Con{TkFat{}, r2}}}}}}}}:
          pick_pst(bytes_is(ck, "Cons"), PExpr{Con{tn, Con{hn, env}}, r2, Con{PKListC{s, t}, ks}}, PFail{"expected 'Cons(h, t) =>'"})
        case _: PFail{"expected ', Cons(h, t) =>'"}
    case PKListC{s, n}:
      match toks:
        case Con{TkRC{}, r2}: PRet{TListMat{s, n, t}, r2, ks}
        case _: PFail{"expected '}' after List match"}
    case PKAppTail{+env}:
      match toks:
        case Con{TkLP{}, Con{TkRP{}, r2}}: PRet{TApp{t, TUnitV{}}, r2, Con{PKAppTail{env}, ks}}
        case Con{TkLP{}, r2}: PExpr{env, r2, Con{PKCallArg{t, env}, ks}}
        case r: PRet{t, r, ks}
    case PKCallArg{hd, +env}:
      match toks:
        case Con{TkCom{}, r2}: PExpr{env, r2, Con{PKCallArg{TApp{hd, t}, env}, ks}}
        case Con{TkRP{}, r2}: PRet{TApp{hd, t}, r2, Con{PKAppTail{env}, ks}}
        case _: PFail{"expected ',' or ')' in call"}
    case PKListItem{acc, +env}:
      match toks:
        case Con{TkCom{}, r2}: PExpr{env, r2, Con{PKListItem{Con{t, acc}, env}, ks}}
        case Con{TkRB{}, r2}: PRet{build_list_rev(Con{t, acc}, TNil{}), r2, ks}
        case _: PFail{"expected ',' or ']' in list literal"}
    case PKParen{env}:
      match toks:
        case Con{TkCom{}, r2}: PExpr{env, r2, Con{PKPairB{t}, ks}}
        case Con{TkRP{}, r2}: PRet{t, r2, ks}
        case _: PFail{"expected ')' or ','"}
    case PKPairB{a}:
      match toks:
        case Con{TkRP{}, r2}: PRet{TPair{a, t}, r2, ks}
        case _: PFail{"expected ')' in pair"}
    case PKBuiltin{tag, +rem_args, acc, +env}:
      match toks:
        case Con{TkCom{}, r2}:
          pick_pst(U32.is_gt(rem_args, 1), PExpr{env, r2, Con{PKBuiltin{tag, U32.sub(rem_args, 1), Con{t, acc}, env}, ks}}, PFail{"too many args to builtin"})
        case Con{TkRP{}, r2}:
          pick_pst(U32.is_eq(rem_args, 1), PRet{mk_builtin(tag, Con{t, acc}), r2, ks}, PFail{"too few args to builtin"})
        case _: PFail{"expected ',' or ')' in builtin"}
    case PKSigA{v, env}:
      match toks:
        case Con{TkCom{}, r2}: PExpr{Con{v, env}, r2, Con{PKSigB{t}, ks}}
        case _: PFail{"expected ',' in Sigma"}
    case PKSigB{a}:
      match toks:
        case Con{TkRP{}, r2}: PRet{TSig{a, t}, r2, ks}
        case _: PFail{"expected ')' in Sigma"}
    case PKReflArg{}:
      match toks:
        case Con{TkRP{}, r2}: PRet{TRefl{}, r2, ks}
        case _: PFail{"expected ')' after refl(...)"}
def p_step(names: List<&2, NameEnt>, st: PSt) -> PSt:
  match st:
    case PDone{t, rem}: PDone{t, rem}
    case PFail{m}: PFail{m}
    case PRet{t, toks, ks}:
      match ks:
        case Nil{}: PDone{t, toks}
        case Con{k, krest}: step_ret_k(k, toks, t, krest)
    case PExpr{+env, toks, ks}:
      match toks:
        case Con{TkId{bs}, Con{TkFat{}, rest}}: PExpr{Con{bs, env}, rest, Con{PKLam{env, None{}}, ks}}
        case Con{TkLam{}, Con{TkId{bs}, Con{TkFat{}, rest}}}: PExpr{Con{bs, env}, rest, Con{PKLam{env, None{}}, ks}}
        case Con{TkLam{}, Con{TkLP{}, Con{TkId{bs}, Con{TkCol{}, rest}}}}: PExpr{env, rest, Con{PKLamTy{bs, env}, ks}}
        case Con{TkId{bs}, rest}: step_expr_id(env, bs, rest, ks)
        case ts: PAtom{env, ts, Con{PKAppTail{env}, Con{PKArr{env}, ks}}}
    case PAtom{+env, toks, ks}:
      match toks:
        case Con{TkStar{}, rest}: PRet{TUniv{}, rest, ks}
        case Con{TkNum{n}, rest}: PRet{mk_nat(n), rest, ks}
        case Con{TkLB{}, Con{TkRB{}, rest}}: PRet{TNil{}, rest, ks}
        case Con{TkLB{}, rest}: PExpr{env, rest, Con{PKListItem{Nil{}, env}, ks}}
        case Con{TkLP{}, Con{TkRP{}, rest}}: PRet{TUnitV{}, rest, ks}
        case Con{TkLP{}, rest}: PExpr{env, rest, Con{PKParen{env}, ks}}
        case Con{TkId{bs}, rest}: step_atom_id(names, env, bs, rest, ks)
        case _: PFail{"unexpected token in expression"}
def p_loop(fuel: Nat, +names: List<&2, NameEnt>, st: PSt) -> PSt:
  match fuel:
    case 0n: PFail{"parse fuel exhausted"}
    case 1n+f:
      match st:
        case PDone{t, rem}: PDone{t, rem}
        case PFail{m}: PFail{m}
        case s: p_loop(f, names, p_step(names, s))
def parse_expr(names: List<&2, NameEnt>, env: List<&2, List<&2, U32>>, toks: List<&2, Tok>) -> PSt:
  p_loop(100000n, names, PExpr{env, toks, Nil{}})

# ---- Top-Level Program Parser (2-pass for mutual recursion) ----
def collect_def_names(toks: List<&2, Tok>, prev_def: Bool, +next_id: U32) -> List<&2, NameEnt>:
  match toks:
    case Nil{}: Nil{}
    case Con{TkId{+bs}, rest}:
      match prev_def:
        case True{}: Con{NameEnt{next_id, bs}, collect_def_names(rest, False{}, U32.add(next_id, 1))}
        case False{}: collect_def_names(rest, bytes_is(bs, "def"), next_id)
    case Con{_, rest}: collect_def_names(rest, False{}, next_id)

type Param is Data:
  Param{nm: List<&2, U32>, ty: Term}

type ParamsSt is Data:
  PsRun{env: List<&2, List<&2, U32>>, acc: List<&2, Param>, toks: List<&2, Tok>}
  PsOk{ps: List<&2, Param>, env: List<&2, List<&2, U32>>, rem: List<&2, Tok>}
  PsErr{msg: String}
def ps_after_ty(r: PSt, +nm: List<&2, U32>, env: List<&2, List<&2, U32>>, acc: List<&2, Param>) -> ParamsSt:
  match r:
    case PFail{m}: PsErr{m}
    case PDone{ty, Con{TkCom{}, r2}}: PsRun{Con{nm, env}, Con{Param{nm, ty}, acc}, r2}
    case PDone{ty, Con{TkRP{}, r2}}: PsOk{Con{Param{nm, ty}, acc}, Con{nm, env}, r2}
    case _: PsErr{"expected ',' or ')' in def params"}
def parse_params_loop(fuel: Nat, +names: List<&2, NameEnt>, st: ParamsSt) -> ParamsSt:
  match fuel:
    case 0n: PsErr{"param fuel exhausted"}
    case 1n+f:
      match st:
        case PsOk{ps, env, rem}: PsOk{ps, env, rem}
        case PsErr{m}: PsErr{m}
        case PsRun{env, acc, Con{TkRP{}, rest}}: PsOk{acc, env, rest}
        case PsRun{+env, acc, Con{TkId{nm}, Con{TkCol{}, rest}}}:
          parse_params_loop(f, names, ps_after_ty(parse_expr(names, env, rest), nm, env, acc))
        case PsRun{_, _, _}: PsErr{"expected 'name: Type' in def params"}
def wrap_pi(rev_ps: List<&2, Param>, ret: Term) -> Term:
  match rev_ps:
    case Nil{}: ret
    case Con{Param{_, ty}, rest}: wrap_pi(rest, TPi{ty, ret})
def wrap_lam(rev_ps: List<&2, Param>, body: Term) -> Term:
  match rev_ps:
    case Nil{}: body
    case Con{Param{_, ty}, rest}: wrap_lam(rest, TLam{Some{ty}, body})
def count_params(ps: List<&2, Param>) -> U32:
  match ps:
    case Nil{}: 0
    case Con{_, rest}: U32.add(1, count_params(rest))

type ProgRes is Data:
  ProgOk{p: Prog}
  ProgErr{msg: String}
def rev_defs(xs: List<&2, Def>, acc: List<&2, Def>) -> List<&2, Def>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: rev_defs(rest, Con{x, acc})
def rev_terms(xs: List<&2, Term>, acc: List<&2, Term>) -> List<&2, Term>:
  match xs:
    case Nil{}: acc
    case Con{x, rest}: rev_terms(rest, Con{x, acc})

type TopSt is Data:
  TSRun{defs: List<&2, Def>, evals: List<&2, Term>, toks: List<&2, Tok>}
  TSOk{p: Prog}
  TSErr{msg: String}
def top_after_body(r: PSt, did: U32, +rev_ps: List<&2, Param>, ret_ty: Term, defs: List<&2, Def>, evals: List<&2, Term>) -> TopSt:
  match r:
    case PFail{m}: TSErr{m}
    case PDone{body, rem}:
      d : Def = Def{did, count_params(rev_ps), wrap_pi(rev_ps, ret_ty), wrap_lam(rev_ps, body)}
      TSRun{Con{d, defs}, evals, rem}
    case _: TSErr{"unexpected parser state"}
def top_after_ret_ty(r: PSt, names: List<&2, NameEnt>, did: U32, rev_ps: List<&2, Param>, env: List<&2, List<&2, U32>>, defs: List<&2, Def>, evals: List<&2, Term>) -> TopSt:
  match r:
    case PFail{m}: TSErr{m}
    case PDone{ret_ty, Con{TkEq{}, r2}}: top_after_body(parse_expr(names, env, r2), did, rev_ps, ret_ty, defs, evals)
    case _: TSErr{"expected '=' after def type"}
def top_after_params(pr: ParamsSt, +names: List<&2, NameEnt>, did: U32, defs: List<&2, Def>, evals: List<&2, Term>) -> TopSt:
  match pr:
    case PsErr{m}: TSErr{m}
    case PsOk{rev_ps, +env, Con{TkCol{}, r2}}: top_after_ret_ty(parse_expr(names, env, r2), names, did, rev_ps, env, defs, evals)
    case _: TSErr{"expected ': RetTy' after def params"}
def top_start_def(mdid: Maybe<&2, U32>, +names: List<&2, NameEnt>, r2: List<&2, Tok>, defs: List<&2, Def>, evals: List<&2, Term>) -> TopSt:
  match mdid:
    case None{}: TSErr{"internal: def name missing"}
    case Some{did}:
      match r2:
        case Con{TkLP{}, r3}: top_after_params(parse_params_loop(200n, names, PsRun{Nil{}, Nil{}, r3}), names, did, defs, evals)
        case Con{TkCol{}, r3}: top_after_ret_ty(parse_expr(names, Nil{}, r3), names, did, Nil{}, Nil{}, defs, evals)
        case _: TSErr{"expected '(' or ':' after def name"}
def top_after_eval(r: PSt, defs: List<&2, Def>, evals: List<&2, Term>) -> TopSt:
  match r:
    case PFail{m}: TSErr{m}
    case PDone{e, rem}: TSRun{defs, Con{e, evals}, rem}
    case _: TSErr{"unexpected parser state"}
def pick_top(c: Bool, a: TopSt, b: TopSt) -> TopSt:
  match c:
    case True{}: a
    case False{}: b
def top_step_def(+names: List<&2, NameEnt>, rest: List<&2, Tok>, defs: List<&2, Def>, evals: List<&2, Term>) -> TopSt:
  match rest:
    case Con{TkId{nm}, r2}: top_start_def(find_name(names, nm), names, r2, defs, evals)
    case _: TSErr{"expected identifier after 'def'"}
def top_step(+names: List<&2, NameEnt>, +defs: List<&2, Def>, +evals: List<&2, Term>, toks: List<&2, Tok>) -> TopSt:
  match toks:
    case Nil{}: TSOk{Prog{rev_defs(defs, Nil{}), rev_terms(evals, Nil{}), names}}
    case Con{TkEOF{}, _}: TSOk{Prog{rev_defs(defs, Nil{}), rev_terms(evals, Nil{}), names}}
    case Con{TkId{+kw}, +rest}:
      pick_top(bytes_is(kw, "def"), top_step_def(names, rest, defs, evals),
      pick_top(bytes_is(kw, "eval"), top_after_eval(parse_expr(names, Nil{}, rest), defs, evals),
        TSErr{String.append("expected 'def' or 'eval', got: ", bytes_to_str(kw))}))
    case _: TSErr{"unexpected top-level token"}
def top_loop(fuel: Nat, +names: List<&2, NameEnt>, st: TopSt) -> ProgRes:
  match fuel:
    case 0n: ProgErr{"top-level parse fuel exhausted"}
    case 1n+f:
      match st:
        case TSOk{p}: ProgOk{p}
        case TSErr{m}: ProgErr{m}
        case TSRun{defs, evals, toks}: top_loop(f, names, top_step(names, defs, evals, toks))
def parse_prog(bs: List<&2, U32>) -> ProgRes:
  +toks = lex_loop(200000n, LMRun{bs, Nil{}})
  +names = collect_def_names(toks, False{}, 0)
  top_loop(1000n, names, TSRun{Nil{}, Nil{}, toks})
