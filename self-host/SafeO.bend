# Pure Bend 2 BendTT Kernel AST (19 constructors), Walkers, Printer, Scope & Group Analysis
import Base
import ./Ast.bend as A
import ./Core.bend as C
import ./SafeEval.bend as E

# ---- 19-Constructor BendTT Kernel AST ----

type O is Data:
  OVar{l: U32}
  ORef{k: List<&2, U32>}
  OAnn{x: O, T: O}
  OLet{q: U32, l: U32, v: O, f: O}
  OTyp{q: O}
  OMin{a: O, b: O}
  OAll{q: U32, l: U32, A: O, B: O}
  OLam{q: U32, l: U32, f: O}
  OApp{q: U32, f: O, x: O}
  OSig{q: U32, l: U32, A: O, B: O}
  OTup{q: U32, a: O, b: O}
  OPrj{h: O}
  OEnu{ks: List<&2, List<&2, U32>>}
  OLab{k: List<&2, U32>}
  OMat{k: List<&2, U32>, h: O, m: O}
  OEfq{}
  OEql{a: O, b: O, T: O}
  ORfl{}
  ORwt{e: O, l: U32, P: O, f: O}

type QArg is Data:
  QArg{q: U32, x: O}

type OBinder is Data:
  OBinder{q: U32, l: U32, A: O}

type QBinder is Data:
  QBinder{q: U32, l: U32}

def rev_os(xs: List<&2, O>, acc: List<&2, O>) -> List<&2, O>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_os(rest, Con{x, acc})

def rev_qargs(xs: List<&2, QArg>, acc: List<&2, QArg>) -> List<&2, QArg>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_qargs(rest, Con{x, acc})

def app_qargs(xs: List<&2, QArg>, ys: List<&2, QArg>) -> List<&2, QArg>:
  rev_qargs(rev_qargs(xs, Nil{}), ys)

def rev_obinders(xs: List<&2, OBinder>, acc: List<&2, OBinder>) -> List<&2, OBinder>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_obinders(rest, Con{x, acc})

def app_obinders(xs: List<&2, OBinder>, ys: List<&2, OBinder>) -> List<&2, OBinder>:
  rev_obinders(rev_obinders(xs, Nil{}), ys)

def rev_qbinders(xs: List<&2, QBinder>, acc: List<&2, QBinder>) -> List<&2, QBinder>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_qbinders(rest, Con{x, acc})

def obinders_to_qbinders(ps: List<&2, OBinder>, acc: List<&2, QBinder>) -> List<&2, QBinder>:
  match ps:
    case Nil{}:
      rev_qbinders(acc, Nil{})
    case Con{OBinder{q, l, _}, rest}:
      obinders_to_qbinders(rest, Con{QBinder{q, l}, acc})

def o_ut() -> O:
  OEnu{Con{C.str_to_bytes("()"), Nil{}}}

def o_uv() -> O:
  OLab{C.str_to_bytes("()")}

def o_qs() -> List<&2, List<&2, U32>>:
  Con{C.str_to_bytes("Q0"), Con{C.str_to_bytes("Q1"), Con{C.str_to_bytes("Q2"), Nil{}}}}

def q_lab_nz(is1: Bool) -> List<&2, U32>:
  match is1:
    case True{}:
      C.str_to_bytes("Q1")
    case False{}:
      C.str_to_bytes("Q2")

def q_lab_name_if(is0: Bool, q: U32) -> List<&2, U32>:
  match is0:
    case True{}:
      C.str_to_bytes("Q0")
    case False{}:
      q_lab_nz(U32.is_eq(q, 1))

def q_lab_str(+q: U32) -> List<&2, U32>:
  q_lab_name_if(U32.is_eq(q, 0), q)

def q_mark_if(is0: Bool, is1: Bool) -> String:
  match is0 is1:
    case True{} _:
      "-"
    case False{} True{}:
      ""
    case False{} False{}:
      "+"

def q_mark(+q: U32) -> String:
  q_mark_if(U32.is_eq(q, 0), U32.is_eq(q, 1))

def o_apps(xs: List<&2, QArg>, f: O) -> O:
  match xs:
    case Nil{}:
      f
    case Con{QArg{q, x}, rest}:
      o_apps(rest, OApp{q, f, x})

def o_tup_rev(xs_rev: List<&2, QArg>, acc: O) -> O:
  match xs_rev:
    case Nil{}:
      acc
    case Con{QArg{q, a}, rest}:
      o_tup_rev(rest, OTup{q, a, acc})

def o_tup(xs: List<&2, QArg>) -> O:
  o_tup_rev(rev_qargs(xs, Nil{}), o_uv())

def mk_all_or_sig(is_sig: Bool, q: U32, l: U32, A: O, B: O) -> O:
  match is_sig:
    case False{}:
      OAll{q, l, A, B}
    case True{}:
      OSig{q, l, A, B}

def o_alls_rev(ps_rev: List<&2, OBinder>, +is_sig: Bool, acc: O) -> O:
  match ps_rev:
    case Nil{}:
      acc
    case Con{OBinder{q, l, A}, rest}:
      o_alls_rev(rest, is_sig, mk_all_or_sig(is_sig, q, l, A, acc))

def o_alls(ps: List<&2, OBinder>, b: O, is_sig: Bool) -> O:
  o_alls_rev(rev_obinders(ps, Nil{}), is_sig, b)

def o_unit(h: O) -> O:
  OMat{C.str_to_bytes("()"), h, OEfq{}}

def o_lams2(+q: U32, +l: U32, b: O) -> O:
  OLam{q, l, OLam{q, U32.add(l, 1), b}}

def o_inferable_loop(fuel: Nat, o: O) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match o:
        case OApp{_, f, _}:
          o_inferable_loop(fl, f)
        case OVar{_}:
          True{}
        case ORef{_}:
          True{}
        case OAnn{_, _}:
          True{}
        case OTyp{_}:
          True{}
        case OMin{_, _}:
          True{}
        case OAll{_, _, _, _}:
          True{}
        case OEnu{_}:
          True{}
        case OEql{_, _, _}:
          True{}
        case _:
          False{}

def o_inferable(o: O) -> Bool:
  o_inferable_loop(10000n, o)

# ---- Fast CEK Walkers over O: o_uses, o_copies, o_move, o_refs_two, o_self_arg ----

type UseJob is Data:
  UseJob{o: O, live: Bool}

def trie_add_use(mo: Maybe<&2, U32>, live: Bool, tr: C.IntTrie<U32>, l: U32) -> C.IntTrie<U32>:
  match mo live:
    case None{} False{}:
      C.it_set(U32, tr, l, 0)
    case None{} True{}:
      C.it_set(U32, tr, l, 1)
    case Some{n} False{}:
      C.it_set(U32, tr, l, n)
    case Some{n} True{}:
      C.it_set(U32, tr, l, U32.add(n, 1))

def o_uses_loop(fuel: Nat, stk: List<&2, UseJob>, acc: C.IntTrie<U32>) -> C.IntTrie<U32>:
  match fuel:
    case 0n:
      acc
    case 1n+fl:
      match stk:
        case Nil{}:
          acc
        case Con{UseJob{o, +live}, rest}:
          match o:
            case OVar{+l}:
              +acc2 = acc
              o_uses_loop(fl, rest, trie_add_use(C.it_get(U32, acc2, l), live, acc2, l))
            case OAnn{x, T}:
              o_uses_loop(fl, Con{UseJob{x, live}, Con{UseJob{T, False{}}, rest}}, acc)
            case OLet{q, _, v, f}:
              o_uses_loop(fl, Con{UseJob{v, Bool.and(live, U32.is_gt(q, 0))}, Con{UseJob{f, live}, rest}}, acc)
            case OAll{_, _, A, B}:
              o_uses_loop(fl, Con{UseJob{A, False{}}, Con{UseJob{B, False{}}, rest}}, acc)
            case OSig{_, _, A, B}:
              o_uses_loop(fl, Con{UseJob{A, False{}}, Con{UseJob{B, False{}}, rest}}, acc)
            case OLam{_, _, f}:
              o_uses_loop(fl, Con{UseJob{f, live}, rest}, acc)
            case OApp{q, f, x}:
              o_uses_loop(fl, Con{UseJob{f, live}, Con{UseJob{x, Bool.and(live, U32.is_gt(q, 0))}, rest}}, acc)
            case OTup{q, a, b}:
              o_uses_loop(fl, Con{UseJob{a, Bool.and(live, U32.is_gt(q, 0))}, Con{UseJob{b, live}, rest}}, acc)
            case OPrj{h}:
              o_uses_loop(fl, Con{UseJob{h, live}, rest}, acc)
            case OMat{_, h, m}:
              o_uses_loop(fl, Con{UseJob{h, live}, Con{UseJob{m, live}, rest}}, acc)
            case OMin{a, b}:
              o_uses_loop(fl, Con{UseJob{a, live}, Con{UseJob{b, live}, rest}}, acc)
            case OEql{a, b, T}:
              o_uses_loop(fl, Con{UseJob{a, False{}}, Con{UseJob{b, False{}}, Con{UseJob{T, False{}}, rest}}}, acc)
            case ORwt{e, _, P, f}:
              o_uses_loop(fl, Con{UseJob{e, live}, Con{UseJob{P, False{}}, Con{UseJob{f, live}, rest}}}, acc)
            case _:
              o_uses_loop(fl, rest, acc)

def o_uses(o: O) -> C.IntTrie<U32>:
  o_uses_loop(2000000n, Con{UseJob{o, True{}}, Nil{}}, C.ITEmp{})

type Cnt2St is Data:
  C2Run{stk: List<&2, O>, c1: U32, c2: U32}
  C2Hit{}

def c2_chk(ge2: Bool, rest: List<&2, O>, c1: U32, c2: U32) -> Cnt2St:
  match ge2:
    case True{}:
      C2Hit{}
    case False{}:
      C2Run{rest, c1, c2}

def c2_inc(eq1: Bool, eq2: Bool, rest: List<&2, O>, +c1: U32, +c2: U32) -> Cnt2St:
  match eq1 eq2:
    case True{} _:
      +n1 = U32.add(c1, 1)
      c2_chk(U32.is_ge(n1, 2), rest, n1, c2)
    case False{} True{}:
      +n2 = U32.add(c2, 1)
      c2_chk(U32.is_ge(n2, 2), rest, c1, n2)
    case False{} False{}:
      C2Run{rest, c1, c2}

def c2_push_if(pos: Bool, x: O, rest: List<&2, O>) -> List<&2, O>:
  match pos:
    case True{}:
      Con{x, rest}
    case False{}:
      rest

def c2_loop(fuel: Nat, +l1: U32, +has_l2: Bool, +l2: U32, st: Cnt2St) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case C2Hit{}:
          True{}
        case C2Run{stk, c1, c2}:
          match stk:
            case Nil{}:
              False{}
            case Con{o, rest}:
              match o:
                case OVar{+l}:
                  eq1 = U32.is_eq(l, l1)
                  eq2 = Bool.and(has_l2, U32.is_eq(l, l2))
                  c2_loop(fl, l1, has_l2, l2, c2_inc(eq1, eq2, rest, c1, c2))
                case OAnn{x, _}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{Con{x, rest}, c1, c2})
                case OLet{q, _, v, f}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{c2_push_if(U32.is_gt(q, 0), v, Con{f, rest}), c1, c2})
                case OLam{_, _, f}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{Con{f, rest}, c1, c2})
                case OApp{q, f, x}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{Con{f, c2_push_if(U32.is_gt(q, 0), x, rest)}, c1, c2})
                case OTup{q, a, b}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{c2_push_if(U32.is_gt(q, 0), a, Con{b, rest}), c1, c2})
                case OPrj{h}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{Con{h, rest}, c1, c2})
                case OMat{_, h, m}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{Con{h, Con{m, rest}}, c1, c2})
                case OMin{a, b}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{Con{a, Con{b, rest}}, c1, c2})
                case ORwt{e, _, _, f}:
                  c2_loop(fl, l1, has_l2, l2, C2Run{Con{e, Con{f, rest}}, c1, c2})
                case _:
                  c2_loop(fl, l1, has_l2, l2, C2Run{rest, c1, c2})

def o_copies_res(hit: Bool) -> U32:
  match hit:
    case True{}:
      2
    case False{}:
      1

def o_copies_if(is1: Bool, b: O, l1: U32, has_l2: Bool, l2: U32, q: U32) -> U32:
  match is1:
    case False{}:
      q
    case True{}:
      o_copies_res(c2_loop(2000000n, l1, has_l2, l2, C2Run{Con{b, Nil{}}, 0, 0}))

def o_copies(+q: U32, b: O, l1: U32, has_l2: Bool, l2: U32) -> U32:
  o_copies_if(U32.is_eq(q, 1), b, l1, has_l2, l2, q)

def o_lams_rev(ps_rev: List<&2, QBinder>, acc: O) -> O:
  match ps_rev:
    case Nil{}:
      acc
    case Con{QBinder{q, +l}, rest}:
      +acc2 = acc
      q2 = o_copies(q, acc2, l, False{}, 0)
      o_lams_rev(rest, OLam{q2, l, acc2})

def o_lams(ps: List<&2, QBinder>, b: O) -> O:
  o_lams_rev(rev_qbinders(ps, Nil{}), b)

# CEK o_move(o, a, b)
type OMSt is Data:
  OMGo{o: O}
  OMRet{o: O}

type OMK is Data:
  OMKAnn1{T: O}
  OMKAnn2{x: O}
  OMKLet1{q: U32, l: U32, f: O}
  OMKLet2{q: U32, l: U32, v: O}
  OMKTyp{}
  OMKMin1{b: O}
  OMKMin2{a: O}
  OMKAll1{q: U32, l: U32, B: O}
  OMKAll2{q: U32, l: U32, A: O}
  OMKSig1{q: U32, l: U32, B: O}
  OMKSig2{q: U32, l: U32, A: O}
  OMKLam{q: U32, l: U32}
  OMKApp1{q: U32, x: O}
  OMKApp2{q: U32, f: O}
  OMKTup1{q: U32, b: O}
  OMKTup2{q: U32, a: O}
  OMKPrj{}
  OMKMat1{k: List<&2, U32>, m: O}
  OMKMat2{k: List<&2, U32>, h: O}
  OMKEql1{b: O, T: O}
  OMKEql2{a: O, T: O}
  OMKEql3{a: O, b: O}
  OMKRwt1{l: U32, P: O, f: O}
  OMKRwt2{l: U32, e: O, f: O}
  OMKRwt3{l: U32, e: O, P: O}

type OMMach is Data:
  OMRun{st: OMSt, ks: List<&2, OMK>}
  OMDone{o: O}

def om_var_if(eq: Bool, l: U32, b: U32) -> O:
  match eq:
    case True{}:
      OVar{b}
    case False{}:
      OVar{l}

def om_step(+a: U32, +b: U32, st: OMSt, ks: List<&2, OMK>) -> OMMach:
  match st:
    case OMGo{o}:
      match o:
        case OVar{+l}:
          OMRun{OMRet{om_var_if(U32.is_eq(l, a), l, b)}, ks}
        case OAnn{x, T}:
          OMRun{OMGo{x}, Con{OMKAnn1{T}, ks}}
        case OLet{q, l, v, f}:
          OMRun{OMGo{v}, Con{OMKLet1{q, l, f}, ks}}
        case OTyp{q}:
          OMRun{OMGo{q}, Con{OMKTyp{}, ks}}
        case OMin{x, y}:
          OMRun{OMGo{x}, Con{OMKMin1{y}, ks}}
        case OAll{q, l, A, B}:
          OMRun{OMGo{A}, Con{OMKAll1{q, l, B}, ks}}
        case OSig{q, l, A, B}:
          OMRun{OMGo{A}, Con{OMKSig1{q, l, B}, ks}}
        case OLam{q, l, f}:
          OMRun{OMGo{f}, Con{OMKLam{q, l}, ks}}
        case OApp{q, f, x}:
          OMRun{OMGo{f}, Con{OMKApp1{q, x}, ks}}
        case OTup{q, x, y}:
          OMRun{OMGo{x}, Con{OMKTup1{q, y}, ks}}
        case OPrj{h}:
          OMRun{OMGo{h}, Con{OMKPrj{}, ks}}
        case OMat{k, h, m}:
          OMRun{OMGo{h}, Con{OMKMat1{k, m}, ks}}
        case OEql{x, y, T}:
          OMRun{OMGo{x}, Con{OMKEql1{y, T}, ks}}
        case ORwt{e, l, P, f}:
          OMRun{OMGo{e}, Con{OMKRwt1{l, P, f}, ks}}
        case other:
          OMRun{OMRet{other}, ks}
    case OMRet{o}:
      match ks:
        case Nil{}:
          OMDone{o}
        case Con{k, rest}:
          match k:
            case OMKAnn1{T}:
              OMRun{OMGo{T}, Con{OMKAnn2{o}, rest}}
            case OMKAnn2{x}:
              OMRun{OMRet{OAnn{x, o}}, rest}
            case OMKLet1{q, l, f}:
              OMRun{OMGo{f}, Con{OMKLet2{q, l, o}, rest}}
            case OMKLet2{q, l, v}:
              OMRun{OMRet{OLet{q, l, v, o}}, rest}
            case OMKTyp{}:
              OMRun{OMRet{OTyp{o}}, rest}
            case OMKMin1{y}:
              OMRun{OMGo{y}, Con{OMKMin2{o}, rest}}
            case OMKMin2{x}:
              OMRun{OMRet{OMin{x, o}}, rest}
            case OMKAll1{q, l, B}:
              OMRun{OMGo{B}, Con{OMKAll2{q, l, o}, rest}}
            case OMKAll2{q, l, A}:
              OMRun{OMRet{OAll{q, l, A, o}}, rest}
            case OMKSig1{q, l, B}:
              OMRun{OMGo{B}, Con{OMKSig2{q, l, o}, rest}}
            case OMKSig2{q, l, A}:
              OMRun{OMRet{OSig{q, l, A, o}}, rest}
            case OMKLam{q, l}:
              OMRun{OMRet{OLam{q, l, o}}, rest}
            case OMKApp1{q, x}:
              OMRun{OMGo{x}, Con{OMKApp2{q, o}, rest}}
            case OMKApp2{q, f}:
              OMRun{OMRet{OApp{q, f, o}}, rest}
            case OMKTup1{q, y}:
              OMRun{OMGo{y}, Con{OMKTup2{q, o}, rest}}
            case OMKTup2{q, x}:
              OMRun{OMRet{OTup{q, x, o}}, rest}
            case OMKPrj{}:
              OMRun{OMRet{OPrj{o}}, rest}
            case OMKMat1{nm, m}:
              OMRun{OMGo{m}, Con{OMKMat2{nm, o}, rest}}
            case OMKMat2{nm, h}:
              OMRun{OMRet{OMat{nm, h, o}}, rest}
            case OMKEql1{y, T}:
              OMRun{OMGo{y}, Con{OMKEql2{o, T}, rest}}
            case OMKEql2{x, T}:
              OMRun{OMGo{T}, Con{OMKEql3{x, o}, rest}}
            case OMKEql3{x, y}:
              OMRun{OMRet{OEql{x, y, o}}, rest}
            case OMKRwt1{l, P, f}:
              OMRun{OMGo{P}, Con{OMKRwt2{l, o, f}, rest}}
            case OMKRwt2{l, e, f}:
              OMRun{OMGo{f}, Con{OMKRwt3{l, e, o}, rest}}
            case OMKRwt3{l, e, P}:
              OMRun{OMRet{ORwt{e, l, P, o}}, rest}

def om_loop(fuel: Nat, +a: U32, +b: U32, m: OMMach) -> O:
  match fuel:
    case 0n:
      OEfq{}
    case 1n+fl:
      match m:
        case OMDone{o}:
          o
        case OMRun{st, ks}:
          om_loop(fl, a, b, om_step(a, b, st, ks))

def o_move(o: O, a: U32, b: U32) -> O:
  om_loop(500000n, a, b, OMRun{OMGo{o}, Nil{}})

# Collect ORef names
type ORefAcc is Data:
  ORefAcc{map: C.NameMap<U32>, ks: List<&2, List<&2, U32>>}

def oref_add(has: Bool, +k: List<&2, U32>, map: C.NameMap<U32>, ks: List<&2, List<&2, U32>>) -> ORefAcc:
  match has:
    case True{}:
      ORefAcc{map, ks}
    case False{}:
      ORefAcc{C.nm_set(U32, map, k, 1), Con{k, ks}}

def o_refs_loop(fuel: Nat, stk: List<&2, O>, acc: ORefAcc) -> ORefAcc:
  match fuel:
    case 0n:
      acc
    case 1n+fl:
      match stk:
        case Nil{}:
          acc
        case Con{o, rest}:
          match o:
            case ORef{+k}:
              match acc:
                case ORefAcc{+map, ks}:
                  o_refs_loop(fl, rest, oref_add(C.nm_has(U32, map, k), k, map, ks))
            case OAnn{x, T}:
              o_refs_loop(fl, Con{x, Con{T, rest}}, acc)
            case OLet{_, _, v, f}:
              o_refs_loop(fl, Con{v, Con{f, rest}}, acc)
            case OTyp{q}:
              o_refs_loop(fl, Con{q, rest}, acc)
            case OMin{a, b}:
              o_refs_loop(fl, Con{a, Con{b, rest}}, acc)
            case OAll{_, _, A, B}:
              o_refs_loop(fl, Con{A, Con{B, rest}}, acc)
            case OSig{_, _, A, B}:
              o_refs_loop(fl, Con{A, Con{B, rest}}, acc)
            case OLam{_, _, f}:
              o_refs_loop(fl, Con{f, rest}, acc)
            case OApp{_, f, x}:
              o_refs_loop(fl, Con{f, Con{x, rest}}, acc)
            case OTup{_, a, b}:
              o_refs_loop(fl, Con{a, Con{b, rest}}, acc)
            case OPrj{h}:
              o_refs_loop(fl, Con{h, rest}, acc)
            case OMat{_, h, m}:
              o_refs_loop(fl, Con{h, Con{m, rest}}, acc)
            case OEql{a, b, T}:
              o_refs_loop(fl, Con{a, Con{b, Con{T, rest}}}, acc)
            case ORwt{e, _, P, f}:
              o_refs_loop(fl, Con{e, Con{P, Con{f, rest}}}, acc)
            case _:
              o_refs_loop(fl, rest, acc)

def oref_acc_ks(ra: ORefAcc) -> List<&2, List<&2, U32>>:
  match ra:
    case ORefAcc{_, ks}:
      ks

def o_refs_two(T: O, v: O) -> List<&2, List<&2, U32>>:
  oref_acc_ks(o_refs_loop(2000000n, Con{T, Con{v, Nil{}}}, ORefAcc{C.nm_emp(U32), Nil{}}))

def o_arg_is_live_var(x: O, q: U32, target_l: U32) -> Bool:
  match x:
    case OVar{l}:
      Bool.and(U32.is_eq(l, target_l), U32.is_gt(q, 0))
    case _:
      False{}

def o_app_head_check(fuel: Nat, o: O, +self_k: List<&2, U32>, +target_l: U32, found: Bool) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match o:
        case OApp{q, f, x}:
          hit = o_arg_is_live_var(x, q, target_l)
          o_app_head_check(fl, f, self_k, target_l, Bool.or(found, hit))
        case ORef{k}:
          Bool.and(found, C.u32_list_eq(k, self_k))
        case _:
          False{}

type SASt is Data:
  SARun{stk: List<&2, O>}
  SAHit{}

def sa_if(hit: Bool, rest: List<&2, O>) -> SASt:
  match hit:
    case True{}:
      SAHit{}
    case False{}:
      SARun{rest}

def o_self_arg_loop(fuel: Nat, +self_k: List<&2, U32>, +target_l: U32, st: SASt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case SAHit{}:
          True{}
        case SARun{stk}:
          match stk:
            case Nil{}:
              False{}
            case Con{o, rest}:
              match o:
                case OApp{q, +f, +x}:
                  hit = o_app_head_check(1000n, OApp{q, f, x}, self_k, target_l, False{})
                  o_self_arg_loop(fl, self_k, target_l, sa_if(hit, Con{f, Con{x, rest}}))
                case OAnn{x, T}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{x, Con{T, rest}}})
                case OLet{_, _, v, f}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{v, Con{f, rest}}})
                case OTyp{q}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{q, rest}})
                case OMin{a, b}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{a, Con{b, rest}}})
                case OAll{_, _, A, B}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{A, Con{B, rest}}})
                case OSig{_, _, A, B}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{A, Con{B, rest}}})
                case OLam{_, _, f}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{f, rest}})
                case OTup{_, a, b}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{a, Con{b, rest}}})
                case OPrj{h}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{h, rest}})
                case OMat{_, h, m}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{h, Con{m, rest}}})
                case OEql{a, b, T}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{a, Con{b, Con{T, rest}}}})
                case ORwt{e, _, P, f}:
                  o_self_arg_loop(fl, self_k, target_l, SARun{Con{e, Con{P, Con{f, rest}}}})
                case _:
                  o_self_arg_loop(fl, self_k, target_l, SARun{rest})

def o_self_arg(o: O, self_k: List<&2, U32>, target_l: U32) -> Bool:
  o_self_arg_loop(2000000n, self_k, target_l, SARun{Con{o, Nil{}}})

# ---- name_tt (Injective BendTT Escaping) ----

def hex_digit_if(lt10: Bool, d: U32) -> U32:
  match lt10:
    case True{}:
      U32.add(48, d)
    case False{}:
      U32.add(87, d)

def hex_digit(+d: U32) -> U32:
  hex_digit_if(U32.is_lt(d, 10), d)

type HexSt is Data:
  HXCont{n: U32, acc: List<&2, U32>}
  HXDone{acc: List<&2, U32>}

def hx_step(is_z: Bool, +n: U32, acc: List<&2, U32>) -> HexSt:
  match is_z:
    case True{}:
      HXDone{acc}
    case False{}:
      HXCont{U32.div(n, 16), Con{hex_digit(U32.mod(n, 16)), acc}}

def hx_loop(fuel: Nat, st: HexSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+fl:
      match st:
        case HXDone{acc}:
          acc
        case HXCont{+n, acc}:
          hx_loop(fl, hx_step(U32.is_eq(n, 0), n, acc))

def u32_hex_if(is_z: Bool, n: U32) -> List<&2, U32>:
  match is_z:
    case True{}:
      Con{48, Nil{}}
    case False{}:
      hx_loop(10n, HXCont{n, Nil{}})

def u32_hex(+n: U32) -> List<&2, U32>:
  u32_hex_if(U32.is_eq(n, 0), n)

def is_ascii_alpha(+b: U32) -> Bool:
  Bool.or(Bool.and(U32.is_ge(b, 65), U32.is_le(b, 90)), Bool.and(U32.is_ge(b, 97), U32.is_le(b, 122)))

def is_ascii_digit(+b: U32) -> Bool:
  Bool.and(U32.is_ge(b, 48), U32.is_le(b, 57))

def is_safe_tt_char(first: Bool, +b: U32) -> Bool:
  match first:
    case True{}:
      is_ascii_alpha(b)
    case False{}:
      Bool.or(is_ascii_alpha(b), Bool.or(is_ascii_digit(b), U32.is_eq(b, 46)))

def push_hex_esc(cp: U32, acc: List<&2, U32>) -> List<&2, U32>:
  Con{95, C.rev_u32(u32_hex(cp), Con{95, acc})}

type Utf8Dec is Data:
  Utf8Dec{cp: U32, rest: List<&2, U32>}

def utf8_next_4(b0: U32, rest: List<&2, U32>) -> Utf8Dec:
  match rest:
    case Con{b1, Con{b2, Con{b3, r3}}}:
      cp = U32.or(U32.shln(U32.and(b0, 7), 18n), U32.or(U32.shln(U32.and(b1, 63), 12n), U32.or(U32.shln(U32.and(b2, 63), 6n), U32.and(b3, 63))))
      Utf8Dec{cp, r3}
    case _:
      Utf8Dec{b0, rest}

def utf8_next_3(b0: U32, rest: List<&2, U32>) -> Utf8Dec:
  match rest:
    case Con{b1, Con{b2, r2}}:
      cp = U32.or(U32.shln(U32.and(b0, 15), 12n), U32.or(U32.shln(U32.and(b1, 63), 6n), U32.and(b2, 63)))
      Utf8Dec{cp, r2}
    case _:
      Utf8Dec{b0, rest}

def utf8_next_2(b0: U32, rest: List<&2, U32>) -> Utf8Dec:
  match rest:
    case Con{b1, r1}:
      cp = U32.or(U32.shln(U32.and(b0, 31), 6n), U32.and(b1, 63))
      Utf8Dec{cp, r1}
    case _:
      Utf8Dec{b0, rest}

def utf8_pick(lt128: Bool, lt224: Bool, lt240: Bool, b0: U32, rest: List<&2, U32>) -> Utf8Dec:
  match lt128 lt224 lt240:
    case True{} _ _:
      Utf8Dec{b0, rest}
    case False{} True{} _:
      utf8_next_2(b0, rest)
    case False{} False{} True{}:
      utf8_next_3(b0, rest)
    case False{} False{} False{}:
      utf8_next_4(b0, rest)

def utf8_decode(+b0: U32, rest: List<&2, U32>) -> Utf8Dec:
  utf8_pick(U32.is_lt(b0, 128), U32.is_lt(b0, 224), U32.is_lt(b0, 240), b0, rest)

type NTSt is Data:
  NTCont{bs: List<&2, U32>, first: Bool, acc: List<&2, U32>}
  NTDone{out: List<&2, U32>}

def nt_emit_cp(safe: Bool, is_us: Bool, cp: U32, rest: List<&2, U32>, acc: List<&2, U32>) -> NTSt:
  match safe is_us:
    case True{} _:
      NTCont{rest, False{}, Con{cp, acc}}
    case False{} True{}:
      NTCont{rest, False{}, Con{95, Con{95, acc}}}
    case False{} False{}:
      NTCont{rest, False{}, push_hex_esc(cp, acc)}

def nt_after_dec(dec: Utf8Dec, first: Bool, acc: List<&2, U32>) -> NTSt:
  match dec:
    case Utf8Dec{+cp, rest}:
      nt_emit_cp(is_safe_tt_char(first, cp), U32.is_eq(cp, 95), cp, rest, acc)

def nt_loop(fuel: Nat, st: NTSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+fl:
      match st:
        case NTDone{out}:
          out
        case NTCont{bs, first, acc}:
          match bs:
            case Nil{}:
              C.rev_u32(acc, Nil{})
            case Con{b0, rest}:
              nt_loop(fl, nt_after_dec(utf8_decode(b0, rest), first, acc))

def name_tt(k: List<&2, U32>) -> List<&2, U32>:
  nt_loop(100000n, NTCont{k, True{}, Nil{}})

# ---- O Printer CEK Machine (book_show / o_show) ----

type ShowItem is Data:
  SIStr{s: String}
  SIO{o: O}
  SIArgs{xs: List<&2, QArg>}
  SIEnu{ks: List<&2, List<&2, U32>>, first: Bool}

type ShowMach is Data:
  SMRun{stk: List<&2, ShowItem>, out: List<&2, String>}
  SMDone{out: List<&2, String>}

type FlatApp is Data:
  FlatApp{head: O, args: List<&2, QArg>}

def flat_app_loop(fuel: Nat, o: O, acc: List<&2, QArg>) -> FlatApp:
  match fuel:
    case 0n:
      FlatApp{o, acc}
    case 1n+fl:
      match o:
        case OApp{q, f, x}:
          flat_app_loop(fl, f, Con{QArg{q, x}, acc})
        case other:
          FlatApp{other, acc}

def show_lab_if(is_unit: Bool, k: List<&2, U32>, rest: List<&2, ShowItem>, out: List<&2, String>) -> ShowMach:
  match is_unit:
    case True{}:
      SMRun{rest, Con{"()", out}}
    case False{}:
      SMRun{rest, Con{C.bytes_to_str(k), Con{".", out}}}

def show_app_flat(fa: FlatApp, rest: List<&2, ShowItem>, out: List<&2, String>) -> ShowMach:
  match fa:
    case FlatApp{h, args}:
      SMRun{Con{SIO{h}, Con{SIArgs{args}, Con{SIStr{")"}, rest}}}, Con{"(", out}}

def show_mat_lab(is_unit: Bool, k: List<&2, U32>, h: O, m: O, rest: List<&2, ShowItem>, out: List<&2, String>) -> ShowMach:
  match is_unit:
    case True{}:
      SMRun{Con{SIO{h}, Con{SIStr{"; "}, Con{SIO{m}, Con{SIStr{"}"}, rest}}}}, Con{"(): ", Con{"λ{", out}}}
    case False{}:
      SMRun{Con{SIO{h}, Con{SIStr{"; "}, Con{SIO{m}, Con{SIStr{"}"}, rest}}}}, Con{": ", Con{C.bytes_to_str(k), Con{"λ{.", out}}}}

def show_step(+pfx: String, item: ShowItem, rest: List<&2, ShowItem>, out: List<&2, String>) -> ShowMach:
  match item:
    case SIStr{s}:
      SMRun{rest, Con{s, out}}
    case SIArgs{xs}:
      match xs:
        case Nil{}:
          SMRun{rest, out}
        case Con{QArg{q, x}, more}:
          SMRun{Con{SIO{x}, Con{SIArgs{more}, rest}}, Con{q_mark(q), Con{" ", out}}}
    case SIEnu{ks, first}:
      match ks first:
        case Nil{} _:
          SMRun{rest, out}
        case Con{k, more} True{}:
          SMRun{Con{SIEnu{more, False{}}, rest}, Con{C.bytes_to_str(k), out}}
        case Con{k, more} False{}:
          SMRun{Con{SIEnu{more, False{}}, rest}, Con{C.bytes_to_str(k), Con{", ", out}}}
    case SIO{o}:
      match o:
        case OVar{l}:
          SMRun{rest, Con{C.u32_show(l), Con{pfx, out}}}
        case ORef{k}:
          SMRun{rest, Con{C.bytes_to_str(k), out}}
        case OAnn{x, T}:
          SMRun{Con{SIO{x}, Con{SIStr{" : "}, Con{SIO{T}, Con{SIStr{"}"}, rest}}}}, Con{"{", out}}
        case OLet{q, l, v, f}:
          SMRun{Con{SIO{v}, Con{SIStr{"; "}, Con{SIO{f}, rest}}}, Con{" = ", Con{C.u32_show(l), Con{pfx, Con{q_mark(q), Con{"!", out}}}}}}
        case OTyp{q}:
          SMRun{Con{SIO{q}, Con{SIStr{")"}, rest}}, Con{"*(", out}}
        case OMin{a, b}:
          SMRun{Con{SIO{a}, Con{SIStr{" <&> "}, Con{SIO{b}, Con{SIStr{")"}, rest}}}}, Con{"(", out}}
        case OAll{q, l, A, B}:
          SMRun{Con{SIO{A}, Con{SIStr{" -> "}, Con{SIO{B}, rest}}}, Con{" : ", Con{C.u32_show(l), Con{pfx, Con{q_mark(q), Con{"∀", out}}}}}}
        case OSig{q, l, A, B}:
          SMRun{Con{SIO{A}, Con{SIStr{" -> "}, Con{SIO{B}, rest}}}, Con{" : ", Con{C.u32_show(l), Con{pfx, Con{q_mark(q), Con{"Σ", out}}}}}}
        case OLam{q, l, f}:
          SMRun{Con{SIO{f}, rest}, Con{" => ", Con{C.u32_show(l), Con{pfx, Con{q_mark(q), Con{"λ", out}}}}}}
        case OApp{q, f, x}:
          show_app_flat(flat_app_loop(10000n, OApp{q, f, x}, Nil{}), rest, out)
        case OTup{q, a, b}:
          SMRun{Con{SIO{a}, Con{SIStr{", "}, Con{SIO{b}, Con{SIStr{")"}, rest}}}}, Con{q_mark(q), Con{"(", out}}}
        case OPrj{h}:
          SMRun{Con{SIO{h}, Con{SIStr{"}"}, rest}}, Con{"λ{(,): ", out}}
        case OEnu{ks}:
          SMRun{Con{SIEnu{ks, True{}}, Con{SIStr{">"}, rest}}, Con{"<", out}}
        case OLab{+k}:
          show_lab_if(C.u32_list_eq(k, C.str_to_bytes("()")), k, rest, out)
        case OMat{+k, h, m}:
          show_mat_lab(C.u32_list_eq(k, C.str_to_bytes("()")), k, h, m, rest, out)
        case OEfq{}:
          SMRun{rest, Con{"λ{}", out}}
        case OEql{a, b, T}:
          SMRun{Con{SIO{a}, Con{SIStr{" == "}, Con{SIO{b}, Con{SIStr{" : "}, Con{SIO{T}, Con{SIStr{"}"}, rest}}}}}}, Con{"{", out}}
        case ORfl{}:
          SMRun{rest, Con{"{==}", out}}
        case ORwt{e, +l, P, f}:
          l1 = C.u32_show(U32.add(l, 1))
          l0 = C.u32_show(l)
          SMRun{Con{SIO{e}, Con{SIStr{" : "}, Con{SIStr{pfx}, Con{SIStr{l0}, Con{SIStr{", "}, Con{SIStr{pfx}, Con{SIStr{l1}, Con{SIStr{" => "}, Con{SIO{P}, Con{SIStr{"; "}, Con{SIO{f}, rest}}}}}}}}}}}, Con{"%", out}}

def show_loop(fuel: Nat, +pfx: String, m: ShowMach) -> List<&2, String>:
  match fuel:
    case 0n:
      Con{"<SHOW_OOF>", Nil{}}
    case 1n+fl:
      match m:
        case SMDone{out}:
          out
        case SMRun{stk, out}:
          match stk:
            case Nil{}:
              out
            case Con{it, rest}:
              show_loop(fl, pfx, show_step(pfx, it, rest, out))

def o_show_chunks(o: O, pfx: String, out: List<&2, String>) -> List<&2, String>:
  show_loop(5000000n, pfx, SMRun{Con{SIO{o}, Nil{}}, out})

def all_digits_nonempty_go(bs: List<&2, U32>, ok: Bool) -> Bool:
  match bs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{b, rest} True{}:
      all_digits_nonempty_go(rest, is_ascii_digit(b))

def all_digits_nonempty(bs: List<&2, U32>) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{b, rest}:
      all_digits_nonempty_go(rest, is_ascii_digit(b))

def match_x_pfx_loop(rem: Nat, bs: List<&2, U32>, ok: Bool) -> Bool:
  match rem bs ok:
    case _ _ False{}:
      False{}
    case 0n rest True{}:
      all_digits_nonempty(rest)
    case 1n+r Con{b, rest} True{}:
      match_x_pfx_loop(r, rest, U32.is_eq(b, 120))
    case 1n+_ Nil{} True{}:
      False{}

def any_clash_go(ks: List<&2, List<&2, U32>>, hit: Bool, +n_xs: Nat) -> Bool:
  match ks hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{k, rest} False{}:
      any_clash_go(rest, match_x_pfx_loop(n_xs, k, True{}), n_xs)

def make_xs_str(n: Nat, acc: String) -> String:
  match n:
    case 0n:
      acc
    case 1n+r:
      make_xs_str(r, SCon{Char.from_u32(120), acc})

type PfxSt is Data:
  PfxCont{n: Nat}
  PfxDone{n: Nat}

def pfx_step(clash: Bool, n: Nat) -> PfxSt:
  match clash:
    case True{}:
      PfxCont{Nat.add(n, 1n)}
    case False{}:
      PfxDone{n}

def pick_pfx_loop(fuel: Nat, +taken: List<&2, List<&2, U32>>, st: PfxSt) -> String:
  match fuel:
    case 0n:
      "xxxx"
    case 1n+fl:
      match st:
        case PfxDone{n}:
          make_xs_str(n, SNil{})
        case PfxCont{+n}:
          pick_pfx_loop(fl, taken, pfx_step(any_clash_go(taken, False{}, n), n))

type OutDef is Data:
  OutDef{k: List<&2, U32>, T: O, v: O, opq: Bool}

def rev_outdefs(xs: List<&2, OutDef>, acc: List<&2, OutDef>) -> List<&2, OutDef>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_outdefs(rest, Con{x, acc})

def opq_prefix(opq: Bool) -> String:
  match opq:
    case True{}:
      "opaque "
    case False{}:
      ""

def show_defs_go(defs: List<&2, OutDef>, first: Bool, +pfx: String, acc: List<&2, String>) -> List<&2, String>:
  match defs first:
    case Nil{} _:
      Con{"\n", acc}
    case Con{OutDef{k, T, v, opq}, rest} True{}:
      o0 : List<&2, String> = Con{" : ", Con{C.bytes_to_str(k), Con{opq_prefix(opq), acc}}}
      o1 = o_show_chunks(T, pfx, o0)
      o2 = o_show_chunks(v, pfx, Con{" =\n  ", o1})
      show_defs_go(rest, False{}, pfx, o2)
    case Con{OutDef{k, T, v, opq}, rest} False{}:
      o0 : List<&2, String> = Con{" : ", Con{C.bytes_to_str(k), Con{opq_prefix(opq), Con{"\n\n", acc}}}}
      o1 = o_show_chunks(T, pfx, o0)
      o2 = o_show_chunks(v, pfx, Con{" =\n  ", o1})
      show_defs_go(rest, False{}, pfx, o2)

def book_show(out_defs: List<&2, OutDef>, taken_list: List<&2, List<&2, U32>>) -> String:
  pfx = pick_pfx_loop(32n, taken_list, PfxCont{1n})
  C.flatten_rev_chunks(show_defs_go(out_defs, True{}, pfx, Nil{}), SNil{})

# ---- Scope, Group, State Types & Accessors ----

type Bind is Data:
  Bind{o: O, T: Maybe<&2, E.Val>, v: Maybe<&2, E.Val>}

type Chain is Data:
  Chain{n: U32, cv: List<&2, U32>}

type Scope is Data:
  Scope{
    c: C.IntTrie<Bind>,
    ty_env: C.IntTrie<E.Val>,
    spec_env: C.IntTrie<E.Val>,
    let_env: C.IntTrie<E.Val>,
    d: U32,
    D: U32,
    cols: List<&2, Maybe<&2, E.Val>>,
    self_k: List<&2, U32>,
    empty: List<&2, O>,
    sub: Bool,
    kq: C.IntTrie<U32>,
    tags: List<&2, U32>,
    dry: Bool,
    again: Bool
  }

def scope_nil(self_k: List<&2, U32>) -> Scope:
  Scope{C.ITEmp{}, C.ITEmp{}, C.ITEmp{}, C.ITEmp{}, 0, 0, Nil{}, self_k, Nil{}, False{}, C.ITEmp{}, Nil{}, False{}, False{}}

def sc_d(sc: Scope) -> U32:
  match sc:
    case Scope{_, _, _, _, d, _, _, _, _, _, _, _, _, _}:
      d

def sc_D(sc: Scope) -> U32:
  match sc:
    case Scope{_, _, _, _, _, D, _, _, _, _, _, _, _, _}:
      D

def sc_let_env(sc: Scope) -> C.IntTrie<E.Val>:
  match sc:
    case Scope{_, _, _, le, _, _, _, _, _, _, _, _, _, _}:
      le

def sc_ty_env(sc: Scope) -> C.IntTrie<E.Val>:
  match sc:
    case Scope{_, te, _, _, _, _, _, _, _, _, _, _, _, _}:
      te

def sc_spec_env(sc: Scope) -> C.IntTrie<E.Val>:
  match sc:
    case Scope{_, _, se, _, _, _, _, _, _, _, _, _, _, _}:
      se

def sc_self_k(sc: Scope) -> List<&2, U32>:
  match sc:
    case Scope{_, _, _, _, _, _, _, sk, _, _, _, _, _, _}:
      sk

def sc_sub(sc: Scope) -> Bool:
  match sc:
    case Scope{_, _, _, _, _, _, _, _, _, s, _, _, _, _}:
      s

def sc_cols_head(sc: Scope) -> Maybe<&2, E.Val>:
  match sc:
    case Scope{_, _, _, _, _, _, Con{c0, _}, _, _, _, _, _, _, _}:
      c0
    case _:
      None{}

def sc_cols_tail(sc: Scope) -> List<&2, Maybe<&2, E.Val>>:
  match sc:
    case Scope{_, _, _, _, _, _, Con{_, cr}, _, _, _, _, _, _, _}:
      cr
    case _:
      Nil{}

def opt_set_trie(mv: Maybe<&2, E.Val>, tr: C.IntTrie<E.Val>, idx: U32) -> C.IntTrie<E.Val>:
  match mv:
    case None{}:
      tr
    case Some{val}:
      C.it_set(E.Val, tr, idx, val)

def kq_maybe_set(has_q: Bool, kq: C.IntTrie<U32>, D: U32, q: U32) -> C.IntTrie<U32>:
  match has_q:
    case True{}:
      C.it_set(U32, kq, D, q)
    case False{}:
      kq

def scope_bind(sc: Scope, o: O, +mT: Maybe<&2, E.Val>, +mv: Maybe<&2, E.Val>, mlet: Maybe<&2, E.Val>) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, +d, D, cols, self_k, empty, sub, kq, tags, dry, again}:
      c2 = C.it_set(Bind, c, d, Bind{o, mT, mv})
      ty2 = opt_set_trie(mT, ty_env, d)
      sp2 = opt_set_trie(mv, spec_env, d)
      le2 = opt_set_trie(mlet, let_env, d)
      Scope{c2, ty2, sp2, le2, U32.add(d, 1), D, cols, self_k, empty, sub, kq, tags, dry, again}

def scope_hide(sc: Scope, has_q: Bool, q: U32) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, d, +D, cols, self_k, empty, sub, kq, tags, dry, again}:
      Scope{c, ty_env, spec_env, let_env, d, U32.add(D, 1), cols, self_k, empty, sub, kq_maybe_set(has_q, kq, D, q), tags, dry, again}

def scope_var(sc: Scope, +mT: Maybe<&2, E.Val>, has_q: Bool, q: U32) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, +d, +D, cols, self_k, empty, sub, kq, tags, dry, again}:
      c2 = C.it_set(Bind, c, d, Bind{OVar{D}, mT, None{}})
      ty2 = opt_set_trie(mT, ty_env, d)
      Scope{c2, ty2, spec_env, let_env, U32.add(d, 1), U32.add(D, 1), cols, self_k, empty, sub, kq_maybe_set(has_q, kq, D, q), tags, dry, again}

def scope_var_let(sc: Scope, +mT: Maybe<&2, E.Val>, q: U32, vj: E.Val) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, +d, +D, cols, self_k, empty, sub, kq, tags, dry, again}:
      c2 = C.it_set(Bind, c, d, Bind{OVar{D}, mT, None{}})
      ty2 = opt_set_trie(mT, ty_env, d)
      le2 = C.it_set(E.Val, let_env, d, vj)
      Scope{c2, ty2, spec_env, le2, U32.add(d, 1), U32.add(D, 1), cols, self_k, empty, sub, C.it_set(U32, kq, D, q), tags, dry, again}

def scope_set_cols(sc: Scope, cols2: List<&2, Maybe<&2, E.Val>>) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, d, D, _, self_k, empty, sub, kq, tags, dry, again}:
      Scope{c, ty_env, spec_env, let_env, d, D, cols2, self_k, empty, sub, kq, tags, dry, again}

def scope_set_sub(sc: Scope, sub2: Bool) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty, _, kq, tags, dry, again}:
      Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty, sub2, kq, tags, dry, again}

def scope_set_dry(sc: Scope, dry2: Bool) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty, sub, kq, tags, _, again}:
      Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty, sub, kq, tags, dry2, again}

def scope_set_dry_again(sc: Scope, dry2: Bool, again2: Bool) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty, sub, kq, tags, _, _}:
      Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty, sub, kq, tags, dry2, again2}

def scope_set_empty(sc: Scope, empty2: List<&2, O>) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, _, sub, kq, tags, dry, again}:
      Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty2, sub, kq, tags, dry, again}

def scope_add_tag(sc: Scope, t: U32) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty, sub, kq, tags, dry, again}:
      Scope{c, ty_env, spec_env, let_env, d, D, cols, self_k, empty, sub, kq, Con{t, tags}, dry, again}

def scope_with_D_kq(sc: Scope, D2: U32, kq2: C.IntTrie<U32>) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, d, _, cols, self_k, empty, sub, _, tags, dry, again}:
      Scope{c, ty_env, spec_env, let_env, d, D2, cols, self_k, empty, sub, kq2, tags, dry, again}

def scope_reset_local(sc: Scope, cols2: List<&2, Maybe<&2, E.Val>>) -> Scope:
  match sc:
    case Scope{_, _, _, _, _, D, _, self_k, empty, _, kq, tags, dry, again}:
      Scope{C.ITEmp{}, C.ITEmp{}, C.ITEmp{}, C.ITEmp{}, 0, D, cols2, self_k, empty, False{}, kq, tags, dry, again}

def map_o_move(xs: List<&2, O>, +a: U32, +b: U32, acc: List<&2, O>) -> List<&2, O>:
  match xs:
    case Nil{}:
      rev_os(acc, Nil{})
    case Con{o, rest}:
      map_o_move(rest, a, b, Con{o_move(o, a, b), acc})

def tags_move_if(eq: Bool, t: U32, b: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match eq:
    case True{}:
      Con{b, Con{t, acc}}
    case False{}:
      Con{t, acc}

def tags_move_go(ts: List<&2, U32>, +a: U32, +b: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match ts:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{+t, rest}:
      tags_move_go(rest, a, b, tags_move_if(U32.is_eq(t, a), t, b, acc))

def c_move_bind(mb: Maybe<&2, Bind>, c: C.IntTrie<Bind>, i: U32, a: U32, b: U32) -> C.IntTrie<Bind>:
  match mb:
    case None{}:
      c
    case Some{Bind{o, T, v}}:
      C.it_set(Bind, c, i, Bind{o_move(o, a, b), T, v})

type CMoveSt is Data:
  CMCont{i: U32, c: C.IntTrie<Bind>}
  CMDone{c: C.IntTrie<Bind>}

def cm_step(lt: Bool, +i: U32, +c: C.IntTrie<Bind>, a: U32, b: U32) -> CMoveSt:
  match lt:
    case False{}:
      CMDone{c}
    case True{}:
      CMCont{U32.add(i, 1), c_move_bind(C.it_get(Bind, c, i), c, i, a, b)}

def c_move_loop(fuel: Nat, +d: U32, +a: U32, +b: U32, st: CMoveSt) -> C.IntTrie<Bind>:
  match fuel:
    case 0n:
      match st:
        case CMDone{c}:
          c
        case CMCont{_, c}:
          c
    case 1n+fl:
      match st:
        case CMDone{c}:
          c
        case CMCont{+i, c}:
          c_move_loop(fl, d, a, b, cm_step(U32.is_lt(i, d), i, c, a, b))

def scope_move(sc: Scope, +a: U32, +b: U32) -> Scope:
  match sc:
    case Scope{c, ty_env, spec_env, let_env, +d, D, cols, self_k, empty, sub, kq, tags, dry, again}:
      c2 = c_move_loop(10000n, d, a, b, CMCont{0, c})
      empty2 = map_o_move(empty, a, b, Nil{})
      tags2 = tags_move_go(tags, a, b, Nil{})
      Scope{c2, ty_env, spec_env, let_env, d, D, cols, self_k, empty2, sub, kq, tags2, dry, again}

def maybe_u32_or(m: Maybe<&2, U32>, def_v: U32) -> U32:
  match m:
    case Some{v}:
      v
    case None{}:
      def_v

def kq_get(kq: C.IntTrie<U32>, l: U32) -> U32:
  maybe_u32_or(C.it_get(U32, kq, l), 1)

# ---- Group Analysis (group_new, back) ----

type Group is Data:
  Group{k: List<&2, U32>, ms: List<&2, List<&2, U32>>, qs: List<&2, U32>}

def count_leading_lams_loop(fuel: Nat, t: C.CTerm, acc: U32) -> U32:
  match fuel:
    case 0n:
      acc
    case 1n+fl:
      match t:
        case C.CAnn{x, _}:
          count_leading_lams_loop(fl, x, acc)
        case C.CLam{_, _, _, f}:
          count_leading_lams_loop(fl, f, U32.add(acc, 1))
        case _:
          acc

type UnappCT is Data:
  UnappCT{h: C.CTerm, xs: List<&2, C.CTerm>}

def unapp_ct_loop(fuel: Nat, t: C.CTerm, acc: List<&2, C.CTerm>) -> UnappCT:
  match fuel:
    case 0n:
      UnappCT{t, acc}
    case 1n+fl:
      match t:
        case C.CAnn{x, _}:
          unapp_ct_loop(fl, x, acc)
        case C.CApp{f, x}:
          unapp_ct_loop(fl, f, Con{x, acc})
        case other:
          UnappCT{other, acc}

type BackNext is Data:
  BackNext{stk: List<&2, C.CTerm>, acc: List<&2, List<&2, C.CTerm>>}

def back_ref_m(eq: Bool, xs: List<&2, C.CTerm>, rest: List<&2, C.CTerm>, acc: List<&2, List<&2, C.CTerm>>) -> BackNext:
  match eq xs:
    case True{} Con{x0, xr}:
      BackNext{rest, Con{Con{x0, xr}, acc}}
    case True{} Nil{}:
      BackNext{rest, acc}
    case False{} other_xs:
      BackNext{C.app_cterms(other_xs, rest), acc}

def back_ua_m(ua: UnappCT, k: List<&2, U32>, rest: List<&2, C.CTerm>, acc: List<&2, List<&2, C.CTerm>>) -> BackNext:
  match ua:
    case UnappCT{h, xs}:
      match h:
        case C.CRef{rk, _}:
          back_ref_m(C.u32_list_eq(rk, k), xs, rest, acc)
        case other:
          BackNext{Con{other, C.app_cterms(xs, rest)}, acc}

def back_loop(fuel: Nat, +k: List<&2, U32>, bn: BackNext) -> List<&2, List<&2, C.CTerm>>:
  match fuel:
    case 0n:
      match bn:
        case BackNext{_, acc}:
          acc
    case 1n+fl:
      match bn:
        case BackNext{stk, acc}:
          match stk:
            case Nil{}:
              acc
            case Con{t, rest}:
              match t:
                case C.CApp{f, x}:
                  back_loop(fl, k, back_ua_m(unapp_ct_loop(1000n, C.CApp{f, x}, Nil{}), k, rest, acc))
                case C.CAnn{x, _}:
                  back_loop(fl, k, BackNext{Con{x, rest}, acc})
                case C.CLet{_, _, _, vs, f}:
                  back_loop(fl, k, BackNext{C.app_cterms(vs, Con{f, rest}), acc})
                case C.CTyp{g}:
                  back_loop(fl, k, BackNext{Con{g, rest}, acc})
                case C.CMin{a, b}:
                  back_loop(fl, k, BackNext{Con{a, Con{b, rest}}, acc})
                case C.CAll{_, _, _, tyA, tyB}:
                  back_loop(fl, k, BackNext{Con{tyA, Con{tyB, rest}}, acc})
                case C.CLam{_, _, _, f}:
                  back_loop(fl, k, BackNext{Con{f, rest}, acc})
                case C.CADT{_, xs, _}:
                  back_loop(fl, k, BackNext{C.app_cterms(xs, rest), acc})
                case C.CCtr{_, xs}:
                  back_loop(fl, k, BackNext{C.app_cterms(xs, rest), acc})
                case C.CMat{_, h, m}:
                  back_loop(fl, k, BackNext{Con{h, Con{m, rest}}, acc})
                case C.CEql{a, b, T}:
                  back_loop(fl, k, BackNext{Con{a, Con{b, Con{T, rest}}}, acc})
                case C.CRwt{e, p, f}:
                  back_loop(fl, k, BackNext{Con{e, Con{p, Con{f, rest}}}, acc})
                case _:
                  back_loop(fl, k, BackNext{rest, acc})

def cterm_is_var_j_loop(fuel: Nat, t: C.CTerm, +j: U32) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match t:
        case C.CAnn{x, _}:
          cterm_is_var_j_loop(fl, x, j)
        case C.CVar{_, i, False{}, _}:
          U32.is_eq(i, j)
        case _:
          False{}

type NthCTSt is Data:
  NCTCont{xs: List<&2, C.CTerm>, j: U32}
  NCTDone{r: Maybe<&2, C.CTerm>}

def nct_step(is_z: Bool, x: C.CTerm, rest: List<&2, C.CTerm>, j: U32) -> NthCTSt:
  match is_z:
    case True{}:
      NCTDone{Some{x}}
    case False{}:
      NCTCont{rest, U32.sub(j, 1)}

def nth_cterm_loop(fuel: Nat, st: NthCTSt) -> Maybe<&2, C.CTerm>:
  match fuel:
    case 0n:
      None{}
    case 1n+fl:
      match st:
        case NCTDone{r}:
          r
        case NCTCont{xs, +j}:
          match xs:
            case Nil{}:
              None{}
            case Con{x, rest}:
              nth_cterm_loop(fl, nct_step(U32.is_eq(j, 0), x, rest, j))

def call_at_j_ok(mt: Maybe<&2, C.CTerm>, j: U32) -> Bool:
  match mt:
    case None{}:
      False{}
    case Some{t}:
      cterm_is_var_j_loop(100n, t, j)

def all_calls_at_j(cs: List<&2, List<&2, C.CTerm>>, ok: Bool, +j: U32) -> Bool:
  match cs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{xs, rest} True{}:
      all_calls_at_j(rest, call_at_j_ok(nth_cterm_loop(1000n, NCTCont{xs, j}), j), j)

type LeadSt is Data:
  LeadCont{j: U32}
  LeadDone{j: U32}

def lead_step(ok: Bool, j: U32) -> LeadSt:
  match ok:
    case True{}:
      LeadCont{U32.add(j, 1)}
    case False{}:
      LeadDone{j}

def helper_lead_loop(fuel: Nat, +n: U32, +cs: List<&2, List<&2, C.CTerm>>, st: LeadSt) -> U32:
  match fuel:
    case 0n:
      0
    case 1n+fl:
      match st:
        case LeadDone{j}:
          j
        case LeadCont{+j}:
          ok = Bool.and(U32.is_lt(j, n), all_calls_at_j(cs, True{}, j))
          helper_lead_loop(fl, n, cs, lead_step(ok, j))

def helper_lead_nonempty(cs: List<&2, List<&2, C.CTerm>>, n: U32) -> U32:
  match cs:
    case Nil{}:
      0
    case Con{c0, cr}:
      helper_lead_loop(1000n, n, Con{c0, cr}, LeadCont{0})

def helper_lead_tld(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>) -> U32:
  match mt:
    case Some{C.CDefDecl{_, _, _, Some{+body}, _, _, _, _, _}}:
      n = count_leading_lams_loop(1000n, body, 0)
      cs = back_loop(200000n, k, BackNext{Con{body, Nil{}}, Nil{}})
      helper_lead_nonempty(cs, n)
    case _:
      0

def u32_min_if(le: Bool, a: U32, b: U32) -> U32:
  match le:
    case True{}:
      a
    case False{}:
      b

def u32_min(+a: U32, +b: U32) -> U32:
  u32_min_if(U32.is_le(a, b), a, b)

def helpers_min_lead(hs: List<&2, List<&2, U32>>, +bk: C.CBook, +k: List<&2, U32>, acc: U32) -> U32:
  match hs:
    case Nil{}:
      acc
    case Con{h, rest}:
      l = helper_lead_tld(E.tld_get(bk, h), k)
      helpers_min_lead(rest, bk, k, u32_min(acc, l))

def push_if_nz(is_z: Bool, q: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match is_z:
    case True{}:
      acc
    case False{}:
      Con{q, acc}

type TDQSt is Data:
  TDQCont{doms: List<&2, E.DomEntry>, rem: U32, acc: List<&2, U32>}
  TDQDone{out: List<&2, U32>}

def tdq_step(is_z: Bool, rest: List<&2, E.DomEntry>, rem: U32, q: U32, acc: List<&2, U32>) -> TDQSt:
  match is_z:
    case True{}:
      TDQDone{C.rev_u32(acc, Nil{})}
    case False{}:
      TDQCont{rest, U32.sub(rem, 1), Con{q, acc}}

def take_dom_qs_loop(fuel: Nat, st: TDQSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+fl:
      match st:
        case TDQDone{out}:
          out
        case TDQCont{doms, +rem, acc}:
          match doms:
            case Nil{}:
              C.rev_u32(acc, Nil{})
            case Con{E.DomEntry{q, _, _}, rest}:
              take_dom_qs_loop(fl, tdq_step(U32.is_eq(rem, 0), rest, rem, E.quant_u32(q), acc))

def take_dom_qs(doms: List<&2, E.DomEntry>, rem: U32) -> List<&2, U32>:
  take_dom_qs_loop(10000n, TDQCont{doms, rem, Nil{}})

def any_live_after_x(qs: List<&2, U32>, hit: Bool, j: U32, +nx: U32) -> Bool:
  match qs hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{q, rest} False{}:
      +j2 = j
      any_live_after_x(rest, Bool.and(U32.is_gt(q, 0), U32.is_ge(j2, nx)), U32.add(j2, 1), nx)

def tld_x(tld: C.CTLD) -> U32:
  match tld:
    case C.CDefDecl{_, x, _, _, _, _, _, _, _}:
      x
    case C.CADTDecl{_, _, _, _, _}:
      0

def group_new_finish(ok: Bool, +k: List<&2, U32>, hs: List<&2, List<&2, U32>>, qs: List<&2, U32>) -> Maybe<&2, Group>:
  match ok:
    case True{}:
      Some{Group{k, Con{k, hs}, qs}}
    case False{}:
      None{}

def group_new_tu(tu: E.TeleUnbindRes, nx: U32, k: List<&2, U32>, hs: List<&2, List<&2, U32>>, lead: U32) -> Maybe<&2, Group>:
  match tu:
    case E.TeleUnbindRes{doms, _}:
      +qs = take_dom_qs(doms, lead)
      group_new_finish(any_live_after_x(qs, False{}, 0, nx), k, hs, qs)

def group_new_tld(mt: Maybe<&2, C.CTLD>, bk: C.CBook, k: List<&2, U32>, hs: List<&2, List<&2, U32>>, lead: U32) -> Maybe<&2, Group>:
  match mt:
    case None{}:
      None{}
    case Some{+tld}:
      group_new_tu(E.tele_unbind(bk, E.VThunk{E.tld_type(tld), C.ITEmp{}}), tld_x(tld), k, hs, lead)

def group_new(+bk: C.CBook, +k: List<&2, U32>, hs: List<&2, List<&2, U32>>) -> Maybe<&2, Group>:
  match hs:
    case Nil{}:
      None{}
    case Con{h0, hr}:
      +hs2 : List<&2, List<&2, U32>> = Con{h0, hr}
      lead = helpers_min_lead(hs2, bk, k, 1000000)
      group_new_tld(E.tld_get(bk, k), bk, k, hs2, lead)

# ---- SafeState, item_key, fresh ----

type TodoItem is Data:
  TodoItem{k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>}

type SafeState is Data:
  SafeState{
    book: C.CBook,
    mb: C.CBook,
    out_rev: List<&2, OutDef>,
    names: C.NameMap<List<&2, U32>>,
    name_keys: List<&2, List<&2, U32>>,
    seen: C.NameMap<U32>,
    todo: List<&2, TodoItem>,
    taken: C.NameMap<U32>,
    taken_list: List<&2, List<&2, U32>>,
    fail: C.NameMap<String>,
    groups: C.NameMap<Group>,
    groups_count: U32,
    stack: List<&2, List<&2, U32>>,
    going: C.NameMap<U32>,
    grew: Bool,
    consts: C.NameMap<List<&2, U32>>,
    fin: C.NameMap<Bool>,
    order_idx: C.NameMap<U32>,
    inst_cands: C.NameMap<List<&2, List<&2, E.Val>>>
  }

def ss_book(ss: SafeState) -> C.CBook:
  match ss:
    case SafeState{book, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      book

def ss_mb(ss: SafeState) -> C.CBook:
  match ss:
    case SafeState{_, mb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      mb

def opt_bytes_or(m: Maybe<&2, List<&2, U32>>, def_v: List<&2, U32>) -> List<&2, U32>:
  match m:
    case Some{v}:
      v
    case None{}:
      def_v

def ss_names_get(ss: SafeState, key: List<&2, U32>) -> List<&2, U32>:
  match ss:
    case SafeState{_, _, _, names, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      opt_bytes_or(C.nm_get(List<&2, U32>, names, key), Nil{})

def st_restore_undo(saved: SafeState, groups2: C.NameMap<Group>, gc2: U32, grew2: Bool) -> SafeState:
  match saved:
    case SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, _, _, stack, going, _, consts, fin, order_idx, inst_cands}:
      SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups2, gc2, stack, going, grew2, consts, fin, order_idx, inst_cands}

def ss_push_out(ss: SafeState, d: OutDef) -> SafeState:
  match ss:
    case SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}:
      SafeState{book, mb, Con{d, out_rev}, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}

def ss_set_fail(ss: SafeState, n: List<&2, U32>, msg: String) -> SafeState:
  match ss:
    case SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}:
      SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, C.nm_set(String, fail, n, msg), groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}

def ss_set_fin(ss: SafeState, fin2: C.NameMap<Bool>) -> SafeState:
  match ss:
    case SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, _, order_idx, inst_cands}:
      SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin2, order_idx, inst_cands}

def ss_set_groups(ss: SafeState, groups2: C.NameMap<Group>, gc2: U32, grew2: Bool) -> SafeState:
  match ss:
    case SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, _, _, stack, going, _, consts, fin, order_idx, inst_cands}:
      SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups2, gc2, stack, going, grew2, consts, fin, order_idx, inst_cands}

def pop_name_list(xs: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def ss_pop_stack(ss: SafeState, key: List<&2, U32>) -> SafeState:
  match ss:
    case SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}:
      SafeState{book, mb, out_rev, names, name_keys, seen, todo, taken, taken_list, fail, groups, gc, pop_name_list(stack), C.nm_set(U32, going, key, 0), grew, consts, fin, order_idx, inst_cands}

def going_has(going: C.NameMap<U32>, key: List<&2, U32>) -> Bool:
  U32.is_eq(maybe_u32_or(C.nm_get(U32, going, key), 0), 1)

def stack_top_eq(stack: List<&2, List<&2, U32>>, key: List<&2, U32>) -> Bool:
  match stack:
    case Con{top, _}:
      C.u32_list_eq(top, key)
    case Nil{}:
      False{}

type FreshRes is Data:
  FreshRes{name: List<&2, U32>, st: SafeState}

type FreshSt is Data:
  FrCont{cand: List<&2, U32>, i: U32}
  FrDone{cand: List<&2, U32>}

def fresh_step(has: Bool, cand: List<&2, U32>, base: List<&2, U32>, +i: U32) -> FreshSt:
  match has:
    case False{}:
      FrDone{cand}
    case True{}:
      c2 = C.rev_u32_app(base, Con{95, C.str_to_bytes(C.u32_show(i))})
      FrCont{c2, U32.add(i, 1)}

def fresh_loop(fuel: Nat, +taken: C.NameMap<U32>, +base: List<&2, U32>, st: FreshSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      base
    case 1n+fl:
      match st:
        case FrDone{cand}:
          cand
        case FrCont{+cand, i}:
          fresh_loop(fl, taken, base, fresh_step(C.nm_has(U32, taken, cand), cand, base, i))

def st_fresh(st: SafeState, +base: List<&2, U32>) -> FreshRes:
  match st:
    case SafeState{book, mb, out_rev, names, name_keys, seen, todo, +taken, taken_list, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}:
      +n = fresh_loop(100000n, taken, base, FrCont{base, 1})
      st2 : SafeState = SafeState{book, mb, out_rev, names, name_keys, seen, todo, C.nm_set(U32, taken, n, 1), Con{n, taken_list}, fail, groups, gc, stack, going, grew, consts, fin, order_idx, inst_cands}
      FreshRes{n, st2}

def item_key_cols(cols: List<&2, Maybe<&2, E.Val>>, +bk: C.CBook, acc: List<&2, U32>) -> List<&2, U32>:
  match cols:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{None{}, rest}:
      item_key_cols(rest, bk, acc)
    case Con{Some{v}, rest}:
      tk = E.tkey_val(bk, v)
      item_key_cols(rest, bk, C.rev_u32(tk, Con{10, acc}))

def item_key(bk: C.CBook, k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>) -> List<&2, U32>:
  item_key_cols(cols, bk, C.rev_u32(k, Nil{}))

def col_tag_byte(hv: E.Val) -> U32:
  match hv:
    case E.VQua{q}:
      U32.add(48, E.quant_u32(q))
    case _:
      118

def col_tag_go(cols: List<&2, Maybe<&2, E.Val>>, acc: List<&2, U32>) -> List<&2, U32>:
  match cols:
    case Nil{}:
      C.rev_u32(acc, Nil{})
    case Con{None{}, rest}:
      col_tag_go(rest, acc)
    case Con{Some{v}, rest}:
      col_tag_go(rest, Con{col_tag_byte(E.force_head(v)), acc})

def item_base_tab_if(is_tab: Bool, rest: List<&2, U32>, orig: List<&2, U32>) -> List<&2, U32>:
  match is_tab:
    case True{}:
      name_tt(C.rev_u32_app(rest, C.str_to_bytes(".group")))
    case False{}:
      name_tt(orig)

def item_base_head(k: List<&2, U32>) -> List<&2, U32>:
  match k:
    case Con{+b, +rest}:
      item_base_tab_if(U32.is_eq(b, 9), rest, Con{b, rest})
    case Nil{}:
      Nil{}

def item_base_append(tag: List<&2, U32>, base0: List<&2, U32>) -> List<&2, U32>:
  match tag:
    case Nil{}:
      base0
    case non_empty:
      C.rev_u32_app(base0, Con{46, Con{113, non_empty}})

def item_base_name(k: List<&2, U32>, cols: List<&2, Maybe<&2, E.Val>>) -> List<&2, U32>:
  item_base_append(col_tag_go(cols, Nil{}), item_base_head(k))

def is_tab_key(k: List<&2, U32>) -> Bool:
  match k:
    case Con{b, _}:
      U32.is_eq(b, 9)
    case Nil{}:
      False{}

def key_head_go(bs: List<&2, U32>, done: Bool, acc: List<&2, U32>) -> List<&2, U32>:
  match bs done:
    case _ True{}:
      C.rev_u32(acc, Nil{})
    case Nil{} False{}:
      C.rev_u32(acc, Nil{})
    case Con{+b, rest} False{}:
      key_head_go(rest, U32.is_eq(b, 10), push_if_nz(U32.is_eq(b, 10), b, acc))

def key_head(bs: List<&2, U32>) -> List<&2, U32>:
  key_head_go(bs, False{}, Nil{})

def rev_cols(xs: List<&2, Maybe<&2, E.Val>>, acc: List<&2, Maybe<&2, E.Val>>) -> List<&2, Maybe<&2, E.Val>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      rev_cols(rest, Con{x, acc})

def app_cols(xs: List<&2, Maybe<&2, E.Val>>, ys: List<&2, Maybe<&2, E.Val>>) -> List<&2, Maybe<&2, E.Val>>:
  rev_cols(rev_cols(xs, Nil{}), ys)

def vals_to_some_cols(xs: List<&2, E.Val>, acc: List<&2, Maybe<&2, E.Val>>) -> List<&2, Maybe<&2, E.Val>>:
  match xs:
    case Nil{}:
      rev_cols(acc, Nil{})
    case Con{v, rest}:
      vals_to_some_cols(rest, Con{Some{v}, acc})

def opt_val_if(lt: Bool, v: E.Val) -> Maybe<&2, E.Val>:
  match lt:
    case True{}:
      Some{v}
    case False{}:
      None{}

def vals_to_group_cols(xs: List<&2, E.Val>, idx: U32, +nx: U32, acc: List<&2, Maybe<&2, E.Val>>) -> List<&2, Maybe<&2, E.Val>>:
  match xs:
    case Nil{}:
      rev_cols(acc, Nil{})
    case Con{v, rest}:
      +i2 = idx
      vals_to_group_cols(rest, U32.add(i2, 1), nx, Con{opt_val_if(U32.is_lt(i2, nx), v), acc})

# ---- Convoy Variable Computation ----

def u32_in_list_step(rest: List<&2, U32>, eq: Bool, x: U32) -> Bool:
  match rest eq:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{y, more} False{}:
      +x2 = x
      u32_in_list_step(more, U32.is_eq(y, x2), x2)

def u32_in_list(xs: List<&2, U32>, x: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, rest}:
      +x2 = x
      u32_in_list_step(rest, U32.is_eq(y, x2), x2)

def u32_add_uniq_if(has: Bool, x: U32, xs: List<&2, U32>) -> List<&2, U32>:
  match has:
    case True{}:
      xs
    case False{}:
      Con{x, xs}

def u32_add_uniq(+x: U32, +xs: List<&2, U32>) -> List<&2, U32>:
  u32_add_uniq_if(u32_in_list(xs, x), x, xs)

def u32_ins_push(le: Bool, x: U32, y: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match le:
    case True{}:
      Con{y, Con{x, acc}}
    case False{}:
      Con{y, acc}

def u32_insert_go(xs: List<&2, U32>, placed: Bool, +x: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match xs placed:
    case Nil{} True{}:
      C.rev_u32(acc, Nil{})
    case Nil{} False{}:
      C.rev_u32(Con{x, acc}, Nil{})
    case Con{y, rest} True{}:
      u32_insert_go(rest, True{}, x, Con{y, acc})
    case Con{+y, rest} False{}:
      +le = U32.is_le(x, y)
      u32_insert_go(rest, le, x, u32_ins_push(le, x, y, acc))

def u32_sort(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      u32_sort(rest, u32_insert_go(acc, False{}, x, Nil{}))

def is_kind_2(mk: Maybe<&2, U32>) -> Bool:
  match mk:
    case Some{k}:
      U32.is_eq(k, 2)
    case None{}:
      False{}

def is_data_kvar_eq(eq: Bool, bk: C.CBook, sc: Scope, bT: E.Val) -> Bool:
  match eq:
    case False{}:
      False{}
    case True{}:
      match sc:
        case Scope{_, _, spec_env, let_env, d, _, _, _, _, _, _, _, _, _}:
          is_kind_2(E.kind_of(bk, let_env, spec_env, d, bT))

def is_data_kvar_bind(mb: Maybe<&2, Bind>, bk: C.CBook, sc: Scope, l: U32) -> Bool:
  match mb:
    case Some{Bind{OVar{bl}, Some{bT}, _}}:
      is_data_kvar_eq(U32.is_eq(bl, l), bk, sc, bT)
    case _:
      False{}

type DKSt is Data:
  DKCont{i: U32}
  DKDone{hit: Bool}

def dk_hit_if(hit: Bool, i: U32) -> DKSt:
  match hit:
    case True{}:
      DKDone{True{}}
    case False{}:
      DKCont{U32.add(i, 1)}

def dk_step(lt: Bool, bk: C.CBook, sc: Scope, c: C.IntTrie<Bind>, l: U32, +i: U32) -> DKSt:
  match lt:
    case False{}:
      DKDone{False{}}
    case True{}:
      dk_hit_if(is_data_kvar_bind(C.it_get(Bind, c, i), bk, sc, l), i)

def dk_step_sc(+sc: Scope, bk: C.CBook, l: U32, +i: U32) -> DKSt:
  match sc:
    case Scope{c, _, _, _, d, _, _, _, _, _, _, _, _, _}:
      dk_step(U32.is_lt(i, d), bk, sc, c, l, i)

def is_data_kvar_loop(fuel: Nat, +bk: C.CBook, +sc: Scope, +l: U32, st: DKSt) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+fl:
      match st:
        case DKDone{hit}:
          hit
        case DKCont{i}:
          is_data_kvar_loop(fl, bk, sc, l, dk_step_sc(sc, bk, l, i))

def use_of(us: C.IntTrie<U32>, l: U32) -> U32:
  maybe_u32_or(C.it_get(U32, us, l), 0)

def cv0_push_if(ok: Bool, l: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match ok:
    case True{}:
      Con{l, acc}
    case False{}:
      acc

def cv0_check_data(pre_ok: Bool, bk: C.CBook, sc: Scope, +l: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match pre_ok:
    case False{}:
      acc
    case True{}:
      cv0_push_if(Bool.not(is_data_kvar_loop(10000n, bk, sc, l, DKCont{0})), l, acc)

type CV0St is Data:
  CV0Cont{l: U32, acc: List<&2, U32>}
  CV0Done{acc: List<&2, U32>}

def cv0_step(lt: Bool, bk: C.CBook, sc: Scope, us: C.IntTrie<U32>, kq: C.IntTrie<U32>, +l: U32, acc: List<&2, U32>) -> CV0St:
  match lt:
    case False{}:
      CV0Done{acc}
    case True{}:
      pre = Bool.and(U32.is_eq(kq_get(kq, l), 1), U32.is_gt(use_of(us, l), 1))
      CV0Cont{U32.add(l, 1), cv0_check_data(pre, bk, sc, l, acc)}

def cv0_step_sc(+sc: Scope, bk: C.CBook, us: C.IntTrie<U32>, +l: U32, acc: List<&2, U32>) -> CV0St:
  match sc:
    case Scope{_, _, _, _, _, D, _, _, _, _, kq, _, _, _}:
      cv0_step(U32.is_lt(l, D), bk, sc, us, kq, l, acc)

def cv0_loop(fuel: Nat, +bk: C.CBook, +sc: Scope, +us: C.IntTrie<U32>, st: CV0St) -> List<&2, U32>:
  match fuel:
    case 0n:
      match st:
        case CV0Done{acc}:
          acc
        case CV0Cont{_, acc}:
          acc
    case 1n+fl:
      match st:
        case CV0Done{acc}:
          acc
        case CV0Cont{l, acc}:
          cv0_loop(fl, bk, sc, us, cv0_step_sc(sc, bk, us, l, acc))

def cv1_expand_one(in_t: Bool, in_tm1: Bool, +l: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match in_t in_tm1:
    case True{} _:
      u32_add_uniq(U32.add(l, 1), u32_add_uniq(l, acc))
    case False{} True{}:
      u32_add_uniq(l, u32_add_uniq(U32.sub(l, 1), acc))
    case False{} False{}:
      u32_add_uniq(l, acc)

def cv1_expand(cv0: List<&2, U32>, +tags: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match cv0:
    case Nil{}:
      acc
    case Con{+l, rest}:
      in_t = u32_in_list(tags, l)
      in_tm1 = Bool.and(U32.is_gt(l, 0), u32_in_list(tags, U32.sub(l, 1)))
      cv1_expand(rest, tags, cv1_expand_one(in_t, in_tm1, l, acc))

def trie_keys_push(ms: Maybe<&2, U32>, l: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match ms:
    case Some{_}:
      Con{l, acc}
    case None{}:
      acc

type TKSt is Data:
  TKCont{l: U32, acc: List<&2, U32>}
  TKDone{acc: List<&2, U32>}

def tk_step(lt: Bool, tr: C.IntTrie<U32>, +l: U32, acc: List<&2, U32>) -> TKSt:
  match lt:
    case False{}:
      TKDone{acc}
    case True{}:
      TKCont{U32.add(l, 1), trie_keys_push(C.it_get(U32, tr, l), l, acc)}

def trie_keys_loop(fuel: Nat, +D: U32, +tr: C.IntTrie<U32>, st: TKSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      match st:
        case TKDone{acc}:
          acc
        case TKCont{_, acc}:
          acc
    case 1n+fl:
      match st:
        case TKDone{acc}:
          acc
        case TKCont{+l, acc}:
          trie_keys_loop(fl, D, tr, tk_step(U32.is_lt(l, D), tr, l, acc))

def filter_not_in_push(in_vs: Bool, l: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match in_vs:
    case True{}:
      acc
    case False{}:
      Con{l, acc}

def filter_not_in(xs: List<&2, U32>, +vs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{+l, rest}:
      filter_not_in(rest, vs, filter_not_in_push(u32_in_list(vs, l), l, acc))

def any_in_trie_step(xs: List<&2, U32>, hit: Bool, +tr: C.IntTrie<U32>) -> Bool:
  match xs hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{l, rest} False{}:
      any_in_trie_step(rest, C.maybe_is_some(U32, C.it_get(U32, tr, l)), tr)

def any_in_list_step(xs: List<&2, U32>, hit: Bool, +vs: List<&2, U32>) -> Bool:
  match xs hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{l, rest} False{}:
      any_in_list_step(rest, u32_in_list(vs, l), vs)

type JsRes is Data:
  JsRes{has_any: Bool, set: C.IntTrie<U32>}

def js_add_if(hit: Bool, j: U32, has_any: Bool, set: C.IntTrie<U32>) -> JsRes:
  match hit:
    case True{}:
      JsRes{True{}, C.it_set(U32, set, j, 1)}
    case False{}:
      JsRes{has_any, set}

def js_bind_check(mb: Maybe<&2, Bind>, D: U32, vs: List<&2, U32>, j: U32, has_any: Bool, set: C.IntTrie<U32>) -> JsRes:
  match mb:
    case None{}:
      JsRes{has_any, set}
    case Some{Bind{bo, _, _}}:
      ks = trie_keys_loop(10000n, D, o_uses(bo), TKCont{0, Nil{}})
      js_add_if(any_in_list_step(ks, False{}, vs), j, has_any, set)

type JsSt is Data:
  JSCont{j: U32, jr: JsRes}
  JSDone{jr: JsRes}

def js_step(lt: Bool, D: U32, c: C.IntTrie<Bind>, vs: List<&2, U32>, +j: U32, jr: JsRes) -> JsSt:
  match lt jr:
    case False{} r:
      JSDone{r}
    case True{} JsRes{ha, set}:
      JSCont{U32.add(j, 1), js_bind_check(C.it_get(Bind, c, j), D, vs, j, ha, set)}

def js_loop(fuel: Nat, +i: U32, +D: U32, +c: C.IntTrie<Bind>, +vs: List<&2, U32>, st: JsSt) -> JsRes:
  match fuel:
    case 0n:
      match st:
        case JSDone{r}:
          r
        case JSCont{_, r}:
          r
    case 1n+fl:
      match st:
        case JSDone{r}:
          r
        case JSCont{+j, jr}:
          js_loop(fl, i, D, c, vs, js_step(U32.is_lt(j, i), D, c, vs, j, jr))

def u32_union_all(ls: List<&2, U32>, vs: List<&2, U32>) -> List<&2, U32>:
  match ls:
    case Nil{}:
      vs
    case Con{l, rest}:
      u32_union_all(rest, u32_add_uniq(l, vs))

def cv_dep_ment(ment: Bool, ls: List<&2, U32>, vs: List<&2, U32>) -> List<&2, U32>:
  match ment:
    case True{}:
      u32_union_all(ls, vs)
    case False{}:
      vs

def cv_dep_js(jr: JsRes, bk: C.CBook, d: U32, bT: E.Val, ls: List<&2, U32>, vs: List<&2, U32>) -> List<&2, U32>:
  match jr:
    case JsRes{False{}, _}:
      vs
    case JsRes{True{}, set}:
      cv_dep_ment(E.mentions_in_set(E.quote_val(bk, bT, d), set), ls, vs)

def cv_dep_any_used(any_u: Bool, bk: C.CBook, d: U32, D: U32, c: C.IntTrie<Bind>, i: U32, bT: E.Val, ls: List<&2, U32>, +vs: List<&2, U32>) -> List<&2, U32>:
  match any_u:
    case False{}:
      vs
    case True{}:
      cv_dep_js(js_loop(10000n, i, D, c, vs, JSCont{0, JsRes{False{}, C.ITEmp{}}}), bk, d, bT, ls, vs)

def cv_dep_bind(mb: Maybe<&2, Bind>, bk: C.CBook, d: U32, +D: U32, c: C.IntTrie<Bind>, us: C.IntTrie<U32>, i: U32, +vs: List<&2, U32>) -> List<&2, U32>:
  match mb:
    case Some{Bind{bo, Some{bT}, _}}:
      +ls = filter_not_in(trie_keys_loop(10000n, D, o_uses(bo), TKCont{0, Nil{}}), vs, Nil{})
      cv_dep_any_used(any_in_trie_step(ls, False{}, us), bk, d, D, c, i, bT, ls, vs)
    case _:
      vs

type CDSt is Data:
  CDCont{i: U32, vs: List<&2, U32>}
  CDDone{vs: List<&2, U32>}

def cd_step(lt: Bool, bk: C.CBook, d: U32, D: U32, +c: C.IntTrie<Bind>, us: C.IntTrie<U32>, +i: U32, vs: List<&2, U32>) -> CDSt:
  match lt:
    case False{}:
      CDDone{vs}
    case True{}:
      CDCont{U32.add(i, 1), cv_dep_bind(C.it_get(Bind, c, i), bk, d, D, c, us, i, vs)}

def cv_dep_loop(fuel: Nat, +bk: C.CBook, +d: U32, +D: U32, +c: C.IntTrie<Bind>, +us: C.IntTrie<U32>, st: CDSt) -> List<&2, U32>:
  match fuel:
    case 0n:
      match st:
        case CDDone{vs}:
          vs
        case CDCont{_, vs}:
          vs
    case 1n+fl:
      match st:
        case CDDone{vs}:
          vs
        case CDCont{+i, vs}:
          cv_dep_loop(fl, bk, d, D, c, us, cd_step(U32.is_lt(i, d), bk, d, D, c, us, i, vs))

def compute_cv_after(cv1: List<&2, U32>, bk: C.CBook, d: U32, D: U32, c: C.IntTrie<Bind>, us: C.IntTrie<U32>) -> List<&2, U32>:
  match cv1:
    case Nil{}:
      Nil{}
    case non_empty:
      u32_sort(cv_dep_loop(10000n, bk, d, D, c, us, CDCont{0, non_empty}), Nil{})

def compute_cv(+bk: C.CBook, +sc: Scope, +us: C.IntTrie<U32>) -> List<&2, U32>:
  match sc:
    case Scope{c, _, _, _, d, D, _, _, _, _, _, tags, _, _}:
      cv0 = cv0_loop(10000n, bk, sc, us, CV0Cont{0, Nil{}})
      compute_cv_after(cv1_expand(cv0, tags, Nil{}), bk, d, D, c, us)

def dry_q_if(pos: Bool) -> U32:
  match pos:
    case True{}:
      1
    case False{}:
      0

def dry_summary_m(mn: Maybe<&2, U32>, l: U32, acc: List<&2, QArg>) -> List<&2, QArg>:
  match mn:
    case None{}:
      acc
    case Some{n}:
      Con{QArg{dry_q_if(U32.is_gt(n, 0)), OVar{l}}, acc}

type DrySt is Data:
  DryCont{l: U32, acc: List<&2, QArg>}
  DryDone{acc: List<&2, QArg>}

def dry_step(lt: Bool, us: C.IntTrie<U32>, +l: U32, acc: List<&2, QArg>) -> DrySt:
  match lt:
    case False{}:
      DryDone{rev_qargs(acc, Nil{})}
    case True{}:
      DryCont{U32.add(l, 1), dry_summary_m(C.it_get(U32, us, l), l, acc)}

def dry_summary_loop(fuel: Nat, +D: U32, +us: C.IntTrie<U32>, st: DrySt) -> List<&2, QArg>:
  match fuel:
    case 0n:
      match st:
        case DryDone{acc}:
          acc
        case DryCont{_, acc}:
          rev_qargs(acc, Nil{})
    case 1n+fl:
      match st:
        case DryDone{acc}:
          acc
        case DryCont{+l, acc}:
          dry_summary_loop(fl, D, us, dry_step(U32.is_lt(l, D), us, l, acc))

# ---- Regroup Helper ----

type RegroupOut is Data:
  RGOk{groups: C.NameMap<Group>, gc: U32, grew: Bool}
  RGErr{msg: String}

def take_until_key(stk: List<&2, List<&2, U32>>, done: Bool, +key: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match stk done:
    case _ True{}:
      acc
    case Nil{} False{}:
      acc
    case Con{+x, rest} False{}:
      take_until_key(rest, C.u32_list_eq(x, key), key, Con{x, acc})

type RGCollect is Data:
  RGCollect{ms: List<&2, List<&2, U32>>, gs: List<&2, Group>}

def add_name_uniq_if(has: Bool, x: List<&2, U32>, xs: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match has:
    case True{}:
      xs
    case False{}:
      Con{x, xs}

def add_name_uniq(+x: List<&2, U32>, +xs: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  add_name_uniq_if(E.name_in_list(xs, x), x, xs)

def add_names_uniq(xs: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      add_names_uniq(rest, add_name_uniq(x, acc))

def group_in_list_step(rest: List<&2, Group>, eq: Bool, gk: List<&2, U32>) -> Bool:
  match rest eq:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{Group{k2, _, _}, more} False{}:
      +gk2 = gk
      group_in_list_step(more, C.u32_list_eq(k2, gk2), gk2)

def group_in_list(gs: List<&2, Group>, gk: List<&2, U32>) -> Bool:
  match gs:
    case Nil{}:
      False{}
    case Con{Group{k2, _, _}, rest}:
      +gk2 = gk
      group_in_list_step(rest, C.u32_list_eq(k2, gk2), gk2)

def add_group_uniq_if(has: Bool, g: Group, gs: List<&2, Group>) -> List<&2, Group>:
  match has:
    case True{}:
      gs
    case False{}:
      Con{g, gs}

def rg_collect_tab(mg: Maybe<&2, Group>, ms: List<&2, List<&2, U32>>, +gs: List<&2, Group>) -> RGCollect:
  match mg:
    case None{}:
      RGCollect{ms, gs}
    case Some{Group{+gk, +gms, gqs}}:
      RGCollect{add_names_uniq(gms, ms), add_group_uniq_if(group_in_list(gs, gk), Group{gk, gms, gqs}, gs)}

def rg_collect_tab_if(is_tab: Bool, nm: List<&2, U32>, orig: List<&2, U32>, groups: C.NameMap<Group>, ms: List<&2, List<&2, U32>>, gs: List<&2, Group>) -> RGCollect:
  match is_tab:
    case True{}:
      rg_collect_tab(C.nm_get(Group, groups, nm), ms, gs)
    case False{}:
      RGCollect{add_name_uniq(orig, ms), gs}

def rg_collect_hd(hd: List<&2, U32>, groups: C.NameMap<Group>, ms: List<&2, List<&2, U32>>, gs: List<&2, Group>) -> RGCollect:
  match hd:
    case Con{+b, +nm}:
      rg_collect_tab_if(U32.is_eq(b, 9), nm, Con{b, nm}, groups, ms, gs)
    case Nil{}:
      RGCollect{add_name_uniq(Nil{}, ms), gs}

def rg_collect_go(keys: List<&2, List<&2, U32>>, +groups: C.NameMap<Group>, acc: RGCollect) -> RGCollect:
  match keys:
    case Nil{}:
      acc
    case Con{k, rest}:
      match acc:
        case RGCollect{ms, gs}:
          rg_collect_go(rest, groups, rg_collect_hd(key_head(k), groups, ms, gs))

def order_at(order_idx: C.NameMap<U32>, x: List<&2, U32>) -> U32:
  maybe_u32_or(C.nm_get(U32, order_idx, x), 0)

def pick_best_name(gt: Bool, best: List<&2, U32>, x: List<&2, U32>) -> List<&2, U32>:
  match gt:
    case True{}:
      x
    case False{}:
      best

def pick_best_idx(gt: Bool, best_i: U32, xi: U32) -> U32:
  match gt:
    case True{}:
      xi
    case False{}:
      best_i

def pick_latest_go(xs: List<&2, List<&2, U32>>, +order_idx: C.NameMap<U32>, best: List<&2, U32>, +best_i: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      best
    case Con{+x, rest}:
      +xi = order_at(order_idx, x)
      +gt = U32.is_gt(xi, best_i)
      pick_latest_go(rest, order_idx, pick_best_name(gt, best, x), pick_best_idx(gt, best_i, xi))

def ins_ord_push(le: Bool, x: List<&2, U32>, y: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match le:
    case True{}:
      Con{y, Con{x, acc}}
    case False{}:
      Con{y, acc}

def insert_name_by_order(xs: List<&2, List<&2, U32>>, placed: Bool, +x: List<&2, U32>, +xi: U32, +order_idx: C.NameMap<U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs placed:
    case Nil{} True{}:
      C.rev_names(acc, Nil{})
    case Nil{} False{}:
      C.rev_names(Con{x, acc}, Nil{})
    case Con{y, rest} True{}:
      insert_name_by_order(rest, True{}, x, xi, order_idx, Con{y, acc})
    case Con{+y, rest} False{}:
      +le = U32.is_le(xi, order_at(order_idx, y))
      insert_name_by_order(rest, le, x, xi, order_idx, ins_ord_push(le, x, y, acc))

def fsh_if(is_lead: Bool, +x: List<&2, U32>, +order_idx: C.NameMap<U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match is_lead:
    case True{}:
      acc
    case False{}:
      insert_name_by_order(acc, False{}, x, order_at(order_idx, x), order_idx, Nil{})

def filter_sort_helpers(ms: List<&2, List<&2, U32>>, +lead_k: List<&2, U32>, +order_idx: C.NameMap<U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ms:
    case Nil{}:
      acc
    case Con{+x, rest}:
      filter_sort_helpers(rest, lead_k, order_idx, fsh_if(C.u32_list_eq(x, lead_k), x, order_idx, acc))

type GMSetRes is Data:
  GMSetRes{groups: C.NameMap<Group>, gc: U32}

def inc_if_new(has: Bool, gc: U32) -> U32:
  match has:
    case True{}:
      gc
    case False{}:
      U32.add(gc, 1)

def set_group_members(ms: List<&2, List<&2, U32>>, +g: Group, +groups: C.NameMap<Group>, gc: U32) -> GMSetRes:
  match ms:
    case Nil{}:
      GMSetRes{groups, gc}
    case Con{+x, rest}:
      gc2 = inc_if_new(C.nm_has(Group, groups, x), gc)
      set_group_members(rest, g, C.nm_set(Group, groups, x, g), gc2)

def rg_gm_res(r: GMSetRes, grew_old: Bool, has_gs: Bool) -> RegroupOut:
  match r:
    case GMSetRes{groups2, gc2}:
      RGOk{groups2, gc2, Bool.or(grew_old, has_gs)}

def rg_finish_group(mg: Maybe<&2, Group>, groups: C.NameMap<Group>, gc: U32, grew_old: Bool, has_gs: Bool) -> RegroupOut:
  match mg:
    case None{}:
      RGErr{"a mutual recursion that no live parameter leads"}
    case Some{Group{k, +ms, qs}}:
      rg_gm_res(set_group_members(ms, Group{k, ms, qs}, groups, gc), grew_old, has_gs)

def rg_check_same_group(gs: List<&2, Group>, ms_len: U32) -> Bool:
  match gs:
    case Con{Group{_, gms, _}, Nil{}}:
      U32.is_eq(ms_len, E.len_names(gms))
    case _:
      False{}

def rg_has_gs(gs: List<&2, Group>) -> Bool:
  match gs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def rg_proceed(bad: Bool, bk: C.CBook, +order_idx: C.NameMap<U32>, groups: C.NameMap<Group>, gc: U32, grew: Bool, ms: List<&2, List<&2, U32>>, gs: List<&2, Group>) -> RegroupOut:
  match bad ms:
    case True{} _:
      RGErr{"a recursion at other specialized arguments"}
    case False{} Con{+m0, +mr}:
      +lead_k = pick_latest_go(mr, order_idx, m0, order_at(order_idx, m0))
      hs = filter_sort_helpers(Con{m0, mr}, lead_k, order_idx, Nil{})
      rg_finish_group(group_new(bk, lead_k, hs), groups, gc, grew, rg_has_gs(gs))
    case False{} Nil{}:
      RGErr{"a recursion at other specialized arguments"}

def rg_after_collect(col: RGCollect, bk: C.CBook, order_idx: C.NameMap<U32>, groups: C.NameMap<Group>, gc: U32, grew: Bool) -> RegroupOut:
  match col:
    case RGCollect{+ms, +gs}:
      +mlen = E.len_names(ms)
      bad = Bool.or(U32.is_lt(mlen, 2), rg_check_same_group(gs, mlen))
      rg_proceed(bad, bk, order_idx, groups, gc, grew, ms, gs)

def do_regroup(st: SafeState, key: List<&2, U32>) -> RegroupOut:
  match st:
    case SafeState{book, _, _, _, _, _, _, _, _, _, +groups, gc, stack, _, grew, _, _, order_idx, _}:
      cyc = take_until_key(stack, False{}, key, Nil{})
      rg_after_collect(rg_collect_go(cyc, groups, RGCollect{Nil{}, Nil{}}), book, order_idx, groups, gc, grew)

# ---- Candidate Template Instance Collector (for inst_pick) ----

type FVJob is Data:
  FVTerm{t: C.CTerm, bnd: C.IntTrie<U32>}

def fv_bind_ids(ids: List<&2, U32>, bnd: C.IntTrie<U32>) -> C.IntTrie<U32>:
  match ids:
    case Nil{}:
      bnd
    case Con{bi, rest}:
      fv_bind_ids(rest, C.it_set(U32, bnd, bi, 1))

def fv_push_list(ts: List<&2, C.CTerm>, +bnd: C.IntTrie<U32>, stk: List<&2, FVJob>) -> List<&2, FVJob>:
  match ts:
    case Nil{}:
      stk
    case Con{t, rest}:
      fv_push_list(rest, bnd, Con{FVTerm{t, bnd}, stk})

type FVSt is Data:
  FVCont{stk: List<&2, FVJob>}
  FVDone{found: Bool}

def fv_var_step(m: Maybe<&2, U32>, rest: List<&2, FVJob>) -> FVSt:
  match m:
    case Some{_}:
      FVCont{rest}
    case None{}:
      FVDone{True{}}

def fv_step(stk: List<&2, FVJob>) -> FVSt:
  match stk:
    case Nil{}:
      FVDone{False{}}
    case Con{FVTerm{t, +bnd}, rest}:
      match t:
        case C.CVar{_, lvl, _, _}:
          fv_var_step(C.it_get(U32, bnd, lvl), rest)
        case C.CLam{_, id, _, f}:
          FVCont{Con{FVTerm{f, C.it_set(U32, bnd, id, 1)}, rest}}
        case C.CAll{_, _, id, tyA, tyB}:
          FVCont{Con{FVTerm{tyA, bnd}, Con{FVTerm{tyB, C.it_set(U32, bnd, id, 1)}, rest}}}
        case C.CLet{_, ids, _, vs, f}:
          FVCont{fv_push_list(vs, bnd, Con{FVTerm{f, fv_bind_ids(ids, bnd)}, rest})}
        case C.CApp{f, x}:
          FVCont{Con{FVTerm{f, bnd}, Con{FVTerm{x, bnd}, rest}}}
        case C.CAnn{x, T}:
          FVCont{Con{FVTerm{x, bnd}, Con{FVTerm{T, bnd}, rest}}}
        case C.CTyp{g}:
          FVCont{Con{FVTerm{g, bnd}, rest}}
        case C.CMin{a, b}:
          FVCont{Con{FVTerm{a, bnd}, Con{FVTerm{b, bnd}, rest}}}
        case C.CADT{_, xs, _}:
          FVCont{fv_push_list(xs, bnd, rest)}
        case C.CCtr{_, xs}:
          FVCont{fv_push_list(xs, bnd, rest)}
        case C.CMat{_, h, m}:
          FVCont{Con{FVTerm{h, bnd}, Con{FVTerm{m, bnd}, rest}}}
        case C.CEql{a, b, T}:
          FVCont{Con{FVTerm{a, bnd}, Con{FVTerm{b, bnd}, Con{FVTerm{T, bnd}, rest}}}}
        case C.CRwt{e, p, f}:
          FVCont{Con{FVTerm{e, bnd}, Con{FVTerm{p, bnd}, Con{FVTerm{f, bnd}, rest}}}}
        case _:
          FVCont{rest}

def fv_loop(fuel: Nat, st: FVSt) -> Bool:
  match fuel st:
    case 0n _:
      True{}
    case 1n+_ FVDone{found}:
      found
    case 1n+fl FVCont{stk}:
      fv_loop(fl, fv_step(stk))

def cterm_has_free_var(t: C.CTerm) -> Bool:
  fv_loop(500000n, FVCont{Con{FVTerm{t, C.ITEmp{}}, Nil{}}})

type UCSt is Data:
  UCGo{t: C.CTerm}
  UCRet{n: U32}

type UCK is Data:
  UCKAdd{r: C.CTerm}
  UCKAddL{a: U32}
  UCKMax{r: C.CTerm}
  UCKMaxL{a: U32}
  UCKList{rs: List<&2, C.CTerm>, acc: U32}

type UCMach is Data:
  UCRun{st: UCSt, ks: List<&2, UCK>}
  UCDone{n: U32}

def u32_one_if(eq: Bool) -> U32:
  match eq:
    case True{}:
      1
    case False{}:
      0

def uc_list_step(rs: List<&2, C.CTerm>, acc2: U32, rest: List<&2, UCK>) -> UCMach:
  match rs:
    case Nil{}:
      UCRun{UCRet{acc2}, rest}
    case Con{r0, rmore}:
      UCRun{UCGo{r0}, Con{UCKList{rmore, acc2}, rest}}

def uc_step(+tid: U32, st: UCSt, ks: List<&2, UCK>) -> UCMach:
  match st:
    case UCGo{t}:
      match t:
        case C.CVar{_, lvl, _, _}:
          UCRun{UCRet{u32_one_if(U32.is_eq(lvl, tid))}, ks}
        case C.CApp{f, x}:
          UCRun{UCGo{f}, Con{UCKAdd{x}, ks}}
        case C.CAnn{x, _}:
          UCRun{UCGo{x}, ks}
        case C.CLam{_, _, _, f}:
          UCRun{UCGo{f}, ks}
        case C.CLet{_, _, _, vs, f}:
          UCRun{UCRet{0}, Con{UCKList{Con{f, vs}, 0}, ks}}
        case C.CCtr{_, xs}:
          UCRun{UCRet{0}, Con{UCKList{xs, 0}, ks}}
        case C.CMat{_, h, m}:
          UCRun{UCGo{h}, Con{UCKMax{m}, ks}}
        case C.CRwt{e, _, f}:
          UCRun{UCGo{e}, Con{UCKAdd{f}, ks}}
        case _:
          UCRun{UCRet{0}, ks}
    case UCRet{n}:
      match ks:
        case Nil{}:
          UCDone{n}
        case Con{UCKAdd{r}, rest}:
          UCRun{UCGo{r}, Con{UCKAddL{n}, rest}}
        case Con{UCKAddL{a}, rest}:
          UCRun{UCRet{U32.add(a, n)}, rest}
        case Con{UCKMax{r}, rest}:
          UCRun{UCGo{r}, Con{UCKMaxL{n}, rest}}
        case Con{UCKMaxL{a}, rest}:
          UCRun{UCRet{E.u32_max(a, n)}, rest}
        case Con{UCKList{rs, acc}, rest}:
          uc_list_step(rs, U32.add(acc, n), rest)

def uc_loop(fuel: Nat, +tid: U32, m: UCMach) -> U32:
  match fuel:
    case 0n:
      0
    case 1n+fl:
      match m:
        case UCDone{n}:
          n
        case UCRun{st, ks}:
          uc_loop(fl, tid, uc_step(tid, st, ks))

def cterm_var_uses(tid: U32, t: C.CTerm) -> U32:
  uc_loop(100000n, tid, UCRun{UCGo{t}, Nil{}})

type NLSt is Data:
  NLCont{stk: List<&2, C.CTerm>}
  NLDone{bad: Bool}

def nl_check_if(bad: Bool, rest: List<&2, C.CTerm>) -> NLSt:
  match bad:
    case True{}:
      NLDone{True{}}
    case False{}:
      NLCont{rest}

def nl_lam_bad(q: A.Quan, id: U32, f: C.CTerm) -> Bool:
  match q:
    case A.QLone{}:
      U32.is_gt(cterm_var_uses(id, f), 1)
    case _:
      False{}

def nl_step(stk: List<&2, C.CTerm>) -> NLSt:
  match stk:
    case Nil{}:
      NLDone{False{}}
    case Con{t, rest}:
      match t:
        case C.CLam{_, id, q, +f}:
          nl_check_if(nl_lam_bad(q, id, f), Con{f, rest})
        case C.CApp{f, x}:
          NLCont{Con{f, Con{x, rest}}}
        case C.CAnn{x, _}:
          NLCont{Con{x, rest}}
        case C.CLet{_, _, _, vs, f}:
          NLCont{C.app_cterms(vs, Con{f, rest})}
        case C.CCtr{_, xs}:
          NLCont{C.app_cterms(xs, rest)}
        case C.CMat{_, h, m}:
          NLCont{Con{h, Con{m, rest}}}
        case C.CRwt{e, _, f}:
          NLCont{Con{e, Con{f, rest}}}
        case _:
          NLCont{rest}

def nl_loop(fuel: Nat, st: NLSt) -> Bool:
  match fuel st:
    case 0n _:
      False{}
    case 1n+_ NLDone{bad}:
      bad
    case 1n+fl NLCont{stk}:
      nl_loop(fl, nl_step(stk))

def cterm_has_nonlin_lam(t: C.CTerm) -> Bool:
  nl_loop(100000n, NLCont{Con{t, Nil{}}})

type TakeCVSt is Data:
  TCVCont{xs: List<&2, C.CTerm>, rem: U32, acc: List<&2, E.Val>}
  TCVDone{r: Maybe<&2, List<&2, E.Val>>}

def tcv_closed_if(bad: Bool, x: C.CTerm, rest: List<&2, C.CTerm>, rem: U32, acc: List<&2, E.Val>) -> TakeCVSt:
  match bad:
    case True{}:
      TCVDone{None{}}
    case False{}:
      TCVCont{rest, U32.sub(rem, 1), Con{E.VThunk{x, C.ITEmp{}}, acc}}

def tcv_step(is_z: Bool, xs: List<&2, C.CTerm>, rem: U32, acc: List<&2, E.Val>) -> TakeCVSt:
  match is_z xs:
    case True{} _:
      TCVDone{Some{E.rev_vals(acc, Nil{})}}
    case False{} Nil{}:
      TCVDone{None{}}
    case False{} Con{+x, rest}:
      tcv_closed_if(Bool.or(cterm_has_free_var(x), cterm_has_nonlin_lam(x)), x, rest, rem, acc)

def take_closed_vals_loop(fuel: Nat, st: TakeCVSt) -> Maybe<&2, List<&2, E.Val>>:
  match fuel:
    case 0n:
      None{}
    case 1n+fl:
      match st:
        case TCVDone{r}:
          r
        case TCVCont{xs, +rem, acc}:
          take_closed_vals_loop(fl, tcv_step(U32.is_eq(rem, 0), xs, rem, acc))

def opt_cands_or(m: Maybe<&2, List<&2, List<&2, E.Val>>>) -> List<&2, List<&2, E.Val>>:
  match m:
    case Some{ps}:
      ps
    case None{}:
      Nil{}

def cands_push_m(mvs: Maybe<&2, List<&2, E.Val>>, +k: List<&2, U32>, +map: C.NameMap<List<&2, List<&2, E.Val>>>) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  match mvs:
    case None{}:
      map
    case Some{vs}:
      prev = opt_cands_or(C.nm_get(List<&2, List<&2, E.Val>>, map, k))
      C.nm_set(List<&2, List<&2, E.Val>>, map, k, Con{vs, prev})

def cands_add_if(ok: Bool, k: List<&2, U32>, xs: List<&2, C.CTerm>, nx: U32, map: C.NameMap<List<&2, List<&2, E.Val>>>) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  match ok:
    case False{}:
      map
    case True{}:
      cands_push_m(take_closed_vals_loop(1000n, TCVCont{xs, nx, Nil{}}), k, map)

def cands_add_call(mt: Maybe<&2, C.CTLD>, k: List<&2, U32>, +xs: List<&2, C.CTerm>, map: C.NameMap<List<&2, List<&2, E.Val>>>) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  match mt:
    case Some{C.CDefDecl{_, +nx, _, _, _, _, _, _, _}}:
      cands_add_if(Bool.and(U32.is_gt(nx, 0), U32.is_ge(C.len_cterms(xs), nx)), k, xs, nx, map)
    case _:
      map

type CandStep is Data:
  CandStep{stk: List<&2, C.CTerm>, map: C.NameMap<List<&2, List<&2, E.Val>>>}

def cands_ua(ua: UnappCT, bk: C.CBook, rest: List<&2, C.CTerm>, map: C.NameMap<List<&2, List<&2, E.Val>>>) -> CandStep:
  match ua:
    case UnappCT{h, +xs}:
      match h:
        case C.CRef{+rk, _}:
          CandStep{C.app_cterms(xs, rest), cands_add_call(E.tld_get(bk, rk), rk, xs, map)}
        case other:
          CandStep{Con{other, C.app_cterms(xs, rest)}, map}

def collect_cands_term(fuel: Nat, +bk: C.CBook, cs: CandStep) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  match fuel:
    case 0n:
      match cs:
        case CandStep{_, map}:
          map
    case 1n+fl:
      match cs:
        case CandStep{stk, map}:
          match stk:
            case Nil{}:
              map
            case Con{t, rest}:
              match t:
                case C.CApp{f, x}:
                  collect_cands_term(fl, bk, cands_ua(unapp_ct_loop(1000n, C.CApp{f, x}, Nil{}), bk, rest, map))
                case C.CAnn{x, T}:
                  collect_cands_term(fl, bk, CandStep{Con{x, Con{T, rest}}, map})
                case C.CLet{_, _, _, vs, f}:
                  collect_cands_term(fl, bk, CandStep{C.app_cterms(vs, Con{f, rest}), map})
                case C.CTyp{g}:
                  collect_cands_term(fl, bk, CandStep{Con{g, rest}, map})
                case C.CMin{a, b}:
                  collect_cands_term(fl, bk, CandStep{Con{a, Con{b, rest}}, map})
                case C.CAll{_, _, _, tyA, tyB}:
                  collect_cands_term(fl, bk, CandStep{Con{tyA, Con{tyB, rest}}, map})
                case C.CLam{_, _, _, f}:
                  collect_cands_term(fl, bk, CandStep{Con{f, rest}, map})
                case C.CADT{_, xs, _}:
                  collect_cands_term(fl, bk, CandStep{C.app_cterms(xs, rest), map})
                case C.CCtr{_, xs}:
                  collect_cands_term(fl, bk, CandStep{C.app_cterms(xs, rest), map})
                case C.CMat{_, h, m}:
                  collect_cands_term(fl, bk, CandStep{Con{h, Con{m, rest}}, map})
                case C.CEql{a, b, T}:
                  collect_cands_term(fl, bk, CandStep{Con{a, Con{b, Con{T, rest}}}, map})
                case C.CRwt{e, p, f}:
                  collect_cands_term(fl, bk, CandStep{Con{e, Con{p, Con{f, rest}}}, map})
                case _:
                  collect_cands_term(fl, bk, CandStep{rest, map})

def collect_cands_tld(mt: Maybe<&2, C.CTLD>, bk: C.CBook, map: C.NameMap<List<&2, List<&2, E.Val>>>) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  match mt:
    case Some{C.CDefDecl{_, 0, T, Some{v}, _, _, _, _, _}}:
      collect_cands_term(500000n, bk, CandStep{Con{T, Con{v, Nil{}}}, map})
    case _:
      map

def collect_cands_book_go(ks: List<&2, List<&2, U32>>, +bk: C.CBook, map: C.NameMap<List<&2, List<&2, E.Val>>>) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  match ks:
    case Nil{}:
      map
    case Con{k, rest}:
      collect_cands_book_go(rest, bk, collect_cands_tld(E.tld_get(bk, k), bk, map))

type PeelLamRes is Data:
  PeelLamRes{body: C.CTerm, env: C.IntTrie<E.Val>}

def peel_cand_lams(vs: List<&2, E.Val>, t: C.CTerm, env: C.IntTrie<E.Val>) -> PeelLamRes:
  match vs t:
    case Con{v, vr} C.CLam{_, id, _, body}:
      peel_cand_lams(vr, body, C.it_set(E.Val, env, id, v))
    case _ other:
      PeelLamRes{other, env}

def prop_cand_apply(pl: PeelLamRes, +bk: C.CBook, map: C.NameMap<List<&2, List<&2, E.Val>>>) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  match pl:
    case PeelLamRes{body, env}:
      inst_ct = E.quote_val(bk, E.VThunk{body, env}, 0)
      collect_cands_term(500000n, bk, CandStep{Con{inst_ct, Nil{}}, map})

type PropSt is Data:
  PropSt{map: C.NameMap<List<&2, List<&2, E.Val>>>, done: C.NameMap<U32>}

def prop_tld_cands(mc: Maybe<&2, List<&2, List<&2, E.Val>>>, k: List<&2, U32>, v: C.CTerm, bk: C.CBook, map: C.NameMap<List<&2, List<&2, E.Val>>>, done: C.NameMap<U32>) -> PropSt:
  match mc:
    case Some{Con{c0, _}}:
      map2 = prop_cand_apply(peel_cand_lams(c0, v, C.ITEmp{}), bk, map)
      PropSt{map2, C.nm_set(U32, done, k, 1)}
    case _:
      PropSt{map, done}

def prop_tld_if(ok: Bool, +k: List<&2, U32>, v: C.CTerm, bk: C.CBook, +map: C.NameMap<List<&2, List<&2, E.Val>>>, done: C.NameMap<U32>) -> PropSt:
  match ok:
    case False{}:
      PropSt{map, done}
    case True{}:
      prop_tld_cands(C.nm_get(List<&2, List<&2, E.Val>>, map, k), k, v, bk, map, done)

def prop_tld_m(mt: Maybe<&2, C.CTLD>, +k: List<&2, U32>, bk: C.CBook, map: C.NameMap<List<&2, List<&2, E.Val>>>, +done: C.NameMap<U32>) -> PropSt:
  match mt:
    case Some{C.CDefDecl{_, nx, _, Some{v}, _, _, _, _, _}}:
      ok = Bool.and(U32.is_gt(nx, 0), Bool.not(C.nm_has(U32, done, k)))
      prop_tld_if(ok, k, v, bk, map, done)
    case _:
      PropSt{map, done}

def prop_cands_pass(ks: List<&2, List<&2, U32>>, +bk: C.CBook, st: PropSt) -> PropSt:
  match ks st:
    case Nil{} s:
      s
    case Con{+k, rest} PropSt{map, done}:
      prop_cands_pass(rest, bk, prop_tld_m(E.tld_get(bk, k), k, bk, map, done))

def prop_cands_rounds(rounds: Nat, +ks: List<&2, List<&2, U32>>, +bk: C.CBook, st: PropSt) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  match rounds st:
    case 0n PropSt{map, _}:
      map
    case 1n+r s:
      prop_cands_rounds(r, ks, bk, prop_cands_pass(ks, bk, s))

def collect_cands_book(+order_fwd: List<&2, List<&2, U32>>, +bk: C.CBook) -> C.NameMap<List<&2, List<&2, E.Val>>>:
  map1 = collect_cands_book_go(order_fwd, bk, C.nm_emp(List<&2, List<&2, E.Val>>))
  prop_cands_rounds(4n, order_fwd, bk, PropSt{map1, C.nm_emp(U32)})

type NthVSt is Data:
  NVLCont{xs: List<&2, E.Val>, j: U32}
  NVLDone{r: Maybe<&2, E.Val>}

def nvl_step(is_z: Bool, x: E.Val, rest: List<&2, E.Val>, j: U32) -> NthVSt:
  match is_z:
    case True{}:
      NVLDone{Some{x}}
    case False{}:
      NVLCont{rest, U32.sub(j, 1)}

def nth_val_loop(fuel: Nat, st: NthVSt) -> Maybe<&2, E.Val>:
  match fuel:
    case 0n:
      None{}
    case 1n+fl:
      match st:
        case NVLDone{r}:
          r
        case NVLCont{xs, +j}:
          match xs:
            case Nil{}:
              None{}
            case Con{x, rest}:
              nth_val_loop(fl, nvl_step(U32.is_eq(j, 0), x, rest, j))

def nth_val(xs: List<&2, E.Val>, j: U32) -> Maybe<&2, E.Val>:
  nth_val_loop(1000n, NVLCont{xs, j})

def first_cand_m(m: Maybe<&2, List<&2, List<&2, E.Val>>>) -> Maybe<&2, List<&2, E.Val>>:
  match m:
    case Some{Con{xs, _}}:
      Some{xs}
    case _:
      None{}

def first_cand_for(cands: C.NameMap<List<&2, List<&2, E.Val>>>, k: List<&2, U32>) -> Maybe<&2, List<&2, E.Val>>:
  first_cand_m(C.nm_get(List<&2, List<&2, E.Val>>, cands, k))
