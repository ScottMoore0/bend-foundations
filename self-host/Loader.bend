# Pure Bend 2 Multi-File Import Loader (proto/self-host)
# Exact 1-to-1 mirror of bend2/bend.ts book_load (lines 968-1039):
#   - Resolves `import Base` and `import <path.bend> as <Alias>`
#   - Posix path normalization, relative namespace computation (`sub = relative(top, got)` without `.bend`)
#   - Import path & alias validation (`ok(s)` regex), duplicate alias detection, cycle & dedup tracking (`seen`)
#   - Single tail-recursive CEK machine inside IO (zero mutual recursion, zero @unsafe).
import Base
import ./Ast.bend as A
import ./Lexer.bend as L
import ./Parser.bend as P
import ./Core.bend as C
import ./Resolve.bend as R

# ---- POSIX Path Utilities on List<&2, U32> ----

def starts_with_slash(p: List<&2, U32>) -> Bool:
  match p:
    case Con{b, _}:
      U32.is_eq(b, 47)
    case Nil{}:
      False{}

def is_dot_seg(s: List<&2, U32>) -> Bool:
  match s:
    case Con{b, Nil{}}:
      U32.is_eq(b, 46)
    case _:
      False{}

def is_dotdot_seg(s: List<&2, U32>) -> Bool:
  match s:
    case Con{b0, Con{b1, Nil{}}}:
      Bool.and(U32.is_eq(b0, 46), U32.is_eq(b1, 46))
    case _:
      False{}

def split_slash_step(rest: List<&2, U32>, is_sl: Bool, b: U32, cur: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match rest is_sl:
    case Nil{} True{}:
      C.rev_names(Con{C.rev_u32(cur, Nil{}), acc}, Nil{})
    case Nil{} False{}:
      C.rev_names(Con{C.rev_u32(Con{b, cur}, Nil{}), acc}, Nil{})
    case Con{+b2, r2} True{}:
      split_slash_step(r2, U32.is_eq(b2, 47), b2, Nil{}, Con{C.rev_u32(cur, Nil{}), acc})
    case Con{+b2, r2} False{}:
      split_slash_step(r2, U32.is_eq(b2, 47), b2, Con{b, cur}, acc)

def split_slash(p: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match p:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      split_slash_step(rest, U32.is_eq(b, 47), b, Nil{}, Nil{})

def norm_push_dd_if(is_dd: Bool, top: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match is_dd:
    case True{}:
      Con{C.str_to_bytes(".."), Con{top, rest}}
    case False{}:
      rest

def norm_push_dotdot(is_abs: Bool, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match is_abs acc:
    case True{} Nil{}:
      Nil{}
    case False{} Nil{}:
      Con{C.str_to_bytes(".."), Nil{}}
    case False{} Con{+top, rest}:
      norm_push_dd_if(is_dotdot_seg(top), top, rest)
    case True{} Con{_, rest}:
      rest

def norm_seg_one(is_empty_or_dot: Bool, is_dd: Bool, is_abs: Bool, seg: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match is_empty_or_dot is_dd:
    case True{} _:
      acc
    case False{} True{}:
      norm_push_dotdot(is_abs, acc)
    case False{} False{}:
      Con{seg, acc}

def seg_is_empty(s: List<&2, U32>) -> Bool:
  match s:
    case Nil{}:
      True{}
    case _:
      False{}

def norm_segs_go(segs: List<&2, List<&2, U32>>, +is_abs: Bool, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match segs:
    case Nil{}:
      C.rev_names(acc, Nil{})
    case Con{+seg, rest}:
      ed = Bool.or(seg_is_empty(seg), is_dot_seg(seg))
      dd = is_dotdot_seg(seg)
      norm_segs_go(rest, is_abs, norm_seg_one(ed, dd, is_abs, seg, acc))

def join_segs_go(segs: List<&2, List<&2, U32>>, first: Bool, acc: List<&2, U32>) -> List<&2, U32>:
  match segs first:
    case Nil{} _:
      C.rev_u32(acc, Nil{})
    case Con{s, rest} True{}:
      join_segs_go(rest, False{}, C.rev_u32(s, acc))
    case Con{s, rest} False{}:
      join_segs_go(rest, False{}, C.rev_u32(s, Con{47, acc}))

def join_segs(is_abs: Bool, segs: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match is_abs segs:
    case True{} Nil{}:
      Con{47, Nil{}}
    case True{} non_empty:
      Con{47, join_segs_go(non_empty, True{}, Nil{})}
    case False{} Nil{}:
      Con{46, Nil{}}
    case False{} non_empty:
      join_segs_go(non_empty, True{}, Nil{})

def path_normalize(+p: List<&2, U32>) -> List<&2, U32>:
  +is_abs = starts_with_slash(p)
  join_segs(is_abs, norm_segs_go(split_slash(p), is_abs, Nil{}))

def drop_last_seg_go(segs: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{_, Nil{}}:
      C.rev_names(acc, Nil{})
    case Con{s, rest}:
      drop_last_seg_go(rest, Con{s, acc})

def path_dir_join(is_abs: Bool, dir_segs: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match is_abs dir_segs:
    case True{} Nil{}:
      Con{47, Nil{}}
    case True{} non_empty:
      C.rev_u32_app(Con{47, join_segs_go(non_empty, True{}, Nil{})}, Con{47, Nil{}})
    case False{} Nil{}:
      Nil{}
    case False{} non_empty:
      C.rev_u32_app(join_segs_go(non_empty, True{}, Nil{}), Con{47, Nil{}})

def path_dirname_slash(+p: List<&2, U32>) -> List<&2, U32>:
  +is_abs = starts_with_slash(p)
  segs = norm_segs_go(split_slash(p), is_abs, Nil{})
  path_dir_join(is_abs, drop_last_seg_go(segs, Nil{}))

def path_resolve_if(is_abs: Bool, dir: List<&2, U32>, rel: List<&2, U32>) -> List<&2, U32>:
  match is_abs:
    case True{}:
      path_normalize(rel)
    case False{}:
      path_normalize(C.rev_u32_app(dir, rel))

def path_resolve(dir: List<&2, U32>, +rel: List<&2, U32>) -> List<&2, U32>:
  path_resolve_if(starts_with_slash(rel), dir, rel)

type RelSegs is Data:
  RelSegs{a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>}

type DropCmnSt is Data:
  DCCont{a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>}
  DCDone{r: RelSegs}

def drop_cmn_eq(eq: Bool, sa: List<&2, U32>, ra: List<&2, List<&2, U32>>, sb: List<&2, U32>, rb: List<&2, List<&2, U32>>) -> DropCmnSt:
  match eq:
    case True{}:
      DCCont{ra, rb}
    case False{}:
      DCDone{RelSegs{Con{sa, ra}, Con{sb, rb}}}

def drop_cmn_step(a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>) -> DropCmnSt:
  match a b:
    case Con{+sa, ra} Con{+sb, rb}:
      drop_cmn_eq(C.u32_list_eq(sa, sb), sa, ra, sb, rb)
    case oa ob:
      DCDone{RelSegs{oa, ob}}

def drop_cmn_loop(fuel: Nat, st: DropCmnSt) -> RelSegs:
  match fuel:
    case 0n:
      RelSegs{Nil{}, Nil{}}
    case 1n+f:
      match st:
        case DCDone{r}:
          r
        case DCCont{a, b}:
          drop_cmn_loop(f, drop_cmn_step(a, b))

def prepend_dotdots(a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match a:
    case Nil{}:
      b
    case Con{_, rest}:
      Con{C.str_to_bytes(".."), prepend_dotdots(rest, b)}

def path_relative_finish(rs: RelSegs) -> List<&2, U32>:
  match rs:
    case RelSegs{ra, rb}:
      join_segs(False{}, prepend_dotdots(ra, rb))

def path_relative(+top_dir: List<&2, U32>, +got: List<&2, U32>) -> List<&2, U32>:
  sa = norm_segs_go(split_slash(top_dir), starts_with_slash(top_dir), Nil{})
  sb = norm_segs_go(split_slash(got), starts_with_slash(got), Nil{})
  path_relative_finish(drop_cmn_loop(10000n, DCCont{sa, sb}))

# ---- Import Path & Alias Validation (exact match to bend2/bend.ts lines 980-1028) ----

def strip_bend_rev(rev_p: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match rev_p:
    case Con{100, Con{110, Con{101, Con{98, Con{46, rest}}}}}:
      Some{C.rev_u32(rest, Nil{})}
    case _:
      None{}

def strip_bend_ext(p: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  strip_bend_rev(C.rev_u32(p, Nil{}))

def strip_dot_slash(p: List<&2, U32>) -> List<&2, U32>:
  match p:
    case Con{46, Con{47, rest}}:
      rest
    case other:
      other

def is_alias_tail_byte(+b: U32) -> Bool:
  Bool.or(L.is_head(b), L.is_digit(b))

def is_alias_tail_go(xs: List<&2, U32>, ok: Bool) -> Bool:
  match xs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{b, rest} True{}:
      is_alias_tail_go(rest, is_alias_tail_byte(b))

def is_valid_alias(s: List<&2, U32>) -> Bool:
  match s:
    case Nil{}:
      False{}
    case Con{b, rest}:
      is_alias_tail_go(rest, L.is_head(b))

def is_seg_tail_byte(+b: U32) -> Bool:
  Bool.or(L.is_head(b), Bool.or(L.is_digit(b), U32.is_eq(b, 45)))

def is_seg_tail_go(xs: List<&2, U32>, ok: Bool) -> Bool:
  match xs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{b, rest} True{}:
      is_seg_tail_go(rest, is_seg_tail_byte(b))

def is_plain_seg(s: List<&2, U32>) -> Bool:
  match s:
    case Nil{}:
      False{}
    case Con{b, rest}:
      is_seg_tail_go(rest, L.is_head(b))

def is_lower_hex(+b: U32) -> Bool:
  Bool.or(L.is_digit(b), Bool.and(U32.is_ge(b, 97), U32.is_le(b, 102)))

def is_hub_hex_step(xs: List<&2, U32>, is_sl: Bool, is_hx: Bool, seen_hex: Bool) -> Bool:
  match xs is_sl is_hx:
    case _ True{} _:
      seen_hex
    case _ False{} False{}:
      False{}
    case Nil{} False{} True{}:
      False{}
    case Con{+b2, r2} False{} True{}:
      is_hub_hex_step(r2, U32.is_eq(b2, 47), is_lower_hex(b2), True{})

def is_hub_path(p: List<&2, U32>) -> Bool:
  match p:
    case Con{48, Con{120, Con{+b, rest}}}:
      is_hub_hex_step(rest, U32.is_eq(b, 47), is_lower_hex(b), False{})
    case _:
      False{}

# Matches /^(\/|(\.\.\/)*)([A-Za-z_][\w-]*\/)*[A-Za-z_][\w-]*$/
def check_plain_segs_go(segs: List<&2, List<&2, U32>>, ok: Bool) -> Bool:
  match segs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{s, rest} True{}:
      check_plain_segs_go(rest, is_plain_seg(s))

def check_plain_nonempty(segs: List<&2, List<&2, U32>>) -> Bool:
  match segs:
    case Nil{}:
      False{}
    case Con{s, rest}:
      check_plain_segs_go(rest, is_plain_seg(s))

def skip_dd_step(rest: List<&2, List<&2, U32>>, is_dd: Bool, s: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match rest is_dd:
    case _ False{}:
      Con{s, rest}
    case Nil{} True{}:
      Nil{}
    case Con{+s2, r2} True{}:
      skip_dd_step(r2, is_dotdot_seg(s2), s2)

def skip_leading_dotdots(segs: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match segs:
    case Nil{}:
      Nil{}
    case Con{+s, rest}:
      skip_dd_step(rest, is_dotdot_seg(s), s)

def is_ok_local_path_segs(is_abs: Bool, segs: List<&2, List<&2, U32>>) -> Bool:
  match is_abs:
    case True{}:
      match segs:
        case Con{Nil{}, rest}:
          check_plain_nonempty(rest)
        case _:
          False{}
    case False{}:
      check_plain_nonempty(skip_leading_dotdots(segs))

def is_ok_local_path(+p: List<&2, U32>) -> Bool:
  Bool.and(Bool.not(is_hub_path(p)), is_ok_local_path_segs(starts_with_slash(p), split_slash(p)))

# ---- Single Tail-Recursive CEK Multi-File Loader in IO ----

type LoadRes is Data:
  LoadOk{book: C.CBook, n0: U32}
  LoadErr{msg: String}

type LState is Data:
  LSLoadFile{file: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, is_entry: Bool}
  LSDoImports{imps: List<&2, A.ImpDecl>, tlds: List<&2, A.Tld>, file: List<&2, U32>, dir: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, al: C.NameMap<List<&2, U32>>, is_entry: Bool}
  LSRet{n0: U32}

type LK is Data:
  LKAfterImp{rest_imps: List<&2, A.ImpDecl>, tlds: List<&2, A.Tld>, file: List<&2, U32>, dir: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, al: C.NameMap<List<&2, U32>>, is_entry: Bool}

type LStepOut is Data:
  LStepNext{st: LState, ks: List<&2, LK>, bk: C.CBook, seen: C.NameMap<U32>}
  LStepDone{res: LoadRes}

def read_all_bytes_close(p: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Result<&1, &1, U32 & String, List<&2, U32>>):
  (f2, res) = p
  do IO<Result<&1, &1, U32 & String, List<&2, U32>>>:
    _ : Unit <- File.close(f2)
    return res

def read_all_bytes_open(r: Result<&1, &1, U32 & String, File>) -> IO(Result<&1, &1, U32 & String, List<&2, U32>>):
  match r:
    case Fail{err}:
      IO.pure(Result<&1, &1, U32 & String, List<&2, U32>>, Fail{err})
    case Done{f}:
      do IO<Result<&1, &1, U32 & String, List<&2, U32>>>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 33554432)
        read_all_bytes_close(pair)

def read_file_bytes(path_bs: List<&2, U32>) -> IO(Result<&1, &1, U32 & String, List<&2, U32>>):
  do IO<Result<&1, &1, U32 & String, List<&2, U32>>>:
    r : Result<&1, &1, U32 & String, File> <- File.open_bytes(path_bs, "r")
    read_all_bytes_open(r)

def pick_top(is_entry: Bool, dir: List<&2, U32>, top: List<&2, U32>) -> List<&2, U32>:
  match is_entry:
    case True{}:
      dir
    case False{}:
      top

def after_parse_file(pr: P.ParseBookRes, +file: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, +is_entry: Bool, ks: List<&2, LK>, bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match pr:
    case P.PBErr{msg}:
      LStepDone{LoadErr{msg}}
    case P.PBOk{A.SurfBook{imps, tlds}}:
      +dir = path_dirname_slash(file)
      top2 = pick_top(is_entry, dir, top)
      LStepNext{LSDoImports{imps, tlds, file, dir, ns, top2, base_path, C.nm_emp(List<&2, U32>), is_entry}, ks, bk, seen}

def after_read_file(rr: Result<&1, &1, U32 & String, List<&2, U32>>, file: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, is_entry: Bool, ks: List<&2, LK>, bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match rr:
    case Fail{(_, msg)}:
      LStepDone{LoadErr{msg}}
    case Done{bs}:
      after_parse_file(P.parse_file(bs), file, ns, top, base_path, is_entry, ks, bk, seen)

def mark_if_base(is_b: Bool, bk: C.CBook, n0: U32) -> C.CBook:
  match is_b:
    case True{}:
      R.mark_book_base(bk, n0)
    case False{}:
      bk

def after_lower_book(br: R.BookRes, +n0: U32, +file: List<&2, U32>, base_path: List<&2, U32>, ks: List<&2, LK>, seen: C.NameMap<U32>) -> LStepOut:
  match br:
    case R.BookErr{msg}:
      LStepDone{LoadErr{msg}}
    case R.BookOk{bk2}:
      bk3 = mark_if_base(C.u32_list_eq(file, base_path), bk2, n0)
      seen2 = C.nm_set(U32, seen, file, 1)
      LStepNext{LSRet{n0}, ks, bk3, seen2}

def imp_sub_ok(ok: Bool, +got: List<&2, U32>, +sub: List<&2, U32>, alias: List<&2, U32>, rest_imps: List<&2, A.ImpDecl>, tlds: List<&2, A.Tld>, file: List<&2, U32>, dir: List<&2, U32>, ns: List<&2, U32>, +top: List<&2, U32>, +base_path: List<&2, U32>, al: C.NameMap<List<&2, U32>>, is_entry: Bool, ks: List<&2, LK>, bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match ok:
    case False{}:
      LStepDone{LoadErr{"load error: invalid resolved import namespace"}}
    case True{}:
      al2 = C.nm_set(List<&2, U32>, al, alias, sub)
      k_frame : LK = LKAfterImp{rest_imps, tlds, file, dir, ns, top, base_path, al2, is_entry}
      LStepNext{LSLoadFile{got, sub, top, base_path, False{}}, Con{k_frame, ks}, bk, seen}

def imp_sub_strip(ms: Maybe<&2, List<&2, U32>>, got: List<&2, U32>, alias: List<&2, U32>, rest_imps: List<&2, A.ImpDecl>, tlds: List<&2, A.Tld>, file: List<&2, U32>, dir: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, al: C.NameMap<List<&2, U32>>, is_entry: Bool, ks: List<&2, LK>, bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match ms:
    case None{}:
      LStepDone{LoadErr{"load error: import must end in .bend"}}
    case Some{+sub}:
      imp_sub_ok(is_ok_local_path(sub), got, sub, alias, rest_imps, tlds, file, dir, ns, top, base_path, al, is_entry, ks, bk, seen)

def imp_raw_ok(ok: Bool, imp_path: List<&2, U32>, alias: List<&2, U32>, rest_imps: List<&2, A.ImpDecl>, tlds: List<&2, A.Tld>, file: List<&2, U32>, +dir: List<&2, U32>, ns: List<&2, U32>, +top: List<&2, U32>, base_path: List<&2, U32>, al: C.NameMap<List<&2, U32>>, is_entry: Bool, ks: List<&2, LK>, bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match ok:
    case False{}:
      LStepDone{LoadErr{"load error: invalid import path"}}
    case True{}:
      +got = path_resolve(dir, imp_path)
      imp_sub_strip(strip_bend_ext(path_relative(top, got)), got, alias, rest_imps, tlds, file, dir, ns, top, base_path, al, is_entry, ks, bk, seen)

def imp_strip_ext(ms: Maybe<&2, List<&2, U32>>, imp_path: List<&2, U32>, alias: List<&2, U32>, rest_imps: List<&2, A.ImpDecl>, tlds: List<&2, A.Tld>, file: List<&2, U32>, dir: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, al: C.NameMap<List<&2, U32>>, is_entry: Bool, ks: List<&2, LK>, bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match ms:
    case None{}:
      LStepDone{LoadErr{"load error: import must end in .bend"}}
    case Some{no_ext}:
      imp_raw_ok(is_ok_local_path(strip_dot_slash(no_ext)), imp_path, alias, rest_imps, tlds, file, dir, ns, top, base_path, al, is_entry, ks, bk, seen)

def imp_alias_ok(ok: Bool, +imp_path: List<&2, U32>, alias: List<&2, U32>, rest_imps: List<&2, A.ImpDecl>, tlds: List<&2, A.Tld>, file: List<&2, U32>, dir: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, al: C.NameMap<List<&2, U32>>, is_entry: Bool, ks: List<&2, LK>, bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match ok:
    case False{}:
      LStepDone{LoadErr{"load error: invalid or duplicate import alias"}}
    case True{}:
      imp_strip_ext(strip_bend_ext(imp_path), imp_path, alias, rest_imps, tlds, file, dir, ns, top, base_path, al, is_entry, ks, bk, seen)

def book_order_len(bk: C.CBook) -> U32:
  match bk:
    case C.CBook{_, _, _, olen}:
      olen

def step_do_imports(imps: List<&2, A.ImpDecl>, tlds: List<&2, A.Tld>, file: List<&2, U32>, dir: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, +al: C.NameMap<List<&2, U32>>, is_entry: Bool, ks: List<&2, LK>, +bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match imps:
    case Nil{}:
      +n0 = book_order_len(bk)
      +bp = base_path
      after_lower_book(R.lower_book(bk, tlds, dir, ns, al), n0, file, bp, ks, seen)
    case Con{A.ImpDecl{imp_path, None{}}, rest}:
      +bp = base_path
      +top2 = top
      k_frame : LK = LKAfterImp{rest, tlds, file, dir, ns, top2, bp, al, is_entry}
      LStepNext{LSLoadFile{bp, Nil{}, top2, bp, False{}}, Con{k_frame, ks}, bk, seen}
    case Con{A.ImpDecl{imp_path, Some{+alias}}, rest}:
      ok = Bool.and(is_valid_alias(alias), Bool.not(C.nm_has(List<&2, U32>, al, alias)))
      imp_alias_ok(ok, imp_path, alias, rest, tlds, file, dir, ns, top, base_path, al, is_entry, ks, bk, seen)

def step_seen_code(is_cyc: Bool, ks: List<&2, LK>, +bk: C.CBook, seen: C.NameMap<U32>) -> IO(LStepOut):
  match is_cyc:
    case True{}:
      IO.pure(LStepOut, LStepDone{LoadErr{"load error: import cycle"}})
    case False{}:
      IO.pure(LStepOut, LStepNext{LSRet{book_order_len(bk)}, ks, bk, seen})

def step_seen_status(ms: Maybe<&2, U32>, +file: List<&2, U32>, ns: List<&2, U32>, top: List<&2, U32>, base_path: List<&2, U32>, is_entry: Bool, ks: List<&2, LK>, +bk: C.CBook, seen: C.NameMap<U32>) -> IO(LStepOut):
  match ms:
    case Some{code}:
      step_seen_code(U32.is_eq(code, 0), ks, bk, seen)
    case None{}:
      seen2 = C.nm_set(U32, seen, file, 0)
      do IO<LStepOut>:
        rr : Result<&1, &1, U32 & String, List<&2, U32>> <- read_file_bytes(file)
        return after_read_file(rr, file, ns, top, base_path, is_entry, ks, bk, seen2)

def step_ret(ks: List<&2, LK>, n0: U32, bk: C.CBook, seen: C.NameMap<U32>) -> LStepOut:
  match ks:
    case Nil{}:
      LStepDone{LoadOk{bk, n0}}
    case Con{LKAfterImp{rest, tlds, file, dir, ns, top, bp, al, is_entry}, rest_ks}:
      LStepNext{LSDoImports{rest, tlds, file, dir, ns, top, bp, al, is_entry}, rest_ks, bk, seen}

def load_step(st: LState, ks: List<&2, LK>, bk: C.CBook, +seen: C.NameMap<U32>) -> IO(LStepOut):
  match st:
    case LSLoadFile{+file, ns, top, bp, is_entry}:
      step_seen_status(C.nm_get(U32, seen, file), file, ns, top, bp, is_entry, ks, bk, seen)
    case LSDoImports{imps, tlds, file, dir, ns, top, bp, al, is_entry}:
      IO.pure(LStepOut, step_do_imports(imps, tlds, file, dir, ns, top, bp, al, is_entry, ks, bk, seen))
    case LSRet{n0}:
      IO.pure(LStepOut, step_ret(ks, n0, bk, seen))

def load_loop(fuel: Nat, out: LStepOut) -> IO(LoadRes):
  match fuel out:
    case 0n _:
      IO.pure(LoadRes, LoadErr{"load error: import depth out of fuel"})
    case 1n+f LStepDone{res}:
      IO.pure(LoadRes, res)
    case 1n+f LStepNext{st, ks, bk, seen}:
      do IO<LoadRes>:
        next : LStepOut <- load_step(st, ks, bk, seen)
        load_loop(f, next)

def load_book(entry_path: List<&2, U32>, base_path: List<&2, U32>) -> IO(LoadRes):
  +ep = path_normalize(entry_path)
  +bp = path_normalize(base_path)
  init : LStepOut = LStepNext{LSLoadFile{ep, Nil{}, path_dirname_slash(ep), bp, True{}}, Nil{}, C.cbook_nil(), C.nm_emp(U32)}
  load_loop(10000n, init)
