import Base
import ./Text.bend as T
import ./Core.bend as C
import ./Lex.bend as L
import ./Path.bend as Pa
import ./Err.bend as E
import ./Parse.bend as Ps
import ./PHelp.bend as X
import ./Lower.bend as Lw
import ./Img.bend as I
import ./BaseImg.bend as BI

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Load: bend.ts's book_load: a file's import lines (Base, or a path with an
# alias), each loaded first and once, an import cycle refused, then the
# rest of the file parsed into the book with the import lines blanked.
# Base is parsed once a process and joins a book as a layer (Lex's Bk).

# Reading files
# -------------

type Sl is Type:
  Sl{f: File, acc: List<&2, List<&2, U32>>, more: Bool}

# a chunk read: an empty one ends the file (the chunks are kept as read,
# newest first, and joined at the end: a file of one chunk is that chunk)
def slurp.more(g: File, xs: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> Sl:
  match xs:
    case Nil{}:
      Sl{g, acc, False{}}
    case Con{h, t}:
      Sl{g, Con{h, t} <> acc, True{}}

def slurp.res(g: File, x: Result<&1, &1, U32 & String, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> IO(Sl):
  match x:
    case Fail{(c, m)}:
      IO.pure(Sl, Sl{g, acc, False{}})
    case Done{xs}:
      IO.pure(Sl, slurp.more(g, xs, acc))

def slurp.got(acc: List<&2, List<&2, U32>>, r: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Sl):
  (g, x) = r
  slurp.res(g, x, acc)

def slurp.step(s: Sl) -> IO(Sl):
  match s:
    case Sl{f, acc, m}:
      do IO<Sl>:
        r : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 1048576)
        slurp.got(acc, r)

# the chunks (newest first) joined in the order read
def slurp.cat(cs: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, Nil{}}:
      c
    case cs:
      List.concat(&2, U32, List.reverse(&2, List<&2, U32>, cs))

def slurp.go(fuel: Nat, s: Sl) -> IO(List<&2, U32>):
  match fuel s:
    case 1n+p Sl{f, acc, True{}}:
      IO.bind(Sl, List<&2, U32>, slurp.step(Sl{f, acc, True{}}), slurp.go(p))
    case _ Sl{f, acc, m}:
      do IO<List<&2, U32>>:
        File.close(f)
        return slurp.cat(acc)

def slurp.opened(r: Result<&1, &1, U32 & String, File>) -> IO(Maybe<&2, List<&2, U32>>):
  match r:
    case Fail{e}:
      IO.pure(Maybe<&2, List<&2, U32>>, None{})
    case Done{f}:
      do IO<Maybe<&2, List<&2, U32>>>:
        xs : List<&2, U32> <- slurp.go(4096n, Sl{f, Nil{}, True{}})
        return Some{xs}

# a whole file's bytes, None when it cannot be opened
def slurp(path: String) -> IO(Maybe<&2, List<&2, U32>>):
  do IO<Maybe<&2, List<&2, U32>>>:
    r : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    slurp.opened(r)

# an import's file, read only when the loader has not seen it: bend.ts's
# book_load checks seen before it reads, and a seen file's bytes are never
# looked at (LjSeen answers its cycle error or the loader as it is)
def slurp.if(z: Bool, path: String) -> IO(Maybe<&2, List<&2, U32>>):
  match z:
    case True{}:
      slurp(path)
    case False{}:
      IO.pure(Maybe<&2, List<&2, U32>>, Some{Nil{}})

# The loader's state
# ------------------

# a file loaded: its real path, namespace, aliases, declarations, and the
# text its spans point into (its import lines blanked); its id. Where Base
# joined the book (the first import of it), a mark: the path "", no text
type Fr is Data:
  Fr{path: String, ns: String, al: List<&2, L.Al>, ds: List<&2, C.Dcl>, txt: List<&2, U32>, fid: U32}

# a path seen: done, or still loading (an import of it is a cycle)
type Sn is Data:
  Sn{real: String, done: Bool}

type Ld is Data:
  Ld{bk: L.Bk, seen: List<&2, Sn>, files: List<&2, Fr>, fid: U32, base: String, lib: String, lazy: Bool}

type LR is Data:
  LOk{ld: Ld}
  LErr{e: C.Er}

def seen.find(ss: List<&2, Sn>, +r: String) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Sn{x, d}, t}:
      Bool.pick(Nat, C.nm.eq(x, r), Bool.pick(Nat, d, 2n, 1n), seen.find(t, r))

def seen.done(ss: List<&2, Sn>, +r: String) -> List<&2, Sn>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Sn{+x, d}, t}:
      Bool.pick(Sn, C.nm.eq(x, r), Sn{x, True{}}, Sn{x, d}) <> seen.done(t, r)

def ld.seen(+r: String, +ld: Ld) -> Nat:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      seen.find(seen, r)

def ld.mark(r: String, ld: Ld) -> Ld:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      Ld{bk, Sn{r, False{}} <> seen, files, fid, base, lib, lazy}

def ld.finish(+r: String, ld: Ld) -> Ld:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      Ld{bk, seen.done(seen, r), files, fid, base, lib, lazy}

def ld.base(ld: Ld) -> String:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      base

def ld.bk(ld: Ld) -> L.Bk:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      bk

def ld.fid(ld: Ld) -> U32:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      fid

def ld.lib(ld: Ld) -> String:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      lib

# a mark where Base first joins the book
def base.place(on: Bool, files: List<&2, Fr>) -> List<&2, Fr>:
  match on:
    case True{}:
      files
    case False{}:
      Fr{"", "", Nil{}, Nil{}, Nil{}, 0} <> files

def bk.bon(b: L.Bk) -> Bool:
  match b:
    case L.Bk{tl, ct, btl, bct, bon, hols}:
      bon

# Base joins the book: its layer on, its path seen, its place marked
def ld.base_on(ld: Ld) -> Ld:
  match ld:
    case Ld{+bk, seen, files, fid, +base, lib, lazy}:
      Ld{L.bk.base_on(bk), Sn{base, True{}} <> seen, base.place(bk.bon(bk), files), fid, base, lib, lazy}

def ld.parsed(bk: L.Bk, f: Fr, ld: Ld) -> Ld:
  match ld:
    case Ld{o, seen, files, fid, base, lib, lazy}:
      Ld{bk, seen, f <> files, (fid + 1 : U32), base, lib, lazy}

def ld.files(ld: Ld) -> List<&2, Fr>:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      files

# Import lines
# ------------

# a text's first line, and the text after its \n (None when it has none):
# line.split one line at a time, so that only the header's lines are cut
type Ln is Data:
  Ln{l: List<&2, U32>, rest: Maybe<&2, List<&2, U32>>}

def line.next(xs: List<&2, U32>, cur: List<&2, U32>) -> Ln:
  match xs:
    case Nil{}:
      Ln{List.reverse(&2, U32, cur), None{}}
    case Con{10, t}:
      Ln{List.reverse(&2, U32, cur), Some{t}}
    case Con{c, t}:
      line.next(t, c <> cur)

def line.split(xs: List<&2, U32>, cur: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      List.reverse(&2, List<&2, U32>, List.reverse(&2, U32, cur) <> acc)
    case Con{10, t}:
      line.split(t, Nil{}, List.reverse(&2, U32, cur) <> acc)
    case Con{c, t}:
      line.split(t, c <> cur, acc)

# String.prototype.trim
def trim.start(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Con{+c, +t}:
      Bool.pick(List<&2, U32>, T.is_space(c), trim.start(t), Con{c, t})
    case Nil{}:
      Nil{}

def trim(+xs: List<&2, U32>) -> List<&2, U32>:
  List.reverse(&2, U32, trim.start(List.reverse(&2, U32, trim.start(xs))))

# a line's role before the first non-import: 0 skip (empty or #), 1 an
# import, 2 the end of the imports
def line.role.after(t: List<&2, U32>) -> Nat:
  match t:
    case Nil{}:
      1n
    case Con{+c, r}:
      Bool.pick(Nat, T.is_space(c), 1n, 2n)

def line.role(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{35, t}:
      0n
    case Con{105, Con{109, Con{112, Con{111, Con{114, Con{116, t}}}}}}:
      line.role.after(t)
    case _:
      2n

# /^import\s+(\S+)(?:\s+as\s+([A-Za-z_]\w*))?\s*(?:#.*)?$/: the path and
# the alias, or none when the line is no import
type Im is Data:
  ImNo{}
  ImBase{}
  ImYes{path: List<&2, U32>, al: Maybe<&2, List<&2, U32>>}

def spaces(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Con{+c, +t}:
      Bool.pick(List<&2, U32>, T.is_space(c), spaces(t), Con{c, t})
    case Nil{}:
      Nil{}

def nonspace.run(xs: List<&2, U32>, on: Bool) -> Nat:
  match xs on:
    case _ False{}:
      0n
    case Nil{} True{}:
      0n
    case Con{+c, t} True{}:
      +z = Bool.not(T.is_space(c))
      Bool.pick(Nat, z, 1n+nonspace.run(t, z), 0n)

def word.run(xs: List<&2, U32>, on: Bool) -> Nat:
  match xs on:
    case _ False{}:
      0n
    case Nil{} True{}:
      0n
    case Con{+c, t} True{}:
      +z = T.is_word(c)
      Bool.pick(Nat, z, 1n+word.run(t, z), 0n)

# is a line terminator other than \n
def is.term(+c: U32) -> Bool:
  Bool.or(Bool.or(U32.is_eq(c, 13), U32.is_eq(c, 8232)), U32.is_eq(c, 8233))

def no.term(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+c, t}:
      Bool.and(Bool.not(is.term(c)), no.term(t))

# \s*(?:#.*)?$
def tail.end.go(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{35, t}:
      no.term(t)
    case _:
      False{}

def tail.end(+xs: List<&2, U32>) -> Bool:
  tail.end.go(spaces(xs))

def starts.space(xs: List<&2, U32>) -> Bool:
  match xs:
    case Con{+c, t}:
      T.is_space(c)
    case Nil{}:
      False{}

# (\s+as\s+([A-Za-z_]\w*))\s*(#.*)?$ on what follows the path: the alias
def tail.id(xs: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match xs:
    case Con{+c, +t}:
      +n : Nat = 1n+word.run(t, True{})
      Bool.pick(Maybe<&2, List<&2, U32>>, Bool.and(T.is_head(c), tail.end(List.drop(&2, U32, Con{c, t}, n))), Some{List.take(&2, U32, Con{c, t}, n)}, None{})
    case Nil{}:
      None{}

def tail.as(xs: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match xs:
    case Con{97, Con{115, +t}}:
      Bool.pick(Maybe<&2, List<&2, U32>>, starts.space(t), tail.id(spaces(t)), None{})
    case _:
      None{}

def tail.alias(+xs: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  Bool.pick(Maybe<&2, List<&2, U32>>, starts.space(xs), tail.as(spaces(xs)), None{})

# the largest k < n with tok[k] == '#' and no line terminator after it
def hash.split(xs: List<&2, U32>, +i: Nat, best: Nat) -> Nat:
  match xs:
    case Nil{}:
      best
    case Con{35, +t}:
      hash.split(t, 1n+i, Bool.pick(Nat, Bool.and(Bool.not(Nat.is_eq(i, 0n)), no.term(t)), i, best))
    case Con{c, t}:
      hash.split(t, 1n+i, best)

def im.hash(+k: Nat, +r: List<&2, U32>) -> Im:
  Bool.pick(Im, Nat.is_eq(k, 0n), ImNo{}, ImYes{List.take(&2, U32, r, k), None{}})

def im.full(a: Maybe<&2, List<&2, U32>>, plain: Bool, +path: List<&2, U32>, +r: List<&2, U32>, +n: Nat) -> Im:
  match a:
    case Some{x}:
      ImYes{path, Some{x}}
    case None{}:
      Bool.pick(Im, plain, ImYes{path, None{}}, im.hash(hash.split(List.take(&2, U32, r, n), 0n, 0n), r))

def im.at(+r: List<&2, U32>, +n: Nat) -> Im:
  +after = List.drop(&2, U32, r, n)
  +path = List.take(&2, U32, r, n)
  im.full(tail.alias(after), tail.end(after), path, r, n)

# "import Base" (no alias) is Base
def im.base(im: Im) -> Im:
  match im:
    case ImYes{+m1, None{}}:
      Bool.pick(Im, T.eq(m1, T.units("Base")), ImBase{}, ImYes{m1, None{}})
    case im:
      im

# the trimmed line, past "import"
def im.match(xs: List<&2, U32>) -> Im:
  match xs:
    case Con{105, Con{109, Con{112, Con{111, Con{114, Con{116, +t}}}}}}:
      +r = spaces(t)
      Bool.pick(Im, Bool.and(starts.space(t), Bool.not(List.is_empty(&2, U32, r))), im.at(r, nonspace.run(r, True{})), ImNo{})
    case _:
      ImNo{}

# lines[i].indexOf(s): the offset of the units s in the line
def index.of.go(xs: List<&2, U32>, +s: List<&2, U32>, +n: U32) -> U32:
  match xs:
    case Nil{}:
      Bool.pick(U32, List.is_empty(&2, U32, s), n, 0)
    case Con{c, +t}:
      Bool.pick(U32, T.prefix(Con{c, t}, s), n, index.of.go(t, s, (n + 1 : U32)))

def q(s: String) -> String:
  "'" ++ s ++ "'"

def imp.err(exp: String, obs: Maybe<&2, String>, +txt: List<&2, U32>, +fid: U32, +beg: U32) -> C.Er:
  C.Er{exp, obs, C.Sp{fid, beg, beg}, txt, None{}}

# The loader
# ----------

# a file being read: its real path, dir (with its slash), the entry's dir,
# namespace, text (units), aliases, and the lines blanked so far
type Fc is Data:
  Fc{real: String, dir: String, top: String, ns: String, txt: List<&2, U32>, al: List<&2, L.Al>}

def fc.txt(f: Fc) -> List<&2, U32>:
  match f:
    case Fc{real, dir, top, ns, txt, al}:
      txt

def al.has(al: List<&2, L.Al>, +a: String) -> Bool:
  match al:
    case Nil{}:
      False{}
    case Con{L.Al{x, n}, t}:
      Bool.or(C.nm.eq(x, a), al.has(t, a))

def join.lines(ls: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{l, Nil{}}:
      l
    case Con{l, t}:
      List.append(&2, U32, l, 10 <> join.lines(t))

# join.lines(ls ++ line.split(rest)), which is ls's lines and then rest
# itself: the header's lines (blanked or kept) joined onto the text from
# the first line that ends it
def join.on(ls: List<&2, List<&2, U32>>, rest: List<&2, U32>) -> List<&2, U32>:
  match ls:
    case Nil{}:
      rest
    case Con{l, t}:
      List.append(&2, U32, l, 10 <> join.on(t, rest))

def lerr(e: C.Er) -> IO(LR):
  IO.pure(LR, LErr{e})

def lok(ld: Ld) -> IO(LR):
  IO.pure(LR, LOk{ld})

# a book_file miss: no such file (at the importer's span, if any)
def nofile(+file: String, sp: Maybe<&2, C.Er>) -> C.Er:
  match sp:
    case Some{C.Er{e, o, s, txt, n}}:
      C.Er{"no such file: " ++ file, None{}, s, txt, None{}}
    case _:
      C.Er{"no such file: " ++ file, None{}, C.NoSp{}, Nil{}, None{}}

def cycle(+file: String, sp: Maybe<&2, C.Er>) -> C.Er:
  match sp:
    case Some{C.Er{e, o, s, txt, n}}:
      C.Er{"an import cycle through " ++ file, None{}, s, txt, None{}}
    case _:
      C.Er{"an import cycle through " ++ file, None{}, C.NoSp{}, Nil{}, None{}}

def lr.then(r: LR, k: Ld -> IO(LR)) -> IO(LR):
  match r:
    case LOk{ld}:
      k(ld)
    case LErr{e}:
      IO.pure(LR, LErr{e})

def parse.fin.env(st: L.St, fc: Fc, ld: Ld) -> LR:
  match st fc:
    case L.St{c, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}} Fc{+real, d2, top, ns2, t2, al2}:
      LOk{ld.finish(real, ld.parsed(bk, Fr{real, ns, al, List.reverse(&2, C.Dcl, ds), txt, fid}, ld))}

def parse.fin(r: L.R<X.PV>, +fc: Fc, +ld: Ld) -> LR:
  match r:
    case L.RErr{e}:
      LErr{e}
    case L.ROk{v, st}:
      parse.fin.env(st, fc, ld)

def parse.file(+fc: Fc, +body: List<&2, U32>, +ld: Ld) -> LR:
  match fc:
    case Fc{real, dir, top, +ns, txt, +al}:
      parse.fin(Ps.parse.book(L.St{L.cur.of(body), L.Env{body, ld.fid(ld), ns, al, dir, 0, Nil{}, 0, Nil{}, ld.bk(ld), Nil{}}}), Fc{real, dir, top, ns, txt, al}, ld)

# the loader's two passes (load.par): the first reads every file and its
# header as parse.file's caller does, and leaves the parse for later: the
# file's Fr with no declarations and its body as txt, at the place and
# with the id the parse would have given it
def ld.lazy(ld: Ld) -> Bool:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      lazy

def parse.later(+fc: Fc, body: List<&2, U32>, +ld: Ld) -> LR:
  match fc:
    case Fc{+real, dir, top, ns, txt, al}:
      LOk{ld.finish(real, ld.parsed(ld.bk(ld), Fr{real, ns, al, Nil{}, body, ld.fid(ld)}, ld))}

def parse.or.later(z: Bool, +fc: Fc, +body: List<&2, U32>, +ld: Ld) -> LR:
  match z:
    case True{}:
      parse.later(fc, body, ld)
    case False{}:
      parse.file(fc, body, ld)

def fc.with_al(+a: String, +ns: String, f: Fc) -> Fc:
  match f:
    case Fc{real, dir, top, n, txt, al}:
      Fc{real, dir, top, n, txt, List.append(&2, L.Al, al, [L.Al{a, ns}])}

def fc.real(f: Fc) -> String:
  match f:
    case Fc{real, dir, top, ns, txt, al}:
      real

def fc.dir(f: Fc) -> String:
  match f:
    case Fc{real, dir, top, ns, txt, al}:
      dir

def fc.top(f: Fc) -> String:
  match f:
    case Fc{real, dir, top, ns, txt, al}:
      top

def fc.ns(f: Fc) -> String:
  match f:
    case Fc{real, dir, top, ns, txt, al}:
      ns

def fc.al(f: Fc) -> List<&2, L.Al>:
  match f:
    case Fc{real, dir, top, ns, txt, al}:
      al

# an import's checks before its file is read (bend.ts's order): a .bend
# path, a fresh alias, no name@version, plain names; the path to read
type Ic is Data:
  IcErr{e: C.Er}
  IcPath{path: String}

def BAD() -> String:
  "an import path of plain names (each starts with a letter or _, then letters, digits, _ and -)"

def at.slash(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{47, t}:
      True{}
    case Con{c, t}:
      at.slash(t)

def has.at.dir(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{47, t}:
      False{}
    case Con{64, t}:
      at.slash(t)
    case Con{c, t}:
      has.at.dir(t)

def sp.with(sp: C.Er, exp: String, obs: Maybe<&2, String>) -> C.Er:
  match sp:
    case C.Er{e, o, s, txt, n}:
      C.Er{exp, obs, s, txt, None{}}
    case e:
      e

def imp.check(+fc: Fc, +m1: String, +al: String, +line: String, +sp: C.Er) -> Ic:
  Bool.pick(Ic, Bool.not(Pa.p.ends_bend(m1)), IcErr{sp.with(sp, "an import of a .bend file", Some{q(m1)})},
  Bool.pick(Ic, al.has(fc.al(fc), al), IcErr{sp.with(sp, "a fresh alias (" ++ al ++ " names an earlier import)", Some{q(line)})},
  Bool.pick(Ic, has.at.dir(T.cps.of(m1)), IcErr{sp.with(sp, "bendbis: a <name>@<version> import (the hub is not read)", None{})},
  Bool.pick(Ic, Bool.not(Pa.p.ok(Pa.p.import_stem(m1))), IcErr{sp.with(sp, BAD(), Some{q(m1)})},
    IcPath{Pa.p.resolve(fc.dir(fc), Pa.p.normalize(m1))}))))

# after the read: the namespace (the path from the entry's dir, less
# .bend), checked again; the hub's store is not read
def imp.sub(+fc: Fc, +got: String, +m1: String, +sp: C.Er, +lib: String) -> Ic:
  +sub = Pa.p.unbend(Pa.p.relative(fc.top(fc), got))
  Bool.pick(Ic, Bool.or(Pa.p.starts(got, lib), Pa.p.is_hub(fc.ns(fc))), IcErr{sp.with(sp, "an import on its side of the hub (a hub file imports only hub files, and a local path stays out of the hub's store)", Some{q(m1)})},
  Bool.pick(Ic, Bool.not(Pa.p.ok(sub)), IcErr{sp.with(sp, BAD(), Some{q(m1) ++ " (resolves to '" ++ Pa.p.relative(fc.dir(fc), got) ++ "')"})},
    IcPath{sub}))

def ic.then(c: Ic, k: String -> IO(LR)) -> IO(LR):
  match c:
    case IcErr{e}:
      lerr(e)
    case IcPath{p}:
      k(p)

def mb.then(m: Maybe<&2, List<&2, U32>>, +e: C.Er, k: List<&2, U32> -> IO(LR)) -> IO(LR):
  match m:
    case None{}:
      lerr(e)
    case Some{xs}:
      k(xs)

def line.len(xs: List<&2, U32>) -> U32:
  U32.from_nat(List.length(&2, U32, xs))

# the loader's answer when a file imports Base and the entry was read
# with no Base layer (its caller reads Base, then the entry again)
def NEED_BASE() -> String:
  "bendbis: Base is needed"

type LJ is Data:
  LjRead{bytes: List<&2, U32>, file: String, ns: String, top: Maybe<&2, String>, sp: Maybe<&2, C.Er>}
  LjSeen{n: Nat, bytes: List<&2, U32>, file: String, ns: String, top: Maybe<&2, String>, sp: Maybe<&2, C.Er>}
  LjText{txt: List<&2, U32>, file: String, ns: String, top: Maybe<&2, String>, sp: Maybe<&2, C.Er>}
  LjLow{txt: List<&2, U32>, file: String, ns: String, top: Maybe<&2, String>}
  LjLines{fc: Fc, ls: Maybe<&2, List<&2, U32>>, at: U32, out: List<&2, List<&2, U32>>}
  LjCut{ln: Ln, from: List<&2, U32>, fc: Fc, at: U32, out: List<&2, List<&2, U32>>}
  LjLine{role: Nat, fc: Fc, l: List<&2, U32>, ls: Maybe<&2, List<&2, U32>>, from: List<&2, U32>, at: U32, out: List<&2, List<&2, U32>>}
  LjIm{im: Im, fc: Fc, l: List<&2, U32>, ls: Maybe<&2, List<&2, U32>>, at: U32, out: List<&2, List<&2, U32>>}
  LjBase{none: Bool, fc: Fc, l: List<&2, U32>, ls: Maybe<&2, List<&2, U32>>, at: U32, out: List<&2, List<&2, U32>>}

def ld.go(+fuel: Nat, j: LJ, +ld: Ld) -> IO(LR):
  match fuel j:
    case 0n _:
      lerr(C.ErRaw{"bendbis: the loader ran out of fuel"})

    # book_load, its file read: a cycle, a second import, or the lines
    case 1n+p LjRead{bytes, +file, ns, top, sp}:
      ld.go(p, LjSeen{ld.seen(file, ld), bytes, file, ns, top, sp}, ld)
    case 1n+p LjSeen{n, bytes, +file, +ns, top, sp}:
      match n:
        case 1n:
          lerr(cycle(file, sp))
        case 2n:
          lok(ld)
        case _:
          ld.go(p, LjText{T.of_bytes(bytes), file, ns, top, sp}, ld)
    # the text lowered (Lower.bend's G: bendbis's additions to upstream
    # Bend; the identity on a file with no `import F64`), then its lines
    case 1n+p LjText{+txt, +file, ns, top, sp}:
      do IO<LR>:
        lib : String <- Lw.f64.path()
        ld.go(p, LjLow{Lw.lower(txt, T.units(Pa.p.relative(Pa.p.dir(file), lib))), file, ns, top}, ld)
    case 1n+p LjLow{+txt, +file, ns, top}:
      +dir = Pa.p.dir(file)
      ld.go(p, LjLines{Fc{file, dir, Maybe.default(&2, String, top, dir), ns, txt, Nil{}}, Some{txt}, 0, Nil{}}, ld.mark(file, ld))

    # the header's lines, one at a time: ls the text from the next line on
    case 1n+p LjLines{+fc, ls, +at, +out}:
      match ls:
        case None{}:
          IO.pure(LR, parse.or.later(ld.lazy(ld), fc, join.lines(List.reverse(&2, List<&2, U32>, out)), ld))
        case Some{+xs}:
          ld.go(p, LjCut{line.next(xs, Nil{}), xs, fc, at, out}, ld)
    case 1n+p LjCut{ln, +from, +fc, +at, +out}:
      match ln:
        case Ln{+l, rest}:
          ld.go(p, LjLine{line.role(trim(l)), fc, l, rest, from, at, out}, ld)

    case 1n+p LjLine{role, +fc, +l, +ls, +from, +at, +out}:
      match role:
        case 0n:
          ld.go(p, LjLines{fc, ls, ((at + line.len(l) : U32) + 1 : U32), l <> out}, ld)
        case 1n:
          ld.go(p, LjIm{im.base(im.match(trim(l))), fc, l, ls, at, out}, ld)
        case _:
          IO.pure(LR, parse.or.later(ld.lazy(ld), fc, join.on(List.reverse(&2, List<&2, U32>, out), from), ld))

    # import Base: its layer on, or, when the entry was read without one,
    # the call for it (NEED_BASE)
    case 1n+p LjBase{none, +fc, +l, +ls, +at, +out}:
      match none:
        case True{}:
          lerr(C.ErRaw{NEED_BASE()})
        case False{}:
          ld.go(p, LjLines{fc, ls, ((at + line.len(l) : U32) + 1 : U32), Nil{} <> out}, ld.base_on(ld))

    case 1n+p LjIm{im, +fc, +l, +ls, +at, +out}:
      match im:
        case ImNo{}:
          +line = trim(l)
          lerr(imp.err("an import ('import Base', or 'import <path> as <Name>')", Some{q(T.str(line))}, fc.txt(fc), ld.fid(ld), (at + index.of.go(l, line, 0) : U32)))
        case ImBase{}:
          ld.go(p, LjBase{String.is_empty(ld.base(ld)), fc, l, ls, at, out}, ld)
        case ImYes{+m1, None{}}:
          +line = trim(l)
          lerr(imp.err("an import ('import Base', or 'import <path> as <Name>')", Some{q(T.str(line))}, fc.txt(fc), ld.fid(ld), (at + index.of.go(l, m1, 0) : U32)))
        case ImYes{+m1, Some{+a}}:
          +line = trim(l)
          +next = ((at + line.len(l) : U32) + 1 : U32)
          +ms = T.str(m1)
          +as = T.str(a)
          +sp = imp.err("", None{}, fc.txt(fc), ld.fid(ld), (at + index.of.go(l, m1, 0) : U32))
          ic.then(imp.check(fc, ms, as, T.str(line), sp), +path =>
            (do IO<LR>:
              mb : Maybe<&2, List<&2, U32>> <- slurp.if(Nat.is_eq(ld.seen(path, ld), 0n), path)
              mb.then(mb, sp.with(sp, "no such file: " ++ path, None{}), bytes =>
                ic.then(imp.sub(fc, path, ms, sp, ld.lib(ld)), +sub =>
                  (do IO<LR>:
                    r : LR <- ld.go(p, LjRead{bytes, path, sub, Some{fc.top(fc)}, Some{sp}}, ld)
                    lr.then(r, ld2 => ld.go(p, LjLines{fc.with_al(as, sub, fc), ls, next, Nil{} <> out}, ld2)))))))

# Base, parsed once: its tables become every book's Base layer
def base.mark(t: C.Tld) -> C.Tld:
  match t:
    case C.TlDef{n, x, v, b, f}:
      C.TlDef{n, x, v, True{}, f}
    case t:
      t

def base.tl.go(m: Map<&2, C.Tld>) -> Map<&2, C.Tld>:
  match m:
    case MTip{}:
      MTip{}
    case MLeaf{k, v}:
      MLeaf{k, base.mark(v)}
    case MNode{pos, lo, hi}:
      MNode{pos, base.tl.go(lo), base.tl.go(hi)}

def base.layer(bk: L.Bk) -> L.Bk:
  match bk:
    case L.Bk{tl, ct, btl, bct, bon, hols}:
      L.Bk{Map.new(&2, C.Tld), Map.new(&2, U32), base.tl.go(tl), ct, False{}, 0}

def ld.new(+base: String, bk: L.Bk, lib: String) -> Ld:
  Ld{bk, Nil{}, Nil{}, 0, base, lib, False{}}

# Base's file id: its spans point into it, not into an entry's files
def BASE_FID() -> U32:
  1000000

# A foreign def's imports are paths from base.bend's directory, joined to
# it as the parser joins them (Path's p.dir, which ends in /, then the
# import's text), so an image holds each one without the directory
# (ffi.cut) and a read of the image joins it to the directory of the file
# it stands for (ffi.put): two copies of one base.bend in two places read
# as each file would.
def ffi.put.go(fs: List<&2, String>, +dir: String) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, t}:
      (dir ++ f) <> ffi.put.go(t, dir)

def ffi.put(ds: List<&2, C.Dcl>, +dir: String) -> List<&2, C.Dcl>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{C.DDef{k, n, x, T, v, u, fs, l, fl}, t}:
      C.DDef{k, n, x, T, v, u, ffi.put.go(fs, dir), l, fl} <> ffi.put(t, dir)
    case Con{d, t}:
      d <> ffi.put(t, dir)

# s without its prefix p, if it has it
def cut.pre(p: String, s: String) -> Maybe<&2, String>:
  match p s:
    case SNil{} s:
      Some{s}
    case SCon{Chr{+a}, pt} SCon{Chr{+b}, st}:
      Bool.pick(Maybe<&2, String>, U32.is_eq(a, b), cut.pre(pt, st), None{})
    case _ _:
      None{}

def ffi.cut.add(+s: String, r: List<&2, String> & Bool) -> List<&2, String> & Bool:
  (xs, ok) = r
  (s <> xs, ok)

def ffi.cut.bad(r: List<&2, String> & Bool) -> List<&2, String> & Bool:
  (xs, ok) = r
  (xs, False{})

def ffi.cut.one(m: Maybe<&2, String>, r: List<&2, String> & Bool) -> List<&2, String> & Bool:
  match m:
    case Some{s}:
      ffi.cut.add(s, r)
    case None{}:
      ffi.cut.bad(r)

def ffi.cut.go(fs: List<&2, String>, +pre: String, ok: Bool) -> List<&2, String> & Bool:
  match fs:
    case Nil{}:
      (Nil{}, ok)
    case Con{f, t}:
      ffi.cut.one(cut.pre(pre, f), ffi.cut.go(t, pre, ok))

def ffi.cut.def(k: String, n: U32, x: U32, T: C.Tm, v: Maybe<&2, C.Tm>, u: Bool, r: List<&2, String> & Bool, l: Bool, fl: Bool, rest: List<&2, C.Dcl> & Bool) -> List<&2, C.Dcl> & Bool:
  (fs, ok1) = r
  (ds, ok2) = rest
  (C.DDef{k, n, x, T, v, u, fs, l, fl} <> ds, Bool.and(ok1, ok2))

def ffi.cons(d: C.Dcl, rest: List<&2, C.Dcl> & Bool) -> List<&2, C.Dcl> & Bool:
  (ds, ok) = rest
  (d <> ds, ok)

# the declarations with each foreign import's directory cut, and whether
# every import had it
def ffi.cut(ds: List<&2, C.Dcl>, +pre: String) -> List<&2, C.Dcl> & Bool:
  match ds:
    case Nil{}:
      (Nil{}, True{})
    case Con{C.DDef{k, n, x, T, v, u, fs, l, fl}, t}:
      ffi.cut.def(k, n, x, T, v, u, ffi.cut.go(fs, pre, True{}), l, fl, ffi.cut(t, pre))
    case Con{d, t}:
      ffi.cons(d, ffi.cut(t, pre))

# base.bend's bytes read as a file (the read an image stands for)
def base.read(+bytes: List<&2, U32>, +path: String, lib: String) -> IO(LR):
  ld.go(4294967295n, LjRead{bytes, path, "", None{}, None{}}, Ld{L.bk.nil(), Nil{}, Nil{}, BASE_FID(), path, lib, False{}})

# an image's read: what base.read leaves on the bytes it was made from (the
# image holds all of it but the path, the library and the text)
def base.of.img(i: I.BImg, +bytes: List<&2, U32>, +path: String, lib: String) -> LR:
  match i:
    case I.BImg{n, h1, h2, bk, ns, al, ds}:
      LOk{Ld{bk, [Sn{path, True{}}], [Fr{path, ns, al, ffi.put(ds, Pa.p.dir(path)), T.of_bytes(bytes), BASE_FID()}], (BASE_FID() + 1 : U32), path, lib, False{}}}

def base.img(m: Maybe<&2, I.BImg>, +bytes: List<&2, U32>, +path: String, lib: String) -> IO(LR):
  match m:
    case Some{i}:
      IO.pure(LR, base.of.img(i, bytes, path, lib))
    case None{}:
      base.read(bytes, path, lib)

def base.got(+bytes: List<&2, U32>, +path: String, lib: String) -> IO(LR):
  base.img(I.find(I.fp(bytes), BI.imgs()), bytes, path, lib)

# load base.bend (at its real path) into an empty book: the Base layer; a
# base.bend with an image's fingerprint is that image (Img.bend)
def base.load(+path: String, lib: String) -> IO(LR):
  do IO<LR>:
    mb : Maybe<&2, List<&2, U32>> <- slurp(path)
    mb.then(mb, C.ErRaw{"bendbis: cannot read Base at " ++ path}, bytes =>
      base.got(bytes, path, lib))

# Images: made, and held to the read
# ----------------------------------

def img.ok(z: Bool, f: I.Fp, bk: L.Bk, ns: String, al: List<&2, L.Al>, ds: List<&2, C.Dcl>) -> Maybe<&2, I.BImg>:
  match z f:
    case True{} I.Fp{n, h1, h2}:
      Some{I.BImg{n, h1, h2, bk, ns, al, ds}}
    case _ _:
      None{}

def img.at(z: Bool, f: I.Fp, bk: L.Bk, ns: String, al: List<&2, L.Al>, r: List<&2, C.Dcl> & Bool) -> Maybe<&2, I.BImg>:
  (ds, ok) = r
  img.ok(Bool.and(z, ok), f, bk, ns, al, ds)

# an image of a read, if the read has the shape base.of.img rebuilds
def img.of(r: LR, +bytes: List<&2, U32>) -> Maybe<&2, I.BImg>:
  match r:
    case LOk{Ld{bk, Con{Sn{p, True{}}, Nil{}}, Con{Fr{q, ns, al, ds, txt, fid}, Nil{}}, n, b, l, False{}}}:
      img.at(Bool.and(T.eq(txt, T.of_bytes(bytes)), Bool.and(U32.is_eq(fid, BASE_FID()), U32.is_eq(n, (BASE_FID() + 1 : U32)))), I.fp(bytes), bk, ns, al, ffi.cut(ds, Pa.p.dir(q)))
    case _:
      None{}

def p.sn(xs: List<&2, Sn>, acc: String) -> String:
  match xs:
    case Nil{}:
      acc
    case Con{Sn{p, d}, t}:
      "Sn{" ++ I.p.str(p, ", " ++ I.p.bool(d, "} " ++ p.sn(t, acc)))

def p.frs(xs: List<&2, Fr>, acc: String) -> String:
  match xs:
    case Nil{}:
      acc
    case Con{Fr{p, ns, al, ds, txt, +fid}, t}:
      "Fr{" ++ I.p.str(p, ", " ++ I.p.str(ns, ", [" ++ I.p.als(al, True{}, ", [" ++ I.p.dcls(ds, True{}, ", [" ++ I.p.u32s(txt, True{}, ", " ++ I.p.u32(fid, "} " ++ p.frs(t, acc)))))))

# a read, printed in full (the gate compares an image's to the read's)
def lr.text(r: LR) -> String:
  match r:
    case LOk{Ld{bk, seen, files, +fid, base, lib, lazy}}:
      "Ld{" ++ I.p.bk(bk, " " ++ p.sn(seen, p.frs(files, I.p.u32(fid, " " ++ I.p.str(base, " " ++ I.p.str(lib, " " ++ I.p.bool(lazy, "}")))))))
    case LErr{e}:
      "LErr"

# the loader state for a new entry over the Base layer
def ld.entry(+base: String, bk: L.Bk, lib: String) -> Ld:
  ld.new(base, base.layer(bk), lib)

# book_load(book, file, "", seen): file as given, real its real path
def load.entry(+file: String, +real: String, ld: Ld) -> IO(LR):
  do IO<LR>:
    mb : Maybe<&2, List<&2, U32>> <- slurp(real)
    mb.then(mb, C.Er{"no such file: " ++ file, None{}, C.NoSp{}, Nil{}, None{}}, bytes =>
      ld.go(4294967295n, LjRead{bytes, real, "", None{}, None{}}, ld))

# book_load of a text (UTF-16 units) as though it were the file at real:
# the round trip parses the printer's output where the file was
def load.text(+real: String, txt: List<&2, U32>, ld: Ld) -> IO(LR):
  ld.go(4294967295n, LjText{txt, real, "", None{}, None{}}, ld)

# Loading in two passes
# ---------------------
#
# bend.ts parses a book's files one after another, each over the tables
# of every file before it (Lex's Bk: whether a name is a def or a
# constructor, a constructor's field count). What a file can name is its
# own, its imports' and Base's, so load.par reads every file first (the
# first pass: ld.go with the parses left for later, parse.later), then
# parses each file once its imports are: at its level, one more than its
# imports' greatest (0 for a file with none), every file of a level at
# once (parallel lets) over the tables of the levels below, with Base on
# or off as the first pass found it at that file (a Base mark before it).
# Each file's declarations then join the tables, in book order. Where two
# files of one level set a name in common, or a parse or the first pass
# fails, the load is done again one file after another (load.entry), so
# that the answer, an error's too, is bend.ts's.

# a parse to do: the file's level, Base on there, its Fr from the first pass
type Jb is Data:
  Jb{lv: U32, on: Bool, f: Fr}

def lv.max(+d: U32, +n: U32) -> U32:
  Bool.pick(U32, Bool.and(U32.is_ne(d, C.NONE()), U32.is_lt(n, (d + 1 : U32))), (d + 1 : U32), n)

# a file's level from its imports' (an alias names an import's namespace)
def lv.of(al: List<&2, L.Al>, +lv: Map<&2, U32>, +n: U32) -> U32:
  match al:
    case Nil{}:
      n
    case Con{L.Al{a, +ns}, t}:
      lv.of(t, lv, lv.max(C.mp.num(C.NONE(), lv, ns), n))

def fr.al(f: Fr) -> List<&2, L.Al>:
  match f:
    case Fr{p, ns, al, ds, txt, fid}:
      al

def fr.ns(f: Fr) -> String:
  match f:
    case Fr{p, ns, al, ds, txt, fid}:
      ns

def fr.path(f: Fr) -> String:
  match f:
    case Fr{p, ns, al, ds, txt, fid}:
      p

def jb.keep(z: Bool, j: Jb, rest: List<&2, Jb>) -> List<&2, Jb>:
  match z:
    case True{}:
      j <> rest
    case False{}:
      rest

# the first pass's files in book order (Base's mark among them, the path
# ""): the parses, the last first
def jb.go(frs: List<&2, Fr>, +on: Bool, +lv: Map<&2, U32>, acc: List<&2, Jb>) -> List<&2, Jb>:
  match frs:
    case Nil{}:
      acc
    case Con{Fr{+p, +ns, +al, ds, txt, fid}, t}:
      +mark = String.is_empty(p)
      +n = lv.of(al, lv, 0)
      jb.go(t, Bool.or(on, mark), Bool.pick(Map<&2, U32>, mark, lv, Map.set(&2, U32, lv, ns, n)), jb.keep(Bool.not(mark), Jb{n, on, Fr{p, ns, al, ds, txt, fid}}, acc))

def jb.top(js: List<&2, Jb>, +n: U32) -> U32:
  match js:
    case Nil{}:
      n
    case Con{Jb{+l, on, f}, t}:
      jb.top(t, U32.max(l, n))

# a level's parses, in book order
def jb.level(js: List<&2, Jb>, +l: U32) -> List<&2, Jb>:
  match js:
    case Nil{}:
      Nil{}
    case Con{Jb{+n, on, f}, t}:
      jb.keep(U32.is_eq(n, l), Jb{n, on, f}, jb.level(t, l))

# a parse's tables: the levels' below, Base on or off, no TODO counted yet
def bk.job(+on: Bool, b: L.Bk) -> L.Bk:
  match b:
    case L.Bk{tl, ct, btl, bct, bon, hols}:
      L.Bk{tl, ct, btl, bct, on, 0}

# parse.file's parse, of a file the first pass read
def jb.parse(f: Fr, +on: Bool, +bk: L.Bk) -> L.R<X.PV>:
  match f:
    case Fr{p, ns, al, ds, +txt, fid}:
      Ps.parse.book(L.St{L.cur.of(txt), L.Env{txt, fid, ns, al, Pa.p.dir(p), 0, Nil{}, 0, Nil{}, bk.job(on, bk), Nil{}}})

# a level's parses as a balanced tree, run as parallel lets
type Jt is Data:
  JtNil{}
  JtOne{j: Jb}
  JtTwo{l: Jt, r: Jt}

type Jo is Data:
  JoOk{p: String, ds: List<&2, C.Dcl>, bk: L.Bk, f: Fr}
  JoErr{}

type Jr is Data:
  JrNil{}
  JrOne{o: Jo}
  JrTwo{l: Jr, r: Jr}

def jt.ones(xs: List<&2, Jb>) -> List<&2, Jt>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      JtOne{x} <> jt.ones(t)

def jt.pair(ts: List<&2, Jt>) -> List<&2, Jt>:
  match ts:
    case Con{a, Con{b, t}}:
      JtTwo{a, b} <> jt.pair(t)
    case ts:
      ts

def jt.chain(ts: List<&2, Jt>) -> Jt:
  match ts:
    case Nil{}:
      JtNil{}
    case Con{a, t}:
      JtTwo{a, jt.chain(t)}

def jt.up(fuel: Nat, ts: List<&2, Jt>) -> Jt:
  match fuel ts:
    case _ Nil{}:
      JtNil{}
    case _ Con{a, Nil{}}:
      a
    case 0n ts:
      jt.chain(ts)
    case 1n+f ts:
      jt.up(f, jt.pair(ts))

# a parse's answer as parse.fin.env takes it: the file's Fr, and its
# declarations (the last first) and tables to join
def jo.of(+p: String, r: L.R<X.PV>) -> Jo:
  match r:
    case L.RErr{e}:
      JoErr{}
    case L.ROk{v, L.St{c, L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, +ds}}}:
      JoOk{p, ds, bk, Fr{p, ns, al, List.reverse(&2, C.Dcl, ds), txt, fid}}

def jt.run(t: Jt, +bk: L.Bk) -> Jr:
  match t:
    case JtNil{}:
      JrNil{}
    case JtOne{Jb{n, +on, +f}}:
      JrOne{jo.of(fr.path(f), jb.parse(f, on, bk))}
    case JtTwo{l, r}:
      a b = jt.run(l, bk) jt.run(r, bk)
      JrTwo{a, b}

def jr.list(t: Jr, acc: List<&2, Jo>) -> List<&2, Jo>:
  match t:
    case JrNil{}:
      acc
    case JrOne{o}:
      o <> acc
    case JrTwo{l, r}:
      jr.list(l, jr.list(r, acc))

# the parses joined, in book order: ok (no parse failed, no name set by two
# files of a level), the tables, the TODOs counted, the names set at this
# level (t: a def's or type's, c: a constructor's), each file's Fr by path
type Mg is Data:
  Mg{ok: Bool, bk: L.Bk, hols: U32, tch: Map<&2, Bool>, out: Map<&2, Fr>}

def mg.fail(m: Mg) -> Mg:
  match m:
    case Mg{ok, bk, hols, tch, out}:
      Mg{False{}, bk, hols, tch, out}

# does one of a file's names clash with another file's at this level?
def mg.clash.cs(cs: List<&2, C.Cn>, +tch: Map<&2, Bool>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{C.Cn{+c, n, T}, t}:
      Bool.or(C.mp.mem(Bool, tch, "c " ++ c), mg.clash.cs(t, tch))

def mg.clash(ds: List<&2, C.Dcl>, +tch: Map<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{C.DAdt{+k, n, g, T, cs}, t}:
      Bool.or(Bool.or(C.mp.mem(Bool, tch, "t " ++ k), mg.clash.cs(cs, tch)), mg.clash(t, tch))
    case Con{C.DDef{+k, n, x, T, v, u, ffi, l, fl}, t}:
      Bool.or(C.mp.mem(Bool, tch, "t " ++ k), mg.clash(t, tch))

# a file's names into the tables: each entry as its parse left it
def mg.tld(+k: String, +jtl: Map<&2, C.Tld>, m: Mg) -> Mg:
  match m:
    case Mg{ok, bk, hols, tch, out}:
      Mg{ok, L.bk.set_tld(k, C.mp.get(C.Tld, C.TlNone{}, jtl, k), bk), hols, Map.set(&2, Bool, tch, "t " ++ k, True{}), out}

def mg.ctrs(cs: List<&2, C.Cn>, +jct: Map<&2, U32>, m: Mg) -> Mg:
  match cs m:
    case Nil{} m:
      m
    case Con{C.Cn{+c, n, T}, t} Mg{ok, bk, hols, tch, out}:
      mg.ctrs(t, jct, Mg{ok, L.bk.set_ctr(c, C.mp.num(C.NONE(), jct, c), bk), hols, Map.set(&2, Bool, tch, "c " ++ c, True{}), out})

def mg.add(ds: List<&2, C.Dcl>, +jtl: Map<&2, C.Tld>, +jct: Map<&2, U32>, m: Mg) -> Mg:
  match ds:
    case Nil{}:
      m
    case Con{C.DAdt{+k, n, g, T, cs}, t}:
      mg.add(t, jtl, jct, mg.ctrs(cs, jct, mg.tld(k, jtl, m)))
    case Con{C.DDef{+k, n, x, T, v, u, ffi, l, fl}, t}:
      mg.add(t, jtl, jct, mg.tld(k, jtl, m))

def mg.tch(m: Mg) -> Map<&2, Bool>:
  match m:
    case Mg{ok, bk, hols, tch, out}:
      tch

def mg.file.at(z: Bool, +p: String, +ds: List<&2, C.Dcl>, +tl: Map<&2, C.Tld>, +ct: Map<&2, U32>, +h: U32, f: Fr, m: Mg) -> Mg:
  match z m:
    case True{} m:
      mg.fail(m)
    case False{} Mg{ok, bk, hols, tch, out}:
      mg.add(ds, tl, ct, Mg{ok, bk, (hols + h : U32), tch, Map.set(&2, Fr, out, p, f)})

def mg.file(+p: String, +ds: List<&2, C.Dcl>, jb: L.Bk, f: Fr, +m: Mg) -> Mg:
  match jb:
    case L.Bk{+tl, +ct, btl, bct, bon, +h}:
      mg.file.at(mg.clash(ds, mg.tch(m)), p, ds, tl, ct, h, f, m)

def mg.one(o: Jo, m: Mg) -> Mg:
  match o:
    case JoErr{}:
      mg.fail(m)
    case JoOk{+p, +ds, bk, f}:
      mg.file(p, ds, bk, f, m)

def mg.go(os: List<&2, Jo>, m: Mg) -> Mg:
  match os:
    case Nil{}:
      m
    case Con{o, t}:
      mg.go(t, mg.one(o, m))

# a level: its parses at once over the tables so far, then joined
def mg.level(js: List<&2, Jb>, m: Mg) -> Mg:
  match m:
    case Mg{True{}, +bk, hols, tch, out}:
      mg.go(jr.list(jt.run(jt.up(64n, jt.ones(js)), bk), Nil{}), Mg{True{}, bk, hols, Map.new(&2, Bool), out})
    case m:
      m

def mg.levels(fuel: Nat, +l: U32, +js: List<&2, Jb>, m: Mg) -> Mg:
  match fuel:
    case 0n:
      m
    case 1n+f:
      mg.levels(f, (l + 1 : U32), js, mg.level(jb.level(js, l), m))

# the first pass's files, the last first, each parsed one in its place
def fr.out(fs: List<&2, Fr>, +out: Map<&2, Fr>) -> List<&2, Fr>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{+f, t}:
      C.mp.get(Fr, f, out, fr.path(f)) <> fr.out(t, out)

def bk.hols.add(+n: U32, b: L.Bk) -> L.Bk:
  match b:
    case L.Bk{tl, ct, btl, bct, bon, hols}:
      L.Bk{tl, ct, btl, bct, bon, (hols + n : U32)}

def par.fin(m: Mg, files: List<&2, Fr>, ld: Ld) -> Maybe<&2, Ld>:
  match m ld:
    case Mg{True{}, bk, hols, tch, +out} Ld{o, seen, fs, fid, base, lib, lazy}:
      Some{Ld{bk.hols.add(hols, bk), seen, fr.out(files, out), fid, base, lib, False{}}}
    case _ _:
      None{}

# the second pass over the first's loader state: None if it falls back
def par.parse(+ld: Ld) -> Maybe<&2, Ld>:
  +js = List.reverse(&2, Jb, jb.go(List.reverse(&2, Fr, ld.files(ld)), False{}, Map.new(&2, U32), Nil{}))
  par.fin(mg.levels(U32.to_nat((jb.top(js, 0) + 1 : U32)), 0, js, Mg{True{}, ld.bk(ld), 0, Map.new(&2, Bool), Map.new(&2, Fr)}), ld.files(ld), ld)

def ld.lazy.on(ld: Ld) -> Ld:
  match ld:
    case Ld{bk, seen, files, fid, base, lib, lazy}:
      Ld{bk, seen, files, fid, base, lib, True{}}

def par.or(m: Maybe<&2, Ld>, +file: String, +real: String, +ld: Ld) -> IO(LR):
  match m:
    case Some{l}:
      lok(l)
    case None{}:
      load.entry(file, real, ld)

def par.then(r: LR, +file: String, +real: String, +ld: Ld) -> IO(LR):
  match r:
    case LOk{l}:
      par.or(par.parse(l), file, real, ld)
    case LErr{e}:
      load.entry(file, real, ld)

# load.par's first pass alone, and its second (pure: None where load.par
# would read the entry again, one file after another)
def load.lazy(+file: String, +real: String, ld: Ld) -> IO(LR):
  load.entry(file, real, ld.lazy.on(ld))

def par.try(r: LR) -> Maybe<&2, Ld>:
  match r:
    case LOk{l}:
      par.parse(l)
    case LErr{e}:
      None{}

# load.entry's answer, in two passes
def load.par(+file: String, +real: String, +ld: Ld) -> IO(LR):
  do IO<LR>:
    r : LR <- load.entry(file, real, ld.lazy.on(ld))
    par.then(r, file, real, ld)
