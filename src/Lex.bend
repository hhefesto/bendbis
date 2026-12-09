import Base
import ./Text.bend as T
import ./Core.bend as C

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Lex: the parser's state and monad, and bend.ts's lexical layer (parse_peek
# to parse_char). bend.ts's Parse record is St here: the cursor Cur (the
# units from pos on, pos, the column parse_col would compute, whether
# parse_nl holds, and the unit before pos) and the rest, Env. A P(A) runs
# on a St and answers A and the next St, or the Er bend.ts would throw.

# an import alias: a names the namespace ns
type Al is Data:
  Al{a: String, ns: String}

# a name in scope at index i (bend.ts's idx and stk, as one stack)
type Sc is Data:
  Sc{k: String, i: U32}

# the book's tables as the parser reads them: its own, and Base's once
# loaded (a layer, so Base is parsed once a process); the TODO count
type Bk is Data:
  Bk{tl: Map<&2, C.Tld>, ct: Map<&2, U32>, btl: Map<&2, C.Tld>, bct: Map<&2, U32>, bon: Bool, hols: U32}

type Env is Data:
  Env{txt: List<&2, U32>, fid: U32, ns: String, al: List<&2, Al>, dir: String, frs: U32, sc: List<&2, Sc>, dep: U32, ann: List<&2, U32>, bk: Bk, ds: List<&2, C.Dcl>}

type Cur is Data:
  Cur{rest: List<&2, U32>, pos: U32, col: U32, nl: Bool, prev: U32}

type St is Data:
  St{c: Cur, e: Env}

type R<-A: Type> is Type:
  ROk{v: A, st: St}
  RErr{e: C.Er}

def P(-A: Type) -> Type:
  St -> R<A>

def P.pure(-A: Type, x: A) -> P(A):
  st => ROk{x, st}

def P.bind.go(-A: Type, -B: Type, r: R<A>, f: A -> P(B)) -> R<B>:
  match r:
    case ROk{a, st}:
      f(a, st)
    case RErr{e}:
      RErr{e}

def P.bind(-A: Type, -B: Type, m: P(A), f: A -> P(B)) -> P(B):
  st => P.bind.go(A, B, m(st), f)

def P.throw(-A: Type, e: C.Er) -> P(A):
  st => RErr{e}

def P.st() -> P(St):
  +st => ROk{st, st}

def P.put(st: St) -> P(Unit):
  old => ROk{Unit{}, st}

def P.cur.go(st: St) -> R<Cur>:
  match st:
    case St{+c, e}:
      ROk{c, St{c, e}}

def P.cur() -> P(Cur):
  st => P.cur.go(st)

def P.set_cur.go(c: Cur, st: St) -> R<Unit>:
  match st:
    case St{o, e}:
      ROk{Unit{}, St{c, e}}

def P.set_cur(c: Cur) -> P(Unit):
  st => P.set_cur.go(c, st)

def P.env.go(st: St) -> R<Env>:
  match st:
    case St{c, +e}:
      ROk{e, St{c, e}}

def P.env() -> P(Env):
  st => P.env.go(st)

def P.set_env.go(e: Env, st: St) -> R<Unit>:
  match st:
    case St{c, o}:
      ROk{Unit{}, St{c, e}}

def P.set_env(e: Env) -> P(Unit):
  st => P.set_env.go(e, st)

# run f on the cursor
def P.mod_cur.go(f: Cur -> Cur, st: St) -> R<Unit>:
  match st:
    case St{c, e}:
      ROk{Unit{}, St{f(c), e}}

def P.mod_cur(f: Cur -> Cur) -> P(Unit):
  st => P.mod_cur.go(f, st)

def P.mod_env.go(f: Env -> Env, st: St) -> R<Unit>:
  match st:
    case St{c, e}:
      ROk{Unit{}, St{c, f(e)}}

def P.mod_env(f: Env -> Env) -> P(Unit):
  st => P.mod_env.go(f, st)

# Env fields
# ----------

def env.txt(e: Env) -> List<&2, U32>:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      txt

def env.fid(e: Env) -> U32:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      fid

def env.ns(e: Env) -> String:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      ns

def env.al(e: Env) -> List<&2, Al>:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      al

def env.dir(e: Env) -> String:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      dir

def env.frs(e: Env) -> U32:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      frs

def env.dep(e: Env) -> U32:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      dep

def env.bk(e: Env) -> Bk:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      bk

def env.ann(e: Env) -> List<&2, U32>:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      ann

def env.sc(e: Env) -> List<&2, Sc>:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      sc

def env.set_frs(n: U32, e: Env) -> Env:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      Env{txt, fid, ns, al, dir, n, sc, dep, ann, bk, ds}

def env.set_bk(b: Bk, e: Env) -> Env:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      Env{txt, fid, ns, al, dir, frs, sc, dep, ann, b, ds}

def env.set_ann(a: List<&2, U32>, e: Env) -> Env:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      Env{txt, fid, ns, al, dir, frs, sc, dep, a, bk, ds}

def env.push_d(d: C.Dcl, e: Env) -> Env:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, d <> ds}

# the scope: push k at i (parse_push); close down to n entries (parse_close)
def env.push(k: String, i: U32, e: Env) -> Env:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      Env{txt, fid, ns, al, dir, frs, Sc{k, i} <> sc, (dep + 1 : U32), ann, bk, ds}

def sc.drop(n: Nat, sc: List<&2, Sc>) -> List<&2, Sc>:
  match n sc:
    case 0n sc:
      sc
    case 1n+p Con{h, t}:
      sc.drop(p, t)
    case 1n+p Nil{}:
      Nil{}

def env.close(+n: U32, e: Env) -> Env:
  match e:
    case Env{txt, fid, ns, al, dir, frs, sc, +dep, ann, bk, ds}:
      Env{txt, fid, ns, al, dir, frs, sc.drop(Nat.sub(U32.to_nat(dep), U32.to_nat(n)), sc), U32.min(dep, n), ann, bk, ds}

# the innermost index bound to k, NONE when k is not in scope; hit: the
# entry before sc bound k, at i (a walk that stops there, where Bool.pick
# would walk the whole scope: its arms are both evaluated)
def sc.find.go(sc: List<&2, Sc>, +k: String, hit: Bool, +i: U32) -> U32:
  match sc hit:
    case _ True{}:
      i
    case Nil{} False{}:
      C.NONE()
    case Con{Sc{j, +i2}, t} False{}:
      sc.find.go(t, k, C.nm.eq(j, k), i2)

def sc.find(sc: List<&2, Sc>, +k: String) -> U32:
  sc.find.go(sc, k, False{}, 0)

# Book tables
# -----------

def bk.tld.base(b: Bool, btl: Map<&2, C.Tld>, k: String) -> C.Tld:
  match b:
    case True{}:
      C.mp.get(C.Tld, C.TlNone{}, btl, k)
    case False{}:
      C.TlNone{}

def bk.tld.or(+bon: Bool, btl: Map<&2, C.Tld>, +k: String, t: C.Tld) -> C.Tld:
  match t:
    case C.TlNone{}:
      bk.tld.base(bon, btl, k)
    case t:
      t

# book.tlds[k]
def bk.tld(b: Bk, +k: String) -> C.Tld:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      bk.tld.or(bon, btl, k, C.mp.get(C.Tld, C.TlNone{}, tl, k))

def bk.ctr.base(b: Bool, bct: Map<&2, U32>, k: String) -> U32:
  match b:
    case True{}:
      C.mp.num(C.NONE(), bct, k)
    case False{}:
      C.NONE()

# Base's table read only when the file's own has no k
def bk.ctr.pick(z: Bool, +bon: Bool, bct: Map<&2, U32>, +k: String, +n: U32) -> U32:
  match z:
    case True{}:
      bk.ctr.base(bon, bct, k)
    case False{}:
      n

def bk.ctr.or(+bon: Bool, bct: Map<&2, U32>, +k: String, +n: U32) -> U32:
  bk.ctr.pick(U32.is_eq(n, C.NONE()), bon, bct, k, n)

# book.ctrs[k]: its field count, NONE when k is not a constructor
def bk.ctr(b: Bk, +k: String) -> U32:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      bk.ctr.or(bon, bct, k, C.mp.num(C.NONE(), ct, k))

def tld.is_none(t: C.Tld) -> Bool:
  match t:
    case C.TlNone{}:
      True{}
    case _:
      False{}

# the file's table, then Base's when it is on (no TlNone is ever set, so
# a key in a table is a def: bk.tld's answer is not TlNone)
# (one def a table's type: a type parameter here made every type hot in
# comp.ts's facts, BLK_SHR on)
def bk.has.tld.or(z: Bool, bon: Bool, m: Map<&2, C.Tld>, +k: String) -> Bool:
  match z bon:
    case True{} _:
      True{}
    case False{} True{}:
      C.mp.mem(C.Tld, m, k)
    case False{} False{}:
      False{}

def bk.has.ctr.or(z: Bool, bon: Bool, m: Map<&2, U32>, +k: String) -> Bool:
  match z bon:
    case True{} _:
      True{}
    case False{} True{}:
      C.mp.mem(U32, m, k)
    case False{} False{}:
      False{}

def bk.has_tld(b: Bk, +k: String) -> Bool:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      bk.has.tld.or(C.mp.mem(C.Tld, tl, k), bon, btl, k)

# (a ctr's field count is never NONE, so a key in a table is a ctr)
def bk.has_ctr(b: Bk, +k: String) -> Bool:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      bk.has.ctr.or(C.mp.mem(U32, ct, k), bon, bct, k)

def bk.set_tld(k: String, t: C.Tld, b: Bk) -> Bk:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      Bk{Map.set(&2, C.Tld, tl, k, t), ct, btl, bct, bon, hols}

def bk.set_ctr(k: String, n: U32, b: Bk) -> Bk:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      Bk{tl, Map.set(&2, U32, ct, k, n), btl, bct, bon, hols}

def bk.hols(b: Bk) -> U32:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      hols

def bk.set_hols(n: U32, b: Bk) -> Bk:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      Bk{tl, ct, btl, bct, bon, n}

def bk.add_hol(b: Bk) -> Bk:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      Bk{tl, ct, btl, bct, bon, (hols + 1 : U32)}

def bk.base_on(b: Bk) -> Bk:
  match b:
    case Bk{tl, ct, btl, bct, bon, hols}:
      Bk{tl, ct, btl, bct, True{}, hols}

def bk.nil() -> Bk:
  Bk{Map.new(&2, C.Tld), Map.new(&2, U32), Map.new(&2, C.Tld), Map.new(&2, U32), False{}, 0}

# Cursor
# ------

def cur.of(xs: List<&2, U32>) -> Cur:
  Cur{xs, 0, 1, True{}, C.NONE()}

def cur.rest(c: Cur) -> List<&2, U32>:
  match c:
    case Cur{rest, pos, col, nl, prev}:
      rest

def cur.pos(c: Cur) -> U32:
  match c:
    case Cur{rest, pos, col, nl, prev}:
      pos

def cur.col(c: Cur) -> U32:
  match c:
    case Cur{rest, pos, col, nl, prev}:
      col

def cur.nl(c: Cur) -> Bool:
  match c:
    case Cur{rest, pos, col, nl, prev}:
      nl

def cur.prev(c: Cur) -> U32:
  match c:
    case Cur{rest, pos, col, nl, prev}:
      prev

def cur.peek.go(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      C.NONE()
    case Con{h, t}:
      h

def cur.peek2.go(xs: List<&2, U32>) -> U32:
  match xs:
    case Con{h, Con{g, t}}:
      g
    case _:
      C.NONE()

def cur.peek(c: Cur) -> U32:
  cur.peek.go(cur.rest(c))

# the unit n past pos
def cur.ahead(c: Cur, n: U32) -> U32:
  T.at(cur.rest(c), n)

# whether parse_nl holds after the unit c: a newline makes it, a space,
# carriage return or tab keeps it, anything else ends it
def nl.after(+c: U32, nl: Bool) -> Bool:
  match c:
    case 10:
      True{}
    case 32:
      nl
    case 13:
      nl
    case 9:
      nl
    case _:
      False{}

def col.after(+c: U32, col: U32) -> U32:
  match c:
    case 10:
      1
    case _:
      (col + 1 : U32)

# one unit forward (parse_bump past the end stays put but counts, as JS does)
def cur.bump(c: Cur) -> Cur:
  match c:
    case Cur{Nil{}, pos, col, nl, prev}:
      Cur{Nil{}, (pos + 1 : U32), (col + 1 : U32), False{}, C.NONE()}
    case Cur{Con{+h, t}, pos, col, nl, prev}:
      Cur{t, (pos + 1 : U32), col.after(h, col), nl.after(h, nl), h}

def cur.adv(n: Nat, c: Cur) -> Cur:
  match n:
    case 0n:
      c
    case 1n+p:
      cur.adv(p, cur.bump(c))

# parse_skip: spaces, newlines, carriage returns, tabs and # comments
def cur.skip.go(xs: List<&2, U32>, pos: U32, col: U32, nl: Bool, prev: U32, cm: Bool) -> Cur:
  match xs cm:
    case Nil{} _:
      Cur{Nil{}, pos, col, nl, prev}
    case Con{10, t} _:
      cur.skip.go(t, (pos + 1 : U32), 1, True{}, 10, False{})
    case Con{+h, t} True{}:
      cur.skip.go(t, (pos + 1 : U32), (col + 1 : U32), nl.after(h, nl), h, True{})
    case Con{32, t} False{}:
      cur.skip.go(t, (pos + 1 : U32), (col + 1 : U32), nl, 32, False{})
    case Con{13, t} False{}:
      cur.skip.go(t, (pos + 1 : U32), (col + 1 : U32), nl, 13, False{})
    case Con{9, t} False{}:
      cur.skip.go(t, (pos + 1 : U32), (col + 1 : U32), nl, 9, False{})
    case Con{35, t} False{}:
      cur.skip.go(t, (pos + 1 : U32), (col + 1 : U32), False{}, 35, True{})
    case Con{h, t} False{}:
      Cur{Con{h, t}, pos, col, nl, prev}

def cur.skip(c: Cur) -> Cur:
  match c:
    case Cur{rest, pos, col, nl, prev}:
      cur.skip.go(rest, pos, col, nl, prev, False{})

# the length of the run of name units at the head of xs
def name.run.go(xs: List<&2, U32>, n: Nat, on: Bool) -> Nat:
  match xs on:
    case _ False{}:
      n
    case Nil{} True{}:
      n
    case Con{+h, t} True{}:
      name.run.go(t, Nat.add(n, Bool.pick(Nat, T.is_name(h), 1n, 0n)), T.is_name(h))

def name.run(xs: List<&2, U32>) -> Nat:
  name.run.go(xs, 0n, True{})

# Failing
# -------

def quote(s: String) -> String:
  "'" ++ s ++ "'"

# parse_fail's observed text: the source between beg and end, else the
# unit at pos, else end of input
def fail.obs(+txt: List<&2, U32>, +beg: U32, +end: U32, +pos: U32) -> String:
  Bool.pick(String, U32.is_lt(beg, end), quote(T.str(T.slice(txt, beg, end))),
    Bool.pick(String, U32.is_lt(pos, U32.from_nat(T.len(txt))), quote(T.str(T.slice(txt, pos, (pos + 1 : U32)))), "end of input"))

def fail.mk(exp: String, +beg: U32, +end: U32, +pos: U32, +e: Env) -> C.Er:
  +txt = env.txt(e)
  C.Er{exp, Some{fail.obs(txt, beg, end, pos)}, C.Sp{env.fid(e), beg, end}, txt, None{}}

def fail.go(-A: Type, exp: String, beg: U32, end: U32, st: St) -> R<A>:
  match st:
    case St{c, e}:
      RErr{fail.mk(exp, beg, end, cur.pos(c), e)}

# parse_fail(p, exp, beg, end)
def P.fail.at(-A: Type, exp: String, beg: U32, end: U32) -> P(A):
  st => fail.go(A, exp, beg, end, st)

def fail.here(-A: Type, exp: String, st: St) -> R<A>:
  match st:
    case St{+c, e}:
      fail.go(A, exp, cur.pos(c), cur.pos(c), St{c, e})

# parse_fail(p, exp)
def P.fail(-A: Type, exp: String) -> P(A):
  st => fail.here(A, exp, st)

def fail.from(-A: Type, exp: String, beg: U32, st: St) -> R<A>:
  match st:
    case St{+c, e}:
      fail.go(A, exp, beg, cur.pos(c), St{c, e})

# parse_fail(p, exp, beg)
def P.fail.from(-A: Type, exp: String, beg: U32) -> P(A):
  st => fail.from(A, exp, beg, st)

def err.go(-A: Type, exp: String, obs: Maybe<&2, String>, s: C.Sp, st: St) -> R<A>:
  match st:
    case St{c, e}:
      RErr{C.Er{exp, obs, s, env.txt(e), None{}}}

# throw Err(book, ctx_nil(), exp, obs, s): an error at a term's span
def P.err(-A: Type, exp: String, obs: Maybe<&2, String>, s: C.Sp) -> P(A):
  st => err.go(A, exp, obs, s, st)

# Lexing
# ------

# The cursor's readers pass the state by hand: the state's own Cur (and
# its rest's first cell) matched and built again, no bind and no shared
# copy of the cursor (P.cur's, whose reads then bump every field)
def P.peek.go(st: St) -> R<U32>:
  match st:
    case St{Cur{Nil{}, pos, col, nl, prev}, e}:
      ROk{C.NONE(), St{Cur{Nil{}, pos, col, nl, prev}, e}}
    case St{Cur{Con{+h, t}, pos, col, nl, prev}, e}:
      ROk{h, St{Cur{Con{h, t}, pos, col, nl, prev}, e}}

def P.peek() -> P(U32):
  st => P.peek.go(st)

def P.ahead.go(n: U32, st: St) -> R<U32>:
  match st:
    case St{Cur{+rest, pos, col, nl, prev}, e}:
      ROk{T.at(rest, n), St{Cur{rest, pos, col, nl, prev}, e}}

def P.ahead(n: U32) -> P(U32):
  st => P.ahead.go(n, st)

def P.pos.go(st: St) -> R<U32>:
  match st:
    case St{Cur{rest, +pos, col, nl, prev}, e}:
      ROk{pos, St{Cur{rest, pos, col, nl, prev}, e}}

def P.pos() -> P(U32):
  st => P.pos.go(st)

def P.col.go(st: St) -> R<U32>:
  match st:
    case St{Cur{rest, pos, +col, nl, prev}, e}:
      ROk{col, St{Cur{rest, pos, col, nl, prev}, e}}

def P.col() -> P(U32):
  st => P.col.go(st)

def P.nl.go(st: St) -> R<Bool>:
  match st:
    case St{Cur{rest, pos, col, +nl, prev}, e}:
      ROk{nl, St{Cur{rest, pos, col, nl, prev}, e}}

def P.nl() -> P(Bool):
  st => P.nl.go(st)

def P.bump.go(st: St) -> R<Unit>:
  match st:
    case St{c, e}:
      ROk{Unit{}, St{cur.bump(c), e}}

def P.bump() -> P(Unit):
  st => P.bump.go(st)

def P.skip.go(st: St) -> R<Unit>:
  match st:
    case St{c, e}:
      ROk{Unit{}, St{cur.skip(c), e}}

def P.skip() -> P(Unit):
  st => P.skip.go(st)

# P.skip() then P.pos(), one step
def P.skip_pos.go(st: St) -> R<U32>:
  match st:
    case St{c, e}:
      P.pos.go(St{cur.skip(c), e})

def P.skip_pos() -> P(U32):
  st => P.skip_pos.go(st)

# parse_at(p, s): the units of s are next
def P.at.go(+s: List<&2, U32>, st: St) -> R<Bool>:
  match st:
    case St{Cur{+rest, pos, col, nl, prev}, e}:
      ROk{T.prefix(rest, s), St{Cur{rest, pos, col, nl, prev}, e}}

def P.at(s: List<&2, U32>) -> P(Bool):
  st => P.at.go(s, st)

def take.if(z: Bool, n: Nat) -> P(Bool):
  match z:
    case True{}:
      do P<Bool>:
        P.mod_cur(cur.adv(n))
        return True{}
    case False{}:
      P.pure(Bool, False{})

# parse_take(p, s)
def take.at(z: Bool, n: Nat, st: St) -> R<Bool>:
  match z st:
    case True{} St{c, e}:
      ROk{True{}, St{cur.adv(n, c), e}}
    case False{} st:
      ROk{False{}, st}

def P.take.go(+s: List<&2, U32>, st: St) -> R<Bool>:
  match st:
    case St{Cur{+rest, pos, col, nl, prev}, e}:
      take.at(T.prefix(rest, s), T.len(s), St{Cur{rest, pos, col, nl, prev}, e})

def P.take(+s: List<&2, U32>) -> P(Bool):
  st => P.take.go(s, st)

def eat.if(z: Bool, s: String) -> P(Unit):
  match z:
    case True{}:
      P.pure(Unit, Unit{})
    case False{}:
      P.fail(Unit, quote(s))

# The lexer's steps
# -----------------
#
# parse_eat, parse_at_word, parse_word and parse_name as steps on the state
# given, as the readers above are: no bind and no closure applied, so each
# is fork-free (comp.ts's forky set: DESIGN.md, "The lanes"); P.eat,
# P.at_word, P.word and P.name hand a step to the parser's do-blocks as
# one closure. Their do-block forms, *.old below, are the reference
# LAWS.bend's lex.* laws hold each step to; nothing else calls them.

# parse_eat(p, s): skip, then the units of s taken, else parse_fail(p,
# 's') where they were not
def eat.end(z: Bool, n: Nat, s: String, c: Cur, e: Env) -> R<Unit>:
  match z:
    case True{}:
      ROk{Unit{}, St{cur.adv(n, c), e}}
    case False{}:
      fail.here(Unit, quote(s), St{c, e})

def eat.st(+u: List<&2, U32>, s: String, c: Cur, e: Env) -> R<Unit>:
  match c:
    case Cur{+rest, pos, col, nl, prev}:
      eat.end(T.prefix(rest, u), T.len(u), s, Cur{rest, pos, col, nl, prev}, e)

def P.eat.go(+s: String, st: St) -> R<Unit>:
  match st:
    case St{c, e}:
      eat.st(T.units(s), s, cur.skip(c), e)

def P.eat(+s: String) -> P(Unit):
  st => P.eat.go(s, st)

# whether the units u are next with no name unit after them
def word.is(+rest: List<&2, U32>, +u: List<&2, U32>) -> Bool:
  Bool.and(T.prefix(rest, u), Bool.not(T.is_name(T.at(rest, U32.from_nat(T.len(u))))))

# parse_at_word(p, w): skip, then w with no name unit after it
def at_word.st(+u: List<&2, U32>, c: Cur, e: Env) -> R<Bool>:
  match c:
    case Cur{+rest, pos, col, nl, prev}:
      ROk{word.is(rest, u), St{Cur{rest, pos, col, nl, prev}, e}}

def P.at_word.go(+w: String, st: St) -> R<Bool>:
  match st:
    case St{c, e}:
      at_word.st(T.units(w), cur.skip(c), e)

def P.at_word(+w: String) -> P(Bool):
  st => P.at_word.go(w, st)

# parse_word(p, w): parse_at_word, then w taken when it holds
def word.st(+u: List<&2, U32>, c: Cur, e: Env) -> R<Bool>:
  match c:
    case Cur{+rest, pos, col, nl, prev}:
      take.at(word.is(rest, u), T.len(u), St{Cur{rest, pos, col, nl, prev}, e})

def P.word.go(+w: String, st: St) -> R<Bool>:
  match st:
    case St{c, e}:
      word.st(T.units(w), cur.skip(c), e)

def P.word(+w: String) -> P(Bool):
  st => P.word.go(w, st)

# parse_eat(p, s), the do-block form (the reference of P.eat.go)
def P.eat.old(+s: String) -> P(Unit):
  do P<Unit>:
    P.skip()
    z : Bool <- P.take(T.units(s))
    eat.if(z, s)

# parse_at_word(p, w), the do-block form (the reference of P.at_word.go)
def P.at_word.old(+w: String) -> P(Bool):
  do P<Bool>:
    P.skip()
    +c : Cur <- P.cur()
    +u : List<&2, U32> = T.units(w)
    return Bool.and(T.prefix(cur.rest(c), u), Bool.not(T.is_name(cur.ahead(c, U32.from_nat(T.len(u))))))

# parse_word(p, w), the do-block form (the reference of P.word.go)
def P.word.old(+w: String) -> P(Bool):
  do P<Bool>:
    z : Bool <- P.at_word.old(w)
    take.if(z, T.len(T.units(w)))

def KEYWORDS() -> List<&2, String>:
  ["def", "type", "law", "match", "case", "do", "return", "for", "exs", "where", "is", "import", "Type", "Data", "Kind", "Quant"]

# KEYWORDS's membership as a fold (the reference kw.class is held to)
def is_keyword.go(ks: List<&2, String>, +k: String) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{h, t}:
      Bool.or(C.nm.eq(h, k), is_keyword.go(t, k))

# A name's keyword class: 0-7 the keywords that head a form or a refusal
# (Type Data Quant Kind do match case return), 8 another keyword (def type
# law for exs where is import), 9 none. By the name's first unit, so it is
# held against the one or two keywords it could be, not all sixteen: Bend's
# arguments are evaluated before the call (Bool.or and Bool.pick are
# functions), so is_keyword.go builds the list and runs every String.eq.
def kw.is(z: Bool, n: Nat) -> Nat:
  match z:
    case True{}:
      n
    case False{}:
      9n

def kw.d(z: Bool, +k: String) -> Nat:
  match z:
    case True{}:
      4n
    case False{}:
      kw.is(String.eq(k, "def"), 8n)

def kw.i(z: Bool, +k: String) -> Nat:
  match z:
    case True{}:
      8n
    case False{}:
      kw.is(String.eq(k, "import"), 8n)

def kw.class.at(+c: U32, +k: String) -> Nat:
  match c:
    case 84:
      kw.is(String.eq(k, "Type"), 0n)
    case 68:
      kw.is(String.eq(k, "Data"), 1n)
    case 81:
      kw.is(String.eq(k, "Quant"), 2n)
    case 75:
      kw.is(String.eq(k, "Kind"), 3n)
    case 100:
      kw.d(String.eq(k, "do"), k)
    case 109:
      kw.is(String.eq(k, "match"), 5n)
    case 99:
      kw.is(String.eq(k, "case"), 6n)
    case 114:
      kw.is(String.eq(k, "return"), 7n)
    case 116:
      kw.is(String.eq(k, "type"), 8n)
    case 108:
      kw.is(String.eq(k, "law"), 8n)
    case 102:
      kw.is(String.eq(k, "for"), 8n)
    case 101:
      kw.is(String.eq(k, "exs"), 8n)
    case 119:
      kw.is(String.eq(k, "where"), 8n)
    case 105:
      kw.i(String.eq(k, "is"), k)
    case _:
      9n

def kw.class(+k: String) -> Nat:
  match k:
    case SCon{Chr{+c}, t}:
      kw.class.at(c, k)
    case _:
      9n

def is_keyword(k: String) -> Bool:
  Bool.not(Nat.is_eq(kw.class(k), 9n))

# a dot not followed by a letter or _ (the lexeme's /\.(?![A-Za-z_])/)
def bad_dot.next(t: List<&2, U32>) -> Bool:
  match t:
    case Nil{}:
      True{}
    case Con{+h, r}:
      Bool.not(T.is_head(h))

def bad_dot(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{46, +t}:
      Bool.or(bad_dot.next(t), bad_dot(t))
    case Con{h, t}:
      bad_dot(t)

def lexeme.check(z: Bool, +k: String, beg: U32) -> P(String):
  match z:
    case True{}:
      P.fail.from(String, "a name (words joined by dots, got " ++ quote(k) ++ ")", beg)
    case False{}:
      P.pure(String, k)

def lexeme.fin(+xs: List<&2, U32>, +beg: U32) -> P(String):
  lexeme.check(bad_dot(xs), T.str(xs), beg)

def lexeme.go(z: Bool, +c: Cur) -> P(String):
  match z:
    case False{}:
      P.fail(String, "a name")
    case True{}:
      +n = name.run(cur.rest(c))
      do P<String>:
        P.mod_cur(cur.adv(n))
        lexeme.fin(T.take(cur.rest(c), n), cur.pos(c))

# lexeme.fin on the state given (no closure applied, so the parser's hot
# reads stay fork-free: DESIGN.md, R3)
def lexeme.check.at(z: Bool, +k: String, beg: U32, st: St) -> R<String>:
  match z:
    case True{}:
      fail.from(String, "a name (words joined by dots, got " ++ quote(k) ++ ")", beg, st)
    case False{}:
      ROk{k, st}

def lexeme.fin.at(+xs: List<&2, U32>, +beg: U32, st: St) -> R<String>:
  lexeme.check.at(bad_dot(xs), T.str(xs), beg, st)

# parse_lexeme (the state passed by hand: lexeme.go's reads of the cursor
# after the skip, its advance, then lexeme.fin's check in that state)
def lexeme.at(z: Bool, +rest: List<&2, U32>, +pos: U32, c: Cur, e: Env) -> R<String>:
  match z:
    case False{}:
      fail.here(String, "a name", St{c, e})
    case True{}:
      +n = name.run(rest)
      lexeme.fin.at(T.take(rest, n), pos, St{cur.adv(n, c), e})

def lexeme.st(c: Cur, e: Env) -> R<String>:
  match c:
    case Cur{+rest, +pos, col, nl, prev}:
      lexeme.at(T.is_head(cur.peek.go(rest)), rest, pos, Cur{rest, pos, col, nl, prev}, e)

def P.lexeme.go(st: St) -> R<String>:
  match st:
    case St{c, e}:
      lexeme.st(cur.skip(c), e)

def P.lexeme() -> P(String):
  st => P.lexeme.go(st)

def name.check(z: Bool, +k: String) -> P(String):
  match z:
    case True{}:
      do P<String>:
        +pos : U32 <- P.pos()
        P.fail.from(String, "a name (got the keyword " ++ quote(k) ++ ")", (pos - U32.from_nat(String.length(k)) : U32))
    case False{}:
      P.pure(String, k)

# parse_name, the do-block form (the reference of P.name.go)
def P.name.old() -> P(String):
  do P<String>:
    +k : String <- P.lexeme()
    name.check(is_keyword(k), k)

# parse_name: a lexeme, refused when it is a keyword, the failure from
# where the keyword began to pos (name.check's, as a step)
def name.kw(+k: String, st: St) -> R<String>:
  match st:
    case St{Cur{rest, +pos, col, nl, prev}, e}:
      fail.from(String, "a name (got the keyword " ++ quote(k) ++ ")", (pos - U32.from_nat(String.length(k)) : U32), St{Cur{rest, pos, col, nl, prev}, e})

def name.at(z: Bool, +k: String, st: St) -> R<String>:
  match z:
    case True{}:
      name.kw(k, st)
    case False{}:
      ROk{k, st}

def name.of(r: R<String>) -> R<String>:
  match r:
    case ROk{+k, st}:
      name.at(is_keyword(k), k, st)
    case RErr{e}:
      RErr{e}

def P.name.go(st: St) -> R<String>:
  name.of(P.lexeme.go(st))

def P.name() -> P(String):
  st => P.name.go(st)

# \u{X} after a backslash: /^u\{([0-9a-f]+)\}/i over the next 11 units
def hex.digit(+c: U32) -> U32:
  Bool.pick(U32, T.is_digit(c), (c - 48 : U32),
    Bool.pick(U32, Bool.and(U32.is_le(97, c), U32.is_le(c, 102)), (c - 87 : U32),
      Bool.pick(U32, Bool.and(U32.is_le(65, c), U32.is_le(c, 70)), (c - 55 : U32), 16)))

def hex.run.go(xs: List<&2, U32>, n: Nat, on: Bool) -> Nat:
  match xs on:
    case _ False{}:
      n
    case Nil{} True{}:
      n
    case Con{+h, t} True{}:
      +d = U32.is_lt(hex.digit(h), 16)
      hex.run.go(t, Nat.add(n, Bool.pick(Nat, d, 1n, 0n)), d)

def hex.val(xs: List<&2, U32>, v: U32) -> U32:
  match xs:
    case Nil{}:
      v
    case Con{+h, t}:
      hex.val(t, ((v << 4n) .|. hex.digit(h) : U32))

def hex.close(xs: List<&2, U32>) -> Bool:
  match xs:
    case Con{125, t}:
      True{}
    case _:
      False{}

# after the backslash, the window w (11 units): the code and the units the
# escape takes past the backslash, or 0n when it is no \u{..}
def hex.esc.got(+ds: List<&2, U32>, +n: Nat) -> U32 & Nat:
  (hex.val(T.take(ds, n), 0), Nat.add(n, 3n))

def hex.esc.body(+ds: List<&2, U32>) -> U32 & Nat:
  +n = hex.run.go(ds, 0n, True{})
  Bool.pick(U32 & Nat, Bool.and(Bool.not(Nat.is_eq(n, 0n)), hex.close(T.drop(ds, n))), hex.esc.got(ds, n), (0, 0n))

def hex.esc(w: List<&2, U32>) -> U32 & Nat:
  match w:
    case Con{117, Con{123, ds}}:
      hex.esc.body(ds)
    case Con{85, Con{123, ds}}:
      hex.esc.body(ds)
    case _:
      (0, 0n)
