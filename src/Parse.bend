import Base
import ./Text.bend as T
import ./Core.bend as C
import ./Lex.bend as L
import ./Res.bend as R
import ./Num.bend as N
import ./Flat.bend as F
import ./High.bend as H
import ./PHelp.bend as X
import ./Show.bend as S

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Parse: bend.ts's parser, from parse_term to parse_book, as two recursive
# defs on the fuel's predecessor: bend.ts's mutually recursive functions
# are their jobs (X.PJ). ps.go runs the hot ones, as frames that read the
# step before them off the value, applying no closure, so that it stays
# fork-free once the checker forks (DESIGN.md, R3); the others, the cold
# ones, it hands back unrun (X.PvCold), and ps.run runs them, each a
# do-block in the parser's monad, then the frames that wait on them. A
# choice on a computed value hands its branches, unrun, to X.ps.if; a
# loop is a job that asks for itself again.

def ps.pure(v: X.PV) -> L.P(X.PV):
  L.P.pure(X.PV, v)

def ps.fail(e: String) -> L.P(X.PV):
  L.P.fail(X.PV, e)

def ps.fail.from(e: String, beg: U32) -> L.P(X.PV):
  L.P.fail.from(X.PV, e, beg)

def ps.err(e: String, s: C.Sp) -> L.P(X.PV):
  L.P.err(X.PV, e, None{}, s)

# the closing unit's text, for parse_eat
def close.text(c: U32) -> String:
  T.str([c])

def quas.of(c: U32) -> Maybe<&2, C.Q>:
  match c:
    case 48:
      Some{C.QN{}}
    case 49:
      Some{C.QL{}}
    case 50:
      Some{C.QM{}}
    case _:
      None{}

def amp.qua(q: Maybe<&2, C.Q>, all: L.P(X.PV)) -> L.P(X.PV):
  match q:
    case Some{q}:
      do L.P<X.PV>:
        L.P.bump()
        L.P.bump()
        return X.PvT{C.TQua{q, C.NoSp{}}}
    case None{}:
      all

def chr.lit.end(z: Bool, n: U32, beg: U32) -> L.P(X.PV):
  match z:
    case False{}:
      L.P.fail(X.PV, "a closing '")
    case True{}:
      do L.P<X.PV>:
        +spn : C.Sp <- R.P.span(beg)
        return X.PvT{C.TCtr{"Chr", [C.TU32{n, spn}], spn}}

def chr.lit(+beg: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    L.P.bump()
    n : U32 <- X.P.char()
    z : Bool <- L.P.take([39])
    chr.lit.end(z, n, beg)

def str.lit(+beg: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    L.P.bump()
    +c : L.Cur <- L.P.cur()
    cs : List<&2, U32> <- X.str.go(4294967295n, Nil{})
    spn : C.Sp <- R.P.span(beg)
    return X.PvT{X.lit.of(cs, spn)}

# chr.lit and str.lit as steps on the state (no bind, no closure applied:
# ps.go's own, DESIGN.md R3), step for step; str.lit.q.go's q is the
# string loop's fuel (ParseOld's str.lit.q), 4294967295n in the parser
def chr.lit.sp(n: U32, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{+spn, st}:
      L.ROk{X.PvT{C.TCtr{"Chr", [C.TU32{n, spn}], spn}}, st}
    case L.RErr{e}:
      L.RErr{e}

# `z : Bool <- L.P.take([39])`, chr.lit.end(z, n, beg)
def chr.lit.z(+beg: U32, n: U32, r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{False{}, st}:
      L.fail.here(X.PV, "a closing '", st)
    case L.ROk{True{}, st}:
      chr.lit.sp(n, R.P.span.go(beg, st))
    case L.RErr{e}:
      L.RErr{e}

def chr.lit.n(+beg: U32, r: L.R<U32>) -> L.R<X.PV>:
  match r:
    case L.ROk{n, st}:
      chr.lit.z(beg, n, L.P.take.go([39], st))
    case L.RErr{e}:
      L.RErr{e}

# `L.P.bump()`, `n : U32 <- X.P.char()`, then the rest
def chr.lit.go(+beg: U32, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, e}:
      chr.lit.n(beg, X.P.char.go(L.St{L.cur.bump(c), e}))

# `spn : C.Sp <- R.P.span(beg)`, the literal
def str.lit.sp(cs: List<&2, U32>, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{spn, st}:
      L.ROk{X.PvT{X.lit.of(cs, spn)}, st}
    case L.RErr{e}:
      L.RErr{e}

def str.lit.cs(+beg: U32, r: L.R<List<&2, U32>>) -> L.R<X.PV>:
  match r:
    case L.ROk{cs, st}:
      str.lit.sp(cs, R.P.span.go(beg, st))
    case L.RErr{e}:
      L.RErr{e}

# `L.P.bump()`, `cs : List<&2, U32> <- X.str.go(q, Nil{})`, the rest
def str.lit.q.go(q: Nat, +beg: U32, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, e}:
      str.lit.cs(beg, X.str.st(q, Nil{}, L.St{L.cur.bump(c), e}))

def str.lit.go(+beg: U32, st: L.St) -> L.R<X.PV>:
  str.lit.q.go(4294967295n, beg, st)

def hole.todo(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      R.P.add_hol()
    case False{}:
      L.P.pure(Unit, Unit{})

def hole.lit() -> L.P(X.PV):
  do L.P<X.PV>:
    L.P.bump()
    +k : String <- L.P.name()
    hole.todo(String.eq(k, "TODO"))
    return X.PvT{C.THol{k, C.NoSp{}}}

# NUMBER at pos: U32, F32, or Nat (and its n+T)
def num.u32.chk(name: Bool, over: Bool, v: U32, ds: List<&2, U32>, beg: U32) -> L.P(X.PV):
  match name over:
    case True{} _:
      L.P.fail(X.PV, "a numeric literal (NUMBER is U32, NUMBER n is Nat)")
    case False{} True{}:
      L.P.fail.from(X.PV, "a u32 literal up to 4294967295 (got " ++ T.str(ds) ++ ")", beg)
    case False{} False{}:
      L.P.pure(X.PV, X.PvT{C.TU32{v, C.NoSp{}}})

def num.u32.vo(name: Bool, vo: U32 & Bool, ds: List<&2, U32>, beg: U32) -> L.P(X.PV):
  (v, over) = vo
  num.u32.chk(name, over, v, ds, beg)

def num.u32(+nm: X.Nm, +beg: U32) -> L.P(X.PV):
  match nm:
    case X.Nm{+ds, kind, fs, neg, xs, len}:
      do L.P<X.PV>:
        c : U32 <- L.P.peek()
        num.u32.vo(T.is_name(c), X.dig.val(ds, 0, False{}), ds, beg)

def num.f32.fail(+beg: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    pos : U32 <- L.P.pos()
    e : L.Env <- L.P.env()
    L.P.fail.from(X.PV, "a float literal with a finite f32 value (got " ++ T.str(T.slice(L.env.txt(e), beg, pos)) ++ ")", beg)

def num.f32(+nm: X.Nm, +beg: U32) -> L.P(X.PV):
  match nm:
    case X.Nm{+ds, kind, +fs, neg, +xs, len}:
      +bits = N.f32.of_dec(ds, fs, neg, xs)
      Bool.pick(L.P(X.PV), U32.is_eq(bits, 2139095040),
        num.f32.fail(beg),
        L.P.pure(X.PV, X.PvT{C.TF32{bits, C.NoSp{}}}))

def num.nat.after(z: Bool, +n: U32) -> L.P(X.PV):
  match z:
    case True{}:
      L.P.fail(X.PV, "a nat literal (NUMBER n)")
    case False{}:
      L.P.pure(X.PV, X.PvT{C.TNat{n, C.NoSp{}}})

def num.nat.add(out: C.Tm, n: U32, +spn: C.Sp) -> L.P(X.PV):
  do L.P<X.PV>:
    k : String <- R.P.own_t("Nat.add")
    return X.PvT{C.TApp{C.TApp{C.TRef{k, spn, False{}}, C.TNat{n, spn}, spn}, out, spn}}

def num.nat.plus(+out: C.Tm, +n: U32, +spn: C.Sp) -> L.P(X.PV):
  Bool.pick(L.P(X.PV), Bool.and(X.tm.is_lit_nat(out), U32.is_le(X.tm.nat_v(out), (4294967295 - n : U32))),
    L.P.pure(X.PV, X.PvT{C.TNat{(n + X.tm.nat_v(out) : U32), spn}}),
    Bool.pick(L.P(X.PV), U32.is_gt(n, 256), num.nat.add(out, n, spn),
      L.P.pure(X.PV, X.PvT{X.succs(U32.to_nat(n), spn, out)})))

# the scope's depth now, to close down to after a binder's body
def ps.close(n: U32, v: X.PV) -> L.P(X.PV):
  do L.P<X.PV>:
    R.P.close(n)
    return v

# Rows of a match: the count check
def rows.succ.note(m: Maybe<&2, U32>) -> String:
  match m:
    case Some{v}:
      "; a successor takes no spaces: " ++ U32.show(v) ++ "n+p"
    case None{}:
      ""

def rows.count.fail(+txt: List<&2, U32>, qs: List<&2, C.Tm>, +n: U32, +qbeg: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    pos : U32 <- L.P.pos()
    L.P.fail.at(X.PV, U32.show(n) ++ " patterns (one per scrutinee" ++ rows.succ.note(X.succ.lit(txt, qs)) ++ ")", qbeg, (pos - 1 : U32))

# the while condition of parse_body's rows: ccol > col, then a case at a
# column of at least ccol (parse_at_word skips first)
def rows.cond.if(z: Bool, +ccol: U32) -> L.P(Bool):
  match z:
    case False{}:
      L.P.pure(Bool, False{})
    case True{}:
      do L.P<Bool>:
        w : Bool <- L.P.at_word("case")
        c : U32 <- L.P.col()
        return Bool.and(w, U32.is_ge(c, ccol))

def rows.cond(+col: U32, +ccol: U32) -> L.P(Bool):
  rows.cond.if(U32.is_gt(ccol, col), ccol)

# the extra binders of a parallel let: !nl, a name or a +, and no keyword
def local.more(+q: C.Q) -> L.P(Bool):
  do L.P<Bool>:
    +c : L.Cur <- L.P.cur()
    +xs : List<&2, U32> = L.cur.rest(c)
    return Bool.and(Bool.and(Bool.not(L.cur.nl(c)), Bool.or(T.is_head(L.cur.peek(c)), Bool.and(C.q.is_lone(q), T.prefix(xs, [43])))), Bool.not(X.at.keyword(xs)))

def maybe.is(m: Maybe<&2, C.Tm>) -> Bool:
  Maybe.is_some(&2, C.Tm, m)

def tm.or_efq(m: Maybe<&2, C.Tm>) -> C.Tm:
  match m:
    case Some{t}:
      t
    case None{}:
      C.TEfq{C.NoSp{}}

def tms.first(ts: List<&2, C.Tm>) -> C.Tm:
  match ts:
    case Con{t, r}:
      t
    case Nil{}:
      C.TEfq{C.NoSp{}}

# the do-block's last statement: its value at M<ts..>'s type
def do.last.ty(z: Bool, k: String, m: String, ts: List<&2, C.Tm>, s: C.Sp) -> L.P(C.Tm):
  match z:
    case True{}:
      L.P.pure(C.Tm, C.TAdt{k, ts, Nil{}, s})
    case False{}:
      R.P.call(m, ts, s)

def do.last(+m: String, +ts: List<&2, C.Tm>, +t: C.Tm) -> L.P(X.PV):
  do L.P<X.PV>:
    R.P.do_end()
    +k : String <- R.P.reso_t(m)
    tld : C.Tld <- R.P.tld(k)
    +s : C.Sp = C.tm.s(t)
    T : C.Tm <- do.last.ty(R.tld.is_adt(tld), k, m, ts, s)
    return X.PvT{C.TAnn{t, T, s}}

# [...ts.slice(0, -1), A, ...ts.slice(-1), v, lam]
def do.bind.rev(rs: List<&2, C.Tm>, A: C.Tm, v: C.Tm, f: C.Tm) -> List<&2, C.Tm>:
  match rs:
    case Nil{}:
      [A, v, f]
    case Con{l, r}:
      List.append(&2, C.Tm, List.reverse(&2, C.Tm, r), [A, l, v, f])

def do.bind.args(ts: List<&2, C.Tm>, A: C.Tm, v: C.Tm, f: C.Tm) -> List<&2, C.Tm>:
  do.bind.rev(List.reverse(&2, C.Tm, ts), A, v, f)

# units up to a " or the end
def ffi.len(xs: List<&2, U32>, n: Nat) -> Nat:
  match xs:
    case Nil{}:
      n
    case Con{34, t}:
      n
    case Con{c, t}:
      ffi.len(t, 1n+n)

def def.ffi.ok(z: Bool, path: String, acc: List<&2, String>, k: List<&2, String> -> L.P(List<&2, String>)) -> L.P(List<&2, String>):
  match z:
    case False{}:
      L.P.fail(List<&2, String>, "a .c or .js path")
    case True{}:
      k(path <> acc)

# /\.(c|js)$/
def ffi.ext.rev(xs: List<&2, U32>) -> Bool:
  match xs:
    case Con{99, Con{46, t}}:
      True{}
    case Con{115, Con{106, Con{46, t}}}:
      True{}
    case _:
      False{}

def ffi.ext(+xs: List<&2, U32>) -> Bool:
  ffi.ext.rev(List.reverse(&2, U32, xs))

def def.ffi.if(z: Bool, acc: List<&2, String>, k: List<&2, String> -> L.P(List<&2, String>)) -> L.P(List<&2, String>):
  match z:
    case False{}:
      L.P.pure(List<&2, String>, List.reverse(&2, String, acc))
    case True{}:
      do L.P<List<&2, String>>:
        L.P.eat("\"")
        +c : L.Cur <- L.P.cur()
        +n : Nat = ffi.len(L.cur.rest(c), 0n)
        L.P.mod_cur(L.cur.adv(n))
        L.P.eat("\"")
        +eff : List<&2, U32> = T.take(L.cur.rest(c), n)
        e : L.Env <- L.P.env()
        def.ffi.ok(ffi.ext(eff), L.env.dir(e) ++ T.str(eff), acc, k)

def def.ffi.go(fuel: Nat, acc: List<&2, String>) -> L.P(List<&2, String>):
  match fuel:
    case 0n:
      L.P.pure(List<&2, String>, List.reverse(&2, String, acc))
    case 1n+f:
      do L.P<List<&2, String>>:
        z : Bool <- L.P.word("import")
        def.ffi.if(z, acc, def.ffi.go(f))

# the law a def fills: a body-less def, not Base's, not foreign
def tld.law(t: C.Tld) -> Bool:
  match t:
    case C.TlDef{n, x, False{}, False{}, False{}}:
      True{}
    case _:
      False{}

def tld.x(t: C.Tld) -> U32:
  match t:
    case C.TlDef{n, x, v, b, f}:
      x
    case _:
      0

def env.tld(k: String, t: C.Tld, e: L.Env) -> L.Env:
  match e:
    case L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, L.bk.set_tld(k, t, bk), ds}

def env.ctr(k: String, n: U32, e: L.Env) -> L.Env:
  match e:
    case L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, L.bk.set_ctr(k, n, bk), ds}

def P.set_tld(k: String, t: C.Tld) -> L.P(Unit):
  L.P.mod_env(env.tld(k, t))

def P.set_ctr(k: String, n: U32) -> L.P(Unit):
  L.P.mod_env(env.ctr(k, n))

def P.decl(d: C.Dcl) -> L.P(Unit):
  L.P.mod_env(L.env.push_d(d))

# a fill takes the law's T: the parser keeps none, so a fill's Dcl holds an
# Efq; the law's own Dcl holds the type
def env.reset(e: L.Env) -> L.Env:
  match e:
    case L.Env{txt, fid, ns, al, dir, frs, sc, dep, ann, bk, ds}:
      L.Env{txt, fid, ns, al, dir, 0, Nil{}, 0, Nil{}, bk, ds}

def P.reset() -> L.P(Unit):
  L.P.mod_env(env.reset)

# parse_term_ns(p, tm, h): an operator under (.. : T) takes T's head as its
# namespace; nested ops and Bool.and, Bool.or and String.append pass it on
type NJ is Data:
  NjT{tm: C.Tm, h: C.Tm}
  NjM{m: Nk, tm: C.Tm, h: C.Tm}
  NjS{tm: C.Tm, h: C.Tm, k: Maybe<&2, String>}

# what parse_term_ns does with a spine: nothing, or each argument (and the
# head renamed, for an operator)
type Nk is Data:
  NkSkip{}
  NkGo{k: Maybe<&2, String>}

def ns.op.at(m: Maybe<&2, String>, +op: String, s: C.Sp) -> L.P(Nk):
  match m:
    case Some{k}:
      do L.P<Nk>:
        q : String <- R.P.reso_t(k ++ op)
        return NkGo{Some{q}}
    case None{}:
      L.P.err(Nk, "a type name after : (the operators' namespace)", None{}, s)

# the head of a type: a Var, a Ref or an ADT names the namespace
def ty.name(t: C.Tm) -> Maybe<&2, String>:
  match t:
    case C.TVar{k, i, s}:
      Some{k}
    case C.TVr{k, i, s, r}:
      Some{k}
    case C.TRef{k, s, b}:
      Some{k}
    case C.TAdt{k, x, r, s}:
      Some{k}
    case _:
      None{}

def ns.op(+h: C.Tm, +op: String) -> L.P(Nk):
  ns.op.at(ty.name(h), op, C.tm.s(h))

def ns.pass(+k: String) -> L.P(Nk):
  do L.P<Nk>:
    a : String <- R.P.own_t("Bool.and")
    o : String <- R.P.own_t("Bool.or")
    s : String <- R.P.own_t("String.append")
    return Bool.pick(Nk, Bool.or(Bool.or(C.nm.eq(a, k), C.nm.eq(o, k)), C.nm.eq(s, k)), NkGo{None{}}, NkSkip{})

def ns.mode.ref(z: Bool, +k: String, h: C.Tm) -> L.P(Nk):
  match z:
    case True{}:
      ns.op(h, k)
    case False{}:
      ns.pass(k)

def ns.mode(f: C.Tm, h: C.Tm) -> L.P(Nk):
  match f:
    case C.TRef{+k, s, b}:
      ns.mode.ref(H.is_op(k), k, h)
    case _:
      L.P.pure(Nk, NkSkip{})

def ns.go(+fuel: Nat, j: NJ) -> L.P(C.Tm):
  match fuel j:
    case 0n _:
      L.P.throw(C.Tm, C.ErRaw{"bendbis: parse_term_ns ran out of fuel"})
    case 1n+p NjT{tm, +h}:
      match tm:
        case C.TLet{bs, f, s}:
          do L.P<C.Tm>:
            g : C.Tm <- ns.go(p, NjT{f, h})
            return C.TLet{bs, g, s}
        case +tm:
          do L.P<C.Tm>:
            m : Nk <- ns.mode(C.tm.head(tm), h)
            ns.go(p, NjM{m, tm, h})
    case 1n+p NjM{m, tm, h}:
      match m:
        case NkSkip{}:
          L.P.pure(C.Tm, tm)
        case NkGo{k}:
          ns.go(p, NjS{tm, h, k})
    case 1n+p NjS{tm, +h, +k}:
      match tm:
        case C.TApp{f, x, s}:
          do L.P<C.Tm>:
            g : C.Tm <- ns.go(p, NjS{f, h, k})
            y : C.Tm <- ns.go(p, NjT{x, h})
            return C.TApp{g, y, s}
        case C.TRef{r, s, b}:
          L.P.pure(C.Tm, C.TRef{Maybe.default(&2, String, k, r), s, b})
        case tm:
          L.P.pure(C.Tm, tm)

def ns.of(tm: C.Tm, h: C.Tm) -> L.P(C.Tm):
  ns.go(4294967295n, NjT{tm, h})

# R.P.span(beg), then R.P.var(k, s), its term the answer (the state passed
# by hand, no bind)
def name.var.t(r: L.R<C.Tm>) -> L.R<X.PV>:
  match r:
    case L.ROk{t, st}:
      L.ROk{X.PvT{t}, st}
    case L.RErr{e}:
      L.RErr{e}

def name.var.sp(+k: String, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{s, st}:
      name.var.t(R.P.var.go(k, s, st))
    case L.RErr{e}:
      L.RErr{e}

def name.var(+k: String, beg: U32) -> L.P(X.PV):
  st => name.var.sp(k, R.P.span.go(beg, st))

def num.len(nm: X.Nm) -> Nat:
  match nm:
    case X.Nm{ds, kind, fs, neg, xs, len}:
      len

def num.kind(nm: X.Nm) -> Nat:
  match nm:
    case X.Nm{ds, kind, fs, neg, xs, len}:
      kind

def num.val(nm: X.Nm) -> U32:
  match nm:
    case X.Nm{ds, kind, fs, neg, xs, len}:
      Pair.fst(U32, Bool, X.dig.val(ds, 0, False{}))

def num.over(nm: X.Nm) -> Bool:
  match nm:
    case X.Nm{ds, kind, fs, neg, xs, len}:
      Pair.snd(U32, Bool, X.dig.val(ds, 0, False{}))

def num.ds(nm: X.Nm) -> List<&2, U32>:
  match nm:
    case X.Nm{ds, kind, fs, neg, xs, len}:
      ds

def num.nat.plus.if(z: Bool, plus: L.P(X.PV), +n: U32) -> L.P(X.PV):
  match z:
    case True{}:
      plus
    case False{}:
      do L.P<X.PV>:
        c : U32 <- L.P.peek()
        num.nat.after(T.is_name(c), n)

def num.nat.ok(over: Bool, +nm: X.Nm, plus: L.P(X.PV)) -> L.P(X.PV):
  match over:
    case True{}:
      L.P.fail(X.PV, "a nat literal up to 4294967295n (got " ++ T.str(num.ds(nm)) ++ "n)")
    case False{}:
      do L.P<X.PV>:
        z : Bool <- L.P.take([43])
        num.nat.plus.if(z, plus, num.val(nm))

def num.nat(+nm: X.Nm, plus: L.P(X.PV)) -> L.P(X.PV):
  num.nat.ok(num.over(nm), nm, plus)

def num.go(k: Nat, +nm: X.Nm, +beg: U32, plus: L.P(X.PV)) -> L.P(X.PV):
  match k:
    case 0n:
      num.u32(nm, beg)
    case 1n:
      num.nat(nm, plus)
    case _:
      num.f32(nm, beg)

def all.quant(exi: Bool) -> L.P(C.Q):
  match exi:
    case True{}:
      L.P.pure(C.Q, C.QL{})
    case False{}:
      R.P.quant()

def all.fin(exi: Bool, q: C.Q, k: String, i: U32, A: C.Tm, B: C.Tm, beg: U32) -> L.P(X.PV):
  match exi:
    case True{}:
      do L.P<X.PV>:
        +s : C.Sp <- R.P.span(beg)
        ex : String <- R.P.own_t("Exists")
        return X.PvT{C.TApp{C.TApp{C.TRef{ex, s, False{}}, A, s}, C.TLam{k, i, B, s, C.QL{}}, s}}
    case False{}:
      X.ps.ret(C.TAll{q, k, i, A, B, C.NoSp{}})

# the name +D's term resolves to ("" for any other term)
def plus.key(t: C.Tm) -> L.P(String):
  match t:
    case C.TAdt{k, x, r, s}:
      L.P.pure(String, k)
    case C.TVar{k, i, s}:
      R.P.reso_t(k)
    case C.TVr{k, i, s, r}:
      R.P.reso_t(k)
    case C.TRef{k, s, b}:
      R.P.reso_t(k)
    case _:
      L.P.pure(String, "")

def plus.adt(t: C.Tm) -> Bool:
  match t:
    case C.TAdt{k, x, r, s}:
      True{}
    case _:
      False{}

def plus.xs(t: C.Tm, n: U32, +s: C.Sp) -> List<&2, C.Tm>:
  match t:
    case C.TAdt{k, x, r, u}:
      x
    case _:
      List.replicate(C.Tm, U32.to_nat(n), C.TQua{C.QL{}, s})

def plus.many(xs: List<&2, C.Tm>, +g: U32, +s: C.Sp, +i: U32) -> List<&2, C.Tm>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      Bool.pick(C.Tm, U32.is_lt(i, g), C.TQua{C.QM{}, s}, x) <> plus.many(t, g, s, (i + 1 : U32))

def plus.fail(+prev: U32, +beg: U32) -> L.P(X.PV):
  L.P.fail.at(X.PV, "a quantified datatype after + (" ++ Bool.pick(String, X.glued(prev), X.OP_SPACES(), "+D<..> sets D's leading quantities to &2") ++ ")", beg, (beg + 1 : U32))

def plus.var(m: Maybe<&2, String>, s: C.Sp, +prev: U32, +beg: U32) -> L.P(X.PV):
  match m:
    case Some{k}:
      X.ps.ret(C.TVar{k, C.MINUS(), s})
    case None{}:
      plus.fail(prev, beg)

def plus.fin(+t: C.Tm, +s: C.Sp, +beg: U32, +prev: U32, +k: String, tld: C.Tld) -> L.P(X.PV):
  match tld:
    case C.TlAdt{+n, +g}:
      Bool.pick(L.P(X.PV), Bool.or(U32.is_eq(g, 0), Bool.and(U32.is_lt(g, n), Bool.not(plus.adt(t)))),
        plus.fail(prev, beg),
        X.ps.ret(C.TAdt{k, plus.many(plus.xs(t, n, s), g, s, 0), Nil{}, s}))
    case _:
      plus.var(X.tm.var.k(t), s, prev, beg)

def mat.end(beg: U32, arms: List<&2, X.Am>, tail: C.Tm) -> L.P(X.PV):
  do L.P<X.PV>:
    +s : C.Sp <- R.P.span(beg)
    return X.PvT{X.mat.build(List.reverse(&2, X.Am, arms), s, C.tm.or_sp(tail, s))}

def mat.colon(z: Bool) -> L.P(Bool):
  match z:
    case True{}:
      L.P.take([58])
    case False{}:
      L.P.pure(Bool, False{})

def rwt.name(m: Maybe<&2, String>) -> L.P(String):
  match m:
    case Some{k}:
      L.P.pure(String, k)
    case None{}:
      L.P.fail(String, "a name before @ (a rewrite binder is one name: %e@E : P)")

def brace.eq(ne: Bool) -> L.P(Bool):
  match ne:
    case True{}:
      L.P.pure(Bool, True{})
    case False{}:
      L.P.take([61, 61])

def brace.b(z: Bool, t: L.P(X.PV)) -> L.P(Maybe<&2, C.Tm>):
  match z:
    case True{}:
      do L.P<Maybe<&2, C.Tm>>:
        v : X.PV <- t
        return Some{X.pv.t(v)}
    case False{}:
      L.P.pure(Maybe<&2, C.Tm>, None{})

def brace.fin(b: Maybe<&2, C.Tm>, ne: Bool, a: C.Tm, T: C.Tm, ns: C.Sp, beg: U32) -> L.P(X.PV):
  match b ne:
    case None{} _:
      X.ps.ret(C.TAnn{a, T, C.NoSp{}})
    case Some{x} False{}:
      X.ps.ret(C.TEql{a, x, T, C.NoSp{}})
    case Some{x} True{}:
      do L.P<X.PV>:
        +s : C.Sp <- R.P.span(beg)
        i : U32 <- R.P.open("_")
        e : String <- R.P.own_t("Empty")
        return X.PvT{C.TAll{C.QL{}, "_", i, C.TEql{a, x, T, s}, C.TRef{e, ns, False{}}, s}}

def body.is_term(b: C.Body) -> Bool:
  match b:
    case C.BTm{t}:
      True{}
    case _:
      False{}

def body.term(b: C.Body) -> C.Tm:
  match b:
    case C.BTm{t}:
      t
    case _:
      C.TEfq{C.NoSp{}}

def tup.comma(z: Bool) -> L.P(Bool):
  match z:
    case True{}:
      L.P.take([44])
    case False{}:
      L.P.pure(Bool, False{})

def tup.ann(an: Bool, out: C.Tm, t: L.P(X.PV)) -> L.P(C.Tm):
  match an:
    case True{}:
      do L.P<C.Tm>:
        T : X.PV <- t
        ns.of(out, C.tm.head(X.pv.t(T)))
    case False{}:
      L.P.pure(C.Tm, out)

def arr.caret(cnt: Bool) -> L.P(Unit):
  match cnt:
    case True{}:
      L.P.pure(Unit, Unit{})
    case False{}:
      L.P.eat("^")

def arr.depth(cnt: Bool, +n: C.Tm) -> L.P(C.Tm):
  match cnt:
    case False{}:
      L.P.pure(C.Tm, n)
    case True{}:
      +k = X.log2.pow(X.nat.of(n, 0))
      Bool.pick(L.P(C.Tm), U32.is_eq(k, C.NONE()),
        L.P.err(C.Tm, "a power of two count (^d takes a depth)", None{}, C.tm.s(n)),
        L.P.pure(C.Tm, C.TNat{k, C.tm.s(n)}))

def list.build(ys: List<&2, C.Tm>, +con: String, +s: C.Sp, nil: C.Tm) -> C.Tm:
  match ys:
    case Nil{}:
      nil
    case Con{y, t}:
      C.TCtr{con, [y, list.build(t, con, s, nil)], s}

def do.lt(lt: Bool, m: String) -> L.P(Unit):
  match lt:
    case True{}:
      L.P.pure(Unit, Unit{})
    case False{}:
      L.P.fail(Unit, "'<' (a do block is written do " ++ m ++ "<...>:)")

def do.typed(z: Bool) -> L.P(Bool):
  match z:
    case True{}:
      L.P.take([58])
    case False{}:
      L.P.pure(Bool, False{})

def do.step(typed: Bool, +col: U32) -> L.P(Bool):
  match typed:
    case True{}:
      L.P.pure(Bool, False{})
    case False{}:
      R.P.more(col)

def do.ty(typed: Bool, step: Bool, +t: C.Tm, term: L.P(X.PV)) -> L.P(X.PV):
  match typed step:
    case True{} _:
      term
    case False{} True{}:
      do L.P<X.PV>:
        u : C.Tm <- R.P.var("Unit", C.tm.s(t))
        return X.PvT{u}
    case False{} False{}:
      X.ps.ret(t)

def do.asg.eq(ee: Bool) -> L.P(Bool):
  match ee:
    case True{}:
      L.P.pure(Bool, False{})
    case False{}:
      L.P.take([61])

def do.asg(typed: Bool) -> L.P(Bool):
  match typed:
    case True{}:
      do L.P<Bool>:
        ee : Bool <- L.P.at([61, 61])
        do.asg.eq(ee)
    case False{}:
      L.P.pure(Bool, False{})

# typed and no = : eat <-; untyped and no step: whether a <- follows
def do.arrow(typed: Bool, asg: Bool, step: Bool) -> L.P(Bool):
  match typed asg step:
    case True{} False{} _:
      do L.P<Bool>:
        L.P.eat("<-")
        return True{}
    case False{} _ False{}:
      L.P.take([60, 45])
    case _ _ _:
      L.P.pure(Bool, True{})

def do.val(step: Bool, t: C.Tm, term: L.P(X.PV)) -> L.P(X.PV):
  match step:
    case True{}:
      X.ps.ret(t)
    case False{}:
      term

def do.binder(typed: Bool, t: C.Tm) -> C.Tm:
  match typed:
    case True{}:
      t
    case False{}:
      C.TVar{"_", 0, C.NoSp{}}

def do.fin.go(asg: Bool, m: String, ts: List<&2, C.Tm>, k: String, i: U32, q: C.Q, v: C.Tm, A: C.Tm, f: C.Tm, +s: C.Sp) -> L.P(X.PV):
  match asg:
    case True{}:
      X.ps.ret(C.TLet{[C.Bnd{k, i, q, C.TAnn{v, A, s}}], f, s})
    case False{}:
      do L.P<X.PV>:
        t : C.Tm <- R.P.call(m ++ ".bind", do.bind.args(ts, A, v, C.TLam{k, i, f, s, q}), s)
        return X.PvT{t}

def do.fin(asg: Bool, m: String, ts: List<&2, C.Tm>, x: C.Pat, v: C.Tm, A: C.Tm, f: C.Tm, +s: C.Sp) -> L.P(X.PV):
  match x:
    case C.PVar{k, i, q, u}:
      do.fin.go(asg, m, ts, k, i, q, v, A, f, s)
    case _:
      L.P.throw(X.PV, C.ErRaw{"bendbis: do binder"})

# a free name before ( is its Ref (out.v)
def call.unvar(t: C.Tm) -> C.Tm:
  match t:
    case C.TVr{k, i, s, r}:
      C.TRef{r, s, False{}}
    case t:
      t

def call.bang(t: C.Tm) -> L.P(C.Tm):
  match t:
    case C.TRef{k, s, b}:
      do L.P<C.Tm>:
        L.P.bump()
        return C.TRef{k, s, True{}}
    case _:
      L.P.fail(C.Tm, "a named def before ! (only f!(..) offloads)")

def call.key(t: C.Tm) -> String:
  match t:
    case C.TRef{k, s, b}:
      k
    case _:
      ""

def tpl.full(z: Bool, out: C.Tm, x: U32) -> L.P(Unit):
  match z:
    case True{}:
      L.P.fail(Unit, "a term (" ++ S.name.key(call.key(out)) ++ " takes " ++ U32.show(x) ++ " ~)")
    case False{}:
      L.P.pure(Unit, Unit{})

def idx.set(nl: Bool) -> L.P(Bool):
  match nl:
    case True{}:
      L.P.pure(Bool, False{})
    case False{}:
      L.P.take([60, 45])

def lam.of(x: C.Pat, f: C.Tm) -> C.Tm:
  match x:
    case C.PVar{k, i, q, s}:
      C.TLam{k, i, f, s, q}
    case _:
      f

def op.tyarg(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      L.P.fail(Unit, "'>' or ',' (a compound type argument takes parens: F<(A & B)>)")
    case False{}:
      L.P.pure(Unit, Unit{})

# k[0] === "." ? k : parse_own(p, k)
def op.fn(k: String) -> L.P(String):
  match k:
    case SCon{Chr{46}, t}:
      L.P.pure(String, SCon{Chr{46}, t})
    case k:
      R.P.own_t(k)

def op.build(o: Nat, out: C.Tm, b: C.Tm, +s: C.Sp, t: C.Sp) -> L.P(C.Tm):
  match o:
    case 1n:
      do L.P<C.Tm>:
        i : U32 <- R.P.open("_")
        return C.TAll{C.QL{}, "_", i, out, b, s}
    case 12n:
      L.P.pure(C.Tm, C.TMin{out, b, s})
    case 10n:
      do L.P<C.Tm>:
        k : String <- R.P.own_c("Con")
        return C.TCtr{k, [out, b], s}
    case +o:
      do L.P<C.Tm>:
        f : String <- op.fn(R.op.k(o))
        +rs : C.Sp = Bool.pick(C.Sp, Bool.or(Nat.is_eq(o, 2n), Nat.is_eq(o, 3n)), s, t)
        return C.TApp{C.TApp{C.TRef{f, rs, False{}}, out, s}, b, s}

def opty.name(m: Maybe<&2, String>) -> L.P(String):
  match m:
    case Some{k}:
      L.P.pure(String, k)
    case None{}:
      L.P.fail(String, "a family name before <..> (a comparison here needs parens)")

def local.write.more(z: Bool, +bcol: U32) -> L.P(Bool):
  match z:
    case True{}:
      R.P.more(bcol)
    case False{}:
      L.P.pure(Bool, False{})

def local.plus(+g: U32, z: Bool) -> L.P(Unit):
  Bool.pick(L.P(Unit), Bool.and(Bool.not(U32.is_eq(g, C.NONE())), z),
    L.P.fail.at(Unit, "'=' (" ++ X.OP_SPACES() ++ ")", g, (g + 1 : U32)), L.P.pure(Unit, Unit{}))

def local.typed(T: Maybe<&2, C.Tm>, +beg: U32, term: L.P(X.PV)) -> L.P(List<&2, C.Tm>):
  match T:
    case Some{A}:
      do L.P<List<&2, C.Tm>>:
        v : X.PV <- term
        s : C.Sp <- R.P.span(beg)
        return [C.TAnn{X.pv.t(v), A, s}]
    case None{}:
      L.P.pure(List<&2, C.Tm>, Nil{})

def pat.var(ok: Bool, t: C.Tm, k: String, s: C.Sp) -> L.P(X.PV):
  match ok:
    case True{}:
      do L.P<X.PV>:
        x : C.Pat <- X.P.bind(t)
        return X.PvP{x}
    case False{}:
      +n = S.name.key(k)
      L.P.err(X.PV, "a braced constructor pattern (" ++ n ++ " is a constructor: write " ++ n ++ "{}, or rename the binder)", None{}, s)

def pat.ctr.fail(+n: U32, +k: String, +s: C.Sp) -> L.P(X.PV):
  Bool.pick(L.P(X.PV), U32.is_eq(n, C.NONE()),
    L.P.err(X.PV, "a declared constructor (unknown: " ++ S.name.key(k) ++ ")", None{}, s),
    L.P.err(X.PV, "a " ++ S.name.key(k) ++ " pattern with " ++ U32.show(n) ++ Bool.pick(String, U32.is_eq(n, 1), " field", " fields"), None{}, s))

def pat.op(h: C.Tm) -> String:
  match h:
    case C.TRef{k, s, b}:
      k
    case _:
      ""

def pat.succ(+op: String, xs: List<&2, C.Tm>) -> Maybe<&2, U32>:
  match xs:
    case Con{C.TNat{v, s}, t}:
      Bool.pick(Maybe<&2, U32>, Bool.or(String.eq(op, ".add"), String.eq(op, "Nat.add")), Some{v}, None{})
    case _:
      None{}

def pat.other.go(m: Maybe<&2, U32>, isop: Bool, +t: C.Tm) -> L.P(X.PV):
  match m isop:
    case Some{v} _:
      L.P.err(X.PV, "a pattern (a successor takes no spaces: " ++ U32.show(v) ++ "n+p)", None{}, C.tm.s(t))
    case None{} True{}:
      L.P.err(X.PV, "a pattern (a binder or a constructor)", None{}, C.tm.s(t))
    case None{} False{}:
      do L.P<X.PV>:
        o : String <- X.P.show_low(t)
        L.P.err(X.PV, "a pattern (a binder or a constructor)", Some{o}, C.tm.s(t))

def pat.other(hx: C.Tm & List<&2, C.Tm>, +t: C.Tm) -> L.P(X.PV):
  (h, xs) = hx
  +op = pat.op(h)
  pat.other.go(pat.succ(op, xs), H.is_op(op), t)

def tele.tilde(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      L.P.fail(Unit, "a plain binder (only leading binders take ~)")
    case False{}:
      L.P.pure(Unit, Unit{})

def tele.ct(z: Bool) -> L.P(Bool):
  match z:
    case True{}:
      L.P.take([126])
    case False{}:
      L.P.pure(Bool, False{})

def tele.q(ct: Bool) -> L.P(C.Q):
  match ct:
    case True{}:
      L.P.pure(C.Q, C.QN{})
    case False{}:
      R.P.quant()

def tele.dup(z: Bool, +k: String) -> L.P(Unit):
  match z:
    case True{}:
      do L.P<Unit>:
        pos : U32 <- L.P.pos()
        L.P.fail.from(Unit, "a fresh field name (duplicate declaration: " ++ k ++ ")", (pos - U32.from_nat(String.length(k)) : U32))
    case False{}:
      L.P.pure(Unit, Unit{})

def tele.colon(bare: Bool) -> L.P(Unit):
  match bare:
    case True{}:
      L.P.pure(Unit, Unit{})
    case False{}:
      L.P.eat(":")

def tele.ty(bare: Bool, s: C.Sp, term: L.P(X.PV)) -> L.P(X.PV):
  match bare:
    case True{}:
      X.ps.ret(C.TQnt{s})
    case False{}:
      term

def def.key(isl: Bool, q: String, nm: String) -> L.P(String):
  match isl:
    case True{}:
      L.P.pure(String, q)
    case False{}:
      R.P.fresh(True{}, "a fresh name", nm)

def def.tilde(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      L.P.fail(Unit, "a name")
    case False{}:
      L.P.pure(Unit, Unit{})

def def.fill.chk(allq: Bool, short: Bool, lx: U32) -> L.P(Unit):
  match allq short:
    case False{} _:
      L.P.fail(Unit, "a name")
    case True{} True{}:
      L.P.fail(Unit, "a name for each ~ clause of the law (" ++ U32.show(lx) ++ ")")
    case True{} False{}:
      L.P.pure(Unit, Unit{})

def def.arrow(ar: Bool, nm: String) -> L.P(Unit):
  match ar:
    case True{}:
      L.P.pure(Unit, Unit{})
    case False{}:
      L.P.fail(Unit, "'->' (a def with no return type fills a law; no law named " ++ nm ++ " is in scope)")

def def.tpl(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      L.P.fail(Unit, "a body (a template is not foreign)")
    case False{}:
      L.P.pure(Unit, Unit{})

def type.params(lt: Bool, tele: L.P(X.PV)) -> L.P(X.PV):
  match lt:
    case True{}:
      tele
    case False{}:
      L.P.pure(X.PV, X.PvTe{Nil{}, 0})

def type.is(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      L.P.pure(Unit, Unit{})
    case False{}:
      L.P.fail(Unit, "'is'")

def type.stop.or(z: Bool, next: L.P(Bool)) -> L.P(Bool):
  match z:
    case True{}:
      L.P.pure(Bool, True{})
    case False{}:
      next

def type.stop(head: Bool) -> L.P(Bool):
  match head:
    case False{}:
      L.P.pure(Bool, True{})
    case True{}:
      do L.P<Bool>:
        d : Bool <- L.P.at_word("def")
        type.stop.or(d, st => (do L.P<Bool>:
          t : Bool <- L.P.at_word("type")
          type.stop.or(t, L.P.at_word("law")))(st))

def law.exs(f: Bool) -> L.P(Bool):
  match f:
    case True{}:
      L.P.pure(Bool, False{})
    case False{}:
      L.P.at_word("exs")

def law.exs.take(all: Bool) -> L.P(Unit):
  match all:
    case True{}:
      L.P.pure(Unit, Unit{})
    case False{}:
      do L.P<Unit>:
        w : Bool <- L.P.word("exs")
        return Unit{}

def law.tilde(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      L.P.fail(Unit, "a plain clause (only leading clauses take ~)")
    case False{}:
      L.P.pure(Unit, Unit{})

def law.ct(all: Bool) -> L.P(Bool):
  match all:
    case True{}:
      L.P.take([126])
    case False{}:
      L.P.pure(Bool, False{})

def law.q(ct: Bool, all: Bool) -> L.P(C.Q):
  match ct all:
    case True{} _:
      L.P.pure(C.Q, C.QN{})
    case False{} True{}:
      R.P.quant()
    case False{} False{}:
      L.P.pure(C.Q, C.QL{})

def law.where(wh: Bool, +c: String, +s: C.Sp, A: C.Tm, term: L.P(X.PV)) -> L.P(C.Tm):
  match wh:
    case True{}:
      do L.P<C.Tm>:
        +b : U32 <- L.P.pos()
        _ : Bool <- L.P.word("where")
        ws : C.Sp <- R.P.span(b)
        +n1 : U32 <- R.P.depth()
        i : U32 <- R.P.open(c)
        w : X.PV <- term
        R.P.close(n1)
        ex : String <- R.P.own_t("Exists")
        return C.TApp{C.TApp{C.TRef{ex, ws, False{}}, A, s}, C.TLam{c, i, X.pv.t(w), s, C.QL{}}, s}
    case False{}:
      L.P.pure(C.Tm, A)

def book.unsafe(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      L.P.pure(Unit, Unit{})
    case False{}:
      L.P.fail(Unit, "'unsafe' (the one decorator)")

def book.def(z: Bool) -> L.P(Unit):
  match z:
    case True{}:
      L.P.pure(Unit, Unit{})
    case False{}:
      L.P.fail(Unit, "'def' (@unsafe marks the def below it)")

# The hot jobs' steps
# -------------------

# Each a step on the state, its answer a value the frame after it reads
# (the state passed by hand: no bind, no closure); the do blocks they
# replace are in each one's comment.

def st.n(r: L.R<U32>) -> L.R<X.PV>:
  match r:
    case L.ROk{n, st}:
      L.ROk{X.PvN{n}, st}
    case L.RErr{e}:
      L.RErr{e}

def st.z(r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{z, st}:
      L.ROk{X.PvZ{z}, st}
    case L.RErr{e}:
      L.RErr{e}

def st.s(r: L.R<String>) -> L.R<X.PV>:
  match r:
    case L.ROk{s, st}:
      L.ROk{X.PvS{s}, st}
    case L.RErr{e}:
      L.RErr{e}

def st.u(r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{z, st}:
      L.ROk{X.PvU{}, st}
    case L.RErr{e}:
      L.RErr{e}

# a frame given a value of another kind than its step answers (no path
# reaches it: each frame follows its own step)
def st.bug(v: X.PV, st: L.St) -> L.R<X.PV>:
  L.RErr{C.ErRaw{"bendbis: a parser frame read a value its step does not answer"}}

# PjTerm's end: `s : C.Sp <- R.P.span(beg)` and the base with its span
def st.term.sp(b: X.PV, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{s, st}:
      L.ROk{X.PvT{C.tm.or_sp(X.pv.t(b), s)}, st}
    case L.RErr{e}:
      L.RErr{e}

# PjOps: `L.P.skip()`, `c : L.Cur <- L.P.cur()`, X.ops.next(c, lvl)
def st.ops.at(+lvl: U32, +c: L.Cur, e: L.Env) -> L.R<X.PV>:
  L.ROk{X.PvOp{X.ops.next(c, lvl)}, L.St{c, e}}

def st.ops(+lvl: U32, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, e}:
      st.ops.at(lvl, L.cur.skip(c), e)

# PjArgs: `L.P.skip()`, `z : Bool <- L.P.take(s)`
def st.skip_take(+s: List<&2, U32>, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, e}:
      st.z(L.P.take.go(s, L.St{L.cur.skip(c), e}))

# PjArgs' separator: `L.P.skip()`, `_ : Bool <- L.P.take([44])`
def st.sep(st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, e}:
      st.u(L.P.take.go([44], L.St{L.cur.skip(c), e}))

# PjCall's: `L.P.bump()`, `tld : C.Tld <- R.P.tld(call.key(o))`,
# `L.P.skip()`, then the def's ~ count R.tld.def_x(tld)
def st.call.x(r: L.R<C.Tld>) -> L.R<X.PV>:
  match r:
    case L.ROk{tld, L.St{c, e}}:
      L.ROk{X.PvN{R.tld.def_x(tld)}, L.St{L.cur.skip(c), e}}
    case L.RErr{e}:
      L.RErr{e}

def st.call(+o: C.Tm, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, e}:
      st.call.x(R.P.tld.go(call.key(o), L.St{L.cur.bump(c), e}))

# PjTpl's: `tl : Bool <- L.P.at([126])`, then whether a ~ argument comes
def st.tpl.z(+x: U32, r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{tl, st}:
      L.ROk{X.PvZ{Bool.and(U32.is_gt(x, 0), tl)}, st}
    case L.RErr{e}:
      L.RErr{e}

# PjTpl's end: `+s : C.Sp <- R.P.span(beg)`, the call's term
def st.tpl.app(out: C.Tm, ts: List<&2, C.Tm>, xs: X.PV, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{+s, st}:
      L.ROk{X.PvT{C.tm.app(out, List.append(&2, C.Tm, List.reverse(&2, C.Tm, ts), X.pv.ts(xs)), s)}, st}
    case L.RErr{e}:
      L.RErr{e}

# PjCtr's end: `c : String <- R.P.reso_c(k)`, the constructor's term
def st.ctr(xs: X.PV, r: L.R<String>) -> L.R<X.PV>:
  match r:
    case L.ROk{c, st}:
      L.ROk{X.PvT{C.TCtr{c, X.pv.ts(xs), C.NoSp{}}}, st}
    case L.RErr{e}:
      L.RErr{e}

# PjTele's reads, its do-block step for step: `L.P.skip()`,
# `z : Bool <- L.P.take([close])` (the end: the cells), else
# `tl : Bool <- L.P.at([126])`, tele.tilde, `+ct : Bool <- tele.ct(..)`,
# `q : C.Q <- tele.q(ct)`: the cell's head (X.PvCq), PjTeleCell's to read
def tele.tilde.st(z: Bool, st: L.St) -> L.R<Unit>:
  match z:
    case True{}:
      L.fail.here(Unit, "a plain binder (only leading binders take ~)", st)
    case False{}:
      L.ROk{Unit{}, st}

def tele.ct.st(z: Bool, st: L.St) -> L.R<Bool>:
  match z:
    case True{}:
      L.P.take.go([126], st)
    case False{}:
      L.ROk{False{}, st}

def tele.q.st(ct: Bool, st: L.St) -> L.R<C.Q>:
  match ct:
    case True{}:
      L.ROk{C.QN{}, st}
    case False{}:
      R.P.quant.go(st)

def tele.head.cq(ct: Bool, r: L.R<C.Q>) -> L.R<X.PV>:
  match r:
    case L.ROk{q, st}:
      L.ROk{X.PvCq{ct, q}, st}
    case L.RErr{e}:
      L.RErr{e}

def tele.head.q(r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{+ct, st}:
      tele.head.cq(ct, tele.q.st(ct, st))
    case L.RErr{e}:
      L.RErr{e}

def tele.head.t2(+close: U32, r: L.R<Unit>) -> L.R<X.PV>:
  match r:
    case L.ROk{_, st}:
      tele.head.q(tele.ct.st(U32.is_eq(close, 41), st))
    case L.RErr{e}:
      L.RErr{e}

def tele.head.tl(+close: U32, +tk: U32, +te: List<&2, X.Te>, r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{tl, st}:
      tele.head.t2(close, tele.tilde.st(Bool.and(Bool.and(U32.is_eq(close, 41), tl), U32.is_lt(tk, X.tele.len(te))), st))
    case L.RErr{e}:
      L.RErr{e}

def tele.head.z(+close: U32, +tk: U32, +te: List<&2, X.Te>, r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{True{}, st}:
      L.ROk{X.PvTe{List.reverse(&2, X.Te, te), tk}, st}
    case L.ROk{False{}, st}:
      tele.head.tl(close, tk, te, L.P.at.go([126], st))
    case L.RErr{e}:
      L.RErr{e}

def tele.head.st(+close: U32, +tk: U32, +te: List<&2, X.Te>, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, e}:
      tele.head.z(close, tk, te, L.P.take.go([close], L.St{L.cur.skip(c), e}))

# PjTeleCell's reads before its type, step for step: `+beg : U32 <-
# L.P.pos()`, `+k : String <- L.P.name()`, tele.dup, `+s : C.Sp <-
# R.P.span(beg)`, `L.P.skip()`, `colon : Bool <- L.P.at([58])`, bare,
# tele.colon(bare): the cell's name, span and bareness (X.PvCell)
def tele.dup.st(z: Bool, +k: String, st: L.St) -> L.R<Unit>:
  match z st:
    case True{} L.St{+c, e}:
      L.fail.from(Unit, "a fresh field name (duplicate declaration: " ++ k ++ ")", (L.cur.pos(c) - U32.from_nat(String.length(k)) : U32), L.St{c, e})
    case False{} st:
      L.ROk{Unit{}, st}

def tele.cell.got(k: String, s: C.Sp, r: L.R<Unit>) -> L.R<X.PV>:
  match r:
    case L.ROk{_, st}:
      L.ROk{X.PvCell{k, s, False{}}, st}
    case L.RErr{e}:
      L.RErr{e}

def tele.cell.colon(k: String, s: C.Sp, bare: Bool, st: L.St) -> L.R<X.PV>:
  match bare:
    case True{}:
      L.ROk{X.PvCell{k, s, True{}}, st}
    case False{}:
      tele.cell.got(k, s, L.P.eat.go(":", st))

def tele.cell.at(k: String, s: C.Sp, +q: C.Q, r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{colon, st}:
      tele.cell.colon(k, s, Bool.and(C.q.is_lone(q), Bool.not(colon)), st)
    case L.RErr{e}:
      L.RErr{e}

def tele.cell.sp(k: String, +q: C.Q, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{s, L.St{c, e}}:
      tele.cell.at(k, s, q, L.P.at.go([58], L.St{L.cur.skip(c), e}))
    case L.RErr{e}:
      L.RErr{e}

def tele.cell.dup(+k: String, +q: C.Q, +beg: U32, r: L.R<Unit>) -> L.R<X.PV>:
  match r:
    case L.ROk{_, st}:
      tele.cell.sp(k, q, R.P.span.go(beg, st))
    case L.RErr{e}:
      L.RErr{e}

def tele.cell.k(+close: U32, +te: List<&2, X.Te>, +q: C.Q, +beg: U32, r: L.R<String>) -> L.R<X.PV>:
  match r:
    case L.ROk{+k, st}:
      tele.cell.dup(k, q, beg, tele.dup.st(Bool.and(U32.is_eq(close, 125), X.tele.has(te, k)), k, st))
    case L.RErr{e}:
      L.RErr{e}

def tele.cell.st(+close: U32, +te: List<&2, X.Te>, +q: C.Q, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{L.Cur{rest, +pos, col, nl, prev}, e}:
      tele.cell.k(close, te, q, pos, L.P.name.go(L.St{L.Cur{rest, pos, col, nl, prev}, e}))

# PjTeleCell's reads after its type: `i : U32 <- R.P.open(k)`,
# `L.P.skip()`, `_ : Bool <- L.P.take([44])`, then the cell joins the
# telescope (X.PvTe: the next PjTele's cells and ~ count)
def tele.cell.end(te: List<&2, X.Te>, tk: U32, r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{_, st}:
      L.ROk{X.PvTe{te, tk}, st}
    case L.RErr{e}:
      L.RErr{e}

def tele.cell.i(+ct: Bool, +tk: U32, te: List<&2, X.Te>, q: C.Q, k: String, s: C.Sp, +bare: Bool, T: C.Tm, r: L.R<U32>) -> L.R<X.PV>:
  match r:
    case L.ROk{i, L.St{c, e}}:
      tele.cell.end(X.Te{Bool.pick(C.Q, bare, C.QN{}, q), k, i, T, s} <> te, Bool.pick(U32, ct, (tk + 1 : U32), tk), L.P.take.go([44], L.St{L.cur.skip(c), e}))
    case L.RErr{e}:
      L.RErr{e}

# PjBody's reads, step for step: `+beg : U32 <- L.P.skip_pos()`, `+bcol :
# U32 <- L.P.col()`, `m : Bool <- L.P.word("match")` (X.PvBh)
def body.head.m(beg: U32, bcol: U32, r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{m, st}:
      L.ROk{X.PvBh{beg, bcol, m}, st}
    case L.RErr{e}:
      L.RErr{e}

def body.head.col(beg: U32, r: L.R<U32>) -> L.R<X.PV>:
  match r:
    case L.ROk{bcol, st}:
      body.head.m(beg, bcol, L.P.word.go("match", st))
    case L.RErr{e}:
      L.RErr{e}

def body.head.beg(r: L.R<U32>) -> L.R<X.PV>:
  match r:
    case L.ROk{beg, st}:
      body.head.col(beg, L.P.col.go(st))
    case L.RErr{e}:
      L.RErr{e}

def body.head.st(st: L.St) -> L.R<X.PV>:
  body.head.beg(L.P.skip_pos.go(st))

# rows.cond as steps: ccol > col, then `w : Bool <- L.P.at_word("case")`,
# `c : U32 <- L.P.col()`, w and c >= ccol
def rows.cond.c(w: Bool, +ccol: U32, r: L.R<U32>) -> L.R<Bool>:
  match r:
    case L.ROk{c, st}:
      L.ROk{Bool.and(w, U32.is_ge(c, ccol)), st}
    case L.RErr{e}:
      L.RErr{e}

def rows.cond.w(+ccol: U32, r: L.R<Bool>) -> L.R<Bool>:
  match r:
    case L.ROk{w, st}:
      rows.cond.c(w, ccol, L.P.col.go(st))
    case L.RErr{e}:
      L.RErr{e}

def rows.cond.st(z: Bool, +ccol: U32, st: L.St) -> L.R<Bool>:
  match z:
    case False{}:
      L.ROk{False{}, st}
    case True{}:
      rows.cond.w(ccol, L.P.at_word.go("case", st))

# PjRows' end: `s : C.Sp <- R.P.span(beg)`, the match's body
def rows.end.sp(es: List<&2, C.Tm>, acc: List<&2, C.Row>, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{s, st}:
      L.ROk{X.PvB{C.BMat{es, List.reverse(&2, C.Row, acc), s}}, st}
    case L.RErr{e}:
      L.RErr{e}

# PjRow's reads before its patterns, step for step: `+rcol : U32 <-
# L.P.col()`, `_ : Bool <- L.P.word("case")`, `+qbeg : U32 <-
# L.P.skip_pos()` (X.PvRh)
def row.head.q(rcol: U32, r: L.R<U32>) -> L.R<X.PV>:
  match r:
    case L.ROk{qbeg, st}:
      L.ROk{X.PvRh{rcol, qbeg}, st}
    case L.RErr{e}:
      L.RErr{e}

def row.head.w(rcol: U32, r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{_, st}:
      row.head.q(rcol, L.P.skip_pos.go(st))
    case L.RErr{e}:
      L.RErr{e}

def row.head.c(r: L.R<U32>) -> L.R<X.PV>:
  match r:
    case L.ROk{rcol, st}:
      row.head.w(rcol, L.P.word.go("case", st))
    case L.RErr{e}:
      L.RErr{e}

def row.head.st(st: L.St) -> L.R<X.PV>:
  row.head.c(L.P.col.go(st))

# PjRow's choice on its pattern count: as many as the scrutinees, then
# `+n0 : U32 <- R.P.depth()` (X.PvQs: the patterns and the depth to
# close to), else the patterns alone (X.PvTs: rows.count.fail's)
def row.qs.st(z: Bool, qs: List<&2, C.Tm>, st: L.St) -> L.R<X.PV>:
  match z st:
    case True{} L.St{c, +e}:
      L.ROk{X.PvQs{qs, L.env.dep(e)}, L.St{c, e}}
    case False{} st:
      L.ROk{X.PvTs{qs}, st}

# `R.P.close(n0)`: the scope back to its depth n0
def st.close(+n0: U32, st: L.St) -> L.St:
  match st:
    case L.St{c, e}:
      L.St{c, L.env.close(n0, e)}

# `L.P.skip()`: the state's cursor past spaces and comments
def st.skip(st: L.St) -> L.St:
  match st:
    case L.St{c, e}:
      L.St{L.cur.skip(c), e}

# PjLocal's - branch: `k : String <- L.P.name()`, `s : C.Sp <-
# R.P.span(beg)`, the binder's term (PjLocalA skips after it)
def local.neg.sp(k: String, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{s, st}:
      L.ROk{X.PvT{C.TVar{k, 0, s}}, st}
    case L.RErr{e}:
      L.RErr{e}

def local.neg.k(+beg: U32, r: L.R<String>) -> L.R<X.PV>:
  match r:
    case L.ROk{k, st}:
      local.neg.sp(k, R.P.span.go(beg, st))
    case L.RErr{e}:
      L.RErr{e}

def local.neg.st(+beg: U32, st: L.St) -> L.R<X.PV>:
  local.neg.k(beg, L.P.name.go(st))

# local.more's reads (`+c : L.Cur <- L.P.cur()`, the state unchanged)
def local.more.at(+q: C.Q, +c: L.Cur) -> Bool:
  +xs = L.cur.rest(c)
  Bool.and(Bool.and(Bool.not(L.cur.nl(c)), Bool.or(T.is_head(L.cur.peek(c)), Bool.and(C.q.is_lone(q), T.prefix(xs, [43])))), Bool.not(X.at.keyword(xs)))

# PjLocalTs' choice, `z : Bool <- local.more(q)`: another binder's term
# (PjLocalTM), else the binders in order (PjLocalT)
def local.ts.job(z: Bool, +col: U32, +beg: U32, +bcol: U32, +q: C.Q, ts: List<&2, C.Tm>) -> X.PJ:
  match z:
    case True{}:
      X.PjLocalTM{col, beg, bcol, q, ts}
    case False{}:
      X.PjLocalT{col, beg, bcol, q, List.reverse(&2, C.Tm, ts)}

# PjLocalT's reads before its choice: `+at : U32 <- L.P.pos()`, `+hs :
# U32 <- R.P.hols()`, `+c0 : L.Cur <- L.P.cur()`, `colon : Bool <-
# L.P.at([58])`, `seen : Bool <- R.P.ann_has(at)`; a typed let when one
# binder, a colon, the position not seen (X.PvLt, the state unchanged)
def local.t.at(+n: U32, +at: U32, +c: L.Cur, +e: L.Env) -> L.R<X.PV>:
  L.ROk{X.PvLt{at, L.bk.hols(L.env.bk(e)), c, Bool.and(Bool.and(U32.is_eq(n, 1), T.prefix(L.cur.rest(c), [58])), Bool.not(List.contains(~U32, ~U32.is_eq, L.env.ann(e), at)))}, L.St{c, e}}

def local.t.st(+n: U32, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{+c, e}:
      local.t.at(n, L.cur.pos(c), c, e)

# PjLocalT's typed branch after its type: `L.P.skip()`, `eq : Bool <-
# L.P.at([61])`; at an =, the type (X.PvMt, Some), else the position
# marked (`R.P.ann_add(at)`), the cursor and the holes put back
# (`L.P.set_cur(c0)`, `R.P.set_hols(hs)`), no type (X.PvMt, None)
def local.tt.eq(eq: Bool, T: C.Tm, at: U32, hs: U32, c0: L.Cur, c: L.Cur, e: L.Env) -> L.R<X.PV>:
  match eq:
    case True{}:
      L.ROk{X.PvMt{Some{T}}, L.St{c, e}}
    case False{}:
      L.ROk{X.PvMt{None{}}, L.St{c0, R.env.hols(hs, R.env.ann_add(at, e))}}

def local.tt.c(T: C.Tm, at: U32, hs: U32, c0: L.Cur, +c: L.Cur, e: L.Env) -> L.R<X.PV>:
  local.tt.eq(T.prefix(L.cur.rest(c), [61]), T, at, hs, c0, c, e)

def local.tt.st(T: C.Tm, at: U32, hs: U32, c0: L.Cur, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, e}:
      local.tt.c(T, at, hs, c0, L.cur.skip(c), e)

# PjLocalU's reads: `+eq : Bool <- L.P.at([61])`, `+eqeq : Bool <-
# L.P.at([61, 61])`; whether a statement with no = (no type, one lone
# binder, no = unless ==), and whether a + before the = is allowed (no =,
# or ==) (X.PvZ2, the state unchanged)
def local.u.z(+eq: Bool, +eqeq: Bool, +q: C.Q, +ts: List<&2, C.Tm>, +T: Maybe<&2, C.Tm>, st: L.St) -> L.R<X.PV>:
  L.ROk{X.PvZ2{Bool.and(Bool.and(Bool.not(maybe.is(T)), C.q.is_lone(q)), Bool.and(U32.is_eq(X.tms.len(ts), 1), Bool.not(Bool.and(eq, Bool.not(eqeq))))), Bool.or(Bool.not(eq), eqeq)}, st}

def local.u.st(+q: C.Q, +ts: List<&2, C.Tm>, +T: Maybe<&2, C.Tm>, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{+c, e}:
      local.u.z(T.prefix(L.cur.rest(c), [61]), T.prefix(L.cur.rest(c), [61, 61]), q, ts, T, L.St{c, e})

# R.P.more's read (`+c : L.Cur <- L.P.cur()`): a ; next, or more at the
# body's column
def local.more.c(+c: L.Cur, +col: U32) -> Bool:
  Bool.or(T.prefix(L.cur.rest(c), [59]), Bool.and(Bool.not(List.is_empty(&2, U32, L.cur.rest(c))), U32.is_eq(L.cur.col(c), col)))

# PjLocalU's statement with no =: `+w <- X.P.term_write(t, beg)` (`set :
# String <- R.P.own_t("Array.set")`, X.write.of), `more : Bool <-
# local.write.more(maybe.is(w), bcol)`: the written value when a write
# and more follow (X.PvMt, Some), else none (PjLocalW's choice)
def local.w.pick(z: Bool, v: C.Tm, st: L.St) -> L.R<X.PV>:
  match z:
    case True{}:
      L.ROk{X.PvMt{Some{v}}, st}
    case False{}:
      L.ROk{X.PvMt{None{}}, st}

def local.w.more(w: Maybe<&2, C.Tm>, +bcol: U32, st: L.St) -> L.R<X.PV>:
  match w st:
    case Some{v} L.St{+c, e}:
      local.w.pick(local.more.c(c, bcol), v, L.St{c, e})
    case None{} st:
      L.ROk{X.PvMt{None{}}, st}

def local.w.set(t: C.Tm, +beg: U32, +bcol: U32, r: L.R<String>) -> L.R<X.PV>:
  match r:
    case L.ROk{set, st}:
      local.w.more(X.write.of(X.write.unapp(5n, t, Nil{}), set, beg), bcol, st)
    case L.RErr{e}:
      L.RErr{e}

def local.w.st(t: C.Tm, +beg: U32, +bcol: U32, st: L.St) -> L.R<X.PV>:
  local.w.set(t, beg, bcol, R.P.own.go(True{}, "Array.set", st))

# PjLocalU's let: `e : L.Env <- L.P.env()`, `local.plus(g, z)` (a + at g
# where no = may follow it: refused there), `L.P.eat("=")`
def local.let.eat(r: L.R<Unit>) -> L.R<X.PV>:
  match r:
    case L.ROk{_, st}:
      L.ROk{X.PvU{}, st}
    case L.RErr{e}:
      L.RErr{e}

def local.let.at(bad: Bool, +g: U32, st: L.St) -> L.R<X.PV>:
  match bad:
    case True{}:
      L.fail.go(X.PV, "'=' (" ++ X.OP_SPACES() ++ ")", g, (g + 1 : U32), st)
    case False{}:
      local.let.eat(L.P.eat.go("=", st))

def local.let.g(+g: U32, z: Bool, st: L.St) -> L.R<X.PV>:
  local.let.at(Bool.and(Bool.not(U32.is_eq(g, C.NONE())), z), g, st)

def local.let.st(ts: List<&2, C.Tm>, z: Bool, st: L.St) -> L.R<X.PV>:
  match st:
    case L.St{c, +e}:
      local.let.g(X.plus.first(L.env.txt(e), List.drop(&2, C.Tm, ts, 1n)), z, L.St{c, e})

# after the let's =, local.typed: a typed let's value (PjLocalAT), else
# no value yet (PjLocalV)
def local.e.job(T: Maybe<&2, C.Tm>, +col: U32, +beg: U32, +q: C.Q, ts: List<&2, C.Tm>) -> X.PJ:
  match T:
    case Some{A}:
      X.PjLocalAT{col, beg, q, ts, A}
    case None{}:
      X.PjLocalV{col, beg, q, ts, None{}, Nil{}}

# local.typed's end: `s : C.Sp <- R.P.span(beg)`, the value annotated
# (X.PvTs)
def local.typed.sp(v: C.Tm, A: C.Tm, r: L.R<C.Sp>) -> L.R<X.PV>:
  match r:
    case L.ROk{s, st}:
      L.ROk{X.PvTs{[C.TAnn{v, A, s}]}, st}
    case L.RErr{e}:
      L.RErr{e}

# PjLocalV's choice: another value (PjLocalVT), else the let's end
def local.v.job(z: Bool, +col: U32, +beg: U32, +q: C.Q, ts: List<&2, C.Tm>, T: Maybe<&2, C.Tm>, vs: List<&2, C.Tm>) -> X.PJ:
  match z:
    case True{}:
      X.PjLocalVT{col, beg, q, ts, T, vs}
    case False{}:
      X.PjLocalVE{col, q, ts, T, vs}

# PjLocalV's end before its patterns: `L.P.skip()`, `_ : Bool <-
# L.P.take([59])`, `+n0 : U32 <- R.P.depth()` (X.PvN)
def local.v.dep(r: L.R<Bool>) -> L.R<X.PV>:
  match r:
    case L.ROk{_, L.St{c, +e}}:
      L.ROk{X.PvN{L.env.dep(e)}, L.St{c, e}}
    case L.RErr{e}:
      L.RErr{e}

def local.v.end.st(st: L.St) -> L.R<X.PV>:
  local.v.dep(L.P.take.go([59], st.skip(st)))

# The parser
# ----------

def ps.go(+fuel: Nat, j: X.PJ, pr: L.R<X.PV>) -> L.R<X.PV>:
  match fuel j:
    case 0n _:
      X.ps.throw.on(C.ErRaw{"bendbis: the parser ran out of fuel"}, pr)

    # parse_term(p, lvl): lvl is bend.ts's plus one
    # (`+beg : U32 <- L.P.skip_pos()`, the base, its span, then its ops)
    case 1n+p X.PjTerm{+lvl}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjTerm1{lvl}, st.n(L.P.skip_pos.go(st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTerm1{+lvl}:
      match pr:
        case L.ROk{X.PvN{+beg}, st}:
          ps.go(p, X.PjTerm2{lvl, beg}, ps.go(p, X.PjBase{beg}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjTerm2{+lvl, +beg}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjTerm2{lvl, beg}, cj, cv, ks, st)
        case L.ROk{b, st}:
          ps.go(p, X.PjTermT{lvl}, st.term.sp(b, R.P.span.go(beg, st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTermT{+lvl}:
      match pr:
        case L.ROk{X.PvT{+t}, st}:
          ps.go(p, X.PjOps{t, C.sp.beg(C.tm.s(t)), lvl}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # (`c : U32 <- L.P.peek()`, then the base by its class)
    case 1n+p X.PjBase{+beg}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjBaseV{beg}, st.n(L.P.peek.go(st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjBaseV{+beg}:
      match pr:
        case L.ROk{X.PvN{+c}, st}:
          ps.go(p, X.PjBaseC{X.base.cls(c), beg}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # (`+k : String <- L.P.lexeme()`, then the name by its class)
    case 1n+p X.PjBaseK{+beg}:
      match pr:
        case L.ROk{X.PvS{+k}, st}:
          ps.go(p, X.PjName{X.kw.cls(k), k, beg}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjBaseC{cls, +beg}:
      match cls:
        case 0n:
          match pr:
            case L.ROk{_, st}:
              ps.go(p, X.PjBaseK{beg}, st.s(L.P.lexeme.go(st)))
            case L.RErr{e}:
              L.RErr{e}
        case 1n:
          ps.go(p, X.PjNum{beg}, pr)
        case 2n:
          ps.go(p, X.PjAll{False{}}, pr)
        case 3n:
          X.ps.esc(X.PjQua{}, pr)
        case 4n:
          ps.go(p, X.PjPlus{beg}, pr)
        case 5n:
          X.ps.esc(X.PjMatB{beg}, pr)
        case 6n:
          ps.go(p, X.PjRwt{beg}, pr)
        case 7n:
          ps.go(p, X.PjBrace{beg}, pr)
        case 8n:
          X.ps.esc(X.PjTupB{beg}, pr)
        case 9n:
          ps.go(p, X.PjList{beg}, pr)
        case 10n:
          ps.go(p, X.PjChr{beg}, pr)
        case 11n:
          ps.go(p, X.PjStr{beg}, pr)
        case 12n:
          X.ps.esc(X.PjHole{}, pr)
        case _:
          X.ps.fail.on("a term", pr)

    case 1n+p X.PjName{cls, +k, +beg}:
      match cls:
        case 0n:
          X.ps.ret.on(C.TTyp{C.TQua{C.QL{}, C.NoSp{}}, C.NoSp{}}, pr)
        case 1n:
          X.ps.ret.on(C.TTyp{C.TQua{C.QM{}, C.NoSp{}}, C.NoSp{}}, pr)
        case 2n:
          X.ps.ret.on(C.TQnt{C.NoSp{}}, pr)
        case 3n:
          X.ps.esc(X.PjParen{}, pr)
        case 4n:
          ps.go(p, X.PjDoHead{beg}, pr)
        case 5n:
          X.ps.fail.from.on("a term (a match heads a def body, not a term)", beg, pr)
        case 6n:
          X.ps.fail.from.on("a match heading this case (this case is orphaned)", beg, pr)
        case 7n:
          X.ps.fail.from.on("a do-block heading this return", beg, pr)
        case 8n:
          X.ps.fail.from.on("a term (the keyword '" ++ k ++ "' cannot head one)", beg, pr)
        # (`z : Bool <- L.P.take([123])`: a constructor, else a variable)
        case _:
          match pr:
            case L.ROk{_, st}:
              ps.go(p, X.PjNameZ{k, beg}, st.z(L.P.take.go([123], st)))
            case L.RErr{e}:
              L.RErr{e}

    case 1n+p X.PjNameZ{+k, +beg}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          ps.go(p, X.PjCtr{k}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvZ{False{}}, st}:
          name.var.sp(k, R.P.span.go(beg, st))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # (`xs : X.PV <-` its args, `c : String <- R.P.reso_c(k)`)
    case 1n+p X.PjCtr{+k}:
      ps.go(p, X.PjCtr2{k}, ps.go(p, X.PjArgs{125, Nil{}}, pr))

    case 1n+p X.PjCtr2{+k}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjCtr2{k}, cj, cv, ks, st)
        case L.ROk{xs, st}:
          st.ctr(xs, R.P.reso.go(False{}, k, st))
        case L.RErr{e}:
          L.RErr{e}

    # parse_term_ops(p, tm, beg, lvl)
    # (`L.P.skip()`, `c : L.Cur <- L.P.cur()`, then by X.ops.next(c, lvl))
    case 1n+p X.PjOps{out, +beg, +lvl}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjOpsGo{out, beg, lvl}, st.ops(lvl, st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjOpsGo{out, +beg, +lvl}:
      match pr:
        case L.ROk{X.PvOp{X.OpStop{}}, st}:
          L.ROk{X.PvT{out}, st}
        case L.ROk{X.PvOp{X.OpCall{}}, st}:
          ps.go(p, X.PjCall{out, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvOp{X.OpIndex{}}, st}:
          ps.go(p, X.PjIndex{out, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvOp{X.OpLam{}}, st}:
          ps.go(p, X.PjLam{out, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvOp{X.OpInfix{o, gl}}, st}:
          ps.go(p, X.PjOp{o, gl, out, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # a term from a step's value, then its ops
    case 1n+p X.PjOpsT{+beg, +lvl}:
      match pr:
        case L.ROk{X.PvT{t}, st}:
          ps.go(p, X.PjOps{t, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # (`+o : C.Tm = call.unvar(out)`, `bang : Bool <- L.P.at([33])`)
    case 1n+p X.PjCall{out, +beg, +lvl}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjCallZ{call.unvar(out), beg, lvl}, st.z(L.P.at.go([33], st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjCallZ{+o, +beg, +lvl}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          X.ps.esc(X.PjBang{o, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvZ{False{}}, st}:
          ps.go(p, X.PjCallX{o, beg, lvl}, st.call(o, st))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjCallX{o, +beg, +lvl}:
      match pr:
        case L.ROk{X.PvN{x}, st}:
          ps.go(p, X.PjTpl{o, beg, lvl, x, Nil{}}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # (`tl : Bool <- L.P.at([126])`: a ~ argument when x > 0 and tl, else
    # the args, `+s : C.Sp <- R.P.span(beg)`, the call, its ops)
    case 1n+p X.PjTpl{+out, +beg, +lvl, +x, +ts}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjTplZ{out, beg, lvl, x, ts}, st.tpl.z(x, L.P.at.go([126], st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTplZ{+out, +beg, +lvl, +x, +ts}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          X.ps.esc(X.PjTilde{out, beg, lvl, x, ts}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvZ{False{}}, st}:
          ps.go(p, X.PjTplA{out, beg, lvl, ts}, ps.go(p, X.PjArgs{41, Nil{}}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjTplA{out, +beg, +lvl, ts}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjTplA{out, beg, lvl, ts}, cj, cv, ks, st)
        case L.ROk{xs, st}:
          ps.go(p, X.PjOpsT{beg, lvl}, st.tpl.app(out, ts, xs, R.P.span.go(beg, st)))
        case L.RErr{e}:
          L.RErr{e}

    # parse_term_args(p, close)
    # (`L.P.skip()`, `z : Bool <- L.P.take([close])`: the end, else a term,
    # `L.P.skip()`, `_ : Bool <- L.P.take([44])`, and the rest)
    case 1n+p X.PjArgs{+close, acc}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjArgsZ{close, acc}, st.skip_take([close], st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjArgsZ{+close, acc}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          L.ROk{X.PvTs{List.reverse(&2, C.Tm, acc)}, st}
        case L.ROk{X.PvZ{False{}}, st}:
          ps.go(p, X.PjArgsX{close, acc}, ps.go(p, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjArgsX{+close, acc}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjArgsX{close, acc}, cj, cv, ks, st)
        case L.ROk{x, st}:
          ps.go(p, X.PjArgs{close, X.pv.t(x) <> acc}, st.sep(st))
        case L.RErr{e}:
          L.RErr{e}

    # parse_tele(p, close, tk): its head (tele.head.st: the cells at the
    # close, else the next cell's ~ mark and quantity), then a cell
    case 1n+p X.PjTele{+close, +tk, +te}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjTeleH{close, tk, te}, tele.head.st(close, tk, te, st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTeleH{+close, +tk, +te}:
      match pr:
        case L.ROk{X.PvCq{ct, q}, st}:
          ps.go(p, X.PjTeleCell{close, tk, te, ct, q}, L.ROk{X.PvU{}, st})
        case L.ROk{v, st}:
          L.ROk{v, st}
        case L.RErr{e}:
          L.RErr{e}

    # a cell: its name, span and bareness (tele.cell.st), its type
    # (tele.ty: a bare cell's is TQnt at its span, else a term), then
    # tele.cell.i's reads and the next PjTele (PjTeleN)
    case 1n+p X.PjTeleCell{+close, +tk, +te, +ct, +q}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjTeleA{close, tk, te, ct, q}, tele.cell.st(close, te, q, st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTeleA{+close, +tk, +te, +ct, +q}:
      match pr:
        case L.ROk{X.PvCell{+k, +s, True{}}, st}:
          ps.go(p, X.PjTeleB{close, tk, te, ct, q, k, s, True{}}, L.ROk{X.PvT{C.TQnt{s}}, st})
        case L.ROk{X.PvCell{+k, +s, False{}}, st}:
          ps.go(p, X.PjTeleB{close, tk, te, ct, q, k, s, False{}}, ps.go(p, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjTeleB{+close, +tk, +te, +ct, +q, +k, +s, +bare}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjTeleB{close, tk, te, ct, q, k, s, bare}, cj, cv, ks, st)
        case L.ROk{Tv, st}:
          ps.go(p, X.PjTeleN{close}, tele.cell.i(ct, tk, te, q, k, s, bare, X.pv.t(Tv), R.P.open.go(k, st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTeleN{+close}:
      match pr:
        case L.ROk{X.PvTe{te, tk}, st}:
          ps.go(p, X.PjTele{close, tk, te}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # 'c' and "s": chr.lit and str.lit as steps (chr.lit.go, str.lit.go)
    case 1n+p X.PjChr{+beg}:
      match pr:
        case L.ROk{_, st}:
          chr.lit.go(beg, st)
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjStr{+beg}:
      match pr:
        case L.ROk{_, st}:
          str.lit.go(beg, st)
        case L.RErr{e}:
          L.RErr{e}

    # parse_terms: a term, then `L.P.skip()`, `z : Bool <-
    # L.P.take([58])`: the terms at a colon, else `_ : Bool <-
    # L.P.take([44])` and the next term
    case 1n+p X.PjTerms{acc}:
      ps.go(p, X.PjTermsX{acc}, ps.go(p, X.PjTerm{1}, pr))

    case 1n+p X.PjTermsX{acc}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjTermsX{acc}, cj, cv, ks, st)
        case L.ROk{x, st}:
          ps.go(p, X.PjTermsE{X.pv.t(x) <> acc}, st.skip_take([58], st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTermsE{acc}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          L.ROk{X.PvTs{List.reverse(&2, C.Tm, acc)}, st}
        case L.ROk{X.PvZ{False{}}, st}:
          ps.go(p, X.PjTerms{acc}, st.u(L.P.take.go([44], st)))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # parse_body(p, col): its head (body.head.st), then a match or a let
    case 1n+p X.PjBody{+col}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjBodyH{col}, body.head.st(st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjBodyH{+col}:
      match pr:
        case L.ROk{X.PvBh{beg, bcol, True{}}, st}:
          ps.go(p, X.PjMatch{col, beg}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvBh{beg, bcol, False{}}, st}:
          ps.go(p, X.PjLocal{col, beg, bcol}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # a match: its scrutinees, then `L.P.skip()`, `c : U32 <- L.P.col()`,
    # and its rows at the case column c
    case 1n+p X.PjMatch{+col, +beg}:
      ps.go(p, X.PjMatchE{col, beg}, ps.go(p, X.PjTerms{Nil{}}, pr))

    case 1n+p X.PjMatchE{+col, +beg}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjMatchE{col, beg}, cj, cv, ks, st)
        case L.ROk{es, L.St{c, e}}:
          ps.go(p, X.PjRowsC{col, X.pv.ts(es), beg}, st.n(L.P.col.go(L.St{L.cur.skip(c), e})))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjRowsC{+col, es, +beg}:
      match pr:
        case L.ROk{X.PvN{c}, st}:
          ps.go(p, X.PjRows{col, c, es, beg, Nil{}}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # the rows: a row while rows.cond holds, then the match's body
    case 1n+p X.PjRows{+col, +ccol, +es, +beg, +acc}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjRowsZ{col, ccol, es, beg, acc}, st.z(rows.cond.st(U32.is_gt(ccol, col), ccol, st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjRowsZ{+col, +ccol, +es, +beg, +acc}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          ps.go(p, X.PjRow{col, ccol, es, beg, acc}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvZ{False{}}, st}:
          rows.end.sp(es, acc, R.P.span.go(beg, st))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # a row: its head (row.head.st), its patterns' terms, their count
    # (row.qs.st; a wrong one is rows.count.fail's, run cold: PjRowFail),
    # the patterns, the body, `R.P.close(n0)`, then the next rows
    case 1n+p X.PjRow{+col, +ccol, +es, +beg, +acc}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjRowH{col, ccol, es, beg, acc}, row.head.st(st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjRowH{+col, +ccol, +es, +beg, +acc}:
      match pr:
        case L.ROk{X.PvRh{rcol, qbeg}, st}:
          ps.go(p, X.PjRowQ{col, ccol, es, beg, acc, rcol, qbeg}, ps.go(p, X.PjTerms{Nil{}}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjRowQ{+col, +ccol, +es, +beg, +acc, +rcol, +qbeg}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjRowQ{col, ccol, es, beg, acc, rcol, qbeg}, cj, cv, ks, st)
        case L.ROk{+qv, st}:
          ps.go(p, X.PjRowN{col, ccol, es, beg, acc, rcol, qbeg}, row.qs.st(U32.is_eq(X.tms.len(X.pv.ts(qv)), X.tms.len(es)), X.pv.ts(qv), st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjRowN{+col, +ccol, +es, +beg, +acc, +rcol, +qbeg}:
      match pr:
        case L.ROk{X.PvQs{qs, n0}, st}:
          ps.go(p, X.PjRowP{col, ccol, es, beg, acc, rcol, n0}, ps.go(p, X.PjPats{qs, False{}, Nil{}}, L.ROk{X.PvU{}, st}))
        case L.ROk{X.PvTs{qs}, st}:
          X.ps.esc(X.PjRowFail{qs, X.tms.len(es), qbeg}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjRowP{+col, +ccol, +es, +beg, +acc, +rcol, +n0}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjRowP{col, ccol, es, beg, acc, rcol, n0}, cj, cv, ks, st)
        case L.ROk{pp, st}:
          ps.go(p, X.PjRowB{col, ccol, es, beg, acc, n0, X.pv.ps(pp)}, ps.go(p, X.PjBody{rcol}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjRowB{+col, +ccol, +es, +beg, +acc, +n0, +pp}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjRowB{col, ccol, es, beg, acc, n0, pp}, cj, cv, ks, st)
        case L.ROk{f, st}:
          ps.go(p, X.PjRows{col, ccol, es, beg, C.Row{pp, X.pv.b(f)} <> acc}, L.ROk{X.PvU{}, st.close(n0, st)})
        case L.RErr{e}:
          L.RErr{e}

    # a let or a body's last statement (parse_body's): `neg : Bool <-
    # L.P.take([45])`, then a -name (local.neg.st) or a term, its binders
    case 1n+p X.PjLocal{+col, +beg, +bcol}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjLocalN{col, beg, bcol}, st.z(L.P.take.go([45], st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalN{+col, +beg, +bcol}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          ps.go(p, X.PjLocalA{col, beg, bcol, C.QN{}, Nil{}}, local.neg.st(beg, st))
        case L.ROk{X.PvZ{False{}}, st}:
          ps.go(p, X.PjLocalA{col, beg, bcol, C.QL{}, Nil{}}, ps.go(p, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # a binder's term, then `L.P.skip()`, the binders so far
    case 1n+p X.PjLocalA{+col, +beg, +bcol, +q, +ts}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjLocalA{col, beg, bcol, q, ts}, cj, cv, ks, st)
        case L.ROk{x, st}:
          ps.go(p, X.PjLocalTs{col, beg, bcol, q, X.pv.t(x) <> ts}, L.ROk{X.PvU{}, st.skip(st)})
        case L.RErr{e}:
          L.RErr{e}

    # `z : Bool <- local.more(q)`: another binder, else the binders' end
    case 1n+p X.PjLocalTs{+col, +beg, +bcol, +q, +ts}:
      match pr:
        case L.ROk{_, L.St{+c, e}}:
          ps.go(p, local.ts.job(local.more.at(q, c), col, beg, bcol, q, ts), L.ROk{X.PvU{}, L.St{c, e}})
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalTM{+col, +beg, +bcol, +q, +ts}:
      ps.go(p, X.PjLocalA{col, beg, bcol, q, ts}, ps.go(p, X.PjTerm{1}, pr))

    # the binders' end: a typed let's : (local.t.st), its type, then
    # PjLocalU
    case 1n+p X.PjLocalT{+col, +beg, +bcol, +q, +ts}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjLocalTH{col, beg, bcol, q, ts}, local.t.st(X.tms.len(ts), st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalTH{+col, +beg, +bcol, +q, +ts}:
      match pr:
        case L.ROk{X.PvLt{at, hs, c0, True{}}, L.St{c, e}}:
          ps.go(p, X.PjLocalTT{col, beg, bcol, q, ts, at, hs, c0}, ps.go(p, X.PjTerm{1}, L.ROk{X.PvU{}, L.St{L.cur.bump(c), e}}))
        case L.ROk{X.PvLt{at, hs, c0, False{}}, st}:
          ps.go(p, X.PjLocalU{col, beg, bcol, q, ts, None{}}, L.ROk{X.PvU{}, st.skip(st)})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjLocalTT{+col, +beg, +bcol, +q, +ts, +at, +hs, +c0}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjLocalTT{col, beg, bcol, q, ts, at, hs, c0}, cj, cv, ks, st)
        case L.ROk{T, st}:
          ps.go(p, X.PjLocalUM{col, beg, bcol, q, ts}, local.tt.st(X.pv.t(T), at, hs, c0, st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalUM{+col, +beg, +bcol, +q, +ts}:
      match pr:
        case L.ROk{X.PvMt{T}, st}:
          ps.go(p, X.PjLocalU{col, beg, bcol, q, ts, T}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # a statement with no = (local.w.st), else a let (local.let.st)
    case 1n+p X.PjLocalU{+col, +beg, +bcol, +q, +ts, +T}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjLocalUZ{col, beg, bcol, q, ts, T}, local.u.st(q, ts, T, st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalUZ{+col, +beg, +bcol, +q, +ts, +T}:
      match pr:
        case L.ROk{X.PvZ2{True{}, z}, st}:
          ps.go(p, X.PjLocalWZ{col, beg, q, tms.first(ts)}, local.w.st(tms.first(ts), beg, bcol, st))
        case L.ROk{X.PvZ2{False{}, z}, st}:
          ps.go(p, local.e.job(T, col, beg, q, ts), local.let.st(ts, z, st))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # PjLocalW's: a write with more after it, a let of the written value;
    # else the body's term
    case 1n+p X.PjLocalWZ{+col, +beg, +q, +t}:
      match pr:
        case L.ROk{X.PvMt{Some{v}}, st}:
          ps.go(p, X.PjLocalV{col, beg, q, [v], None{}, [t]}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvMt{None{}}, st}:
          L.ROk{X.PvB{C.BTm{t}}, st}
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # local.typed: the value, `s : C.Sp <- R.P.span(beg)`, annotated
    case 1n+p X.PjLocalAT{+col, +beg, +q, +ts, +A}:
      ps.go(p, X.PjLocalAV{col, beg, q, ts, A}, ps.go(p, X.PjTerm{1}, pr))

    case 1n+p X.PjLocalAV{+col, +beg, +q, +ts, +A}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjLocalAV{col, beg, q, ts, A}, cj, cv, ks, st)
        case L.ROk{v, st}:
          ps.go(p, X.PjLocalVS{col, beg, q, ts, A}, local.typed.sp(X.pv.t(v), A, R.P.span.go(beg, st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalVS{+col, +beg, +q, +ts, +A}:
      match pr:
        case L.ROk{X.PvTs{vs}, st}:
          ps.go(p, X.PjLocalV{col, beg, q, ts, Some{A}, vs}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    # the let's values, one a binder; then `L.P.skip()`, `L.P.take([59])`,
    # `+n0 : U32 <- R.P.depth()` (local.v.end.st), its patterns, its body,
    # `R.P.close(n0)`
    case 1n+p X.PjLocalV{+col, +beg, +q, +ts, +T, +vs}:
      ps.go(p, local.v.job(U32.is_lt(X.tms.len(vs), X.tms.len(ts)), col, beg, q, ts, T, vs), pr)

    case 1n+p X.PjLocalVT{+col, +beg, +q, +ts, +T, +vs}:
      ps.go(p, X.PjLocalVA{col, beg, q, ts, T, vs}, ps.go(p, X.PjTerm{1}, pr))

    case 1n+p X.PjLocalVA{+col, +beg, +q, +ts, +T, +vs}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjLocalVA{col, beg, q, ts, T, vs}, cj, cv, ks, st)
        case L.ROk{v, st}:
          ps.go(p, X.PjLocalV{col, beg, q, ts, T, X.pv.t(v) <> vs}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalVE{+col, +q, +ts, +T, +vs}:
      match pr:
        case L.ROk{_, st}:
          ps.go(p, X.PjLocalVP{col, q, ts, T, vs}, local.v.end.st(st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalVP{+col, +q, +ts, +T, +vs}:
      match pr:
        case L.ROk{X.PvN{n0}, st}:
          ps.go(p, X.PjLocalVB{col, q, vs, n0}, ps.go(p, X.PjPats{ts, Bool.or(U32.is_gt(X.tms.len(ts), 1), maybe.is(T)), Nil{}}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          st.bug(v, st)

    case 1n+p X.PjLocalVB{+col, +q, +vs, +n0}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjLocalVB{col, q, vs, n0}, cj, cv, ks, st)
        case L.ROk{kv, st}:
          ps.go(p, X.PjLocalVF{q, vs, n0, X.pv.ps(kv)}, ps.go(p, X.PjBody{col}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjLocalVF{+q, +vs, +n0, +ks}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks2}, st}:
          X.ps.wait(X.PjLocalVF{q, vs, n0, ks}, cj, cv, ks2, st)
        case L.ROk{f, st}:
          L.ROk{X.PvB{C.BLoc{ks, q, List.reverse(&2, C.Tm, vs), X.pv.b(f)}}, st.close(n0, st)}
        case L.RErr{e}:
          L.RErr{e}

    # a cold job: handed back to ps.run
    case _ j:
      X.ps.esc(j, pr)

# ps.go to the end. ps.go applies no closure, so it and all it calls stay
# fork-free (a closure applied anywhere makes Clo~apply forky, then every
# caller of a closure; DESIGN.md, R3): the jobs it has no case for, the
# cold ones (a do-block each, in the parser's monad), it hands back unrun
# (X.ps.esc: X.PvCold, the job, the value before it, and the frames that
# wait on its answer); here they run, their own jobs through ps.run again,
# then the frames, through ps.go.
def ps.run(+fuel: Nat, j: X.PJ, pr: L.R<X.PV>) -> L.R<X.PV>:
  match fuel j:
    case 0n _:
      X.ps.throw.on(C.ErRaw{"bendbis: the parser ran out of fuel"}, pr)

    # ps.go's answer: a cold job it handed back runs, then the frames that
    # wait on it (innermost first); an answer passes the frames in order
    case 1n+p X.PjDrive{Nil{}}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks2}, st}:
          ps.run(p, X.PjDrive{ks2}, ps.run(p, cj, L.ROk{cv, st}))
        case L.ROk{v, st}:
          L.ROk{v, st}
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjDrive{Con{f, t}}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks2}, st}:
          ps.run(p, X.PjDrive{X.pj.cat(ks2, f <> t)}, ps.run(p, cj, L.ROk{cv, st}))
        case L.ROk{v, st}:
          ps.run(p, X.PjDrive{t}, ps.go(p, f, L.ROk{v, st}))
        case L.RErr{e}:
          L.RErr{e}

    # PjBaseC's and PjName's cold classes
    case 1n+p X.PjQua{}:
      X.ps.on((do L.P<X.PV>:
        c : U32 <- L.P.ahead(1)
        amp.qua(quas.of(c), st => ps.run(p, X.PjAll{True{}}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjMatB{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        L.P.eat("{")
        (s0 => ps.run(p, X.PjMat{beg, Nil{}}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjTupB{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        (s0 => ps.run(p, X.PjTup{beg}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjHole{}:
      X.ps.on((hole.lit()), pr)

    # PjCallZ's bang call and PjTplZ's ~ argument
    case 1n+p X.PjBang{+o, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        b : C.Tm <- call.bang(o)
        (s0 => ps.run(p, X.PjOps{b, beg, lvl}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjTilde{+out, +beg, +lvl, +x, +ts}:
      X.ps.on((do L.P<X.PV>:
        tpl.full(U32.is_eq(X.tms.len(ts), x), out, x)
        L.P.bump()
        a : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        _ : Bool <- L.P.take([44])
        L.P.skip()
        (s0 => ps.run(p, X.PjTpl{out, beg, lvl, x, X.pv.t(a) <> ts}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjParen{}:
      X.ps.on((do L.P<X.PV>:
        L.P.eat("(")
        g : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat(")")
        return X.PvT{C.TTyp{X.pv.t(g), C.NoSp{}}}), pr)

    case 1n+p X.PjNum{+beg}:
      X.ps.on((do L.P<X.PV>:
        +c : L.Cur <- L.P.cur()
        +nm : X.Nm = X.num.read(L.cur.rest(c))
        L.P.mod_cur(L.cur.adv(num.len(nm)))
        num.go(num.kind(nm), nm, beg, st => ps.run(p, X.PjNumPlus{num.val(nm), beg}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjNumPlus{+n, +beg}:
      X.ps.on((do L.P<X.PV>:
        out : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        spn : C.Sp <- R.P.span(beg)
        num.nat.plus(X.pv.t(out), n, spn)), pr)

    # parse_term_all(p, exi)
    case 1n+p X.PjAll{+exi}:
      X.ps.on((do L.P<X.PV>:
        +beg : U32 <- L.P.pos()
        L.P.bump()
        q : C.Q <- all.quant(exi)
        +k : String <- L.P.name()
        L.P.eat(":")
        A : X.PV <- (s0 => ps.run(p, X.PjTerm{2}, L.ROk{X.PvU{}, s0}))
        L.P.eat("->")
        +n0 : U32 <- R.P.depth()
        i : U32 <- R.P.open(k)
        B : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        R.P.close(n0)
        all.fin(exi, q, k, i, X.pv.t(A), X.pv.t(B), beg)), pr)

    # + D: a reusable binder's mark, or a datatype's leading quantities at &2
    case 1n+p X.PjPlus{+beg}:
      X.ps.on((do L.P<X.PV>:
        +c : L.Cur <- L.P.cur()
        L.P.bump()
        +r : X.PV <- (s0 => ps.run(p, X.PjTerm{13}, L.ROk{X.PvU{}, s0}))
        +s : C.Sp <- R.P.span(beg)
        +t : C.Tm = X.pv.t(r)
        +k : String <- plus.key(t)
        +tld : C.Tld <- R.P.tld(k)
        plus.fin(t, s, beg, L.cur.prev(c), k, tld)), pr)

    # \{K: h; ...; tail}
    case 1n+p X.PjMat{+beg, +arms}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        z : Bool <- L.P.take([125])
        X.ps.if(z, mat.end(beg, arms, C.TEfq{C.NoSp{}}), st => ps.run(p, X.PjMatArm{beg, arms}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjMatArm{+beg, +arms}:
      X.ps.on((do L.P<X.PV>:
        tv : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        +t : C.Tm = X.pv.t(tv)
        +nm : Maybe<&2, String> = X.tm.vr(t)
        z : Bool <- mat.colon(Maybe.is_some(&2, String, nm))
        X.ps.if(z,
          st => (do L.P<X.PV>:
            h : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            c : String <- R.P.reso_c(Maybe.default(&2, String, nm, ""))
            L.P.skip()
            _ : Bool <- L.P.take([59])
            (s0 => ps.run(p, X.PjMat{beg, X.Am{c, X.pv.t(h)} <> arms}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            L.P.skip()
            _ : Bool <- L.P.take([59])
            L.P.eat("}")
            mat.end(beg, arms, t))(st))), pr)

    # %e@E : P; f
    case 1n+p X.PjRwt{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        e0 : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        at : Bool <- L.P.take([64])
        +t : C.Tm = X.pv.t(e0)
        X.ps.if(at,
          st => (do L.P<X.PV>:
            +k : String <- rwt.name(X.tm.var.k(t))
            e : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            (s0 => ps.run(p, X.PjRwt2{beg, t, k, X.pv.t(e)}, L.ROk{X.PvU{}, s0})))(st),
          st => ps.run(p, X.PjRwt2{beg, t, "", t}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjRwt2{+beg, e0, +k, e}:
      X.ps.on((do L.P<X.PV>:
        L.P.eat(":")
        +n0 : U32 <- R.P.depth()
        +xi : U32 <- R.P.fresh_index()
        R.P.push("_", xi)
        ei : U32 <- R.P.open(k)
        P : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        R.P.close(n0)
        L.P.skip()
        _ : Bool <- L.P.take([59])
        f : X.PV <- (s0 => ps.run(p, X.PjBlock{}, L.ROk{X.PvU{}, s0}))
        +s : C.Sp <- R.P.span(beg)
        return X.PvT{C.TRwt{e, C.TLam{"_", xi, C.TLam{k, ei, X.pv.t(P), C.tm.s(e0), C.QL{}}, s, C.QL{}}, X.pv.t(f), s}}), pr)

    # {==}, {x : T}, {a == b : T}, {a != b : T}
    case 1n+p X.PjBrace{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        L.P.skip()
        rf : Bool <- L.P.take([61, 61])
        X.ps.if(rf,
          st => (do L.P<X.PV>:
            L.P.eat("}")
            return X.PvT{C.TRfl{C.NoSp{}}})(st),
          st => (do L.P<X.PV>:
            a : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            ne : Bool <- L.P.take([33, 61])
            pos : U32 <- L.P.pos()
            ns : C.Sp <- R.P.span((pos - 2 : U32))
            (s0 => ps.run(p, X.PjBrace2{beg, X.pv.t(a), ne, ns}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjBrace2{+beg, a, +ne, ns}:
      X.ps.on((do L.P<X.PV>:
        eq : Bool <- brace.eq(ne)
        b : Maybe<&2, C.Tm> <- brace.b(Bool.or(ne, eq), st => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        L.P.eat(":")
        T : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat("}")
        brace.fin(b, ne, a, X.pv.t(T), ns, beg)), pr)

    # ( body ), (a, b, ..), (x : T)
    case 1n+p X.PjTup{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        c : U32 <- L.P.col()
        b : X.PV <- (s0 => ps.run(p, X.PjBody{(c - 1 : U32)}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        +bd : C.Body = X.pv.b(b)
        cm : Bool <- tup.comma(body.is_term(bd))
        X.ps.if(cm,
          st => (do L.P<X.PV>:
            rest : X.PV <- (s0 => ps.run(p, X.PjTup{beg}, L.ROk{X.PvU{}, s0}))
            k : String <- R.P.own_c("Tuple")
            s : C.Sp <- R.P.span(beg)
            return X.PvT{C.TCtr{k, [body.term(bd), X.pv.t(rest)], s}})(st),
          st => (do L.P<X.PV>:
            out : C.Tm <- F.flatten(bd, Nil{})
            an : Bool <- L.P.take([58])
            o2 : C.Tm <- tup.ann(an, out, st2 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, st2}))
            L.P.eat(")")
            return X.PvT{o2})(st))), pr)

    # [a, b], [x : T*n], [x : T^d]
    case 1n+p X.PjList{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        L.P.skip()
        e : Bool <- L.P.at([93])
        X.ps.if(e,
          st => ps.run(p, X.PjArgsList{beg, Nil{}}, L.ROk{X.PvU{}, st}),
          st => (do L.P<X.PV>:
            +x : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            col : Bool <- L.P.take([58])
            X.ps.if(col, st2 => ps.run(p, X.PjArr{beg, X.pv.t(x)}, L.ROk{X.PvU{}, st2}), st2 => (do L.P<X.PV>:
              _ : Bool <- L.P.take([44])
              (s0 => ps.run(p, X.PjArgsList{beg, [X.pv.t(x)]}, L.ROk{X.PvU{}, s0})))(st2)))(st))), pr)

    case 1n+p X.PjArr{+beg, x}:
      X.ps.on((do L.P<X.PV>:
        Tv : X.PV <- (s0 => ps.run(p, X.PjTerm{13}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        +cnt : Bool <- L.P.take([42])
        arr.caret(cnt)
        n : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat("]")
        +s : C.Sp <- R.P.span(beg)
        +T : C.Tm = X.pv.t(Tv)
        x0 : C.Tm <- ns.of(x, C.tm.head(T))
        d : C.Tm <- arr.depth(cnt, X.pv.t(n))
        k : String <- R.P.own_t("Array.new")
        return X.PvT{C.TApp{C.TApp{C.TApp{C.TRef{k, s, False{}}, T, s}, d, s}, x0, s}}), pr)

    case 1n+p X.PjArgsList{+beg, xs}:
      X.ps.on((do L.P<X.PV>:
        ys : X.PV <- (s0 => ps.run(p, X.PjArgs{93, List.reverse(&2, C.Tm, xs)}, L.ROk{X.PvU{}, s0}))
        +spn : C.Sp <- R.P.span(beg)
        +con : String <- R.P.own_c("Con")
        nil : String <- R.P.own_c("Nil")
        return X.PvT{list.build(X.pv.ts(ys), con, spn, C.TCtr{nil, Nil{}, spn})}), pr)

    # do M<ts..>: statements
    case 1n+p X.PjDoHead{+beg}:
      X.ps.on((do L.P<X.PV>:
        +m : String <- L.P.name()
        L.P.skip()
        lt : Bool <- L.P.take([60])
        do.lt(lt, m)
        +k : String <- R.P.reso_t(m)
        xs : X.PV <- (s0 => ps.run(p, X.PjArgs{62, Nil{}}, L.ROk{X.PvU{}, s0}))
        s : C.Sp <- R.P.span(beg)
        ts : List<&2, C.Tm> <- R.P.fill(k, X.pv.ts(xs), s)
        L.P.eat(":")
        L.P.skip()
        c : U32 <- L.P.col()
        (s0 => ps.run(p, X.PjDo{m, ts, c}, L.ROk{X.PvU{}, s0}))), pr)

    # parse_term_do_stmt(p, m, ts, col)
    case 1n+p X.PjDo{+m, +ts, +col}:
      X.ps.on((do L.P<X.PV>:
        +beg : U32 <- L.P.skip_pos()
        r : Bool <- L.P.word("return")
        X.ps.if(r,
          st => (do L.P<X.PV>:
            e : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            R.P.do_end()
            s : C.Sp <- R.P.span(beg)
            t : C.Tm <- R.P.call(m ++ ".pure", List.append(&2, C.Tm, ts, [X.pv.t(e)]), s)
            return X.PvT{t})(st),
          st => (do L.P<X.PV>:
            tv : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            +t : C.Tm = X.pv.t(tv)
            +typed : Bool <- do.typed(Maybe.is_some(&2, String, X.tm.var.k(t)))
            step : Bool <- do.step(typed, col)
            (s0 => ps.run(p, X.PjDoStmt{m, ts, col, beg, t, typed, step}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjDoStmt{+m, +ts, +col, +beg, +t, +typed, +step}:
      X.ps.on((do L.P<X.PV>:
        A : X.PV <- do.ty(typed, step, t, st => ps.run(p, X.PjTerm{2}, L.ROk{X.PvU{}, st}))
        L.P.skip()
        +asg : Bool <- do.asg(typed)
        arrow : Bool <- do.arrow(typed, asg, step)
        X.ps.if(Bool.and(Bool.and(Bool.not(typed), Bool.not(step)), Bool.not(arrow)),
          do.last(m, ts, t),
          st => ps.run(p, X.PjDoBind{m, ts, col, beg, t, typed, step, X.pv.t(A), asg}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjDoBind{+m, +ts, +col, +beg, +t, typed, +step, A, asg}:
      X.ps.on((do L.P<X.PV>:
        vv : X.PV <- do.val(step, t, st => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        L.P.skip()
        _ : Bool <- L.P.take([59])
        +s : C.Sp <- R.P.span(beg)
        +n0 : U32 <- R.P.depth()
        +x : C.Pat <- X.P.bind(do.binder(typed, t))
        f : X.PV <- (s0 => ps.run(p, X.PjDo{m, ts, col}, L.ROk{X.PvU{}, s0}))
        R.P.close(n0)
        do.fin(asg, m, ts, x, X.pv.t(vv), A, X.pv.t(f), s)), pr)

    case 1n+p X.PjIndex{+out, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        ix : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat("]")
        +s : C.Sp <- R.P.span(beg)
        uk : String <- R.P.own_t("U32")
        +u : C.Tm = C.TRef{uk, s, False{}}
        +i : C.Tm <- ns.of(X.pv.t(ix), u)
        L.P.skip()
        nl : Bool <- L.P.nl()
        w : Bool <- idx.set(nl)
        X.ps.if(w,
          st => (do L.P<X.PV>:
            v : X.PV <- (s0 => ps.run(p, X.PjTerm{3}, L.ROk{X.PvU{}, s0}))
            k : String <- R.P.own_t("Array.set")
            (s0 => ps.run(p, X.PjOps{C.tm.app(C.TRef{k, s, False{}}, [u, out, i, X.pv.t(v)], s), beg, lvl}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            k : String <- R.P.own_t("Array.get")
            (s0 => ps.run(p, X.PjOps{C.tm.app(C.TRef{k, s, False{}}, [u, out, i], s), beg, lvl}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjLam{out, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        L.P.mod_cur(L.cur.adv(2n))
        +n0 : U32 <- R.P.depth()
        x : C.Pat <- X.P.bind(out)
        f : X.PV <- (s0 => ps.run(p, X.PjBlock{}, L.ROk{X.PvU{}, s0}))
        R.P.close(n0)
        (s0 => ps.run(p, X.PjOps{lam.of(x, X.pv.t(f)), beg, lvl}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjOp{+o, +gl, +out, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        +n : Nat = T.len(R.op.text(o))
        L.P.mod_cur(L.cur.adv(n))
        +pos : U32 <- L.P.pos()
        +t : C.Sp <- R.P.span2((pos - U32.from_nat(n) : U32), pos)
        +b : X.PV <- (s0 => ps.run(p, X.PjTerm{Bool.pick(U32, R.op.right(o), R.op.prc(o), (R.op.prc(o) + 1 : U32))}, L.ROk{X.PvU{}, s0}))
        +s : C.Sp <- R.P.span(beg)
        L.P.skip()
        +c : L.Cur <- L.P.cur()
        op.tyarg(Bool.and(Bool.and(Nat.is_eq(o, 6n), gl), X.tyarg.bad(L.cur.rest(c))))
        +ty : Bool = Bool.and(Nat.is_eq(o, 6n), Bool.or(T.prefix(L.cur.rest(c), [62]), T.prefix(L.cur.rest(c), [44])))
        X.ps.if(ty,
          st => ps.run(p, X.PjOpTy{out, X.pv.t(b), s, beg, lvl}, L.ROk{X.PvU{}, st}),
          st => (do L.P<X.PV>:
            r : C.Tm <- op.build(o, out, X.pv.t(b), s, t)
            (s0 => ps.run(p, X.PjOps{r, beg, lvl}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjOpTy{out, b, +s, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        k : String <- opty.name(X.tm.vr(out))
        _ : Bool <- L.P.take([44])
        +d : String <- R.P.reso_t(k)
        rest : X.PV <- (s0 => ps.run(p, X.PjArgs{62, Nil{}}, L.ROk{X.PvU{}, s0}))
        xs : List<&2, C.Tm> <- R.P.fill(d, b <> X.pv.ts(rest), s)
        (s0 => ps.run(p, X.PjOps{C.TAdt{d, xs, Nil{}, s}, beg, lvl}, L.ROk{X.PvU{}, s0}))), pr)

    # PjRowN's: a row's patterns not as many as the match's scrutinees
    # (`+e : L.Env <- L.P.env()` and rows.count.fail, PjRow's as it was)
    case 1n+p X.PjRowFail{qs, +n, +qbeg}:
      X.ps.on((do L.P<X.PV>:
        +e : L.Env <- L.P.env()
        rows.count.fail(L.env.txt(e), qs, n, qbeg)), pr)

    # parse_block
    case 1n+p X.PjBlock{}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        c : U32 <- L.P.col()
        b : X.PV <- (s0 => ps.run(p, X.PjBody{(c - 1 : U32)}, L.ROk{X.PvU{}, s0}))
        t : C.Tm <- F.flatten(X.pv.b(b), Nil{})
        return X.PvT{t}), pr)

    # the patterns of a case or a let, in order
    case 1n+p X.PjPats{ts, +names, acc}:
      match ts:
        case Nil{}:
          X.ps.on((L.P.pure(X.PV, X.PvPs{List.reverse(&2, C.Pat, acc)})), pr)
        case Con{+t, r}:
          X.ps.on((X.ps.if(Bool.and(names, Bool.not(Maybe.is_some(&2, String, X.tm.var.k(t)))),
            L.P.err(X.PV, "a name (a parallel or typed let binds names; destructure in its body)", None{}, C.tm.s(t)),
            st => (do L.P<X.PV>:
              x : X.PV <- (s0 => ps.run(p, X.PjPat{t}, L.ROk{X.PvU{}, s0}))
              (s0 => ps.run(p, X.PjPats{r, names, X.pv.p(x) <> acc}, L.ROk{X.PvU{}, s0})))(st))), pr)

    # parse_patt(p, t)
    case 1n+p X.PjPat{t}:
      match t:
        case C.TVar{+k, +i, +s}:
          X.ps.on((do L.P<X.PV>:
            c : String <- R.P.reso_c(k)
            n : U32 <- R.P.ctr_n(c)
            pat.var(U32.is_eq(n, C.NONE()), C.TVar{k, i, s}, k, s)), pr)
        case C.TVr{+k, +i, +s, +r}:
          X.ps.on((do L.P<X.PV>:
            c : String <- R.P.reso_c(k)
            n : U32 <- R.P.ctr_n(c)
            pat.var(U32.is_eq(n, C.NONE()), C.TVr{k, i, s, r}, k, s)), pr)
        case C.TCtr{+k, +xs, +s}:
          X.ps.on((do L.P<X.PV>:
            +n : U32 <- R.P.ctr_n(k)
            X.ps.if(Bool.and(Bool.not(U32.is_eq(n, C.NONE())), U32.is_eq(n, X.tms.len(xs))),
              st => (do L.P<X.PV>:
                ps : X.PV <- (s0 => ps.run(p, X.PjPats{xs, False{}, Nil{}}, L.ROk{X.PvU{}, s0}))
                return X.PvP{C.PCtr{k, X.pv.ps(ps), s}})(st),
              pat.ctr.fail(n, k, s))), pr)
        case C.TNat{v, s}:
          ps.run(p, X.PjPat{X.lit.step(C.TNat{v, s})}, pr)
        case C.TU32{v, s}:
          ps.run(p, X.PjPat{X.lit.step(C.TU32{v, s})}, pr)
        case C.TF32{v, s}:
          ps.run(p, X.PjPat{X.lit.step(C.TF32{v, s})}, pr)
        case C.TStr{v, s}:
          ps.run(p, X.PjPat{X.lit.step(C.TStr{v, s})}, pr)
        case +t:
          X.ps.on((pat.other(C.tm.unapp(t), t)), pr)

    # parse_def(p, u)
    case 1n+p X.PjDef{+u}:
      X.ps.on((do L.P<X.PV>:
        +nm : String <- L.P.name()
        +q : String <- R.P.reso_t(nm)
        +tld : C.Tld <- R.P.tld(q)
        +isl : Bool = tld.law(tld)
        k : String <- def.key(isl, q, nm)
        un : Bool <- L.P.take([63])
        L.P.eat("(")
        L.P.skip()
        tl : Bool <- L.P.at([126])
        def.tilde(Bool.and(isl, tl))
        (s0 => ps.run(p, X.PjDefTele{Bool.or(un, u), nm, k, isl, tld.x(tld)}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjDefTele{+u, +nm, +k, +islaw, +lx}:
      X.ps.on((do L.P<X.PV>:
        +tv : X.PV <- (s0 => ps.run(p, X.PjTele{41, 0, Nil{}}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        +te : List<&2, X.Te> = X.pv.te(tv)
        +tk : U32 = X.pv.tk(tv)
        X.ps.if(islaw,
          st => (do L.P<X.PV>:
            def.fill.chk(X.tele.all_qnt(te), U32.is_lt(X.tele.len(te), lx), lx)
            P.set_tld(k, C.TlDef{X.tele.len(te), lx, False{}, False{}, False{}})
            (s0 => ps.run(p, X.PjDefBody{k, True{}, te, lx, u, C.TEfq{C.NoSp{}}}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            ar : Bool <- L.P.take([45, 62])
            def.arrow(ar, nm)
            rv : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            +T : C.Tm = X.tele.bind(te, X.pv.t(rv))
            X.P.higher(T)
            P.set_tld(k, C.TlDef{X.tele.len(te), tk, False{}, False{}, False{}})
            (s0 => ps.run(p, X.PjDefBody{k, False{}, te, tk, u, T}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjDefBody{+k, +islaw, +te, +x, +u, +T}:
      X.ps.on((do L.P<X.PV>:
        L.P.eat(":")
        imp : Bool <- L.P.at_word("import")
        X.ps.if(imp,
          st => (do L.P<X.PV>:
            def.tpl(U32.is_gt(x, 0))
            P.set_tld(k, C.TlDef{X.tele.len(te), x, False{}, False{}, True{}})
            +c : L.Cur <- L.P.cur()
            fs : List<&2, String> <- def.ffi.go(4294967295n, Nil{})
            P.decl(C.DDef{k, X.tele.len(te), x, T, None{}, u, fs, False{}, islaw})
            return X.PvU{})(st),
          st => (do L.P<X.PV>:
            b : X.PV <- (s0 => ps.run(p, X.PjBody{0}, L.ROk{X.PvU{}, s0}))
            +bd : C.Body = X.pv.b(b)
            t : C.Tm <- F.flatten(bd, X.tele.vars(te))
            v : C.Tm <- X.P.norm.by(H.body.ops(bd), t)
            P.set_tld(k, C.TlDef{X.tele.len(te), x, True{}, False{}, False{}})
            P.decl(C.DDef{k, X.tele.len(te), x, T, Some{v}, u, Nil{}, False{}, islaw})
            return X.PvU{})(st))), pr)

    # type K<params> is Kind: constructors
    case 1n+p X.PjType{}:
      X.ps.on((do L.P<X.PV>:
        nm : String <- L.P.name()
        +k : String <- R.P.fresh(True{}, "a fresh name", nm)
        L.P.skip()
        lt : Bool <- L.P.take([60])
        pv : X.PV <- type.params(lt, st => ps.run(p, X.PjTele{62, 0, Nil{}}, L.ROk{X.PvU{}, st}))
        isw : Bool <- L.P.word("is")
        type.is(isw)
        K : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat(":")
        +te : List<&2, X.Te> = X.pv.te(pv)
        +T : C.Tm = X.tele.bind(te, X.pv.t(K))
        X.P.higher(T)
        P.set_tld(k, C.TlAdt{X.tele.len(te), X.tele.g(te, 0)})
        (s0 => ps.run(p, X.PjTypeCtrs{k, te, T, Nil{}}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjTypeCtrs{+k, +te, +T, +cs}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        c : U32 <- L.P.peek()
        stop : Bool <- type.stop(T.is_head(c))
        X.ps.if(stop,
          st => (do L.P<X.PV>:
            P.decl(C.DAdt{k, X.tele.len(te), X.tele.g(te, 0), T, List.reverse(&2, C.Cn, cs)})
            return X.PvU{})(st),
          st => (do L.P<X.PV>:
            cn : String <- L.P.name()
            +c : String <- R.P.fresh(False{}, "a fresh constructor name", cn)
            L.P.eat("{")
            +n1 : U32 <- R.P.depth()
            fv : X.PV <- (s0 => ps.run(p, X.PjTele{125, 0, Nil{}}, L.ROk{X.PvU{}, s0}))
            +fs : List<&2, X.Te> = X.pv.te(fv)
            +cT : C.Tm = X.tele.bind(List.append(&2, X.Te, te, fs), C.TAdt{k, X.tele.tip(te), Nil{}, C.NoSp{}})
            X.P.higher(cT)
            R.P.close(n1)
            P.set_ctr(c, X.tele.len(fs))
            (s0 => ps.run(p, X.PjTypeCtrs{k, te, T, C.Cn{c, X.tele.len(fs), cT} <> cs}, L.ROk{X.PvU{}, s0})))(st))), pr)

    # law K: clauses, then the claim
    case 1n+p X.PjLaw{}:
      X.ps.on((do L.P<X.PV>:
        nm : String <- L.P.name()
        k : String <- R.P.fresh(True{}, "a fresh name", nm)
        L.P.eat(":")
        (s0 => ps.run(p, X.PjLawCls{k, Nil{}, 0}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjLawCls{+k, +cl, +tc}:
      X.ps.on((do L.P<X.PV>:
        +f : Bool <- L.P.at_word("for")
        e : Bool <- law.exs(f)
        X.ps.if(Bool.or(f, e),
          st => (do L.P<X.PV>:
            +all : Bool <- L.P.word("for")
            law.exs.take(all)
            L.P.skip()
            tl : Bool <- L.P.at([126])
            law.tilde(Bool.and(Bool.and(all, tl), U32.is_lt(tc, U32.from_nat(List.length(&2, X.Cl, cl)))))
            +ct : Bool <- law.ct(all)
            q : C.Q <- law.q(ct, all)
            +beg : U32 <- L.P.pos()
            +c : String <- L.P.name()
            +s : C.Sp <- R.P.span(beg)
            L.P.eat(":")
            A : X.PV <- (s0 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            wh : Bool <- L.P.at_word("where")
            A2 : C.Tm <- law.where(wh, c, s, X.pv.t(A), st2 => ps.run(p, X.PjTerm{1}, L.ROk{X.PvU{}, st2}))
            i : U32 <- R.P.open(c)
            (s0 => ps.run(p, X.PjLawCls{k, X.Cl{all, q, c, i, A2, s} <> cl, Bool.pick(U32, ct, (tc + 1 : U32), tc)}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            bv : X.PV <- (s0 => ps.run(p, X.PjBlock{}, L.ROk{X.PvU{}, s0}))
            ex : String <- R.P.own_t("Exists")
            +cs : List<&2, X.Cl> = List.reverse(&2, X.Cl, cl)
            +T : C.Tm = X.law.type(ex, cs, X.pv.t(bv))
            X.P.higher(T)
            +n : U32 = X.law.n(cs, 0)
            P.set_tld(k, C.TlDef{n, tc, False{}, False{}, False{}})
            P.decl(C.DDef{k, n, tc, T, None{}, False{}, Nil{}, True{}, False{}})
            return X.PvU{})(st))), pr)

    # parse_book: def, @unsafe def, type, law, until the end
    case 1n+p X.PjBook{}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        c : L.Cur <- L.P.cur()
        X.ps.if(List.is_empty(&2, U32, L.cur.rest(c)), L.P.pure(X.PV, X.PvU{}),
          st => (do L.P<X.PV>:
            P.reset()
            at : Bool <- L.P.take([64])
            X.ps.if(at,
              st2 => (do L.P<X.PV>:
                un : Bool <- L.P.word("unsafe")
                book.unsafe(un)
                d : Bool <- L.P.word("def")
                book.def(d)
                _ : X.PV <- (s0 => ps.run(p, X.PjDef{True{}}, L.ROk{X.PvU{}, s0}))
                (s0 => ps.run(p, X.PjBook{}, L.ROk{X.PvU{}, s0})))(st2),
              st2 => (do L.P<X.PV>:
                d : Bool <- L.P.word("def")
                X.ps.if(d,
                  st3 => (do L.P<X.PV>:
                    _ : X.PV <- (s0 => ps.run(p, X.PjDef{False{}}, L.ROk{X.PvU{}, s0}))
                    (s0 => ps.run(p, X.PjBook{}, L.ROk{X.PvU{}, s0})))(st3),
                  st3 => (do L.P<X.PV>:
                    ty : Bool <- L.P.word("type")
                    X.ps.if(ty,
                      st4 => (do L.P<X.PV>:
                        _ : X.PV <- (s0 => ps.run(p, X.PjType{}, L.ROk{X.PvU{}, s0}))
                        (s0 => ps.run(p, X.PjBook{}, L.ROk{X.PvU{}, s0})))(st4),
                      st4 => (do L.P<X.PV>:
                        lw : Bool <- L.P.word("law")
                        X.ps.if(lw,
                          st5 => (do L.P<X.PV>:
                            _ : X.PV <- (s0 => ps.run(p, X.PjLaw{}, L.ROk{X.PvU{}, s0}))
                            (s0 => ps.run(p, X.PjBook{}, L.ROk{X.PvU{}, s0})))(st5),
                          L.P.fail(X.PV, "'def', 'type' or 'law'")))(st4)))(st3)))(st2)))(st))), pr)


    # a hot job: ps.go, then its answer finished
    case 1n+p hj:
      ps.run(p, X.PjDrive{Nil{}}, ps.go(p, hj, pr))

# parse_book(book, dir, src, ns, al)
def parse.book(st: L.St) -> L.R<X.PV>:
  ps.run(4294967295n, X.PjBook{}, L.ROk{X.PvU{}, st})
