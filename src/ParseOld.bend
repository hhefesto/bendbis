import Base
import ./Text.bend as T
import ./Core.bend as C
import ./Lex.bend as L
import ./Res.bend as R
import ./Flat.bend as F
import ./High.bend as H
import ./PHelp.bend as X
import ./Parse.bend as Ps

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# ParseOld: the parser as it was at 55b2d0d (ps.go.old, ps.run.old,
# parse.book.old), the reference LAWS.bend's ps.* laws hold Parse's
# closure-free machine to. Nothing else calls it.
#
# One change: the fuel of each sub-machine it starts (flatten's fl.go,
# parse_term_ns's ns.go, the string's str.go, the foreign paths' def.ffi.go,
# term_higher's hm.go and nu.go, body.ops' ops.go), a constant 4294967295n
# there, is the parameter q here, which parse.book.old sets to that same
# constant. The BendTT kernel unrolls a Nat literal before it runs a match
# on it (cnt(16777215n, 5) runs out of its fuel, cnt(4294967295n, 5) is
# refused), so the laws give q a small one. Parse's helpers it reads are
# Parse's own (Ps.), unchanged; the lifted ones are below.

def flatten.q(+q: Nat, b: C.Body, vars: List<&2, C.Pat>) -> L.P(C.Tm):
  do L.P<C.Tm>:
    r : F.FV <- F.fl.go(q, F.FjBody{b, vars})
    return F.fv.t(r)

def ns.of.q(+q: Nat, tm: C.Tm, h: C.Tm) -> L.P(C.Tm):
  Ps.ns.go(q, Ps.NjT{tm, h})

def str.lit.q(+q: Nat, +beg: U32) -> L.P(X.PV):
  do L.P<X.PV>:
    L.P.bump()
    +c : L.Cur <- L.P.cur()
    cs : List<&2, U32> <- X.str.go(q, Nil{})
    spn : C.Sp <- R.P.span(beg)
    return X.PvT{X.lit.of(cs, spn)}

def tup.ann.q(+q: Nat, an: Bool, out: C.Tm, t: L.P(X.PV)) -> L.P(C.Tm):
  match an:
    case True{}:
      do L.P<C.Tm>:
        T : X.PV <- t
        ns.of.q(q, out, C.tm.head(X.pv.t(T)))
    case False{}:
      L.P.pure(C.Tm, out)

def higher.q(+q: Nat, t: C.Tm) -> L.P(Unit):
  do L.P<Unit>:
    e : L.Env <- L.P.env()
    X.higher.got(H.hm.go(q, L.env.txt(e), H.JH{t, H.EmTip{}}))

def norm.q(+q: Nat, t: C.Tm) -> L.P(C.Tm):
  do L.P<C.Tm>:
    +e : L.Env <- L.P.env()
    X.norm.got(H.hm.go(q, L.env.txt(e), H.JLB{H.hm.go(q, L.env.txt(e), H.JH{t, H.EmTip{}}), 0}))

def nf.at.q(+q: Nat, t: C.Tm, +top: U32) -> H.HR:
  H.nr.r(H.nu.go(q, H.NuT{t, H.Nw{(top - 1 : U32), 6n, 64, Array.new(H.Ne, 6n, H.NeNo{})}, 0}))

def norm.by.q(+q: Nat, ops: Bool, t: C.Tm) -> L.P(C.Tm):
  match ops:
    case True{}:
      norm.q(q, t)
    case False{}:
      do L.P<C.Tm>:
        +e : L.Env <- L.P.env()
        X.norm.got(nf.at.q(q, t, L.env.frs(e)))

def show.low.q(+q: Nat, t: C.Tm) -> L.P(String):
  do L.P<String>:
    +e : L.Env <- L.P.env()
    X.show.low.got(H.hm.go(q, L.env.txt(e), H.JLB{H.hm.go(q, L.env.txt(e), H.JH{t, H.EmTip{}}), 0}))

def pat.other.go.q(+q: Nat, m: Maybe<&2, U32>, isop: Bool, +t: C.Tm) -> L.P(X.PV):
  match m isop:
    case Some{v} _:
      L.P.err(X.PV, "a pattern (a successor takes no spaces: " ++ U32.show(v) ++ "n+p)", None{}, C.tm.s(t))
    case None{} True{}:
      L.P.err(X.PV, "a pattern (a binder or a constructor)", None{}, C.tm.s(t))
    case None{} False{}:
      do L.P<X.PV>:
        o : String <- show.low.q(q, t)
        L.P.err(X.PV, "a pattern (a binder or a constructor)", Some{o}, C.tm.s(t))

def pat.other.q(+q: Nat, hx: C.Tm & List<&2, C.Tm>, +t: C.Tm) -> L.P(X.PV):
  (h, xs) = hx
  +op = Ps.pat.op(h)
  pat.other.go.q(q, Ps.pat.succ(op, xs), H.is_op(op), t)

# The parser, 55b2d0d's
# ---------------------

def ps.go.old(+fuel: Nat, j: X.PJ, pr: L.R<X.PV>) -> L.R<X.PV>:
  match fuel j:
    case 0n _:
      X.ps.throw.on(C.ErRaw{"bendbis: the parser ran out of fuel"}, pr)

    # parse_term(p, lvl): lvl is bend.ts's plus one
    # (`+beg : U32 <- L.P.skip_pos()`, the base, its span, then its ops)
    case 1n+p X.PjTerm{+lvl}:
      match pr:
        case L.ROk{_, st}:
          ps.go.old(p, X.PjTerm1{lvl}, Ps.st.n(L.P.skip_pos.go(st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTerm1{+lvl}:
      match pr:
        case L.ROk{X.PvN{+beg}, st}:
          ps.go.old(p, X.PjTerm2{lvl, beg}, ps.go.old(p, X.PjBase{beg}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    case 1n+p X.PjTerm2{+lvl, +beg}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjTerm2{lvl, beg}, cj, cv, ks, st)
        case L.ROk{b, st}:
          ps.go.old(p, X.PjTermT{lvl}, Ps.st.term.sp(b, R.P.span.go(beg, st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTermT{+lvl}:
      match pr:
        case L.ROk{X.PvT{+t}, st}:
          ps.go.old(p, X.PjOps{t, C.sp.beg(C.tm.s(t)), lvl}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    # (`c : U32 <- L.P.peek()`, then the base by its class)
    case 1n+p X.PjBase{+beg}:
      match pr:
        case L.ROk{_, st}:
          ps.go.old(p, X.PjBaseV{beg}, Ps.st.n(L.P.peek.go(st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjBaseV{+beg}:
      match pr:
        case L.ROk{X.PvN{+c}, st}:
          ps.go.old(p, X.PjBaseC{X.base.cls(c), beg}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    # (`+k : String <- L.P.lexeme()`, then the name by its class)
    case 1n+p X.PjBaseK{+beg}:
      match pr:
        case L.ROk{X.PvS{+k}, st}:
          ps.go.old(p, X.PjName{X.kw.cls(k), k, beg}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    case 1n+p X.PjBaseC{cls, +beg}:
      match cls:
        case 0n:
          match pr:
            case L.ROk{_, st}:
              ps.go.old(p, X.PjBaseK{beg}, Ps.st.s(L.P.lexeme.go(st)))
            case L.RErr{e}:
              L.RErr{e}
        case 1n:
          ps.go.old(p, X.PjNum{beg}, pr)
        case 2n:
          ps.go.old(p, X.PjAll{False{}}, pr)
        case 3n:
          X.ps.esc(X.PjQua{}, pr)
        case 4n:
          ps.go.old(p, X.PjPlus{beg}, pr)
        case 5n:
          X.ps.esc(X.PjMatB{beg}, pr)
        case 6n:
          ps.go.old(p, X.PjRwt{beg}, pr)
        case 7n:
          ps.go.old(p, X.PjBrace{beg}, pr)
        case 8n:
          X.ps.esc(X.PjTupB{beg}, pr)
        case 9n:
          ps.go.old(p, X.PjList{beg}, pr)
        case 10n:
          X.ps.esc(X.PjChr{beg}, pr)
        case 11n:
          X.ps.esc(X.PjStr{beg}, pr)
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
          ps.go.old(p, X.PjDoHead{beg}, pr)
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
              ps.go.old(p, X.PjNameZ{k, beg}, Ps.st.z(L.P.take.go([123], st)))
            case L.RErr{e}:
              L.RErr{e}

    case 1n+p X.PjNameZ{+k, +beg}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          ps.go.old(p, X.PjCtr{k}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvZ{False{}}, st}:
          Ps.name.var.sp(k, R.P.span.go(beg, st))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    # (`xs : X.PV <-` its args, `c : String <- R.P.reso_c(k)`)
    case 1n+p X.PjCtr{+k}:
      ps.go.old(p, X.PjCtr2{k}, ps.go.old(p, X.PjArgs{125, Nil{}}, pr))

    case 1n+p X.PjCtr2{+k}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjCtr2{k}, cj, cv, ks, st)
        case L.ROk{xs, st}:
          Ps.st.ctr(xs, R.P.reso.go(False{}, k, st))
        case L.RErr{e}:
          L.RErr{e}

    # parse_term_ops(p, tm, beg, lvl)
    # (`L.P.skip()`, `c : L.Cur <- L.P.cur()`, then by X.ops.next(c, lvl))
    case 1n+p X.PjOps{out, +beg, +lvl}:
      match pr:
        case L.ROk{_, st}:
          ps.go.old(p, X.PjOpsGo{out, beg, lvl}, Ps.st.ops(lvl, st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjOpsGo{out, +beg, +lvl}:
      match pr:
        case L.ROk{X.PvOp{X.OpStop{}}, st}:
          L.ROk{X.PvT{out}, st}
        case L.ROk{X.PvOp{X.OpCall{}}, st}:
          ps.go.old(p, X.PjCall{out, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvOp{X.OpIndex{}}, st}:
          ps.go.old(p, X.PjIndex{out, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvOp{X.OpLam{}}, st}:
          ps.go.old(p, X.PjLam{out, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvOp{X.OpInfix{o, gl}}, st}:
          ps.go.old(p, X.PjOp{o, gl, out, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    # a term from a step's value, then its ops
    case 1n+p X.PjOpsT{+beg, +lvl}:
      match pr:
        case L.ROk{X.PvT{t}, st}:
          ps.go.old(p, X.PjOps{t, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    # (`+o : C.Tm = Ps.call.unvar(out)`, `bang : Bool <- L.P.at([33])`)
    case 1n+p X.PjCall{out, +beg, +lvl}:
      match pr:
        case L.ROk{_, st}:
          ps.go.old(p, X.PjCallZ{Ps.call.unvar(out), beg, lvl}, Ps.st.z(L.P.at.go([33], st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjCallZ{+o, +beg, +lvl}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          X.ps.esc(X.PjBang{o, beg, lvl}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvZ{False{}}, st}:
          ps.go.old(p, X.PjCallX{o, beg, lvl}, Ps.st.call(o, st))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    case 1n+p X.PjCallX{o, +beg, +lvl}:
      match pr:
        case L.ROk{X.PvN{x}, st}:
          ps.go.old(p, X.PjTpl{o, beg, lvl, x, Nil{}}, L.ROk{X.PvU{}, st})
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    # (`tl : Bool <- L.P.at([126])`: a ~ argument when x > 0 and tl, else
    # the args, `+s : C.Sp <- R.P.span(beg)`, the call, its ops)
    case 1n+p X.PjTpl{+out, +beg, +lvl, +x, +ts}:
      match pr:
        case L.ROk{_, st}:
          ps.go.old(p, X.PjTplZ{out, beg, lvl, x, ts}, Ps.st.tpl.z(x, L.P.at.go([126], st)))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjTplZ{+out, +beg, +lvl, +x, +ts}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          X.ps.esc(X.PjTilde{out, beg, lvl, x, ts}, L.ROk{X.PvU{}, st})
        case L.ROk{X.PvZ{False{}}, st}:
          ps.go.old(p, X.PjTplA{out, beg, lvl, ts}, ps.go.old(p, X.PjArgs{41, Nil{}}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    case 1n+p X.PjTplA{out, +beg, +lvl, ts}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjTplA{out, beg, lvl, ts}, cj, cv, ks, st)
        case L.ROk{xs, st}:
          ps.go.old(p, X.PjOpsT{beg, lvl}, Ps.st.tpl.app(out, ts, xs, R.P.span.go(beg, st)))
        case L.RErr{e}:
          L.RErr{e}

    # parse_term_args(p, close)
    # (`L.P.skip()`, `z : Bool <- L.P.take([close])`: the end, else a term,
    # `L.P.skip()`, `_ : Bool <- L.P.take([44])`, and the rest)
    case 1n+p X.PjArgs{+close, acc}:
      match pr:
        case L.ROk{_, st}:
          ps.go.old(p, X.PjArgsZ{close, acc}, Ps.st.skip_take([close], st))
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjArgsZ{+close, acc}:
      match pr:
        case L.ROk{X.PvZ{True{}}, st}:
          L.ROk{X.PvTs{List.reverse(&2, C.Tm, acc)}, st}
        case L.ROk{X.PvZ{False{}}, st}:
          ps.go.old(p, X.PjArgsX{close, acc}, ps.go.old(p, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        case L.RErr{e}:
          L.RErr{e}
        case L.ROk{v, st}:
          Ps.st.bug(v, st)

    case 1n+p X.PjArgsX{+close, acc}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks}, st}:
          X.ps.wait(X.PjArgsX{close, acc}, cj, cv, ks, st)
        case L.ROk{x, st}:
          ps.go.old(p, X.PjArgs{close, X.pv.t(x) <> acc}, Ps.st.sep(st))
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
def ps.run.old(+fuel: Nat, +qf: Nat, j: X.PJ, pr: L.R<X.PV>) -> L.R<X.PV>:
  match fuel j:
    case 0n _:
      X.ps.throw.on(C.ErRaw{"bendbis: the parser ran out of fuel"}, pr)

    # ps.go's answer: a cold job it handed back runs, then the frames that
    # wait on it (innermost first); an answer passes the frames in order
    case 1n+p X.PjDrive{Nil{}}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks2}, st}:
          ps.run.old(p, qf, X.PjDrive{ks2}, ps.run.old(p, qf, cj, L.ROk{cv, st}))
        case L.ROk{v, st}:
          L.ROk{v, st}
        case L.RErr{e}:
          L.RErr{e}

    case 1n+p X.PjDrive{Con{f, t}}:
      match pr:
        case L.ROk{X.PvCold{cj, cv, ks2}, st}:
          ps.run.old(p, qf, X.PjDrive{X.pj.cat(ks2, f <> t)}, ps.run.old(p, qf, cj, L.ROk{cv, st}))
        case L.ROk{v, st}:
          ps.run.old(p, qf, X.PjDrive{t}, ps.go.old(p, f, L.ROk{v, st}))
        case L.RErr{e}:
          L.RErr{e}

    # PjBaseC's and PjName's cold classes
    case 1n+p X.PjQua{}:
      X.ps.on((do L.P<X.PV>:
        c : U32 <- L.P.ahead(1)
        Ps.amp.qua(Ps.quas.of(c), st => ps.run.old(p, qf, X.PjAll{True{}}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjMatB{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        L.P.eat("{")
        (s0 => ps.run.old(p, qf, X.PjMat{beg, Nil{}}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjTupB{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        (s0 => ps.run.old(p, qf, X.PjTup{beg}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjChr{+beg}:
      X.ps.on((Ps.chr.lit(beg)), pr)

    case 1n+p X.PjStr{+beg}:
      X.ps.on((str.lit.q(qf, beg)), pr)

    case 1n+p X.PjHole{}:
      X.ps.on((Ps.hole.lit()), pr)

    # PjCallZ's bang call and PjTplZ's ~ argument
    case 1n+p X.PjBang{+o, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        b : C.Tm <- Ps.call.bang(o)
        (s0 => ps.run.old(p, qf, X.PjOps{b, beg, lvl}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjTilde{+out, +beg, +lvl, +x, +ts}:
      X.ps.on((do L.P<X.PV>:
        Ps.tpl.full(U32.is_eq(X.tms.len(ts), x), out, x)
        L.P.bump()
        a : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        _ : Bool <- L.P.take([44])
        L.P.skip()
        (s0 => ps.run.old(p, qf, X.PjTpl{out, beg, lvl, x, X.pv.t(a) <> ts}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjParen{}:
      X.ps.on((do L.P<X.PV>:
        L.P.eat("(")
        g : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat(")")
        return X.PvT{C.TTyp{X.pv.t(g), C.NoSp{}}}), pr)

    case 1n+p X.PjNum{+beg}:
      X.ps.on((do L.P<X.PV>:
        +c : L.Cur <- L.P.cur()
        +nm : X.Nm = X.num.read(L.cur.rest(c))
        L.P.mod_cur(L.cur.adv(Ps.num.len(nm)))
        Ps.num.go(Ps.num.kind(nm), nm, beg, st => ps.run.old(p, qf, X.PjNumPlus{Ps.num.val(nm), beg}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjNumPlus{+n, +beg}:
      X.ps.on((do L.P<X.PV>:
        out : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        spn : C.Sp <- R.P.span(beg)
        Ps.num.nat.plus(X.pv.t(out), n, spn)), pr)

    # parse_term_all(p, exi)
    case 1n+p X.PjAll{+exi}:
      X.ps.on((do L.P<X.PV>:
        +beg : U32 <- L.P.pos()
        L.P.bump()
        q : C.Q <- Ps.all.quant(exi)
        +k : String <- L.P.name()
        L.P.eat(":")
        A : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{2}, L.ROk{X.PvU{}, s0}))
        L.P.eat("->")
        +n0 : U32 <- R.P.depth()
        i : U32 <- R.P.open(k)
        B : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        R.P.close(n0)
        Ps.all.fin(exi, q, k, i, X.pv.t(A), X.pv.t(B), beg)), pr)

    # + D: a reusable binder's mark, or a datatype's leading quantities at &2
    case 1n+p X.PjPlus{+beg}:
      X.ps.on((do L.P<X.PV>:
        +c : L.Cur <- L.P.cur()
        L.P.bump()
        +r : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{13}, L.ROk{X.PvU{}, s0}))
        +s : C.Sp <- R.P.span(beg)
        +t : C.Tm = X.pv.t(r)
        +k : String <- Ps.plus.key(t)
        +tld : C.Tld <- R.P.tld(k)
        Ps.plus.fin(t, s, beg, L.cur.prev(c), k, tld)), pr)

    # \{K: h; ...; tail}
    case 1n+p X.PjMat{+beg, +arms}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        z : Bool <- L.P.take([125])
        X.ps.if(z, Ps.mat.end(beg, arms, C.TEfq{C.NoSp{}}), st => ps.run.old(p, qf, X.PjMatArm{beg, arms}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjMatArm{+beg, +arms}:
      X.ps.on((do L.P<X.PV>:
        tv : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        +t : C.Tm = X.pv.t(tv)
        +nm : Maybe<&2, String> = X.tm.vr(t)
        z : Bool <- Ps.mat.colon(Maybe.is_some(&2, String, nm))
        X.ps.if(z,
          st => (do L.P<X.PV>:
            h : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            c : String <- R.P.reso_c(Maybe.default(&2, String, nm, ""))
            L.P.skip()
            _ : Bool <- L.P.take([59])
            (s0 => ps.run.old(p, qf, X.PjMat{beg, X.Am{c, X.pv.t(h)} <> arms}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            L.P.skip()
            _ : Bool <- L.P.take([59])
            L.P.eat("}")
            Ps.mat.end(beg, arms, t))(st))), pr)

    # %e@E : P; f
    case 1n+p X.PjRwt{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        e0 : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        at : Bool <- L.P.take([64])
        +t : C.Tm = X.pv.t(e0)
        X.ps.if(at,
          st => (do L.P<X.PV>:
            +k : String <- Ps.rwt.name(X.tm.var.k(t))
            e : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            (s0 => ps.run.old(p, qf, X.PjRwt2{beg, t, k, X.pv.t(e)}, L.ROk{X.PvU{}, s0})))(st),
          st => ps.run.old(p, qf, X.PjRwt2{beg, t, "", t}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjRwt2{+beg, e0, +k, e}:
      X.ps.on((do L.P<X.PV>:
        L.P.eat(":")
        +n0 : U32 <- R.P.depth()
        +xi : U32 <- R.P.fresh_index()
        R.P.push("_", xi)
        ei : U32 <- R.P.open(k)
        P : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        R.P.close(n0)
        L.P.skip()
        _ : Bool <- L.P.take([59])
        f : X.PV <- (s0 => ps.run.old(p, qf, X.PjBlock{}, L.ROk{X.PvU{}, s0}))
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
            a : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            ne : Bool <- L.P.take([33, 61])
            pos : U32 <- L.P.pos()
            ns : C.Sp <- R.P.span((pos - 2 : U32))
            (s0 => ps.run.old(p, qf, X.PjBrace2{beg, X.pv.t(a), ne, ns}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjBrace2{+beg, a, +ne, ns}:
      X.ps.on((do L.P<X.PV>:
        eq : Bool <- Ps.brace.eq(ne)
        b : Maybe<&2, C.Tm> <- Ps.brace.b(Bool.or(ne, eq), st => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        L.P.eat(":")
        T : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat("}")
        Ps.brace.fin(b, ne, a, X.pv.t(T), ns, beg)), pr)

    # ( body ), (a, b, ..), (x : T)
    case 1n+p X.PjTup{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        c : U32 <- L.P.col()
        b : X.PV <- (s0 => ps.run.old(p, qf, X.PjBody{(c - 1 : U32)}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        +bd : C.Body = X.pv.b(b)
        cm : Bool <- Ps.tup.comma(Ps.body.is_term(bd))
        X.ps.if(cm,
          st => (do L.P<X.PV>:
            rest : X.PV <- (s0 => ps.run.old(p, qf, X.PjTup{beg}, L.ROk{X.PvU{}, s0}))
            k : String <- R.P.own_c("Tuple")
            s : C.Sp <- R.P.span(beg)
            return X.PvT{C.TCtr{k, [Ps.body.term(bd), X.pv.t(rest)], s}})(st),
          st => (do L.P<X.PV>:
            out : C.Tm <- flatten.q(qf, bd, Nil{})
            an : Bool <- L.P.take([58])
            o2 : C.Tm <- tup.ann.q(qf, an, out, st2 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, st2}))
            L.P.eat(")")
            return X.PvT{o2})(st))), pr)

    # [a, b], [x : T*n], [x : T^d]
    case 1n+p X.PjList{+beg}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        L.P.skip()
        e : Bool <- L.P.at([93])
        X.ps.if(e,
          st => ps.run.old(p, qf, X.PjArgsList{beg, Nil{}}, L.ROk{X.PvU{}, st}),
          st => (do L.P<X.PV>:
            +x : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            col : Bool <- L.P.take([58])
            X.ps.if(col, st2 => ps.run.old(p, qf, X.PjArr{beg, X.pv.t(x)}, L.ROk{X.PvU{}, st2}), st2 => (do L.P<X.PV>:
              _ : Bool <- L.P.take([44])
              (s0 => ps.run.old(p, qf, X.PjArgsList{beg, [X.pv.t(x)]}, L.ROk{X.PvU{}, s0})))(st2)))(st))), pr)

    case 1n+p X.PjArr{+beg, x}:
      X.ps.on((do L.P<X.PV>:
        Tv : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{13}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        +cnt : Bool <- L.P.take([42])
        Ps.arr.caret(cnt)
        n : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat("]")
        +s : C.Sp <- R.P.span(beg)
        +T : C.Tm = X.pv.t(Tv)
        x0 : C.Tm <- ns.of.q(qf, x, C.tm.head(T))
        d : C.Tm <- Ps.arr.depth(cnt, X.pv.t(n))
        k : String <- R.P.own_t("Array.new")
        return X.PvT{C.TApp{C.TApp{C.TApp{C.TRef{k, s, False{}}, T, s}, d, s}, x0, s}}), pr)

    case 1n+p X.PjArgsList{+beg, xs}:
      X.ps.on((do L.P<X.PV>:
        ys : X.PV <- (s0 => ps.run.old(p, qf, X.PjArgs{93, List.reverse(&2, C.Tm, xs)}, L.ROk{X.PvU{}, s0}))
        +spn : C.Sp <- R.P.span(beg)
        +con : String <- R.P.own_c("Con")
        nil : String <- R.P.own_c("Nil")
        return X.PvT{Ps.list.build(X.pv.ts(ys), con, spn, C.TCtr{nil, Nil{}, spn})}), pr)

    # do M<ts..>: statements
    case 1n+p X.PjDoHead{+beg}:
      X.ps.on((do L.P<X.PV>:
        +m : String <- L.P.name()
        L.P.skip()
        lt : Bool <- L.P.take([60])
        Ps.do.lt(lt, m)
        +k : String <- R.P.reso_t(m)
        xs : X.PV <- (s0 => ps.run.old(p, qf, X.PjArgs{62, Nil{}}, L.ROk{X.PvU{}, s0}))
        s : C.Sp <- R.P.span(beg)
        ts : List<&2, C.Tm> <- R.P.fill(k, X.pv.ts(xs), s)
        L.P.eat(":")
        L.P.skip()
        c : U32 <- L.P.col()
        (s0 => ps.run.old(p, qf, X.PjDo{m, ts, c}, L.ROk{X.PvU{}, s0}))), pr)

    # parse_term_do_stmt(p, m, ts, col)
    case 1n+p X.PjDo{+m, +ts, +col}:
      X.ps.on((do L.P<X.PV>:
        +beg : U32 <- L.P.skip_pos()
        r : Bool <- L.P.word("return")
        X.ps.if(r,
          st => (do L.P<X.PV>:
            e : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            R.P.do_end()
            s : C.Sp <- R.P.span(beg)
            t : C.Tm <- R.P.call(m ++ ".pure", List.append(&2, C.Tm, ts, [X.pv.t(e)]), s)
            return X.PvT{t})(st),
          st => (do L.P<X.PV>:
            tv : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            +t : C.Tm = X.pv.t(tv)
            +typed : Bool <- Ps.do.typed(Maybe.is_some(&2, String, X.tm.var.k(t)))
            step : Bool <- Ps.do.step(typed, col)
            (s0 => ps.run.old(p, qf, X.PjDoStmt{m, ts, col, beg, t, typed, step}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjDoStmt{+m, +ts, +col, +beg, +t, +typed, +step}:
      X.ps.on((do L.P<X.PV>:
        A : X.PV <- Ps.do.ty(typed, step, t, st => ps.run.old(p, qf, X.PjTerm{2}, L.ROk{X.PvU{}, st}))
        L.P.skip()
        +asg : Bool <- Ps.do.asg(typed)
        arrow : Bool <- Ps.do.arrow(typed, asg, step)
        X.ps.if(Bool.and(Bool.and(Bool.not(typed), Bool.not(step)), Bool.not(arrow)),
          Ps.do.last(m, ts, t),
          st => ps.run.old(p, qf, X.PjDoBind{m, ts, col, beg, t, typed, step, X.pv.t(A), asg}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjDoBind{+m, +ts, +col, +beg, +t, typed, +step, A, asg}:
      X.ps.on((do L.P<X.PV>:
        vv : X.PV <- Ps.do.val(step, t, st => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        L.P.skip()
        _ : Bool <- L.P.take([59])
        +s : C.Sp <- R.P.span(beg)
        +n0 : U32 <- R.P.depth()
        +x : C.Pat <- X.P.bind(Ps.do.binder(typed, t))
        f : X.PV <- (s0 => ps.run.old(p, qf, X.PjDo{m, ts, col}, L.ROk{X.PvU{}, s0}))
        R.P.close(n0)
        Ps.do.fin(asg, m, ts, x, X.pv.t(vv), A, X.pv.t(f), s)), pr)

    case 1n+p X.PjIndex{+out, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        L.P.bump()
        ix : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat("]")
        +s : C.Sp <- R.P.span(beg)
        uk : String <- R.P.own_t("U32")
        +u : C.Tm = C.TRef{uk, s, False{}}
        +i : C.Tm <- ns.of.q(qf, X.pv.t(ix), u)
        L.P.skip()
        nl : Bool <- L.P.nl()
        w : Bool <- Ps.idx.set(nl)
        X.ps.if(w,
          st => (do L.P<X.PV>:
            v : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{3}, L.ROk{X.PvU{}, s0}))
            k : String <- R.P.own_t("Array.set")
            (s0 => ps.run.old(p, qf, X.PjOps{C.tm.app(C.TRef{k, s, False{}}, [u, out, i, X.pv.t(v)], s), beg, lvl}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            k : String <- R.P.own_t("Array.get")
            (s0 => ps.run.old(p, qf, X.PjOps{C.tm.app(C.TRef{k, s, False{}}, [u, out, i], s), beg, lvl}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjLam{out, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        L.P.mod_cur(L.cur.adv(2n))
        +n0 : U32 <- R.P.depth()
        x : C.Pat <- X.P.bind(out)
        f : X.PV <- (s0 => ps.run.old(p, qf, X.PjBlock{}, L.ROk{X.PvU{}, s0}))
        R.P.close(n0)
        (s0 => ps.run.old(p, qf, X.PjOps{Ps.lam.of(x, X.pv.t(f)), beg, lvl}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjOp{+o, +gl, +out, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        +n : Nat = T.len(R.op.text(o))
        L.P.mod_cur(L.cur.adv(n))
        +pos : U32 <- L.P.pos()
        +t : C.Sp <- R.P.span2((pos - U32.from_nat(n) : U32), pos)
        +b : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{Bool.pick(U32, R.op.right(o), R.op.prc(o), (R.op.prc(o) + 1 : U32))}, L.ROk{X.PvU{}, s0}))
        +s : C.Sp <- R.P.span(beg)
        L.P.skip()
        +c : L.Cur <- L.P.cur()
        Ps.op.tyarg(Bool.and(Bool.and(Nat.is_eq(o, 6n), gl), X.tyarg.bad(L.cur.rest(c))))
        +ty : Bool = Bool.and(Nat.is_eq(o, 6n), Bool.or(T.prefix(L.cur.rest(c), [62]), T.prefix(L.cur.rest(c), [44])))
        X.ps.if(ty,
          st => ps.run.old(p, qf, X.PjOpTy{out, X.pv.t(b), s, beg, lvl}, L.ROk{X.PvU{}, st}),
          st => (do L.P<X.PV>:
            r : C.Tm <- Ps.op.build(o, out, X.pv.t(b), s, t)
            (s0 => ps.run.old(p, qf, X.PjOps{r, beg, lvl}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjOpTy{out, b, +s, +beg, +lvl}:
      X.ps.on((do L.P<X.PV>:
        k : String <- Ps.opty.name(X.tm.vr(out))
        _ : Bool <- L.P.take([44])
        +d : String <- R.P.reso_t(k)
        rest : X.PV <- (s0 => ps.run.old(p, qf, X.PjArgs{62, Nil{}}, L.ROk{X.PvU{}, s0}))
        xs : List<&2, C.Tm> <- R.P.fill(d, b <> X.pv.ts(rest), s)
        (s0 => ps.run.old(p, qf, X.PjOps{C.TAdt{d, xs, Nil{}, s}, beg, lvl}, L.ROk{X.PvU{}, s0}))), pr)

    # parse_terms
    case 1n+p X.PjTerms{acc}:
      X.ps.on((do L.P<X.PV>:
        x : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        z : Bool <- L.P.take([58])
        +acc2 : List<&2, C.Tm> = X.pv.t(x) <> acc
        X.ps.if(z, L.P.pure(X.PV, X.PvTs{List.reverse(&2, C.Tm, acc2)}),
          st => (do L.P<X.PV>:
            _ : Bool <- L.P.take([44])
            (s0 => ps.run.old(p, qf, X.PjTerms{acc2}, L.ROk{X.PvU{}, s0})))(st))), pr)

    # parse_block
    case 1n+p X.PjBlock{}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        c : U32 <- L.P.col()
        b : X.PV <- (s0 => ps.run.old(p, qf, X.PjBody{(c - 1 : U32)}, L.ROk{X.PvU{}, s0}))
        t : C.Tm <- flatten.q(qf, X.pv.b(b), Nil{})
        return X.PvT{t}), pr)

    # parse_body(p, col)
    case 1n+p X.PjBody{+col}:
      X.ps.on((do L.P<X.PV>:
        +beg : U32 <- L.P.skip_pos()
        +bcol : U32 <- L.P.col()
        m : Bool <- L.P.word("match")
        X.ps.if(m, st => ps.run.old(p, qf, X.PjMatch{col, beg}, L.ROk{X.PvU{}, st}), st => ps.run.old(p, qf, X.PjLocal{col, beg, bcol}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjMatch{+col, +beg}:
      X.ps.on((do L.P<X.PV>:
        es : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerms{Nil{}}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        c : U32 <- L.P.col()
        (s0 => ps.run.old(p, qf, X.PjRows{col, c, X.pv.ts(es), beg, Nil{}}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjRows{+col, +ccol, +es, +beg, +acc}:
      X.ps.on((do L.P<X.PV>:
        z : Bool <- Ps.rows.cond(col, ccol)
        X.ps.if(z, st => ps.run.old(p, qf, X.PjRow{col, ccol, es, beg, acc}, L.ROk{X.PvU{}, st}),
          st => (do L.P<X.PV>:
            s : C.Sp <- R.P.span(beg)
            return X.PvB{C.BMat{es, List.reverse(&2, C.Row, acc), s}})(st))), pr)

    case 1n+p X.PjRow{+col, +ccol, +es, +beg, +acc}:
      X.ps.on((do L.P<X.PV>:
        +rcol : U32 <- L.P.col()
        _ : Bool <- L.P.word("case")
        +qbeg : U32 <- L.P.skip_pos()
        qv : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerms{Nil{}}, L.ROk{X.PvU{}, s0}))
        +qs : List<&2, C.Tm> = X.pv.ts(qv)
        +e : L.Env <- L.P.env()
        X.ps.if(U32.is_eq(X.tms.len(qs), X.tms.len(es)),
          st => (do L.P<X.PV>:
            +n0 : U32 <- R.P.depth()
            pp : X.PV <- (s0 => ps.run.old(p, qf, X.PjPats{qs, False{}, Nil{}}, L.ROk{X.PvU{}, s0}))
            f : X.PV <- (s0 => ps.run.old(p, qf, X.PjBody{rcol}, L.ROk{X.PvU{}, s0}))
            R.P.close(n0)
            (s0 => ps.run.old(p, qf, X.PjRows{col, ccol, es, beg, C.Row{X.pv.ps(pp), X.pv.b(f)} <> acc}, L.ROk{X.PvU{}, s0})))(st),
          Ps.rows.count.fail(L.env.txt(e), qs, X.tms.len(es), qbeg))), pr)

    case 1n+p X.PjLocal{+col, +beg, +bcol}:
      X.ps.on((do L.P<X.PV>:
        neg : Bool <- L.P.take([45])
        X.ps.if(neg,
          st => (do L.P<X.PV>:
            k : String <- L.P.name()
            s : C.Sp <- R.P.span(beg)
            L.P.skip()
            (s0 => ps.run.old(p, qf, X.PjLocalTs{col, beg, bcol, C.QN{}, [C.TVar{k, 0, s}]}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            t : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            (s0 => ps.run.old(p, qf, X.PjLocalTs{col, beg, bcol, C.QL{}, [X.pv.t(t)]}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjLocalTs{+col, +beg, +bcol, +q, +ts}:
      X.ps.on((do L.P<X.PV>:
        z : Bool <- Ps.local.more(q)
        X.ps.if(z,
          st => (do L.P<X.PV>:
            t : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            (s0 => ps.run.old(p, qf, X.PjLocalTs{col, beg, bcol, q, X.pv.t(t) <> ts}, L.ROk{X.PvU{}, s0})))(st),
          st => ps.run.old(p, qf, X.PjLocalT{col, beg, bcol, q, List.reverse(&2, C.Tm, ts)}, L.ROk{X.PvU{}, st}))), pr)

    case 1n+p X.PjLocalT{+col, +beg, +bcol, +q, +ts}:
      X.ps.on((do L.P<X.PV>:
        +at : U32 <- L.P.pos()
        +hs : U32 <- R.P.hols()
        +c0 : L.Cur <- L.P.cur()
        colon : Bool <- L.P.at([58])
        seen : Bool <- R.P.ann_has(at)
        X.ps.if(Bool.and(Bool.and(U32.is_eq(X.tms.len(ts), 1), colon), Bool.not(seen)),
          st => (do L.P<X.PV>:
            L.P.bump()
            T : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            L.P.skip()
            eq : Bool <- L.P.at([61])
            X.ps.if(eq,
              st2 => ps.run.old(p, qf, X.PjLocalU{col, beg, bcol, q, ts, Some{X.pv.t(T)}}, L.ROk{X.PvU{}, st2}),
              st2 => (do L.P<X.PV>:
                R.P.ann_add(at)
                L.P.set_cur(c0)
                R.P.set_hols(hs)
                (s0 => ps.run.old(p, qf, X.PjLocalU{col, beg, bcol, q, ts, None{}}, L.ROk{X.PvU{}, s0})))(st2)))(st),
          st => (do L.P<X.PV>:
            L.P.skip()
            (s0 => ps.run.old(p, qf, X.PjLocalU{col, beg, bcol, q, ts, None{}}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjLocalU{+col, +beg, +bcol, +q, +ts, +T}:
      X.ps.on((do L.P<X.PV>:
        +eq : Bool <- L.P.at([61])
        +eqeq : Bool <- L.P.at([61, 61])
        X.ps.if(Bool.and(Bool.and(Bool.not(Ps.maybe.is(T)), C.q.is_lone(q)), Bool.and(U32.is_eq(X.tms.len(ts), 1), Bool.not(Bool.and(eq, Bool.not(eqeq))))),
          st => (do L.P<X.PV>:
            +w : Maybe<&2, C.Tm> <- X.P.term_write(Ps.tms.first(ts), beg)
            +t : C.Tm = Ps.tms.first(ts)
            more : Bool <- Ps.local.write.more(Ps.maybe.is(w), bcol)
            (s0 => ps.run.old(p, qf, X.PjLocalW{col, beg, q, t, w, more}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            e : L.Env <- L.P.env()
            Ps.local.plus(X.plus.first(L.env.txt(e), List.drop(&2, C.Tm, ts, 1n)), Bool.or(Bool.not(eq), eqeq))
            L.P.eat("=")
            vs : List<&2, C.Tm> <- Ps.local.typed(T, beg, st2 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, st2}))
            (s0 => ps.run.old(p, qf, X.PjLocalV{col, beg, q, ts, T, vs}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjLocalW{+col, +beg, +q, +t, w, more}:
      match w more:
        case Some{v} True{}:
          ps.run.old(p, qf, X.PjLocalV{col, beg, q, [v], None{}, [t]}, pr)
        case _ _:
          X.ps.on((L.P.pure(X.PV, X.PvB{C.BTm{t}})), pr)

    case 1n+p X.PjLocalV{+col, +beg, +q, +ts, +T, +vs}:
      X.ps.on((X.ps.if(U32.is_lt(X.tms.len(vs), X.tms.len(ts)),
        st => (do L.P<X.PV>:
          v : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
          (s0 => ps.run.old(p, qf, X.PjLocalV{col, beg, q, ts, T, X.pv.t(v) <> vs}, L.ROk{X.PvU{}, s0})))(st),
        st => (do L.P<X.PV>:
          L.P.skip()
          _ : Bool <- L.P.take([59])
          +n0 : U32 <- R.P.depth()
          ks : X.PV <- (s0 => ps.run.old(p, qf, X.PjPats{ts, Bool.or(U32.is_gt(X.tms.len(ts), 1), Ps.maybe.is(T)), Nil{}}, L.ROk{X.PvU{}, s0}))
          f : X.PV <- (s0 => ps.run.old(p, qf, X.PjBody{col}, L.ROk{X.PvU{}, s0}))
          R.P.close(n0)
          return X.PvB{C.BLoc{X.pv.ps(ks), q, List.reverse(&2, C.Tm, vs), X.pv.b(f)}})(st))), pr)

    # the patterns of a case or a let, in order
    case 1n+p X.PjPats{ts, +names, acc}:
      match ts:
        case Nil{}:
          X.ps.on((L.P.pure(X.PV, X.PvPs{List.reverse(&2, C.Pat, acc)})), pr)
        case Con{+t, r}:
          X.ps.on((X.ps.if(Bool.and(names, Bool.not(Maybe.is_some(&2, String, X.tm.var.k(t)))),
            L.P.err(X.PV, "a name (a parallel or typed let binds names; destructure in its body)", None{}, C.tm.s(t)),
            st => (do L.P<X.PV>:
              x : X.PV <- (s0 => ps.run.old(p, qf, X.PjPat{t}, L.ROk{X.PvU{}, s0}))
              (s0 => ps.run.old(p, qf, X.PjPats{r, names, X.pv.p(x) <> acc}, L.ROk{X.PvU{}, s0})))(st))), pr)

    # parse_patt(p, t)
    case 1n+p X.PjPat{t}:
      match t:
        case C.TVar{+k, +i, +s}:
          X.ps.on((do L.P<X.PV>:
            c : String <- R.P.reso_c(k)
            n : U32 <- R.P.ctr_n(c)
            Ps.pat.var(U32.is_eq(n, C.NONE()), C.TVar{k, i, s}, k, s)), pr)
        case C.TVr{+k, +i, +s, +r}:
          X.ps.on((do L.P<X.PV>:
            c : String <- R.P.reso_c(k)
            n : U32 <- R.P.ctr_n(c)
            Ps.pat.var(U32.is_eq(n, C.NONE()), C.TVr{k, i, s, r}, k, s)), pr)
        case C.TCtr{+k, +xs, +s}:
          X.ps.on((do L.P<X.PV>:
            +n : U32 <- R.P.ctr_n(k)
            X.ps.if(Bool.and(Bool.not(U32.is_eq(n, C.NONE())), U32.is_eq(n, X.tms.len(xs))),
              st => (do L.P<X.PV>:
                ps : X.PV <- (s0 => ps.run.old(p, qf, X.PjPats{xs, False{}, Nil{}}, L.ROk{X.PvU{}, s0}))
                return X.PvP{C.PCtr{k, X.pv.ps(ps), s}})(st),
              Ps.pat.ctr.fail(n, k, s))), pr)
        case C.TNat{v, s}:
          ps.run.old(p, qf, X.PjPat{X.lit.step(C.TNat{v, s})}, pr)
        case C.TU32{v, s}:
          ps.run.old(p, qf, X.PjPat{X.lit.step(C.TU32{v, s})}, pr)
        case C.TF32{v, s}:
          ps.run.old(p, qf, X.PjPat{X.lit.step(C.TF32{v, s})}, pr)
        case C.TStr{v, s}:
          ps.run.old(p, qf, X.PjPat{X.lit.step(C.TStr{v, s})}, pr)
        case +t:
          X.ps.on((pat.other.q(qf, C.tm.unapp(t), t)), pr)

    # parse_tele(p, close, tk)
    case 1n+p X.PjTele{+close, +tk, +te}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        z : Bool <- L.P.take([close])
        X.ps.if(z, L.P.pure(X.PV, X.PvTe{List.reverse(&2, X.Te, te), tk}),
          st => (do L.P<X.PV>:
            tl : Bool <- L.P.at([126])
            Ps.tele.tilde(Bool.and(Bool.and(U32.is_eq(close, 41), tl), U32.is_lt(tk, X.tele.len(te))))
            +ct : Bool <- Ps.tele.ct(U32.is_eq(close, 41))
            q : C.Q <- Ps.tele.q(ct)
            (s0 => ps.run.old(p, qf, X.PjTeleCell{close, tk, te, ct, q}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjTeleCell{+close, +tk, +te, +ct, +q}:
      X.ps.on((do L.P<X.PV>:
        +beg : U32 <- L.P.pos()
        +k : String <- L.P.name()
        Ps.tele.dup(Bool.and(U32.is_eq(close, 125), X.tele.has(te, k)), k)
        +s : C.Sp <- R.P.span(beg)
        L.P.skip()
        colon : Bool <- L.P.at([58])
        +bare : Bool = Bool.and(C.q.is_lone(q), Bool.not(colon))
        Ps.tele.colon(bare)
        Tv : X.PV <- Ps.tele.ty(bare, s, st => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, st}))
        i : U32 <- R.P.open(k)
        L.P.skip()
        _ : Bool <- L.P.take([44])
        (s0 => ps.run.old(p, qf, X.PjTele{close, Bool.pick(U32, ct, (tk + 1 : U32), tk), X.Te{Bool.pick(C.Q, bare, C.QN{}, q), k, i, X.pv.t(Tv), s} <> te}, L.ROk{X.PvU{}, s0}))), pr)

    # parse_def(p, u)
    case 1n+p X.PjDef{+u}:
      X.ps.on((do L.P<X.PV>:
        +nm : String <- L.P.name()
        +q : String <- R.P.reso_t(nm)
        +tld : C.Tld <- R.P.tld(q)
        +isl : Bool = Ps.tld.law(tld)
        k : String <- Ps.def.key(isl, q, nm)
        un : Bool <- L.P.take([63])
        L.P.eat("(")
        L.P.skip()
        tl : Bool <- L.P.at([126])
        Ps.def.tilde(Bool.and(isl, tl))
        (s0 => ps.run.old(p, qf, X.PjDefTele{Bool.or(un, u), nm, k, isl, Ps.tld.x(tld)}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjDefTele{+u, +nm, +k, +islaw, +lx}:
      X.ps.on((do L.P<X.PV>:
        +tv : X.PV <- (s0 => ps.run.old(p, qf, X.PjTele{41, 0, Nil{}}, L.ROk{X.PvU{}, s0}))
        L.P.skip()
        +te : List<&2, X.Te> = X.pv.te(tv)
        +tk : U32 = X.pv.tk(tv)
        X.ps.if(islaw,
          st => (do L.P<X.PV>:
            Ps.def.fill.chk(X.tele.all_qnt(te), U32.is_lt(X.tele.len(te), lx), lx)
            Ps.P.set_tld(k, C.TlDef{X.tele.len(te), lx, False{}, False{}, False{}})
            (s0 => ps.run.old(p, qf, X.PjDefBody{k, True{}, te, lx, u, C.TEfq{C.NoSp{}}}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            ar : Bool <- L.P.take([45, 62])
            Ps.def.arrow(ar, nm)
            rv : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            +T : C.Tm = X.tele.bind(te, X.pv.t(rv))
            higher.q(qf, T)
            Ps.P.set_tld(k, C.TlDef{X.tele.len(te), tk, False{}, False{}, False{}})
            (s0 => ps.run.old(p, qf, X.PjDefBody{k, False{}, te, tk, u, T}, L.ROk{X.PvU{}, s0})))(st))), pr)

    case 1n+p X.PjDefBody{+k, +islaw, +te, +x, +u, +T}:
      X.ps.on((do L.P<X.PV>:
        L.P.eat(":")
        imp : Bool <- L.P.at_word("import")
        X.ps.if(imp,
          st => (do L.P<X.PV>:
            Ps.def.tpl(U32.is_gt(x, 0))
            Ps.P.set_tld(k, C.TlDef{X.tele.len(te), x, False{}, False{}, True{}})
            +c : L.Cur <- L.P.cur()
            fs : List<&2, String> <- Ps.def.ffi.go(qf, Nil{})
            Ps.P.decl(C.DDef{k, X.tele.len(te), x, T, None{}, u, fs, False{}, islaw})
            return X.PvU{})(st),
          st => (do L.P<X.PV>:
            b : X.PV <- (s0 => ps.run.old(p, qf, X.PjBody{0}, L.ROk{X.PvU{}, s0}))
            +bd : C.Body = X.pv.b(b)
            t : C.Tm <- flatten.q(qf, bd, X.tele.vars(te))
            v : C.Tm <- norm.by.q(qf, H.ops.go(qf, [H.OwB{bd}]), t)
            Ps.P.set_tld(k, C.TlDef{X.tele.len(te), x, True{}, False{}, False{}})
            Ps.P.decl(C.DDef{k, X.tele.len(te), x, T, Some{v}, u, Nil{}, False{}, islaw})
            return X.PvU{})(st))), pr)

    # type K<params> is Kind: constructors
    case 1n+p X.PjType{}:
      X.ps.on((do L.P<X.PV>:
        nm : String <- L.P.name()
        +k : String <- R.P.fresh(True{}, "a fresh name", nm)
        L.P.skip()
        lt : Bool <- L.P.take([60])
        pv : X.PV <- Ps.type.params(lt, st => ps.run.old(p, qf, X.PjTele{62, 0, Nil{}}, L.ROk{X.PvU{}, st}))
        isw : Bool <- L.P.word("is")
        Ps.type.is(isw)
        K : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
        L.P.eat(":")
        +te : List<&2, X.Te> = X.pv.te(pv)
        +T : C.Tm = X.tele.bind(te, X.pv.t(K))
        higher.q(qf, T)
        Ps.P.set_tld(k, C.TlAdt{X.tele.len(te), X.tele.g(te, 0)})
        (s0 => ps.run.old(p, qf, X.PjTypeCtrs{k, te, T, Nil{}}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjTypeCtrs{+k, +te, +T, +cs}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        c : U32 <- L.P.peek()
        stop : Bool <- Ps.type.stop(T.is_head(c))
        X.ps.if(stop,
          st => (do L.P<X.PV>:
            Ps.P.decl(C.DAdt{k, X.tele.len(te), X.tele.g(te, 0), T, List.reverse(&2, C.Cn, cs)})
            return X.PvU{})(st),
          st => (do L.P<X.PV>:
            cn : String <- L.P.name()
            +c : String <- R.P.fresh(False{}, "a fresh constructor name", cn)
            L.P.eat("{")
            +n1 : U32 <- R.P.depth()
            fv : X.PV <- (s0 => ps.run.old(p, qf, X.PjTele{125, 0, Nil{}}, L.ROk{X.PvU{}, s0}))
            +fs : List<&2, X.Te> = X.pv.te(fv)
            +cT : C.Tm = X.tele.bind(List.append(&2, X.Te, te, fs), C.TAdt{k, X.tele.tip(te), Nil{}, C.NoSp{}})
            higher.q(qf, cT)
            R.P.close(n1)
            Ps.P.set_ctr(c, X.tele.len(fs))
            (s0 => ps.run.old(p, qf, X.PjTypeCtrs{k, te, T, C.Cn{c, X.tele.len(fs), cT} <> cs}, L.ROk{X.PvU{}, s0})))(st))), pr)

    # law K: clauses, then the claim
    case 1n+p X.PjLaw{}:
      X.ps.on((do L.P<X.PV>:
        nm : String <- L.P.name()
        k : String <- R.P.fresh(True{}, "a fresh name", nm)
        L.P.eat(":")
        (s0 => ps.run.old(p, qf, X.PjLawCls{k, Nil{}, 0}, L.ROk{X.PvU{}, s0}))), pr)

    case 1n+p X.PjLawCls{+k, +cl, +tc}:
      X.ps.on((do L.P<X.PV>:
        +f : Bool <- L.P.at_word("for")
        e : Bool <- Ps.law.exs(f)
        X.ps.if(Bool.or(f, e),
          st => (do L.P<X.PV>:
            +all : Bool <- L.P.word("for")
            Ps.law.exs.take(all)
            L.P.skip()
            tl : Bool <- L.P.at([126])
            Ps.law.tilde(Bool.and(Bool.and(all, tl), U32.is_lt(tc, U32.from_nat(List.length(&2, X.Cl, cl)))))
            +ct : Bool <- Ps.law.ct(all)
            q : C.Q <- Ps.law.q(ct, all)
            +beg : U32 <- L.P.pos()
            +c : String <- L.P.name()
            +s : C.Sp <- R.P.span(beg)
            L.P.eat(":")
            A : X.PV <- (s0 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, s0}))
            wh : Bool <- L.P.at_word("where")
            A2 : C.Tm <- Ps.law.where(wh, c, s, X.pv.t(A), st2 => ps.run.old(p, qf, X.PjTerm{1}, L.ROk{X.PvU{}, st2}))
            i : U32 <- R.P.open(c)
            (s0 => ps.run.old(p, qf, X.PjLawCls{k, X.Cl{all, q, c, i, A2, s} <> cl, Bool.pick(U32, ct, (tc + 1 : U32), tc)}, L.ROk{X.PvU{}, s0})))(st),
          st => (do L.P<X.PV>:
            bv : X.PV <- (s0 => ps.run.old(p, qf, X.PjBlock{}, L.ROk{X.PvU{}, s0}))
            ex : String <- R.P.own_t("Exists")
            +cs : List<&2, X.Cl> = List.reverse(&2, X.Cl, cl)
            +T : C.Tm = X.law.type(ex, cs, X.pv.t(bv))
            higher.q(qf, T)
            +n : U32 = X.law.n(cs, 0)
            Ps.P.set_tld(k, C.TlDef{n, tc, False{}, False{}, False{}})
            Ps.P.decl(C.DDef{k, n, tc, T, None{}, False{}, Nil{}, True{}, False{}})
            return X.PvU{})(st))), pr)

    # parse_book: def, @unsafe def, type, law, until the end
    case 1n+p X.PjBook{}:
      X.ps.on((do L.P<X.PV>:
        L.P.skip()
        c : L.Cur <- L.P.cur()
        X.ps.if(List.is_empty(&2, U32, L.cur.rest(c)), L.P.pure(X.PV, X.PvU{}),
          st => (do L.P<X.PV>:
            Ps.P.reset()
            at : Bool <- L.P.take([64])
            X.ps.if(at,
              st2 => (do L.P<X.PV>:
                un : Bool <- L.P.word("unsafe")
                Ps.book.unsafe(un)
                d : Bool <- L.P.word("def")
                Ps.book.def(d)
                _ : X.PV <- (s0 => ps.run.old(p, qf, X.PjDef{True{}}, L.ROk{X.PvU{}, s0}))
                (s0 => ps.run.old(p, qf, X.PjBook{}, L.ROk{X.PvU{}, s0})))(st2),
              st2 => (do L.P<X.PV>:
                d : Bool <- L.P.word("def")
                X.ps.if(d,
                  st3 => (do L.P<X.PV>:
                    _ : X.PV <- (s0 => ps.run.old(p, qf, X.PjDef{False{}}, L.ROk{X.PvU{}, s0}))
                    (s0 => ps.run.old(p, qf, X.PjBook{}, L.ROk{X.PvU{}, s0})))(st3),
                  st3 => (do L.P<X.PV>:
                    ty : Bool <- L.P.word("type")
                    X.ps.if(ty,
                      st4 => (do L.P<X.PV>:
                        _ : X.PV <- (s0 => ps.run.old(p, qf, X.PjType{}, L.ROk{X.PvU{}, s0}))
                        (s0 => ps.run.old(p, qf, X.PjBook{}, L.ROk{X.PvU{}, s0})))(st4),
                      st4 => (do L.P<X.PV>:
                        lw : Bool <- L.P.word("law")
                        X.ps.if(lw,
                          st5 => (do L.P<X.PV>:
                            _ : X.PV <- (s0 => ps.run.old(p, qf, X.PjLaw{}, L.ROk{X.PvU{}, s0}))
                            (s0 => ps.run.old(p, qf, X.PjBook{}, L.ROk{X.PvU{}, s0})))(st5),
                          L.P.fail(X.PV, "'def', 'type' or 'law'")))(st4)))(st3)))(st2)))(st))), pr)


    # a hot job: ps.go, then its answer finished
    case 1n+p hj:
      ps.run.old(p, qf, X.PjDrive{Nil{}}, ps.go.old(p, hj, pr))

# parse_book(book, dir, src, ns, al)
def parse.book.old(st: L.St) -> L.R<X.PV>:
  ps.run.old(4294967295n, 4294967295n, X.PjBook{}, L.ROk{X.PvU{}, st})
