import Base

# The reader, first half: text to tokens, with Bend 2's layout.
#
# A logical line is a physical line and the lines after it that sit inside
# an open bracket, or that are indented deeper while the line does not end
# with ':'. TNl ends a logical line; a line that ends with ':' and is
# followed by a deeper one opens a block (TIn), closed by TOut.
# Operators need spaces on both sides; a '<' glued to what precedes it
# opens a type application, and a glued '>' closes one.

type Tok is Data:
  TName{+s: String}
  TImp{+s: String}
  TNum{+n: Nat}
  TNat{+n: Nat}
  TNatP{+n: Nat}
  TChr{+c: Nat}
  TStr{+s: String}
  TF64{+s: String}
  TFlt{+s: String}
  THole{+s: String}
  TOp{+k: Nat}
  TLP{}
  TRP{}
  TLB{}
  TRB{}
  TLC{}
  TRC{}
  TLA{}
  TRA{}
  TRfl{}
  TCom{}
  TSemi{}
  TCol{}
  TEq{}
  TEqEq{}
  TNe{}
  TFat{}
  TArr{}
  TBack{}
  TCons{}
  TMeet{}
  TAmp{}
  TAmpOp{}
  TBarOp{}
  TPls{}
  TMin{}
  TPct{}
  TBang{}
  TAt{}
  TTil{}
  TNl{}
  TIn{}
  TOut{}
  TErr{}

# A token and the characters it took.
type Sc is Data:
  Sc{+t: Tok, +n: Nat}

type LexSt is Data:
  LexSt{+skip: Nat, +depth: Nat, +bol: Bool, +col: Nat, +sp: Bool, +colon: Bool, +lstart: Nat, +ind: List<&2, Nat>, +toks: List<&2, Tok>, +any: Bool}

type Lay is Data:
  Lay{+lstart: Nat, +ind: List<&2, Nat>, +toks: List<&2, Tok>}

# Characters
# ----------

def in(+x: U32, lo: U32, hi: U32) -> Bool:
  Bool.and(U32.is_ge(x, lo), U32.is_le(x, hi))

def is.digit(x: U32) -> Bool:
  in(x, 48, 57)

def is.alpha(+x: U32) -> Bool:
  Bool.or(in(x, 97, 122), Bool.or(in(x, 65, 90), U32.is_eq(x, 95)))

# a name's characters: letters, digits, '_' and '.'
def is.nm(+x: U32) -> Bool:
  Bool.or(is.alpha(x), Bool.or(in(x, 48, 57), U32.is_eq(x, 46)))

def is.sp(+x: U32) -> Bool:
  Bool.or(U32.is_eq(x, 32), Bool.or(U32.is_eq(x, 9), U32.is_eq(x, 13)))

# a space, a newline or the end
def is.gap(+x: U32) -> Bool:
  Bool.or(is.sp(x), Bool.or(U32.is_eq(x, 10), U32.is_eq(x, 0)))

# the head's code, 0 at the end
def hd(s: String) -> U32:
  match s:
    case SNil{}:
      0
    case SCon{Chr{x}, t}:
      x

def tl(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{h, t}:
      t

# a predicate by number: 0 a name's character, 1 a digit, 2 not a newline,
# 3 not a gap, 4 not '}', 5 a space
def pred(k: Nat, +x: U32) -> Bool:
  match k:
    case 0n:
      is.nm(x)
    case 1n:
      is.digit(x)
    case 2n:
      Bool.and(U32.is_ne(x, 10), U32.is_ne(x, 0))
    case 3n:
      Bool.not(is.gap(x))
    case 4n:
      Bool.and(U32.is_ne(x, 125), U32.is_ne(x, 0))
    case j:
      is.sp(x)

# the characters at the head of s that hold pred k; ok is pred k of s's head
def span(+k: Nat, s: String, ok: Bool) -> Nat:
  match s ok:
    case SCon{h, +t} True{}:
      1n+span(k, t, pred(k, hd(t)))
    case r o:
      0n

def spn(+k: Nat, +s: String) -> Nat:
  span(k, s, pred(k, hd(s)))

def digits(n: Nat, s: String, acc: Nat) -> Nat:
  match n s:
    case 1n+p SCon{Chr{x}, t}:
      digits(p, t, Nat.add(Nat.mul(acc, 10n), U32.to_nat(U32.sub(x, 48))))
    case m r:
      acc

# Quoted text
# -----------

def hexv(+x: U32) -> U32:
  Bool.pick(U32, in(x, 48, 57), U32.sub(x, 48), Bool.pick(U32, in(x, 97, 102), U32.sub(x, 87), U32.sub(x, 55)))

def hexs(n: Nat, s: String, acc: U32) -> U32:
  match n s:
    case 1n+p SCon{Chr{x}, t}:
      hexs(p, t, U32.add(U32.mul(acc, 16), hexv(x)))
    case m r:
      acc

# the code an escape letter stands for
def esc(+x: U32) -> U32:
  Bool.pick(U32, U32.is_eq(x, 110), 10, Bool.pick(U32, U32.is_eq(x, 116), 9, Bool.pick(U32, U32.is_eq(x, 114), 13, Bool.pick(U32, U32.is_eq(x, 48), 0, x))))

# what the head of a quoted text is: 0 the end or a newline, 1 the closing
# quote, 2 a backslash before u, 3 another backslash, 4 a plain character
def qk(+s: String, q: U32) -> Nat:
  +x = hd(s)
  +bs = U32.is_eq(x, 92)
  Bool.pick(Nat, Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 10)), 0n, Bool.pick(Nat, U32.is_eq(x, q), 1n, Bool.pick(Nat, Bool.and(bs, U32.is_eq(hd(tl(s)), 117)), 2n, Bool.pick(Nat, bs, 3n, 4n))))

type Qt is Data:
  Qt{+s: String, +n: Nat, +ok: Bool}

def qt.put(c: U32, r: Qt) -> Qt:
  match r:
    case Qt{s, n, ok}:
      Qt{SCon{Chr{c}, s}, 1n+n, ok}

def qt.skip(r: Qt) -> Qt:
  match r:
    case Qt{s, n, ok}:
      Qt{s, 1n+n, ok}

# The text up to the closing quote q, its escapes read, and the characters
# taken, the closing quote among them. k is qk of s; j characters are the
# rest of an escape, and skipped.
def quoted(s: String, j: Nat, k: Nat, +q: U32) -> Qt:
  match s j k:
    case SCon{h, +t} 1n+i a:
      qt.skip(quoted(t, i, qk(t, q), q))
    case SCon{h, +t} 0n 1n:
      Qt{SNil{}, 1n, True{}}
    case SCon{h, +t} 0n 2n:
      +u = String.drop(t, 2n)
      +w = spn(4n, u)
      qt.put(hexs(w, u, 0), quoted(t, Nat.add(3n, w), 0n, q))
    case SCon{h, +t} 0n 3n:
      qt.put(esc(hd(t)), quoted(t, 1n, 0n, q))
    case SCon{Chr{x}, +t} 0n 4n:
      qt.put(x, quoted(t, 0n, qk(t, q), q))
    case r i a:
      Qt{SNil{}, 0n, False{}}

def sc.str(r: Qt) -> Sc:
  match r:
    case Qt{s, n, True{}}:
      Sc{TStr{s}, 1n+n}
    case Qt{s, n, False{}}:
      Sc{TErr{}, 1n}

def sc.chr(r: Qt) -> Sc:
  match r:
    case Qt{s, n, True{}}:
      Sc{TChr{U32.to_nat(hd(s))}, 1n+n}
    case Qt{s, n, False{}}:
      Sc{TErr{}, 1n}

# Tokens
# ------

# the length of a number's fraction and exponent, at a (after its digits)
def fl.frac(+a: String) -> Nat:
  Bool.pick(Nat, Bool.and(U32.is_eq(hd(a), 46), is.digit(hd(tl(a)))), 1n+spn(1n, tl(a)), 0n)

def fl.exp(+a: String) -> Nat:
  +x = hd(a)
  +y = hd(tl(a))
  +sg = Bool.pick(Nat, Bool.or(U32.is_eq(y, 43), U32.is_eq(y, 45)), 1n, 0n)
  +ed = spn(1n, String.drop(a, 1n+sg))
  Bool.pick(Nat, Bool.and(Bool.or(U32.is_eq(x, 101), U32.is_eq(x, 69)), Nat.is_gt(ed, 0n)), Nat.add(1n+sg, ed), 0n)

def sc.num(+s: String) -> Sc:
  +nd = spn(1n, s)
  +v = digits(Nat.min(nd, 14n), s, 0n)
  +a = String.drop(s, nd)
  +c1 = hd(a)
  +c2 = hd(tl(a))
  +f1 = fl.frac(a)
  +fe = Nat.add(f1, fl.exp(String.drop(a, f1)))
  +a3 = String.drop(a, fe)
  +isd = Bool.and(U32.is_eq(hd(a3), 100), Bool.not(is.nm(hd(tl(a3)))))
  +isn = Bool.and(U32.is_eq(c1, 110), Bool.not(is.nm(c2)))
  Bool.pick(Sc, isd, Sc{TF64{String.take(s, Nat.add(nd, fe))}, 1n+Nat.add(nd, fe)},
    Bool.pick(Sc, Nat.is_gt(fe, 0n), Sc{TFlt{String.take(s, Nat.add(nd, fe))}, Nat.add(nd, fe)},
      Bool.pick(Sc, Bool.and(isn, U32.is_eq(c2, 43)), Sc{TNatP{v}, 2n+nd},
        Bool.pick(Sc, isn, Sc{TNat{v}, 1n+nd}, Sc{TNum{v}, nd}))))

def sc.imp(+a: String, +n: Nat) -> Sc:
  +sp = spn(5n, a)
  +p = String.drop(a, sp)
  +m = spn(3n, p)
  Sc{TImp{String.take(p, m)}, Nat.add(n, Nat.add(sp, m))}

def sc.name(+s: String) -> Sc:
  +n = spn(0n, s)
  +a = String.drop(s, n)
  +q = Bool.pick(Nat, U32.is_eq(hd(a), 63), 1n, 0n)
  +nm = String.take(s, Nat.add(n, q))
  Bool.pick(Sc, String.eq(nm, "import"), sc.imp(a, n), Sc{TName{nm}, Nat.add(n, q)})

# a character's class, for scan
def tk.is(+x: U32, c: U32, k: Nat, r: Nat) -> Nat:
  Bool.pick(Nat, U32.is_eq(x, c), k, r)

def tk.sym(+x: U32) -> Nat:
  tk.is(x, 34, 3n, tk.is(x, 39, 4n, tk.is(x, 40, 5n, tk.is(x, 41, 6n, tk.is(x, 91, 7n, tk.is(x, 93, 8n,
  tk.is(x, 123, 9n, tk.is(x, 125, 10n, tk.is(x, 44, 11n, tk.is(x, 59, 12n, tk.is(x, 58, 13n, tk.is(x, 61, 14n,
  tk.is(x, 45, 15n, tk.is(x, 43, 16n, tk.is(x, 60, 17n, tk.is(x, 62, 18n, tk.is(x, 38, 19n, tk.is(x, 124, 20n,
  tk.is(x, 46, 21n, tk.is(x, 42, 22n, tk.is(x, 47, 23n, tk.is(x, 37, 24n, tk.is(x, 33, 25n, tk.is(x, 64, 26n,
  tk.is(x, 126, 27n, tk.is(x, 63, 28n, 0n))))))))))))))))))))))))))

def tk(+x: U32) -> Nat:
  Bool.pick(Nat, is.alpha(x), 1n, Bool.pick(Nat, is.digit(x), 2n, tk.sym(x)))

def sc1(t: Tok) -> Sc:
  Sc{t, 1n}

def sc2(t: Tok) -> Sc:
  Sc{t, 2n}

def pk(c: Bool, a: Sc, b: Sc) -> Sc:
  Bool.pick(Sc, c, a, b)

# The token at x, r what follows it, n1 and n2 r's first two characters,
# sp whether a gap precedes x.
def scan(k: Nat, +x: U32, +r: String, +n1: U32, +n2: U32, +sp: Bool) -> Sc:
  match k:
    case 1n:
      sc.name(SCon{Chr{x}, r})
    case 2n:
      sc.num(SCon{Chr{x}, r})
    case 3n:
      sc.str(quoted(r, 0n, qk(r, 34), 34))
    case 4n:
      sc.chr(quoted(r, 0n, qk(r, 39), 39))
    case 5n:
      sc1(TLP{})
    case 6n:
      sc1(TRP{})
    case 7n:
      sc1(TLB{})
    case 8n:
      sc1(TRB{})
    case 9n:
      pk(Bool.and(U32.is_eq(n1, 61), Bool.and(U32.is_eq(n2, 61), U32.is_eq(hd(String.drop(r, 2n)), 125))), Sc{TRfl{}, 4n}, sc1(TLC{}))
    case 10n:
      sc1(TRC{})
    case 11n:
      sc1(TCom{})
    case 12n:
      sc1(TSemi{})
    case 13n:
      sc1(TCol{})
    case 14n:
      pk(U32.is_eq(n1, 61), sc2(TEqEq{}), pk(U32.is_eq(n1, 62), sc2(TFat{}), sc1(TEq{})))
    case 15n:
      pk(U32.is_eq(n1, 62), sc2(TArr{}), pk(Bool.and(sp, is.gap(n1)), sc1(TOp{2n}), sc1(TMin{})))
    case 16n:
      pk(U32.is_eq(n1, 43), sc2(TOp{12n}), pk(Bool.and(sp, is.gap(n1)), sc1(TOp{1n}), sc1(TPls{})))
    case 17n:
      pk(Bool.not(sp), sc1(TLA{}), pk(U32.is_eq(n1, 62), sc2(TCons{}), pk(Bool.and(U32.is_eq(n1, 38), U32.is_eq(n2, 62)), Sc{TMeet{}, 3n},
        pk(U32.is_eq(n1, 45), sc2(TBack{}), pk(U32.is_eq(n1, 61), sc2(TOp{7n}), pk(U32.is_eq(n1, 60), sc2(TOp{16n}), sc1(TOp{6n})))))))
    case 18n:
      pk(Bool.not(sp), sc1(TRA{}), pk(U32.is_eq(n1, 61), sc2(TOp{9n}), pk(U32.is_eq(n1, 62), sc2(TOp{17n}), sc1(TOp{8n}))))
    case 19n:
      pk(U32.is_eq(n1, 38), sc2(TOp{10n}), pk(is.gap(n1), sc1(TAmpOp{}), sc1(TAmp{})))
    case 20n:
      pk(U32.is_eq(n1, 124), sc2(TOp{11n}), sc1(TBarOp{}))
    case 21n:
      pk(Bool.and(U32.is_eq(n2, 46), U32.is_eq(n1, 38)), Sc{TOp{13n}, 3n}, pk(Bool.and(U32.is_eq(n2, 46), U32.is_eq(n1, 124)), Sc{TOp{14n}, 3n},
        pk(Bool.and(U32.is_eq(n2, 46), U32.is_eq(n1, 94)), Sc{TOp{15n}, 3n}, sc1(TErr{}))))
    case 22n:
      sc1(TOp{3n})
    case 23n:
      sc1(TOp{4n})
    case 24n:
      pk(Bool.and(sp, is.gap(n1)), sc1(TOp{5n}), sc1(TPct{}))
    case 25n:
      pk(U32.is_eq(n1, 61), sc2(TNe{}), sc1(TBang{}))
    case 26n:
      sc1(TAt{})
    case 27n:
      sc1(TTil{})
    case 28n:
      Sc{THole{String.take(r, spn(0n, r))}, 1n+spn(0n, r)}
    case j:
      sc1(TErr{})

# Layout
# ------

def top(ind: List<&2, Nat>) -> Nat:
  match ind:
    case Nil{}:
      0n
    case Con{h, t}:
      h

def lay.pop(ind: List<&2, Nat>, lt: Bool, +col: Nat, toks: List<&2, Tok>) -> Lay:
  match ind lt:
    case Con{h, +t} True{}:
      lay.pop(t, Nat.is_lt(col, top(t)), col, Con{TOut{}, toks})
    case i o:
      Lay{col, i, toks}

def lay.go(act: Bool, any: Bool, cont: Bool, push: Bool, +col: Nat, lstart: Nat, +ind: List<&2, Nat>, toks: List<&2, Tok>) -> Lay:
  match act any cont push:
    case False{} a c p:
      Lay{lstart, ind, toks}
    case True{} False{} c p:
      Lay{col, ind, toks}
    case True{} True{} True{} p:
      Lay{lstart, ind, toks}
    case True{} True{} False{} True{}:
      Lay{col, Con{col, ind}, Con{TIn{}, Con{TNl{}, toks}}}
    case True{} True{} False{} False{}:
      lay.pop(ind, Nat.is_lt(col, top(ind)), col, Con{TNl{}, toks})

# What a token at column col does to the layout, before it is emitted.
def lay(bol: Bool, depth: Nat, any: Bool, +colon: Bool, +col: Nat, +lstart: Nat, +ind: List<&2, Nat>, toks: List<&2, Tok>) -> Lay:
  lay.go(Bool.and(bol, Nat.is_eq(depth, 0n)), any, Bool.and(Bool.not(colon), Nat.is_gt(col, lstart)), Bool.and(colon, Nat.is_gt(col, top(ind))), col, lstart, ind, toks)

def dep(t: Tok, +depth: Nat) -> Nat:
  match t:
    case TLP{}:
      1n+depth
    case TLB{}:
      1n+depth
    case TLC{}:
      1n+depth
    case TLA{}:
      1n+depth
    case TRP{}:
      Nat.sub(depth, 1n)
    case TRB{}:
      Nat.sub(depth, 1n)
    case TRC{}:
      Nat.sub(depth, 1n)
    case TRA{}:
      Nat.sub(depth, 1n)
    case o:
      depth

def is.col(t: Tok) -> Bool:
  match t:
    case TCol{}:
      True{}
    case o:
      False{}

# the last token wants more: the line goes on, however it is indented
def open.tok(t: Tok) -> Bool:
  match t:
    case TArr{}:
      True{}
    case TOp{k}:
      True{}
    case TCons{}:
      True{}
    case TAmpOp{}:
      True{}
    case TBarOp{}:
      True{}
    case TFat{}:
      True{}
    case TMeet{}:
      True{}
    case TEq{}:
      True{}
    case o:
      False{}

def open(toks: List<&2, Tok>) -> Bool:
  match toks:
    case Nil{}:
      False{}
    case Con{t, r}:
      open.tok(t)

# The loop
# --------

def lex.tok(sc: Sc, l: Lay, depth: Nat) -> LexSt:
  match sc l:
    case Sc{+t, n} Lay{lstart, ind, toks}:
      LexSt{Nat.sub(n, 1n), dep(t, depth), False{}, 0n, False{}, is.col(t), lstart, ind, Con{t, toks}, True{}}

# a character's class: 0 a space, 1 a newline, 2 a comment, 3 a token
def ck(+x: U32) -> Nat:
  Bool.pick(Nat, is.sp(x), 0n, Bool.pick(Nat, U32.is_eq(x, 10), 1n, Bool.pick(Nat, U32.is_eq(x, 35), 2n, 3n)))

def lex.ch(k: Nat, +x: U32, +r: String, +depth: Nat, +bol: Bool, +col: Nat, sp: Bool, colon: Bool, lstart: Nat, ind: List<&2, Nat>, +toks: List<&2, Tok>, any: Bool) -> LexSt:
  match k:
    case 0n:
      LexSt{0n, depth, bol, Nat.add(col, Bool.pick(Nat, bol, 1n, 0n)), True{}, colon, lstart, ind, toks, any}
    case 1n:
      LexSt{0n, depth, True{}, 0n, True{}, colon, lstart, ind, toks, any}
    case 2n:
      LexSt{spn(2n, r), depth, bol, col, True{}, colon, lstart, ind, toks, any}
    case j:
      lex.tok(scan(tk(x), x, r, hd(r), hd(tl(r)), sp), lay(bol, depth, any, colon, Bool.pick(Nat, open(toks), 100000n, col), lstart, ind, toks), depth)

def lex.at(st: LexSt, c: Char, r: String) -> LexSt:
  match st c:
    case LexSt{1n+k, depth, bol, col, sp, colon, lstart, ind, toks, any} ch:
      LexSt{k, depth, bol, col, sp, colon, lstart, ind, toks, any}
    case LexSt{0n, depth, bol, col, sp, colon, lstart, ind, toks, any} Chr{+x}:
      lex.ch(ck(x), x, r, depth, bol, col, sp, colon, lstart, ind, toks, any)

def lex(s: String, st: LexSt) -> LexSt:
  match s:
    case SNil{}:
      st
    case SCon{c, +t}:
      lex(t, lex.at(st, c, t))

def outs(ind: List<&2, Nat>, toks: List<&2, Tok>) -> List<&2, Tok>:
  match ind:
    case Nil{}:
      toks
    case Con{h, t}:
      outs(t, Con{TOut{}, toks})

def lex.end(st: LexSt) -> List<&2, Tok>:
  match st:
    case LexSt{skip, depth, bol, col, sp, colon, lstart, ind, toks, True{}}:
      List.reverse(&2, Tok, outs(List.tail(&2, Nat, ind), Con{TNl{}, toks}))
    case LexSt{skip, depth, bol, col, sp, colon, lstart, ind, toks, False{}}:
      Nil{}

# The tokens of a text.
def tokens(s: String) -> List<&2, Tok>:
  lex.end(lex(s, LexSt{0n, 0n, True{}, 0n, True{}, False{}, 0n, [0n], [], False{}}))
