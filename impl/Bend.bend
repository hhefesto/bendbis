import Base
import ../Spec.bend as S
import ./Parse.bend as P
import ./Elab.bend as E
import ./Check.bend as C
import ./Kernel.bend as Kn
import ./Lower.bend as L

# Bend, as the laws name it.
#
# A Program is a file's text that reads: its text, and the proof that
# the reader takes it whole. So show is the text, read is the reader's
# check, and a lowering moves nothing it does not replace.

# the reader takes s whole
def valid(s: String) -> Bool:
  P.ok(P.parse(s))

type Program is Data:
  Program{+text: String, +ok: {valid(text) == True{} : Bool}}

def read.go(s: String, b: Bool, e: {valid(s) == b : Bool}) -> Maybe<&2, Program>:
  match b:
    case True{}:
      Some{Program{s, e}}
    case False{}:
      None{}

# The program the text s spells, if it spells one.
def read(s: String) -> Maybe<&2, Program>:
  +t = s
  read.go(t, valid(t), {==})

# p as text.
def show(p: Program) -> String:
  match p:
    case Program{t, ok}:
      t

# where F64's definition in plain Bend is, from the root of this branch
def lib() -> String:
  "./impl/lib/F64.bend"

# p uses no addition.
def plain(p: Program) -> Bool:
  L.plain(show(p))

def lower.ok(pl: Bool, p: Program, q: Program) -> Program:
  match pl:
    case True{}:
      q
    case False{}:
      p

def lower.to(p: Program, r: Maybe<&2, Program>) -> Program:
  match r:
    case None{}:
      p
    case Some{+q}:
      lower.ok(plain(q), p, q)

def lower.if(pl: Bool, +p: Program) -> Program:
  match pl:
    case True{}:
      p
    case False{}:
      lower.to(p, read(L.text(show(p), lib())))

# p with every addition replaced by its definition in plain Bend: its
# text lowered, where that reads and is plain; else p itself.
def lower(p: Program) -> Program:
  +q = p
  lower.if(plain(q), q)

def core.fix(ok: Bool, +bk: S.Book) -> Maybe<&2, S.Book>:
  match ok:
    case True{}:
      Some{C.fixed(C.book(bk), bk)}
    case False{}:
      None{}

def core.out(o: E.Out) -> Maybe<&2, S.Book>:
  match o:
    case E.Out{+bk, dn, g, todo, tr}:
      core.fix(C.closed(bk), bk)

# a plain text's book, with the quantities the checker sets
def core.text(s: String) -> Maybe<&2, S.Book>:
  core.out(E.elab([E.Mod{E.FX{"", Nil{}, False{}}, P.parse(s)}]))

# p as a book of the calculus, if it names only what it defines.
def core(p: Program) -> Maybe<&2, S.Book>:
  core.text(show(lower(p)))

# every def's live part is affine
def aff(bk: S.Book) -> Bool:
  match bk:
    case Nil{}:
      True{}
    case Con{S.Def{T, v}, r}:
      Bool.and(S.affine(v), aff(r))

# The checker: bk's defs are well typed and their live parts affine. Well
# typed: the rules accept the book as it stands, with no quantity to set
# (Check.bend), and the kernel accepts it (Kernel.bend). The kernel is
# what `sound` is proved of.
def check(bk: S.Book) -> Bool:
  +b = bk
  Bool.and(aff(b), Bool.and(C.typed(b), Kn.book(b)))

# The answer of def k of bk within n steps, on one core.
def one(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>:
  S.eval(False{}, n, bk, S.Ref{k})

# The same within n rounds, on every core.
def many(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>:
  S.eval(True{}, n, bk, S.Ref{k})

# The same on the GPU.
def gpu(n: Nat, bk: S.Book, k: Nat) -> Maybe<&2, S.Tm>:
  S.eval(True{}, n, bk, S.Ref{k})
