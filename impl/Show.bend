import Base
import ../Spec.bend as S
import ./Elab.bend as E
import ./Map.bend as M

# A value of the calculus in Bend 2's notation, as upstream prints a
# main's answer: a constructor by its name, a Nat as 3n, a U32 as 42, a
# string and a character quoted, a list in brackets, a tuple in
# parentheses (a pair's second pair runs on in the same ones).

def cis.all(ts: List<&2, E.TI>) -> List<&2, E.CI>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{E.TI{k, cs}, r}:
      List.append(&2, E.CI, cs, cis.all(r))

def ci.hit(cs: List<&2, E.CI>, k: Nat) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{E.CI{n, lab, fs}, r}:
      Nat.is_eq(lab, k)

# the name of the constructor labelled k
def ci.name(cs: List<&2, E.CI>, hit: Bool, +k: Nat) -> String:
  match cs hit:
    case Nil{} h:
      "?"
    case Con{E.CI{n, lab, fs}, r} True{}:
      n
    case Con{c, +r} False{}:
      ci.name(r, ci.hit(r, k), k)

# the fields of a constructor's payload
def pay(t: S.Tm) -> List<&2, S.Tm>:
  match t:
    case S.Tup{q, a, b}:
      Con{a, pay(b)}
    case o:
      Nil{}

def lab(t: S.Tm) -> Nat:
  match t:
    case S.Tup{q, S.Lab{k}, p}:
      k
    case o:
      0n

def fld(t: S.Tm, i: Nat) -> S.Tm:
  match t:
    case S.Tup{q, l, p}:
      Maybe.default(&2, S.Tm, List.get(&2, S.Tm, pay(p), i), S.Efq{})
    case o:
      S.Efq{}

# a Nat's number: its Succs, down to its Zero
def nat.val(t: S.Tm, +succ: Nat, hit: Bool) -> Nat:
  match t hit:
    case S.Tup{q, l, S.Tup{p, +a, r}} True{}:
      1n+nat.val(a, succ, Nat.is_eq(lab(a), succ))
    case o h:
      0n

# a Word's number, its first bit the lowest
def word.val(t: S.Tm, +tru: Nat) -> Nat:
  match t:
    case S.Tup{q, l, S.Tup{p, b, S.Tup{r, w, e}}}:
      Nat.add(Bool.pick(Nat, Nat.is_eq(lab(b), tru), 1n, 0n), Nat.mul(2n, word.val(w, tru)))
    case o:
      0n

def u32.val(t: S.Tm, tru: Nat) -> Nat:
  word.val(fld(t, 0n), tru)

def str.val(t: S.Tm, +scon: Nat, +tru: Nat, hit: Bool) -> String:
  match t hit:
    case S.Tup{q, l, S.Tup{p, c, S.Tup{r, +s, e}}} True{}:
      SCon{Chr{U32.from_nat(u32.val(fld(c, 0n), tru))}, str.val(s, scon, tru, Nat.is_eq(lab(s), scon))}
    case o h:
      SNil{}

# what kind of value a label makes: 1 a Nat, 2 a U32, 3 a String, 4 a
# Char, 5 a list, 6 a tuple, 0 any other
def kind(+k: Nat, +bl: E.BL, +con: Nat, +nil: Nat, +tup: Nat) -> Nat:
  E.pkn(Bool.or(Nat.is_eq(k, E.bl.get(bl, 8n)), Nat.is_eq(k, E.bl.get(bl, 9n))), 1n,
    E.pkn(Nat.is_eq(k, E.bl.get(bl, 0n)), 2n,
    E.pkn(Bool.or(Nat.is_eq(k, E.bl.get(bl, 6n)), Nat.is_eq(k, E.bl.get(bl, 7n))), 3n,
    E.pkn(Nat.is_eq(k, E.bl.get(bl, 5n)), 4n,
    E.pkn(Bool.or(Nat.is_eq(k, con), Nat.is_eq(k, nil)), 5n,
    E.pkn(Nat.is_eq(k, tup), 6n, 0n))))))

type SO is Data:
  SV{+t: S.Tm}
  SK{+k: Nat, +t: S.Tm}
  SF{+ts: List<&2, S.Tm>, +sep: String}
  SL{+t: S.Tm, +sep: String}
  ST{+t: S.Tm}

# the tables a value is shown with
type SX is Data:
  SX{+cs: List<&2, E.CI>, +bl: E.BL, +con: Nat, +nil: Nat, +tup: Nat}

def sx.kind(x: SX, k: Nat) -> Nat:
  match x:
    case SX{cs, bl, con, nil, tup}:
      kind(k, bl, con, nil, tup)

def sx.name(x: SX, +k: Nat) -> String:
  match x:
    case SX{+cs, bl, con, nil, tup}:
      ci.name(cs, ci.hit(cs, k), k)

def sx.bl(x: SX, i: Nat) -> Nat:
  match x:
    case SX{cs, bl, con, nil, tup}:
      E.bl.get(bl, i)

def sx.con(x: SX) -> Nat:
  match x:
    case SX{cs, bl, con, nil, tup}:
      con

def sx.tup(x: SX) -> Nat:
  match x:
    case SX{cs, bl, con, nil, tup}:
      tup

def sh(+f: Nat, +x: SX, op: SO) -> String:
  match f op:
    case 0n o:
      "..."
    case 1n+g SV{S.Tup{q, S.Lab{k}, p}}:
      sh(g, x, SK{sx.kind(x, k), S.Tup{q, S.Lab{k}, p}})
    case 1n+g SV{S.Rfl{}}:
      "{==}"
    case 1n+g SV{S.Lab{k}}:
      "&" ++ Nat.show(k)
    case 1n+g SV{t}:
      "<function>"
    case 1n+g SK{1n, t}:
      Nat.show(nat.val(t, sx.bl(x, 9n), Nat.is_eq(lab(t), sx.bl(x, 9n)))) ++ "n"
    case 1n+g SK{2n, t}:
      Nat.show(u32.val(t, sx.bl(x, 3n)))
    case 1n+g SK{3n, t}:
      String.quote(str.val(t, sx.bl(x, 6n), sx.bl(x, 3n), Nat.is_eq(lab(t), sx.bl(x, 6n))))
    case 1n+g SK{4n, t}:
      "'" ++ Char.quote(39, Chr{U32.from_nat(u32.val(fld(t, 0n), sx.bl(x, 3n)))}) ++ "'"
    case 1n+g SK{5n, t}:
      "[" ++ sh(g, x, SL{t, ""}) ++ "]"
    case 1n+g SK{6n, t}:
      "(" ++ sh(g, x, ST{t}) ++ ")"
    case 1n+g SK{j, S.Tup{q, S.Lab{k}, p}}:
      E.strip(sx.name(x, k)) ++ "{" ++ sh(g, x, SF{pay(p), ""}) ++ "}"
    case 1n+g SK{j, t}:
      "?"
    case 1n+g SF{Nil{}, sep}:
      ""
    case 1n+g SF{Con{t, r}, sep}:
      sep ++ sh(g, x, SV{t}) ++ sh(g, x, SF{r, ", "})
    case 1n+g SL{S.Tup{q, l, S.Tup{p, h, S.Tup{r, t, e}}}, sep}:
      sep ++ sh(g, x, SV{h}) ++ sh(g, x, SL{t, ", "})
    case 1n+g SL{t, sep}:
      ""
    case 1n+g ST{S.Tup{q, l, S.Tup{p, a, S.Tup{r, +b, e}}}}:
      sh(g, x, SV{a}) ++ ", " ++ Bool.pick(String, Nat.is_eq(lab(b), sx.tup(x)), sh(g, x, ST{b}), sh(g, x, SV{b}))
    case 1n+g ST{t}:
      "?"

def show(g: E.Glo, t: S.Tm) -> String:
  match g:
    case E.Glo{+names, types, laws, bl}:
      sh(1000000n, SX{cis.all(types), bl, E.lab.of(M.get(E.GE, names, "#Con")), E.lab.of(M.get(E.GE, names, "#Nil")), E.lab.of(M.get(E.GE, names, "#Tuple"))}, SV{t})
