import Base
import ./Text.bend as T
import ./Core.bend as C
import ./Lex.bend as L
import ./Path.bend as Pa
import ./Err.bend as E
import ./Load.bend as Ld
import ./Gate.bend as G
import ./Gate2.bend as G2
import ./Lower.bend as Lw
import ./Img.bend as I
import ./BaseImg.bend as BI
import ./Valid.bend as V
import ./Wnf.bend as W
import ./ImgH.bend as J
import ./BaseChk.bend as BCk

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Main: the command line.
#
#   bendbis FILE --check-only   bend FILE --check-only: upstream's verdict,
#                               its text, stream and exit code
#   bendbis FILE           bend FILE: check it, then run main (milestone
#                          4: a pure main printed in normal form)
#   bendbis parse FILE..   read each FILE as bend would (its imports, Base
#                          once), print upstream's error or what it read
#   bendbis gate2 UP OUT FILE..   milestone 2's gate (Gate2.bend)
#   bendbis lower FILE     G(FILE): the file with bendbis's additions
#                          lowered to upstream Bend (Lower.bend)
#
# The environment: BENDBIS_BASE, the base.bend to read (default
# $HOME/src/bend2-upstream/bend2/base.bend); BEND_LIB as bend reads it;
# BENDBIS_LIB, the directory of F64.bend (default $HOME/src/bendbis/lib).

def env.or(r: Result<&1, &1, U32 & String, String>, d: String) -> String:
  match r:
    case Done{v}:
      v
    case Fail{e}:
      d

def env(name: String, d: String) -> IO(String):
  do IO<String>:
    r : Result<&1, &1, U32 & String, String> <- IO.get_env(name)
    return env.or(r, d)

type Cfg is Data:
  Cfg{cwd: String, base: String, lib: String}

def cfg() -> IO(Cfg):
  do IO<Cfg>:
    +home : String <- env("HOME", "/")
    +cwd : String <- env("PWD", "/")
    base : String <- env("BENDBIS_BASE", home ++ "/src/bend2-upstream/bend2/base.bend")
    lib : String <- env("BEND_LIB", home ++ "/.bend/lib")
    return Cfg{cwd, Pa.p.resolve(cwd, base), Pa.p.resolve(cwd, lib) ++ "/"}

def fr.count(fs: List<&2, Ld.Fr>, n: U32) -> U32:
  match fs:
    case Nil{}:
      n
    case Con{Ld.Fr{p, ns, al, ds, tx, fi}, t}:
      fr.count(t, (n + U32.from_nat(List.length(&2, C.Dcl, ds)) : U32))

# the term nodes of a file's declarations: types and values
def ds.size(ds: List<&2, C.Dcl>, +n: U32) -> U32:
  match ds:
    case Nil{}:
      n
    case Con{C.DAdt{k, a, g, T, cs}, t}:
      ds.size(t, C.tms.size(4294967295n, [T], n))
    case Con{C.DDef{k, a, x, T, v, u, ffi, l, fl}, t}:
      ds.size(t, C.tms.size(4294967295n, T <> Maybe.default(&2, List<&2, C.Tm>, Maybe.map(&2, C.Tm, List<&2, C.Tm>, x => [x], v), Nil{}), n))

def fr.size(fs: List<&2, Ld.Fr>, +n: U32) -> U32:
  match fs:
    case Nil{}:
      n
    case Con{Ld.Fr{p, ns, al, ds, tx, fi}, t}:
      fr.size(t, ds.size(ds, n))

def show.ok(+file: String, ld: Ld.Ld) -> String:
  +fs = Ld.ld.files(ld)
  "parsed " ++ file ++ ": " ++ U32.show(U32.from_nat(List.length(&2, Ld.Fr, fs))) ++ " files, " ++ U32.show(fr.count(fs, 0)) ++ " declarations, " ++ U32.show(fr.size(fs, 0)) ++ " term nodes"

def report(+file: String, r: Ld.LR) -> IO(U32):
  match r:
    case Ld.LOk{ld}:
      do IO<U32>:
        IO.print(show.ok(file, ld))
        return 0
    case Ld.LErr{e}:
      do IO<U32>:
        IO.print_err("SOME PROOFS FAIL\n" ++ E.Err.show(e))
        return 1

def parse.each(fs: List<String>, +c: Cfg, +base: L.Bk, +rc: U32) -> IO(U32):
  match fs:
    case Nil{}:
      IO.pure(U32, rc)
    case Con{+f, t}:
      match c:
        case Cfg{+cwd, +bp, +lib}:
          do IO<U32>:
            r : Ld.LR <- Ld.load.entry(f, Pa.p.resolve(cwd, f), Ld.ld.entry(bp, base, lib))
            n : U32 <- report(f, r)
            parse.each(t, Cfg{cwd, bp, lib}, base, U32.max(rc, n))

def base.of(r: Ld.LR) -> L.Bk:
  match r:
    case Ld.LOk{ld}:
      Ld.ld.bk(ld)
    case Ld.LErr{e}:
      L.bk.nil()

def base.err(r: Ld.LR) -> Maybe<&2, String>:
  match r:
    case Ld.LOk{ld}:
      None{}
    case Ld.LErr{e}:
      Some{E.Err.show(e)}

def main.parse.go(e: Maybe<&2, String>, fs: List<String>, c: Cfg, base: L.Bk) -> IO(Unit):
  match e:
    case Some{m}:
      IO.die(Unit, 2, "bendbis: Base did not parse:\n" ++ m)
    case None{}:
      do IO<Unit>:
        rc : U32 <- parse.each(fs, c, base, 0)
        IO.exit(rc)

def main.parse(fs: List<String>, c: Cfg) -> IO(Unit):
  match c:
    case Cfg{+cwd, +bp, +lib}:
      do IO<Unit>:
        +br : Ld.LR <- Ld.base.load(bp, lib)
        main.parse.go(base.err(br), fs, Cfg{cwd, bp, lib}, base.of(br))

def USAGE() -> String:
  "usage: bendbis FILE --check-only\n       bendbis FILE\n       bendbis lower FILE\n       bendbis parse FILE..\n       bendbis gate2 UPDIR OUTDIR FILE..\n       bendbis gate1 UPDIR OUTDIR FILE.. (BENDBIS_RT_CAP: the round trip's term size cap)\n       bendbis blocks MD STEM (each ```python block of MD as STEM_NN.bend)"

def gate1.base(e: Maybe<&2, String>, fs: List<String>, c: Cfg, base: L.Bk, +cap: U32) -> IO(Unit):
  match e fs c:
    case Some{m} _ _:
      IO.die(Unit, 2, "bendbis: Base did not parse:\n" ++ m)
    case None{} Con{up, Con{out, files}} Cfg{cwd, bp, lib}:
      G.gate.run(files, cwd, bp, base, lib, up, out, cap)
    case None{} _ _:
      IO.die(Unit, 2, USAGE())

def main.gate1(fs: List<String>, c: Cfg) -> IO(Unit):
  match c:
    case Cfg{+cwd, +bp, +lib}:
      do IO<Unit>:
        +br : Ld.LR <- Ld.base.load(bp, lib)
        cs : String <- env("BENDBIS_RT_CAP", "2000000")
        gate1.base(base.err(br), fs, Cfg{cwd, bp, lib}, base.of(br), Maybe.default(&2, U32, U32.read(cs), 2000000))

def main.code(+cmd: String) -> Nat:
  Bool.pick(Nat, String.eq(cmd, "parse"), 1n, Bool.pick(Nat, String.eq(cmd, "gate1"), 2n, Bool.pick(Nat, String.eq(cmd, "blocks"), 3n, Bool.pick(Nat, String.eq(cmd, "gate2"), 4n, Bool.pick(Nat, String.eq(cmd, "lower"), 5n, Bool.pick(Nat, String.eq(cmd, "baseimg"), 6n, Bool.pick(Nat, String.eq(cmd, "baseimg-check"), 7n, Bool.pick(Nat, String.eq(cmd, "basechk"), 8n, Bool.pick(Nat, String.eq(cmd, "basechk-check"), 9n, 0n)))))))))

# G(FILE) on stdout
def main.lower.out(mb: Maybe<&2, List<&2, U32>>, +real: String, lib: String) -> IO(Unit):
  match mb:
    case None{}:
      IO.die(Unit, 1, "bendbis: no such file: " ++ real)
    case Some{bytes}:
      IO.write(T.str(Lw.lower(T.of_bytes(bytes), T.units(Pa.p.relative(Pa.p.dir(real), lib)))))

def main.lower.at(+real: String) -> IO(Unit):
  do IO<Unit>:
    mb : Maybe<&2, List<&2, U32>> <- Ld.slurp(real)
    lib : String <- Lw.f64.path()
    main.lower.out(mb, real, lib)

def main.lower(fs: List<String>, c: Cfg) -> IO(Unit):
  match fs c:
    case Con{f, Nil{}} Cfg{cwd, bp, lib}:
      main.lower.at(Pa.p.resolve(cwd, f))
    case _ _:
      IO.die(Unit, 2, USAGE())

def main.blocks(fs: List<String>) -> IO(Unit):
  match fs:
    case Con{md, Con{stem, Nil{}}}:
      G.blocks(md, stem)
    case _:
      IO.die(Unit, 2, USAGE())

def main.check(act: G2.Act, +f: String, c: Cfg) -> IO(Unit):
  match c:
    case Cfg{cwd, bp, lib}:
      G2.check.main(act, f, cwd, bp, lib)

def main.gate2(fs: List<String>, c: Cfg) -> IO(Unit):
  match fs c:
    case Con{up, Con{out, files}} Cfg{cwd, bp, lib}:
      G2.gate.run(files, cwd, bp, lib, up, out)
    case _ _:
      IO.die(Unit, 2, USAGE())

# bendbis baseimg FILE..: src/BaseImg.bend for these base.bend files (Img.bend)
def img.text(m: Maybe<&2, I.BImg>, +f: String) -> String:
  match m:
    case Some{i}:
      I.p.img(i, "")
    case None{}:
      "bendbis: no image of " ++ f

def img.one(+f: String, +c: Cfg) -> IO(String):
  match c:
    case Cfg{+cwd, bp, +lib}:
      +p = Pa.p.resolve(cwd, f)
      do IO<String>:
        mb : Maybe<&2, List<&2, U32>> <- Ld.slurp(p)
        +bytes : List<&2, U32> = Maybe.default(&2, List<&2, U32>, mb, Nil{})
        r : Ld.LR <- Ld.base.read(bytes, p, lib)
        return img.text(Ld.img.of(r, bytes), f)

def img.all(fs: List<String>, +c: Cfg, acc: List<&2, String>) -> IO(List<&2, String>):
  match fs:
    case Nil{}:
      IO.pure(List<&2, String>, List.reverse(&2, String, acc))
    case Con{+f, t}:
      do IO<List<&2, String>>:
        s : String <- img.one(f, c)
        img.all(t, c, s <> acc)

def IMG_HEAD() -> String:
  "import Base\nimport ./Core.bend as C\nimport ./Lex.bend as L\nimport ./Img.bend as I\n\n# made by gate/baseimg.sh (`bendbis baseimg FILE..`): Base's read, for each\n# base.bend bendbis knows (Img.bend); edit nothing here by hand\ndef imgs() -> List<&2, I.BImg>:\n  ["

def main.baseimg(fs: List<String>, c: Cfg) -> IO(Unit):
  do IO<Unit>:
    xs : List<&2, String> <- img.all(fs, c, Nil{})
    IO.print(IMG_HEAD() ++ String.join(xs, ",\n   ") ++ "]")

# bendbis baseimg-check FILE: FILE read as a file and as bendbis's build
# answers it (its image when it has one), both printed in full, compared
def img.say(z: Bool, same: Bool, +n: Nat) -> IO(Unit):
  match same:
    case True{}:
      IO.print(Bool.pick(String, z, "image: ", "no image: ") ++ "same (" ++ Nat.show(n) ++ " characters)")
    case False{}:
      IO.die(Unit, 1, Bool.pick(String, z, "image: ", "no image: ") ++ "DIFF")

def img.cmp(z: Bool, +a: String, b: String) -> IO(Unit):
  img.say(z, String.eq(a, b), String.length(a))

def main.imgcheck(fs: List<String>, c: Cfg) -> IO(Unit):
  match fs c:
    case Con{f, Nil{}} Cfg{cwd, bp, lib}:
      +p = Pa.p.resolve(cwd, f)
      +l = lib
      do IO<Unit>:
        mb : Maybe<&2, List<&2, U32>> <- Ld.slurp(p)
        +bytes : List<&2, U32> = Maybe.default(&2, List<&2, U32>, mb, Nil{})
        r1 : Ld.LR <- Ld.base.read(bytes, p, l)
        r2 : Ld.LR <- Ld.base.got(bytes, p, l)
        img.cmp(Maybe.is_some(&2, I.BImg, I.find(I.fp(bytes), BI.imgs())), Ld.lr.text(r1), Ld.lr.text(r2))
    case _ _:
      IO.die(Unit, 2, USAGE())

# bendbis basechk FILE..: src/BaseChk.bend for these base.bend files (each
# read as Base, then checked as Valid's base.check checks it, with no
# elaboration kept)
def chk.img.text(m: Maybe<&2, J.BChk>, +f: String) -> String:
  match m:
    case Some{c}:
      J.p.chk(c, "")
    case None{}:
      "bendbis: no check of " ++ f

def chk.text(r: Ld.LR, +p: String, +f: String) -> String:
  match r:
    case Ld.LOk{ld}:
      +frs = Ld.ld.files(ld)
      chk.img.text(V.chk.of(V.base.check(frs, p, W.el.off()), V.base.fp(frs)), f)
    case Ld.LErr{e}:
      "bendbis: no check of " ++ f

def chk.one(+f: String, +c: Cfg) -> IO(String):
  match c:
    case Cfg{+cwd, bp, +lib}:
      +p = Pa.p.resolve(cwd, f)
      do IO<String>:
        r : Ld.LR <- Ld.base.load(p, lib)
        return chk.text(r, p, f)

def chk.all(fs: List<String>, +c: Cfg, acc: List<&2, String>) -> IO(List<&2, String>):
  match fs:
    case Nil{}:
      IO.pure(List<&2, String>, List.reverse(&2, String, acc))
    case Con{+f, t}:
      do IO<List<&2, String>>:
        s : String <- chk.one(f, c)
        chk.all(t, c, s <> acc)

def CHK_HEAD() -> String:
  "import Base\nimport ./Core.bend as C\nimport ./High.bend as H\nimport ./Wnf.bend as W\nimport ./ImgH.bend as J\n\n# made by gate/basechk.sh (`bendbis basechk FILE..`): Base's check, for\n# each base.bend bendbis knows (ImgH.bend); edit nothing here by hand\ndef chks() -> List<&2, J.BChk>:\n  ["

def main.basechk(fs: List<String>, c: Cfg) -> IO(Unit):
  do IO<Unit>:
    xs : List<&2, String> <- chk.all(fs, c, Nil{})
    IO.print(CHK_HEAD() ++ String.join(xs, ",\n   ") ++ "]")

# bendbis basechk-check FILE: FILE read as Base, checked as base.check
# checks it and as bendbis's build answers it (its image when it has one),
# both printed in full, compared
def chk.cmp(r: Ld.LR, +p: String) -> IO(Unit):
  match r:
    case Ld.LOk{ld}:
      +frs = Ld.ld.files(ld)
      img.cmp(Maybe.is_some(&2, J.BChk, J.find(V.base.fp(frs), BCk.chks())), V.br.text(V.base.check(frs, p, W.el.off())), V.br.text(V.base.check.img(frs, p, W.el.off())))
    case Ld.LErr{e}:
      IO.die(Unit, 1, "bendbis: Base did not load")

def main.chkcheck(fs: List<String>, c: Cfg) -> IO(Unit):
  match fs c:
    case Con{f, Nil{}} Cfg{cwd, bp, lib}:
      +p = Pa.p.resolve(cwd, f)
      do IO<Unit>:
        r : Ld.LR <- Ld.base.load(p, lib)
        chk.cmp(r, p)
    case _ _:
      IO.die(Unit, 2, USAGE())

# a command, or (k = 0) `bendbis FILE [args]`: check FILE, then run main
def main.cmd(k: Nat, +f: String, fs: List<String>, c: Cfg) -> IO(Unit):
  match k:
    case 1n:
      main.parse(fs, c)
    case 2n:
      main.gate1(fs, c)
    case 3n:
      main.blocks(fs)
    case 4n:
      main.gate2(fs, c)
    case 5n:
      main.lower(fs, c)
    case 6n:
      main.baseimg(fs, c)
    case 7n:
      main.imgcheck(fs, c)
    case 8n:
      main.basechk(fs, c)
    case 9n:
      main.chkcheck(fs, c)
    case _:
      main.check(G2.ActRun{}, f, c)

def main.two(z: Bool, +f: String, +o: String, c: Cfg) -> IO(Unit):
  match z:
    case True{}:
      main.check(G2.ActChk{}, f, c)
    case False{}:
      main.cmd(main.code(f), f, [o], c)

# `bendbis FILE -o OUT` (OUT a .c file: the C; any other name: the binary
# built from it, Build.bend), else a command with
# two arguments
def main.three(z: Bool, +f: String, +o: String, +out: String, c: Cfg) -> IO(Unit):
  match z:
    case True{}:
      main.check(G2.ActC{out}, f, c)
    case False{}:
      main.cmd(main.code(f), f, [o, out], c)

def main.go(args: List<String>, c: Cfg) -> IO(Unit):
  match args:
    case Con{+f, Con{+o, Nil{}}}:
      main.two(String.eq(o, "--check-only"), f, o, c)
    case Con{+f, Con{+o, Con{+out, Nil{}}}}:
      main.three(String.eq(o, "-o"), f, o, out, c)
    case Con{+cmd, fs}:
      main.cmd(main.code(cmd), cmd, fs, c)
    case Nil{}:
      IO.die(Unit, 2, USAGE())

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    c : Cfg <- cfg()
    main.go(List.tail(&1, String, args), c)
