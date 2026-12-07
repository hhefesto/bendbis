import Base

# A program as the reader sees it: one file's declarations. Lists, tuples,
# operators, strings' quotes and do blocks are already their meaning here
# (a call, a constructor); a quantity is 0, 1 or 2, and 3 where a
# parameter was written bare.

type Ex is Data:
  EVar{+n: String}
  ENum{+n: Nat}
  EFlt{+n: Nat}
  ENat{+n: Nat, +e: Ex}
  EChr{+c: Nat}
  EStr{+s: String}
  ECtr{+n: String, +xs: List<&2, Ex>}
  ELam{+q: Nat, +x: String, +b: Ex}
  EApp{+f: Ex, +xs: List<&2, Ex>}
  ETyp{+n: String, +plus: Bool, +xs: List<&2, Ex>}
  EAnn{+x: Ex, +t: Ex}
  ERfl{}
  EEql{+a: Ex, +b: Ex, +t: Ex}
  ERwt{+e: Ex, +nm: String, +p: Ex, +b: Ex}
  EAll{+q: Nat, +x: String, +a: Ex, +b: Ex}
  ESig{+x: String, +a: Ex, +b: Ex}
  EQua{+n: Nat}
  EMin{+a: Ex, +b: Ex}
  ELet{+q: Nat, +x: String, +v: Ex, +b: Ex}
  EDes{+p: Pat, +v: String, +b: Ex}
  EPar{+xs: List<&2, String>, +vs: List<&2, Ex>, +b: Ex}
  EMat{+xs: List<&2, String>, +cs: List<&2, Case>}
  EHol{+n: String}
  ENil{}
  EErr{+m: String}

type Pat is Data:
  PVar{+plus: Bool, +n: String}
  PCtr{+n: String, +ps: List<&2, Pat>}
  PNum{+n: Nat}
  PChr{+c: Nat}
  PStr{+s: String}
  PNat{+n: Nat, +p: Pat}
  PErr{}

type Case is Data:
  Case{+ps: List<&2, Pat>, +b: Ex}

type Par is Data:
  Par{+q: Nat, +n: String, +t: Ex}

type Ctr is Data:
  Ctr{+n: String, +fs: List<&2, Par>}

type Decl is Data:
  DImp{+path: String, +as: String}
  DTyp{+n: String, +ps: List<&2, Par>, +k: Ex, +cs: List<&2, Ctr>}
  DDef{+n: String, +unsafe: Bool, +ps: List<&2, Par>, +t: Ex, +b: Ex}
  DLaw{+n: String, +t: Ex}
  DErr{+m: String}
