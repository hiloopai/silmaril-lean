module

public import Silmaril.Computability.BusyBeaver.Cryptids.Indexed.Defs
public import Silmaril.Computability.BusyBeaver.Beeping.Defs

@[expose] public section

/-!
# Published extended tables

The source permalinks and digests for these inputs are in
`docs/projects/computability/bbchallenge-cryptids.md`. Row and read-symbol order start at zero.
-/

namespace Silmaril.Computability.BusyBeaver.Cryptids

def zf192Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/zf192.tm"

def zf192 : Option (IndexedTable 192 2) :=
  IndexedTable.parse 192 2 (some 192) zf192Source

def pa196Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/pa196.tm"

def pa196 : Option (IndexedTable 196 2) :=
  IndexedTable.parse 196 2 (some 196) pa196Source

def zfcI3334Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/zfcI3334.tm"

def zfcI3334 : Option (IndexedTable 334 2) :=
  IndexedTable.parse 334 2 (some 334) zfcI3334Source

def riemann95Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/riemann95.tm"

def riemann95 : Option (IndexedTable 95 2) :=
  IndexedTable.parse 95 2 none riemann95Source

def brocard28Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/brocard28.tm"

def brocard28 : Option (IndexedTable 28 2) :=
  IndexedTable.parse 28 2 none brocard28Source

def brocard27Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/brocard27.tm"

def brocard27 : Option (IndexedTable 27 2) :=
  IndexedTable.parse 27 2 none brocard27Source

def riesel45Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/riesel45.tm"

def riesel45 : Option (IndexedTable 45 2) :=
  IndexedTable.parse 45 2 none riesel45Source

def pEqualsNp278Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/pEqualsNp278.tm"

def pEqualsNp278 : Option (IndexedTable 278 2) :=
  IndexedTable.parse 278 2 none pEqualsNp278Source

def pEqualsNp278Beeper : Option (BeepingMachine (Fin 278) (Fin 2)) :=
  pEqualsNp278.map fun table => ⟨table.toMachine, 10⟩

def pEqualsPspace291Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/pEqualsPspace291.tm"

def pEqualsPspace291 : Option (IndexedTable 291 2) :=
  IndexedTable.parse 291 2 none pEqualsPspace291Source

def pEqualsPspace291Beeper : Option (BeepingMachine (Fin 291) (Fin 2)) :=
  pEqualsPspace291.map fun table => ⟨table.toMachine, 10⟩

def pEqualsPp295Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/pEqualsPp295.tm"

def pEqualsPp295 : Option (IndexedTable 295 2) :=
  IndexedTable.parse 295 2 none pEqualsPp295Source

def pEqualsPp295Beeper : Option (BeepingMachine (Fin 295) (Fin 2)) :=
  pEqualsPp295.map fun table => ⟨table.toMachine, 15⟩

def npEqualsConp317Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/npEqualsConp317.tm"

def npEqualsConp317 : Option (IndexedTable 317 2) :=
  IndexedTable.parse 317 2 none npEqualsConp317Source

def npEqualsConp317Beeper : Option (BeepingMachine (Fin 317) (Fin 2)) :=
  npEqualsConp317.map fun table => ⟨table.toMachine, 7⟩

def factorization324Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/factorization324.tm"

def factorization324 : Option (IndexedTable 324 2) :=
  IndexedTable.parse 324 2 none factorization324Source

def factorization324Beeper : Option (BeepingMachine (Fin 324) (Fin 2)) :=
  factorization324.map fun table => ⟨table.toMachine, 5⟩

def discreteLog400Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/discreteLog400.tm"

def discreteLog400 : Option (IndexedTable 400 2) :=
  IndexedTable.parse 400 2 none discreteLog400Source

def discreteLog400Beeper : Option (BeepingMachine (Fin 400) (Fin 2)) :=
  discreteLog400.map fun table => ⟨table.toMachine, 4⟩

def linearMultiply403Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/linearMultiply403.tm"

def linearMultiply403 : Option (IndexedTable 403 2) :=
  IndexedTable.parse 403 2 none linearMultiply403Source

def linearMultiply403Beeper : Option (BeepingMachine (Fin 403) (Fin 2)) :=
  linearMultiply403.map fun table => ⟨table.toMachine, 30⟩

def graphIsomorphism415Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/graphIsomorphism415.tm"

def graphIsomorphism415 : Option (IndexedTable 415 2) :=
  IndexedTable.parse 415 2 none graphIsomorphism415Source

def graphIsomorphism415Beeper : Option (BeepingMachine (Fin 415) (Fin 2)) :=
  graphIsomorphism415.map fun table => ⟨table.toMachine, 4⟩

def linearNtt469Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/linearNtt469.tm"

def linearNtt469 : Option (IndexedTable 469 2) :=
  IndexedTable.parse 469 2 none linearNtt469Source

def linearNtt469Beeper : Option (BeepingMachine (Fin 469) (Fin 2)) :=
  linearNtt469.map fun table => ⟨table.toMachine, 12⟩

def twinPrimes19Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/twinPrimes19.tm"

def twinPrimes19 : Option (IndexedTable 19 2) :=
  IndexedTable.parse 19 2 none twinPrimes19Source

def twinPrimes19Beeper : Option (BeepingMachine (Fin 19) (Fin 2)) :=
  twinPrimes19.map fun table => ⟨table.toMachine, 5⟩

def npInPPoly325Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/npInPPoly325.tm"

def npInPPoly325 : Option (IndexedTable 325 2) :=
  IndexedTable.parse 325 2 none npInPPoly325Source

def npInPPoly325Beeper : Option (BeepingMachine (Fin 325) (Fin 2)) :=
  npInPPoly325.map fun table => ⟨table.toMachine, 6⟩

def promiseBpp333Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/promiseBpp333.tm"

def promiseBpp333 : Option (IndexedTable 333 2) :=
  IndexedTable.parse 333 2 none promiseBpp333Source

def promiseBpp333Beeper : Option (BeepingMachine (Fin 333) (Fin 2)) :=
  promiseBpp333.map fun table => ⟨table.toMachine, 15⟩

def lEqualsP373Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/lEqualsP373.tm"

def lEqualsP373 : Option (IndexedTable 373 2) :=
  IndexedTable.parse 373 2 none lEqualsP373Source

def lEqualsP373Beeper : Option (BeepingMachine (Fin 373) (Fin 2)) :=
  lEqualsP373.map fun table => ⟨table.toMachine, 6⟩

def lEqualsNl415Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/lEqualsNl415.tm"

def lEqualsNl415 : Option (IndexedTable 415 2) :=
  IndexedTable.parse 415 2 none lEqualsNl415Source

def lEqualsNl415Beeper : Option (BeepingMachine (Fin 415) (Fin 2)) :=
  lEqualsNl415.map fun table => ⟨table.toMachine, 6⟩

def linearMatrixMultiply494Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/linearMatrixMultiply494.tm"

def linearMatrixMultiply494 : Option (IndexedTable 494 2) :=
  IndexedTable.parse 494 2 none linearMatrixMultiply494Source

def linearMatrixMultiply494Beeper : Option (BeepingMachine (Fin 494) (Fin 2)) :=
  linearMatrixMultiply494.map fun table => ⟨table.toMachine, 30⟩

def riemann744Source : String :=
  include_str "../../../../../data/busy-beaver/cryptids/riemann744.tm"

def riemann744 : Except NamedTableError (NamedTable 744 2) :=
  NamedTable.parse 744 2 riemann744Source

/-- Source state labels for the Riesel table, in row order. In particular `H` is a
working state. The source's absent cells are the only halt attempts. -/
def riesel45StateNames : List String :=
  (include_str "../../../../../data/busy-beaver/cryptids/riesel45.states").splitOn "\n"
    |>.dropLast

end Silmaril.Computability.BusyBeaver.Cryptids
