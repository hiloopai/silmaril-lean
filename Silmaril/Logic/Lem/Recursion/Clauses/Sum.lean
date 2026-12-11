module

public import Silmaril.Logic.Lem.Recursion.Clauses.Thms
public import Silmaril.Logic.Lem.Library.Scalar.Thms

/-! # An independent arithmetic interpretation of an interleaved fold -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Sum
open Core Library.Scalar
open Spine.Ordered (weaken)

abbrev step : Ty 0 := .arr .nat .nat
abbrev add : Ty 0 := .arr .nat step
abbrev fold : Ty 0 := fn .nat .nat

variable {F : Fragment} {a : Ty 0}

/-- A projected one-method dictionary after expanding its saved body. -/
def field (d : Hom Data.fragment F) (u : Term F Fin.elim0 a) : Term F Fin.elim0 a :=
  .app ((Data.fst a .bool).map d) (.app (.app ((Data.pair a .bool).map d) u) (.bool true))

structure Inputs (F : Fragment) where
  data : Hom Data.fragment F
  scalar : Hom Library.Scalar.fragment F

variable (i : Inputs F)

def Inputs.plus : Term F Fin.elim0 add :=
  field i.data ((External.arithmetic .nat .add).term.map i.scalar)

def Inputs.number (k : Nat) : Term F Fin.elim0 (.nat : Ty 0) :=
  let convert : Term F Fin.elim0 (.arr numeral .nat : Ty 0) :=
    .lam (.app ((External.fromNumeral .nat).term.map i.scalar) (.var 0))
  .app (field i.data convert) ((payload k).map i.scalar)

def Inputs.binary : Term F Fin.elim0 add :=
  .lam (.lam (.app (.app (weaken i.plus) (.var 1)) (.var 0)))

def Inputs.group (k : Nat) : Group F .nat .nat step where
  peer := .lam (.app (.app (weaken i.plus) (.var 0)) (weaken (i.number k)))
  nil := weaken (i.number 0)
  cons := .app (.app (weaken i.plus) (.app (.var 0) (.var 3))) (.app (.var 1) (.var 2))

def total (k : Nat) (xs : List Nat) := (xs.map (· + k)).sum

end Silmaril.Logic.Lem.Recursion.Clauses.Sum
