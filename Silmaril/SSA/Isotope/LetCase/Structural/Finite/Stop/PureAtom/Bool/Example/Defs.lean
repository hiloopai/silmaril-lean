module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Defs

/-! # Two independent Boolean queries on two atoms -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `test` is a declared-pure Boolean query on an atom. -/
inductive BoolOp where
  | test
  deriving DecidableEq

instance : HasTy BoolOp (Ty Unit) where
  src _ := .base ()
  trg _ := boolTy

instance : HasEff BoolOp Bool where
  eff _ := false

/-- Two atom slots. -/
abbrev twoAtoms : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc (.base ())).snoc (.base ())

def ops : Fin 2 → BoolOp := fun _ => .test

/-- Key `i` asks `test` on atom slot `i`. -/
def args : (i : Fin 2) → Symbol twoAtoms (instrSrc (τ := Ty Unit) (ops i)) :=
  fun i => .var i () (by fin_cases i <;> rfl)

abbrev Atom := Symbol twoAtoms (.base ())

def x : Atom := .var 0 () rfl
def y : Atom := .var 1 () rfl

/-- Return `x` exactly when both queries answer `true`, testing key `0` first. -/
def firstThenSecond : QTree 2 Atom :=
  .node 0 (.node 1 (.leaf x) (.leaf y)) (.node 1 (.leaf y) (.leaf y))

/-- The same function, testing key `1` first and without a redundant test. -/
def secondThenFirst : QTree 2 Atom := .node 1 (.node 0 (.leaf x) (.leaf y)) (.leaf y)

/-- Branch on key `0` only. -/
def onFirst : QTree 2 Atom := .node 0 (.leaf x) (.leaf y)

/-- Branch on key `1` only. -/
def onSecond : QTree 2 Atom := .node 1 (.leaf x) (.leaf y)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example
