module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Defs

/-! # A declared-pure boolean query asked twice -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `test` is a declared-pure boolean query on an atom; `send` and `halt` are
requests. -/
inductive QueryOp where
  | test
  | send
  | halt
  deriving DecidableEq

instance : HasTy QueryOp (Ty Unit) where
  src
    | .test => .base ()
    | .send => .base ()
    | .halt => .unit
  trg
    | .test => .coprod .unit .unit
    | .send => .unit
    | .halt => .unit

/-- Only `test` passes the purity test `false`. -/
instance : HasEff QueryOp Bool where
  eff
    | .test => false
    | .send => true
    | .halt => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- Ask `test a`. -/
def query : Tm Empty QueryOp 1 := .op .test (.bv 0)

def queryDerivation : Derivation QueryOp Γ₀ oneAtom query (.coprod .unit .unit) :=
  .op (f := QueryOp.test) (varDerivation 0 rfl)

/-- Branch once on `test a`: send `a` on the left, halt on the right. -/
def once : Tm Empty QueryOp 1 := .case query (.op .send (.bv 1)) (.op .halt .unit)

def onceDerivation : Derivation QueryOp Γ₀ oneAtom once .unit :=
  .case queryDerivation (.op (f := QueryOp.send) (varDerivation 1 rfl))
    (.op (f := QueryOp.halt) .unit)

/-- Branch on `test a`, and on the left branch ask `test a` again. -/
def twice : Tm Empty QueryOp 1 :=
  .case query (.case (.op .test (.bv 1)) (.op .send (.bv 2)) (.op .halt .unit)) (.op .halt .unit)

def twiceDerivation : Derivation QueryOp Γ₀ oneAtom twice .unit :=
  .case queryDerivation
    (.case (.op (f := QueryOp.test) (varDerivation 1 rfl))
      (.op (f := QueryOp.send) (varDerivation 2 rfl)) (.op (f := QueryOp.halt) .unit))
    (.op (f := QueryOp.halt) .unit)

def sendDerivation : Derivation QueryOp Γ₀ oneAtom (.op .send (.bv 0)) .unit :=
  .op (f := QueryOp.send) (varDerivation 0 rfl)

def haltDerivation : Derivation QueryOp Γ₀ oneAtom (.op .halt .unit) .unit :=
  .op (f := QueryOp.halt) .unit

/-- The unit argument of `halt` in the code values. -/
abbrev unitArg : CVal Unit QueryOp (instrSrc (τ := Ty Unit) QueryOp.halt) := PUnit.unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example
