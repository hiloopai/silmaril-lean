module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Defs

/-! # A pure lookup returning an atom payload or nothing

`find : atom → atom + unit` is declared pure and `send : atom → unit` is a
request. The programs case on `find x` and, when it finds an atom, send
either that payload or the input `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive PayOp where
  | find
  | send
  deriving DecidableEq

instance : HasTy PayOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff PayOp Bool where
  eff
    | .find => false
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- The context of the found branch: slot `0` is the payload, slot `1` the
input. -/
abbrev found : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

abbrev missing : BoundCtx (Ty Unit) 2 := oneAtom.snoc .unit

/-- The query argument: the input atom. -/
def input : Symbol oneAtom (instrSrc (τ := Ty Unit) PayOp.find) := .var 0 () rfl

theorem find_trg : instrTrg (τ := Ty Unit) PayOp.find = .coprod (.base ()) .unit := rfl

/-- Send slot `j` of the found branch. -/
def sendSlot (j : Fin 2) : Tm Empty PayOp 2 := .op .send (.bv j)

def sendSlotDerivation (j : Fin 2) (hj : found.get j = .base ()) :
    Derivation PayOp Γ₀ found (sendSlot j) .unit :=
  .op (f := PayOp.send) (varDerivation j hj)

/-- Case on `find x`, sending slot `j` when an atom is found. -/
def lookupSend (j : Fin 2) : Tm Empty PayOp 1 :=
  .case (.op .find (input.term (Φ := PayOp))) (sendSlot j) .unit

def lookupSendDerivation (j : Fin 2) (hj : found.get j = .base ()) :
    Derivation PayOp Γ₀ oneAtom (lookupSend j) .unit :=
  .case (opDerivation find_trg input.derivation) (sendSlotDerivation j hj) .unit

/-- Send the found payload. -/
def sendPayload : Tm Empty PayOp 1 := lookupSend 0

/-- Send the input, ignoring the payload. -/
def sendInput : Tm Empty PayOp 1 := lookupSend 1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example
