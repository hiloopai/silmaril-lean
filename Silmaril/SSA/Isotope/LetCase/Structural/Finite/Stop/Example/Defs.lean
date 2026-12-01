module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs

/-! # A signature with a sum-valued request and two halting requests -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `ask` answers with a bit; `stop b` never answers. -/
inductive Op where
  | ask
  | stop (bit : Bool)
  deriving DecidableEq

instance : HasTy Op Types where
  src _ := .unit
  trg
    | .ask => .coprod .unit .unit
    | .stop _ => .empty

/-- Abort on the empty reply of `stop b` directly. -/
def halt (bit : Bool) : Term Op 0 := .abort (.op (.stop bit) .unit)

def haltDerivation (bit : Bool) :
    Derivation Op (Γ₀ (α := Empty)) .nil (halt bit) (.unit : Types) :=
  .abort (.op (f := Op.stop bit) .unit)

/-- Bind the empty reply of `stop b`, then abort on the bound variable. -/
def haltSequenced (bit : Bool) : Term Op 0 := .let₁ (.op (.stop bit) .unit) (.abort (.bv 0))

def haltSequencedDerivation (bit : Bool) :
    Derivation Op (Γ₀ (α := Empty)) .nil (haltSequenced bit) (.unit : Types) :=
  .let₁ (.op (f := Op.stop bit) .unit) (.abort .bv)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example
