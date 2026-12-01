module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Defs

/-! # A signature with a declared-pure note and halting requests -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `note` consumes an atom and is declared pure; `stop b` never answers. -/
inductive MixedOp where
  | note
  | stop (bit : Bool)
  deriving DecidableEq

instance : HasTy MixedOp (Ty Unit) where
  src
    | .note => .base ()
    | .stop _ => .unit
  trg
    | .note => .unit
    | .stop _ => .empty

/-- Only `note` passes the purity test `false`. -/
instance : HasEff MixedOp Bool where
  eff
    | .note => false
    | .stop _ => true

/-- One atom slot. -/
abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- Note the atom. -/
def noteAtom : Tm Empty MixedOp 1 := .op .note (.bv 0)

def noteDerivation :
    Derivation MixedOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom noteAtom (.unit : Ty Unit) :=
  .op (f := MixedOp.note) (varDerivation (Φ := MixedOp) 0 rfl)

def unitDerivation :
    Derivation MixedOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom .unit (.unit : Ty Unit) :=
  .unit

/-- Abort on the empty reply of `stop b`. -/
def halt (bit : Bool) : Tm Empty MixedOp 1 := .abort (.op (.stop bit) .unit)

def haltDerivation (bit : Bool) :
    Derivation MixedOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (halt bit) (.unit : Ty Unit) :=
  .abort (.op (f := MixedOp.stop bit) .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure.Example
