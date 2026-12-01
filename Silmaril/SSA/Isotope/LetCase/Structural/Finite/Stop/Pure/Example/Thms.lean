module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Example

/-! # A declared-pure note is erased; halting requests stay observable

In the signature `MixedOp`, `note` consumes an atom and passes the purity test
`false`; `stop b` does not. Natively, noting the atom equals `()`, so it is valid
at purity test `false`. In the pure-unit model the note is answered with
`pure ()`, without a request. The two halting requests remain separated by
the same class.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure.Example

open LocallyNameless (AbortEquiv)
open Silmaril.Isotope.Semantics (BoundEnv)

theorem pureUnit : PureUnit (α := Unit) (Φ := MixedOp) false :=
  ExampleProofs.pureUnit

/-- Noting an atom is natively `()`. -/
theorem note_abortEquiv :
    AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom noteAtom .unit (.unit : Ty Unit) :=
  ExampleProofs.note_abortEquiv

theorem note_validAt : ValidAt false noteDerivation unitDerivation :=
  validAt_of_abortEquiv _ _ note_abortEquiv

/-- The pure-unit model answers the note without a request or log entry. -/
theorem prunP_note (ρ : BoundEnv (Val Unit) oneAtom) :
    prunP false noteDerivation ρ = pure PUnit.unit :=
  ExampleProofs.prunP_note ρ

/-- Different halting requests are separated at purity test `false`. -/
theorem halt_not_validAt : ¬ ValidAt false (haltDerivation true) (haltDerivation false) :=
  ExampleProofs.halt_not_validAt

theorem halt_ne :
    ¬ AbortEquiv false (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (halt true) (halt false)
      (.unit : Ty Unit) :=
  fun h => halt_not_validAt (validAt_of_abortEquiv _ _ h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure.Example
