module

public import Silmaril.SSA.BaseStructure.Standard.Footprints.Thms
public import Silmaril.SSA.BasePreservation.Escape.Test.Thms
public import Silmaril.SSA.BasePreservation.Coarse.Thms
import Silmaril.Proofs.SSA.BaseStructure.Standard.Footprints.Tests

/-! Separating tests for the new S2 certificate on Neel Krishnaswami's standard heap. -/

public section

namespace SSA.BaseStructure.Standard.Footprints

open Ref SSA.Std BasePreservation Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Certify the program whose total nonblocking typing needs both invariance and effect transfer. -/
theorem issue :
    Checked (.reg .tot (Test.exit N) (Test.issue N (Γ := Γ)) (Invariant.cell N) Fx.detNb) :=
  Proofs.Footprints.issue

/-- Neither the original block nor the heap-rule certificate works here. -/
theorem no_producer (γ : (model N).env (Addr :: Γ)) :
    ¬ Producer (returnedName N _) (Test.issue N (Γ := Γ)) (Invariant.cell N) :=
  Proofs.Footprints.no_producer γ

/-- The pointer-observation producer escapes every certificate in this new fragment.
Its forwarding equation still weakens by changing the producer. -/
theorem no_coarse (m : Mode) (ε : Fx) :
    ¬ Checked (.reg m (.arr Coarse.Data (freshExit (Weakening.result N)) .one) (Coarse.issue N []) .emp ε) :=
  Proofs.Footprints.no_coarse m ε

end SSA.BaseStructure.Standard.Footprints
