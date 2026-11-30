module

public import Silmaril.Calculi.Halting.BinaryLambda.Defs

public section

namespace Silmaril.Calculi.Halting.BinaryLambda

open Silmaril.Calculi.BusyBeaver.BinaryLambda
open Silmaril.Logic.Halting

/-- Acceptance preserves the exact contraction count and result of the native run. -/
theorem accepts_iff_haltsIn (p : ClosedTerm) (steps : Nat) (result : Term) :
    computation.accepts p (steps, result) ↔ HaltsIn p.term steps result :=
  Iff.rfl

/-- A program halts in the model exactly when it halts by native leftmost evaluation. -/
theorem halts_iff (p : ClosedTerm) : computation.Halts p ↔ Halts p.term :=
  ⟨fun ⟨⟨steps, result⟩, h⟩ => ⟨steps, result, h⟩,
    fun ⟨steps, result, h⟩ => ⟨(steps, result), h⟩⟩

end Silmaril.Calculi.Halting.BinaryLambda
