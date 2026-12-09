module

public import Silmaril.Machine.MemInterface.V2.Sail.Defs
public import Silmaril.Machine.MemInterface.V2.Free.Defs

/-!
# Interpreting memory commands

The same deterministic handler used by `MemOp.run` interprets free request
trees in `StateM`. A single request preserves both the reply and the new state,
including when the reply carries an abort.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail

open Silmaril.Machine.MemInterface.V2.MonadImpl (MonadInterface)
open Silmaril.Machine.MemInterface.V2.Free (FreeI)

/-- Use a deterministic memory oracle as a stateful command handler. -/
@[instance_reducible] def MemStep.toMonadInterface {cfg : V2.Config} {σ : Type}
    (step : MemStep cfg σ) : MonadInterface (V2.interface cfg) (StateM σ) :=
  ⟨step⟩

/-- Interpreting a single command returns the oracle's reply and state. -/
theorem MemStep.interp_perform {cfg : V2.Config} {σ : Type}
    (step : MemStep cfg σ) (c : V2.Cmd cfg) :
    letI := step.toMonadInterface
    FreeI.interp (I := V2.interface cfg) (M := StateM σ) (.request c .ret) = step c := by
  rfl

end Silmaril.Machine.MemInterface.V2.Sail
