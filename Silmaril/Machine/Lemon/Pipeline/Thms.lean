module

public import Silmaril.Machine.Lemon.Pipeline.Defs
import Silmaril.Proofs.Machine.Lemon.Pipeline.Client

namespace Silmaril.Machine.Lemon.Pipeline

open Silmaril.Tokens.Driver

variable {α L T E F R C P SO PO Call : Type}
variable {model : Model α L T E F R C P SO PO}
variable {runner : BagRunner C T E F R SO PO Call}

@[simp] public theorem Model.admits_comap {N : Type} (state : N → C) (q : Request T) (before : N) :
    (model.comap state).admits q before = model.admits q (state before) := by
  cases q <;> rfl

@[simp] public theorem Model.post_comap {N : Type} (state : N → C) (q : Request T) (before : N)
    (reply : (signature T E F R).Response q) (after : N) (events : List (observation SO PO q)) :
    (model.comap state).post q before reply after events =
      model.post q (state before) reply (state after) events := by
  cases q <;> rfl

/-- Sequence independently proved source and parser calls at their shared grant. -/
public theorem Model.client (correct : runner.Satisfies model.contract) : model.Client runner :=
  Proofs.client correct

end Silmaril.Machine.Lemon.Pipeline
