module

public import Silmaril.Machine.Lemon.Pipeline.Lir.Defs
public import Silmaril.Machine.Lemon.Pipeline.Thms
import Silmaril.Proofs.Machine.Lemon.Pipeline.Lir

namespace Silmaril.Machine.Lemon.Pipeline.IR

open Silmaril.Semantics.FunctionBag
open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {α L T E F R C P SO PO Reg Hook World : Type} [DecidableEq Reg]
variable {Actions : Signature.{0, 0}} {Observe : Actions.Request → Type}
variable {api : Interface T E F R C SO PO Reg Hook World Actions Observe}
variable {model : Model α L T E F R C P SO PO}
variable {actions : Operations.Contract Actions World Observe}

/-- A total contract for a selected function in the concrete installation. -/
public theorem Interface.Valid.method (valid : api.Valid model actions) {q before}
    (admitted : model.admits q before) :
    ∃ f, api.bag.entry (exportOf q) = some f ∧
      api.bag.MethodContract api.link (api.watch q before) f (api.args q before) (api.memory before)
        (fun calls values out => api.Post model actions q before ⟨calls, values, out⟩) :=
  Proofs.method valid admitted

/-- Checked entries satisfy the shared operation contract and the independent
action contracts on their concrete ordered receipts. -/
public theorem Interface.Valid.sound (valid : api.Valid model actions) :
    api.runner.Satisfies model.contract ∧ api.runner.RespectsImports model.admits actions :=
  Proofs.sound valid

/-- The external client has a finite execution, and every return has the same
result and trace as the logical tokenizer-to-parser protocol. -/
public theorem Interface.Valid.client (valid : api.Valid model actions) : model.Client api.runner :=
  model.client valid.sound.1

end Silmaril.Machine.Lemon.Pipeline.IR
