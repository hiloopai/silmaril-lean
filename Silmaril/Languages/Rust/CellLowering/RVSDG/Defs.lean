module

public import Silmaril.Languages.Rust.CellLowering.Defs
public import Silmaril.Languages.Rust.PaperImports.RustBelt.Defs

/-! The signature-checked Cell plan as typed entry ports for a numbered RVSDG. -/

@[expose] public section

namespace Silmaril.Languages.Rust.CellLowering

open Silmaril.Semantics.Rust
open Silmaril.SSA.RVSDG
open Silmaril.SSA.RVSDG.ActionScript.Imports (entryPorts lower observe)
open Silmaril.Languages.Rust.PaperImports.RustBelt (adapter)

abbrev GraphResult := List RustBelt.Observation × Except RustBelt.Fault RustBelt.State

/-- The existing source runner reports the observations only on success. -/
def GraphResult.toHostResult (result : GraphResult) :
    Except RustBelt.Fault (RustBelt.State × List RustBelt.Observation) :=
  result.2.map (fun state => (state, result.1))

/-- The state port and one operand port per resolved call, in source order. -/
abbrev Plan.GraphInput (plan : Plan) :=
  Tuple adapter.Val (entryPorts (adapter.names plan.actions))

/-- Encode the model state and the operands evaluated from the source inputs. -/
def Plan.graphInput (plan : Plan) (state : RustBelt.State) : plan.GraphInput :=
  adapter.input state plan.actions

/-- Execute the typed numbered graph, reporting successful observations in
order and either the final state or the first fault. -/
def Plan.runGraph (plan : Plan) (input : plan.GraphInput) : GraphResult :=
  observe (do
    let output ← ActionScript.runGraph adapter.runOpcode (lower (adapter.names plan.actions)) input
    pure (output.get .head))

/-- Run the resolved source calls through the linked host and retain observations
from successful calls even if a later call faults. -/
def Plan.runHostObserved (plan : Plan) (host : Host) (state : RustBelt.State) : GraphResult :=
  ActionScript.Imports.replay (fun state call => host state call.binding.name call.args) state plan

end Silmaril.Languages.Rust.CellLowering
