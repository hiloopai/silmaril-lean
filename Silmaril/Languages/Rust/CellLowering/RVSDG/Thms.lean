module

public import Silmaril.Languages.Rust.CellLowering.RVSDG.Defs
import Silmaril.Proofs.Languages.Rust.CellLowering.RVSDG.Agreement

public section

namespace Silmaril.Languages.Rust.CellLowering

open Silmaril.Semantics.Rust

/-- For a signature-checked entry and a linked host, the graph on related
inputs agrees with the host on ordered observations, including the successful
prefix on fault, and either the final state or the first fault. -/
theorem runGraph_eq_runHostObserved {host : Host} {linkage : Linkage}
    (agreement : host.Agrees linkage) {entry : FnItem} {inputs : List Value} {plan : Plan}
    (lowered : Lowers linkage entry inputs plan) (state : RustBelt.State)
    (input : plan.GraphInput) (related : input = plan.graphInput state) :
    plan.runGraph input = plan.runHostObserved host state :=
  Proofs.Languages.Rust.CellLowering.RVSDG.runGraph_eq_runHostObserved
    agreement lowered state input related

/-- Convert the graph's result to the existing source runner's encoding,
projecting away the retained successful observation prefix on fault to match
`Plan.runHost`. -/
theorem runGraph_eq_runHost {host : Host} {linkage : Linkage}
    (agreement : host.Agrees linkage) {entry : FnItem} {inputs : List Value} {plan : Plan}
    (lowered : Lowers linkage entry inputs plan) (state : RustBelt.State)
    (input : plan.GraphInput) (related : input = plan.graphInput state) :
    (plan.runGraph input).toHostResult = Plan.runHost host state plan :=
  Proofs.Languages.Rust.CellLowering.RVSDG.runGraph_eq_runHost
    agreement lowered state input related

end Silmaril.Languages.Rust.CellLowering
