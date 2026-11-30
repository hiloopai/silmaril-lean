module

public import Silmaril.Languages.Rust.CellLowering.Lower
public import Silmaril.Semantics.Rust.RustBelt.Thms
import Silmaril.Proofs.Languages.Rust.CellLowering.Replay

public section

namespace Silmaril.Languages.Rust.CellLowering

open Silmaril.Semantics.Rust

/-- Lowering a primitive's operands enforces its full ordered argument profile. -/
theorem action_has_signature {primitive : Primitive} {args : List Value}
    {action : RustBelt.Action} (typed : primitive.action args = some action) :
    args.map Value.sort = primitive.signature.params :=
  Proofs.Languages.Rust.CellLowering.action_has_signature typed

/-- Every source derivation preserves ordered import observations and the final
state on success, and preserves the first fault, under the import contract. -/
theorem runHost_eq_replay {host : Host} {linkage : Linkage} (agreement : host.Agrees linkage)
    {entry : FnItem} {inputs : List Value} {plan : Plan}
    (lowered : Lowers linkage entry inputs plan) (state : RustBelt.State) :
    Plan.runHost host state plan = plan.replay state :=
  Proofs.Languages.Rust.CellLowering.runHost_eq_replay agreement lowered state

/-- Every successful replay is admitted by the model and preserves ordinary words. -/
theorem replay_preserves_ordinary {plan : Plan} {initial final : RustBelt.State}
    {observations : List RustBelt.Observation} (success : plan.replay initial = .ok (final, observations))
    (location : RustBelt.Location) : final.ordinaryWord location = initial.ordinaryWord location :=
  RustBelt.admittedTrace_preserves_ordinary success location

/-- Under `Host.Agrees`, every successful host execution of a lowered plan preserves
ordinary words at every location. -/
theorem runHost_preserves_ordinary {host : Host} {linkage : Linkage} (agreement : host.Agrees linkage)
    {entry : FnItem} {inputs : List Value} {plan : Plan}
    (lowered : Lowers linkage entry inputs plan) {initial final : RustBelt.State}
    {observations : List RustBelt.Observation}
    (success : Plan.runHost host initial plan = .ok (final, observations))
    (location : RustBelt.Location) : final.ordinaryWord location = initial.ordinaryWord location := by
  rw [runHost_eq_replay agreement lowered initial] at success
  exact replay_preserves_ordinary success location

end Silmaril.Languages.Rust.CellLowering
