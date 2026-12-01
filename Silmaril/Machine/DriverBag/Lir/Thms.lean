module

public import Silmaril.Machine.DriverBag.Lir.Defs
public import Silmaril.Machine.CBackend.Lir.Bag.Thms
import Silmaril.Proofs.Machine.DriverBag.Lir

public section

namespace Silmaril.Machine.DriverBag

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Exports : Signature.{0, 0}} {Method R Hook State View Event : Type} [DecidableEq R]

/-- Transport the client contract to an actual Lir entry and its routed returns.
`Lir.Bag.MethodContract.onlyReturns` then excludes trap, stuck and divergence
for that same call in the underlying deterministic Lir semantics. -/
theorem LirValidation.sound {high : Behavior Exports State Event} {bag : Lir.Bag Method R}
    {link : Lir.Installation R} {watch : Lir.FuncId → Option Hook}
    {obs : LirInterface Exports Method Hook State Event} {spec : Contract Exports View Event}
    {rep : State → View → Prop} (valid : LirValidation high bag link watch obs)
    (correct : spec.Correct high rep) {q s v mem} (entry : obs.represents mem s)
    (related : rep s v) (ready : spec.requires q v) :
    ∃ f, bag.entry (obs.method q) = some f ∧
      bag.MethodContract link watch f (obs.args q) mem (fun calls values out =>
        ∃ log result final v', obs.observes q mem calls values out log result ∧
          obs.represents out final ∧ rep final v' ∧ spec.allows q v log result v') :=
  Proofs.lir_sound valid correct entry related ready

end Silmaril.Machine.DriverBag
