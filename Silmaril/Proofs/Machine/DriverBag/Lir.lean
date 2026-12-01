module

public import Silmaril.Machine.DriverBag.Lir.Defs

namespace Silmaril.Machine.DriverBag.Proofs

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Exports : Signature.{0, 0}} {Method R Hook State View Event : Type} [DecidableEq R]

public theorem lir_sound {high : Behavior Exports State Event} {bag : Lir.Bag Method R}
    {link : Lir.Installation R} {watch : Lir.FuncId → Option Hook}
    {obs : LirInterface Exports Method Hook State Event} {spec : Contract Exports View Event}
    {rep : State → View → Prop} (valid : LirValidation high bag link watch obs)
    (correct : spec.Correct high rep) {q s v mem} (entry : obs.represents mem s)
    (related : rep s v) (ready : spec.requires q v) :
    ∃ f, bag.entry (obs.method q) = some f ∧
      bag.MethodContract link watch f (obs.args q) mem (fun calls values out =>
        ∃ log result final v', obs.observes q mem calls values out log result ∧
          obs.represents out final ∧ rep final v' ∧ spec.allows q v log result v') := by
  obtain ⟨f, start, exported, starts, run⟩ := valid.progress entry (correct.progress related ready)
  refine ⟨f, exported, start, starts, run, ?_⟩
  intro _ _ _ actual
  obtain ⟨log, result, final, highRun, observed, finalRep⟩ := valid.returns entry exported starts actual
  obtain ⟨v', allowed, viewRep⟩ := correct.returns related ready highRun
  exact ⟨log, result, final, v', observed, finalRep, viewRep, allowed⟩

end Silmaril.Machine.DriverBag.Proofs
