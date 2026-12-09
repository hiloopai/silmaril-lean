module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Defs
public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire

open Data (Limits)

def toB4 : Input → Option ClockedTransaction.Input
  | .advance now => some (.advance now)
  | .sample db key => some (.sample db key)
  | .call origin =>
    match origin.command.action with
    | .transaction action => some (.call (origin.map fun _ => action))
    | _ => none

/-- Each premise is checked at the corresponding B4 pre-state, including FIFO
execution positions reached after SELECT and the configured sample domain. -/
def StepAdmittedB4 (limits : Limits) (s : ClockedTransaction.State) : ClockedTransaction.Input → Prop
  | .call call => B4Admitted limits s call
  | .advance now => s.server.now.val ≤ now.val
  | .sample db _ => (s.server.database db).isSome

def LogAdmittedB4 (limits : Limits) (s : ClockedTransaction.State) :
    List ClockedTransaction.Observation → Prop
  | [] => True
  | entry :: log => StepAdmittedB4 limits s entry.event ∧ LogAdmittedB4 limits entry.after log

/-- The watch-free projection compares outcome, original slot invocation and
retained state at every boundary. Watch signals remain extra observations. -/
def AgreesB4 (observation : Observation) (base : ClockedTransaction.Observation) : Prop :=
  toB4 observation.event = some base.event ∧
  observation.result.reply = base.reply.map liftB4Reply ∧
  observation.result.slots.map ExecutedSlot.erase = base.slots.map some ∧
  observation.result.after = State.ofB4 base.after

end Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire

end
