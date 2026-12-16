module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Models

/-! # Preconditions for realizing a source word with typed requests -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open RaceUB

def Ready (w : Protocol.World Nat) : Action Nat → Protocol.World Nat → Prop
  | .mem e, v => w.status e.thread = .active ∧ SchedulerRA.addressable e ∧ v = w
  | .sync t op, v => Protocol.next w t op = some v

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
