module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Models
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Safety

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Buffer

/-! # Mixed TSO with issuer and publication drainage
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

variable {u v : Mem}

/-- At an arbitrary cut include the unpropagated bytes of the current owner. -/
theorem tso_prefix (sched : Scheduled root q es r) {s : XState Nat}
    (exec : Execution buffered (xembed u) es s) :
    Execution Protocol.step u es (overlay r.1.2 s) :=
  Proofs.tso_prefix sched exec

/-- The unique byte owner sees any uncommitted write. At drainage its overlay is global memory. -/
theorem tso_replay (sched : Scheduled root q es r)
    (exec : Execution buffered (xembed u) es (xembed v)) : Execution Protocol.step u es v :=
  Proofs.tso_replay sched exec

/-- SC embeds with the same word and empty buffers at every synchronization. -/
theorem tso_embed (exec : Execution Protocol.step u es v) :
    Execution buffered (xembed u) es (xembed v) :=
  Proofs.tso_embed exec

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
