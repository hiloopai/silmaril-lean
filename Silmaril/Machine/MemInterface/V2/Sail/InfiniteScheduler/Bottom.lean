module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Streams

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Bottom

/-! # Divergence without a single mixed request
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open _root_.SSA
open RaceUB
open MixedScheduler (Issue site)

/-- The converse fails even without a race. Pure divergence has no first mixed tick. -/
theorem bottom_obstruction :
    RAModelBridge.Diverges 0 bottomStart ∧
      (Std.model Nat).Mt.withSched.Diverges (SSA.run bottomStart.pool) bottomStart.mem.heap ∧
      ∀ w z y, ¬ (Protocol.schedule (raw 0)).Tr (site bottomStart, w) z y :=
  Proofs.bottom_obstruction

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
