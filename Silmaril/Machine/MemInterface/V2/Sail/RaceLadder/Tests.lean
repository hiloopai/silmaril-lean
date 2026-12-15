module

import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms
import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Thms
import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering.Thms

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder

open Control V2.X86 Silmaril.X86.MemoryModel.Tso

-- Keep the lowered SSA blocks, all returns, the exact word and the final heap together.
open BlockBridge in
example : ∃ q, Checked .ra .writesOnly program SB.start q Litmus.zeroMem SB.word SB.finalHeap ∧
    RaceUB.Runs .conflict program SB.start q Litmus.zeroMem SB.word SB.finalHeap ∧
    finished q SB.zeros := by
  obtain ⟨q, h, done⟩ := SB.tso_allowed
  have ww := base_to_checked (p := .writesOnly) (tso_to_ra h)
  exact ⟨q, ww, checked_to_conflict ww, done⟩

-- The earlier load is already a read/write conflict. The top inclusion
-- must not try to replay its stale reply in SC.
example : ∃ P : Program x86Interface Bool Nat, Fault .ra .writesOnly P 0 Litmus.zeroMem ∧
    ¬ Fault .sc .writesOnly P 0 Litmus.zeroMem ∧ Fault .sc .conflict P 0 Litmus.zeroMem := by
  obtain ⟨P, h, safe⟩ := ww_fault_gap
  exact ⟨P, fault_tso_to_ra h, safe, fault_to_conflict (fault_tso_to_ra h)⟩

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder
