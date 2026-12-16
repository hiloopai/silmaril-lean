module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Handoff.Schedule

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff

open AtomicWord.WithFutex (pcs)
open ExtensionRace.WithFutex (Checked)

/-- Covers every possible offer, including a reader that runs first. -/
theorem discipline : Discipline key id client := Proofs.discipline

/-- The payload is initially unmapped. -/
theorem absent : start 0 = none := rfl

/-- One heap and one contended word work for both policies on all
three machines. The write creates the byte and the next owner reads it. -/
theorem handoff :
    ∃ u, u 0 = some 1 ∧ Futex.readWord u key = some 2 ∧ ∀ b p, Checked b p client.interleave
      (pcs .start .start) (pcs .done .held) start (Visible.events (schedule 1)) u :=
  Proofs.handoff

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff
