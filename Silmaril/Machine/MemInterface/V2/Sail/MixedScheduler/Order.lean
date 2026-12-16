module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Safety

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Order

/-! # Happens-before on individual bytes
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
variable {o n : Rights} {es : List (Action Nat)} {e f : XEvent Nat} {x : Nat}

/-- A shared byte orders the two occurrences through the intervening edges, even for two reads. -/
theorem overlap_hb {pre tail : List (Action Nat)}
    (word : Execution Transfer o (pre ++ .mem e :: (es ++ .mem f :: tail)) n)
    (he : Covers e x) (hf : Covers f x) : HB e es f :=
  Proofs.overlap_hb word he hf

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
