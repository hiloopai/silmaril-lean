module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Rounds

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.History

/-! # Timestamp persistence and drained observations
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
variable {k : Nat → Tick}
variable {s : Nat → Protocol.RAState Nat}

/-- A stored message persists at every later cut of the same Sail RA stream. -/
theorem history_persists (h : Follows Protocol.RAStep k s) {i j t : Nat} {msg : RA.Message}
    (le : i ≤ j) (old : (s i).bytes.history t = some msg) : (s j).bytes.history t = some msg :=
  Proofs.history_persists h le old

/-- Infinitely many store occurrences allocate distinct positive timestamps. -/
theorem store_stamps (h : Follows Protocol.RAStep k s) (atStore : Nat → Nat) (mono : StrictMono atStore)
    (stores : ∀ r, ∃ t x bs, k (atStore r) = .effect t (.mem (.store t x bs))) :
    ∃ stamp : Nat → Nat, Function.Injective stamp ∧
      ∀ r, ∃ msg, 0 < stamp r ∧ (s (atStore r)).bytes.history (stamp r) = none ∧
        ∀ j, atStore r < j → (s j).bytes.history (stamp r) = some msg :=
  Proofs.store_stamps h atStore mono stores

/-- The periodic writes have distinct persistent messages, despite writing the same value. -/
theorem workers_stamps (h : Follows Protocol.RAStep alternating s) :
    ∃ stamp : Nat → Nat, Function.Injective stamp ∧
      ∀ r, ∃ msg, 0 < stamp r ∧ (s (3*r + 1)).bytes.history (stamp r) = none ∧
        ∀ j, 3*r + 1 < j → (s j).bytes.history (stamp r) = some msg :=
  Proofs.workers_stamps h

/-- At a drained TSO cut the observation agrees with global memory. -/
theorem drained_cut {buf : XState Nat} {o : MixedScheduler.Rights} (empty : ∀ t, buf.buffer t = []) :
    MixedScheduler.overlay o buf = buf.memory :=
  Proofs.drained_cut empty

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
