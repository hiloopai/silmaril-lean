module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Replay

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Divergence

/-! # Compressing the finish acknowledgements
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

open MixedScheduler (site Both Path)
open SSA.RAModelBridge (Faults)
open SchedulerRA (agrees)
variable {c₀ : Source X} {c : Nat → Source X} {B : Nat → Finset Nat}

/-- After finitely many unchanged states a real step occurs. A finish decreases the number of active pool IDs. -/
theorem next_step (ctl : ControlPath root q k) (run : Linked root q k m c B) (n : Nat) :
    ∃ j, n ≤ j ∧ (∀ i, n ≤ i → i ≤ j → c i = c n) ∧ Both root (c j) (B j) (c (j + 1)) :=
  Proofs.next_step ctl run n

/-- A strictly increasing subsequence from the original start takes a step in both machines at every index. -/
theorem compress (ctl : ControlPath root q k) (run : Linked root q k m c B) :
    ∃ f : Nat → Nat, f 0 = 0 ∧ StrictMono f ∧
      ∀ i, Both root (c (f i)) (B (f (i + 1) - 1)) (c (f (i + 1))) :=
  Proofs.compress ctl run

/-- The infinite chain witnesses divergence of the RA bridge and of the pinned scheduler tree. -/
theorem diverges (ctl : ControlPath root q k) (run : Linked root q k m c B) :
    SSA.RAModelBridge.Diverges root (c 0) ∧
      (SSA.Std.model Nat).Mt.withSched.Diverges (SSA.run (c 0).pool) (c 0).mem.heap :=
  Proofs.diverges ctl run

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
