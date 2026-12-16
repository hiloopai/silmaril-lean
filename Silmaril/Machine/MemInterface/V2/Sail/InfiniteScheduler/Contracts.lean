module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Divergence

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Contracts

/-! # Divergence observations and totality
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

open SSA.RAModelBridge (Correct Total out)
variable {b : RaceLadder.Model} {p : Policy} {g : SSA.Heap Nat} {Q : Set (X × SSA.Heap Nat)}

/-- Partial correctness excludes fault override. Divergence belongs to the two identical outcome sets. -/
theorem correct_diverges (hc : Correct root c₀ g Q) (start : site c₀ = (q 0).1.1)
    (eq : agrees (m 0) c₀.mem.heap) (h : Checked b p root q k m) :
    ∃ c B, c 0 = c₀ ∧ Linked root q k m c B ∧
      SSA.RAModelBridge.Diverges root c₀ ∧
      (SSA.Std.model Nat).Mt.withSched.Diverges (SSA.run c₀.pool) c₀.mem.heap ∧
      ∃ outcomes, out root c₀ = some outcomes ∧
        (SSA.Std.model Nat).Mt.withSched.out (SSA.run c₀.pool) c₀.mem.heap = some outcomes ∧
        none ∈ outcomes :=
  Proofs.correct_diverges hc start eq h

/-- A total source contract rules out every coherent infinite checked run. -/
theorem total_excludes (ht : Total root c₀ g Q) (start : site c₀ = (q 0).1.1)
    (eq : agrees (m 0) c₀.mem.heap) : ¬ Checked b p root q k m :=
  Proofs.total_excludes ht start eq

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
