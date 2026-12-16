module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Divergence

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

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

theorem correct_diverges (hc : Correct root c₀ g Q) (start : site c₀ = (q 0).1.1)
    (eq : agrees (m 0) c₀.mem.heap) (h : Checked b p root q k m) :
    ∃ c B, c 0 = c₀ ∧ Linked root q k m c B ∧
      SSA.RAModelBridge.Diverges root c₀ ∧
      (SSA.Std.model Nat).Mt.withSched.Diverges (SSA.run c₀.pool) c₀.mem.heap ∧
      ∃ outcomes, out root c₀ = some outcomes ∧
        (SSA.Std.model Nat).Mt.withSched.out (SSA.run c₀.pool) c₀.mem.heap = some outcomes ∧
        none ∈ outcomes := by
  have run := checked_iff.mp h
  obtain ⟨_, _, _, _, _, _, _, res⟩ := hc.certified.2
  obtain ⟨s, B, hs, path⟩ := replay run start eq hc.certified.1 res (.inr hc.safe)
  obtain ⟨ra, pool⟩ := diverges run.1 path
  rw [hs] at ra pool
  refine ⟨s, B, hs, path, ra, pool, ?_⟩
  rw [← SSA.RAModelBridge.out_eq hc.certified, out, ite_eq_right hc.safe]
  exact ⟨_, rfl, rfl, .inr ⟨ra, rfl⟩⟩

theorem total_excludes (ht : Total root c₀ g Q) (start : site c₀ = (q 0).1.1)
    (eq : agrees (m 0) c₀.mem.heap) : ¬ Checked b p root q k m := by
  intro h
  obtain ⟨_, _, _, _, div, _⟩ := correct_diverges ht.toCorrect start eq h
  exact ht.finite div

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
