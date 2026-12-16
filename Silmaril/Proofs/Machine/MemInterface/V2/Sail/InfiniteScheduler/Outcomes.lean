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

theorem enabled_at (ctl : ControlPath root q k) (run : Linked root q k m c B) (n : Nat) :
    (∃ i, (c n).pool.Enabled i) ∧ ¬ ∃ x, (c n).pool.Done x := by
  obtain ⟨j, ge, same, go⟩ := next_step ctl run n
  rw [same j ge le_rfl] at go
  obtain ⟨i, hi⟩ := go.2.enabled
  exact ⟨⟨i, hi⟩, SSA.St.not_done_of_enabled hi⟩

theorem stuck_at (ctl : ControlPath root q k) (run : Linked root q k m c B) (n : Nat)
    (stuck : (SSA.Std.model Nat).Mt.PoolStuck (c n).pool (c n).mem.heap) :
    (SSA.Std.model Nat).Mt.withSched.Blocked (SSA.run (c 0).pool) (c 0).mem.heap ∧
      ∃ (i : SSA.Thr Nat) (a : (SSA.RAModelBridge.Sig Nat).Kind)
        (v : (SSA.RAModelBridge.Sig Nat).Arg a)
        (f : (SSA.thrSig Nat (SSA.RAModelBridge.Sig Nat)).R ⟨.inl a, v⟩ → SchedulerRA.Tree X),
        (c n).pool.tree i = some (SSA.Tree.node ⟨.inl a, v⟩ f) ∧
          (SSA.Std.model Nat).Mt.step ⟨a, v⟩ (c n).mem.heap = some ∅ := by
  obtain ⟨⟨i, hi⟩, _⟩ := enabled_at ctl run n
  exact ⟨MixedScheduler.blocked (source_prefix run n) stuck, stuck.resolve_left (fun bad => bad.2 i hi)⟩

theorem fault_at (run : Linked root q k m c B) (n : Nat)
    (bad : (SSA.Std.model Nat).Mt.PoolFault (c n).pool (c n).mem.heap) :
    SSA.RAModelBridge.out root (c 0) = none ∧
      (SSA.Std.model Nat).Mt.withSched.Faults (SSA.run (c 0).pool) (c 0).mem.heap := by
  exact MixedScheduler.fault (source_prefix run n) bad

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
