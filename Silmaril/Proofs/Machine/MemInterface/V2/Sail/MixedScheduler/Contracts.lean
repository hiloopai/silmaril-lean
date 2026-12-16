module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Runs
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Contracts

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

open SchedulerRA (agrees)
open SSA.RAModelBridge (Certified Correct Total Faults out)
open scoped Pointwise
variable {c : Source X} {u v : Mem} {b : RaceLadder.Model} {p : Policy}
  {g : SSA.Heap Nat} {Q : Set (X × SSA.Heap Nat)}

private theorem back {d : Source X} {B : Finset Nat} (path : SSA.RAModelBridge.Run root c B d)
    (bad : Faults root d) : Faults root c := by
  induction path with
  | refl => exact bad
  | step st _ ih =>
    obtain ⟨_, e, more, fault⟩ := ih bad
    exact ⟨_, e, .step st more, fault⟩

theorem checked_prefix (ch : Checked b p root q r u es v) (start : site c = q.1.1)
    (hc : Correct root c g Q) (eq : agrees u c.mem.heap) :
    ∃ B d, Path root c es B d ∧ site d = r.1.1 ∧ agrees v d.mem.heap ∧ Certified root d ∧
      ¬ Faults root d ∧ out root d = (SSA.Std.model Nat).Mt.withSched.out (SSA.run d.pool) d.mem.heap := by
  obtain ⟨_, _, _, _, _, _, _, reserved⟩ := hc.certified.2
  obtain ⟨B, d, path, run, _, hd, heap⟩ :=
    runs (checked_iff.mp ch) start hc.certified.1 reserved eq (.inr hc.safe)
  have cert := SSA.RAModelBridge.run_certified hc.certified run
  refine ⟨B, d, path, hd, heap, cert, ?_, SSA.RAModelBridge.out_eq cert⟩
  exact fun bad => hc.safe (back run bad)

theorem exit_post (ch : Checked b p root q r u es v) (start : site c = q.1.1)
    (hc : Correct root c g Q) (eq : agrees u c.mem.heap) {x : X} (done : r.1.1.pool.Done x) :
    ∃ B d, Path root c es B d ∧ site d = r.1.1 ∧ agrees v d.mem.heap ∧
      (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run c.pool) c.mem.heap B x d.mem.heap ∧
      ∃ (D : Finset Nat) (y : X) (h w : SSA.Heap Nat),
        SSA.Nom.Res.mk B (x, d.mem.heap) = SSA.Nom.Res.mk D (y, w) ∧
        Disjoint D (SSA.Nom.supp g) ∧ SSA.Avoids D Q ∧ SSA.SepAlg.Join h g w ∧ (y, h) ∈ Q := by
  obtain ⟨B, d, path, hd, heap, _⟩ := checked_prefix ch start hc eq
  rw [← hd] at done
  obtain ⟨ra, pinned⟩ := exit path done
  exact ⟨B, d, path, hd, heap, pinned, hc.post _ _ _ ra⟩

theorem completion (ch : Checked b p root q r u es v) (start : site c = q.1.1)
    (hc : Total root c g Q) (eq : agrees u c.mem.heap) :
    ∃ B d, Path root c es B d ∧ site d = r.1.1 ∧ agrees v d.mem.heap ∧
      ¬ (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap ∧
      ∃ D x f, SSA.RAModelBridge.Exits root d D x f ∧
        (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run d.pool) d.mem.heap D x f.mem.heap := by
  obtain ⟨B, d, path, hd, heap, cert, _⟩ := checked_prefix ch start hc.toCorrect eq
  have run := (erase path).1
  obtain ⟨D, x, f, ex⟩ := hc.completion _ _ run
  exact ⟨B, d, path, hd, heap, hc.unblocked _ _ run, D, x, f, ex, SSA.RAModelBridge.exits_project cert ex⟩

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
