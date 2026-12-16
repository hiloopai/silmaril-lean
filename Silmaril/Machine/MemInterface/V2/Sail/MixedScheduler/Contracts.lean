module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Runs
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Contracts

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Contracts

/-! # Direct and institutional contracts for mixed observations
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

open SchedulerRA (agrees)
open SSA.RAModelBridge (Certified Correct Total Faults out)
open scoped Pointwise
variable {c : Source X} {u v : Mem} {b : RaceLadder.Model} {p : Policy}
  {g : SSA.Heap Nat} {Q : Set (X × SSA.Heap Nat)}

/-- Every checked prefix of a correct client preserves the source invariant and residual outcomes. -/
theorem checked_prefix (ch : Checked b p root q r u es v) (start : site c = q.1.1)
    (hc : Correct root c g Q) (eq : agrees u c.mem.heap) :
    ∃ B d, Path root c es B d ∧ site d = r.1.1 ∧ agrees v d.mem.heap ∧ Certified root d ∧
      ¬ Faults root d ∧ out root d = (SSA.Std.model Nat).Mt.withSched.out (SSA.run d.pool) d.mem.heap :=
  Proofs.checked_prefix ch start hc eq

/-- The actual scheduler exits with the framed postcondition, up to renaming of private names. -/
theorem exit_post (ch : Checked b p root q r u es v) (start : site c = q.1.1)
    (hc : Correct root c g Q) (eq : agrees u c.mem.heap) {x : X} (done : r.1.1.pool.Done x) :
    ∃ B d, Path root c es B d ∧ site d = r.1.1 ∧ agrees v d.mem.heap ∧
      (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run c.pool) c.mem.heap B x d.mem.heap ∧
      ∃ (D : Finset Nat) (y : X) (h w : SSA.Heap Nat),
        SSA.Nom.Res.mk B (x, d.mem.heap) = SSA.Nom.Res.mk D (y, w) ∧
        Disjoint D (SSA.Nom.supp g) ∧ SSA.Avoids D Q ∧ SSA.SepAlg.Join h g w ∧ (y, h) ∈ Q :=
  Proofs.exit_post ch start hc eq done

/-- A total client has a completion in both source machines. It may leave the target fragment. -/
theorem completion (ch : Checked b p root q r u es v) (start : site c = q.1.1)
    (hc : Total root c g Q) (eq : agrees u c.mem.heap) :
    ∃ B d, Path root c es B d ∧ site d = r.1.1 ∧ agrees v d.mem.heap ∧
      ¬ (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap ∧
      ∃ D x f, SSA.RAModelBridge.Exits root d D x f ∧
        (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run d.pool) d.mem.heap D x f.mem.heap :=
  Proofs.completion ch start hc eq

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
