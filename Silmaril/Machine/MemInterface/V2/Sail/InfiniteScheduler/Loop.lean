module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Rounds

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Loop

/-! # A protected recursive λ_lab program
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open _root_.SSA _root_.SSA.Ref
open RaceUB
open MixedScheduler (Site site)

/-- The actual recursive label unfolds to one complete critical section. -/
theorem loop_unfold :
    loop = SSA.Tree.node ⟨.inr .acquire, (2 : Nat)⟩ fun _ =>
      SSA.Tree.node ⟨.inl (.inl .write), ((1 : Nat), Val.num 1)⟩ fun _ =>
        SSA.Tree.node ⟨.inr .release, (2 : Nat)⟩ fun _ => loop :=
  Proofs.loop_unfold

/-- All finite depths of the loop satisfy the syntax rule. -/
theorem loop_protected : Protected 2 false loop :=
  Proofs.loop_protected

/-- The worker has finite name support. -/
theorem loop_supported : HasSupp loop :=
  Proofs.loop_supported

/-- Both live scheduler slots contain the recursive region. -/
theorem worker_trees (i : Thr Nat) (ok : i = Thr.main ∨ i = .inl 3) :
    workers.pool.tree i = some loop :=
  Proofs.worker_trees i ok

/-- The entire two-worker graph qualifies for program-wide race freedom. -/
theorem workers_protected : Invariant 0 2 start :=
  Proofs.workers_protected

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
