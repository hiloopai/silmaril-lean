module

public import Silmaril.SSA.SpawnLaws.LockOrder.Defs
import Silmaril.Proofs.SSA.SpawnLaws.LockOrder.Script
import Silmaril.Proofs.SSA.SpawnLaws.LockOrder.Deadlock

/-! # Reachable blocking and exits for two locks in Neel Krishnaswami’s SSA machine -/

public section

namespace Silmaril.SSA.SpawnLaws.LockOrder

open _root_.SSA Nom SepAlg Machine

attribute [local instance] Machine.instNominalPUnit

variable {F G : Finset Bool} {a : LockOp Bool} {l : List (LockOp Bool)}
  {X : Type} [Nominal ℕ X] {x : X}

/-- The available lock action has exactly the prescribed outcome. -/
theorem enabled (ok : advance F a = some G) :
    machine.step (action a) (state F) = some {Res.mk ∅ (.inl .unit, state G)} :=
  Proofs.enabled ok

/-- Taking an unavailable lock blocks without a fault. -/
theorem disabled {i : Bool} (h : i ∉ F) :
    machine.step (action (.acq i)) (state F) = some ∅ :=
  Proofs.disabled h

/-- A successful finite computation witnesses an exit and excludes blocked runs. -/
theorem script_success (ok : run l F = some G) :
    machine.Exits (script x l) (state F) ∅ x (state G) ∧
      ¬ machine.Blocked (script x l) (state F) :=
  Proofs.script_success ok

/-- Either serial ordering exits with both locks free and never blocks. -/
theorem serial_success (i : Bool) :
    machine.Exits (serialPair i) (state {false, true}) ∅ (.unit, .unit) (state {false, true}) ∧
      ¬ machine.Blocked (serialPair i) (state {false, true}) :=
  Proofs.serial_success i

/-- Each thread holds the lock the other thread needs. -/
theorem reach_deadlock :
    machine.Reaches (sch.inter (critical false) (critical true)) (state {false, true})
      (sch.inter (waiting false) (waiting true)) (state ∅) :=
  Proofs.reach_deadlock

/-- Neither pending acquisition has any possible successor. -/
theorem both_wait (i : Bool) : machine.step (action (.acq (!i))) (state ∅) = some ∅ :=
  Proofs.both_wait i

/-- The original interleaving can reach a blocked action. -/
theorem parallel_blocked :
    machine.Blocked (sch.inter (critical false) (critical true)) (state {false, true}) :=
  Proofs.parallel_blocked

/-- Two threads can exchange their initially held locks by interleaving. -/
theorem exchange_exits :
    ∃ B, machine.Exits (sch.inter (exchange false) (exchange true)) (state ∅)
      B (.unit, .unit) (state ∅) :=
  Proofs.exchange_exits

/-- Neither sequential order can exchange the initially held locks. -/
theorem serial_exchange_no_exit (i : Bool) (o : Res ℕ ((PUnit × PUnit) × (Heap ℕ × Free Bool))) :
    ¬ machine.ExitsTo (serialExchange i) (state ∅) o :=
  Proofs.serial_exchange_no_exit i o

/-- The exchange example separates the original outcome sets in both orders. -/
theorem exchange_out_ne (i : Bool) :
    machine.out (sch.inter (exchange false) (exchange true)) (state ∅) ≠
      machine.out (serialExchange i) (state ∅) :=
  Proofs.exchange_out_ne i

end Silmaril.SSA.SpawnLaws.LockOrder
