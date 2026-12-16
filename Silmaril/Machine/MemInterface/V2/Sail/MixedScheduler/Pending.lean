module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Runs

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Pending

/-! # Waiting turns and failing checks
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open RaceUB
open _root_.SSA (St Thr)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {c d : Source X} {B : Finset Nat} {es : List (Action Nat)}
  {i : Thr Nat} {k : Nat} {f : PUnit → SchedulerRA.Tree X}

/-- A held lock disables this thread. -/
theorem acquire_wait (here : d.pool.tree i = some (SSA.Tree.node ⟨.inr .acquire, k⟩ f))
    (held : d.pool.lk.val k = some .held) : ¬ d.pool.Enabled i :=
  Proofs.acquire_wait here held

/-- A still-running joinable child disables this joiner. -/
theorem join_wait (here : d.pool.tree i = some (SSA.Tree.node ⟨.inr .join, k⟩ f))
    (wait : d.pool.JoinWait k) : ¬ d.pool.Enabled i :=
  Proofs.join_wait here wait

/-- No other thread can release the mutex. Apply `blocked` to the replayed path. -/
theorem alone_held (here : d.pool.tree Thr.main = some (SSA.Tree.node ⟨.inr .acquire, k⟩ f))
    (held : d.pool.lk.val k = some .held) (alone : d.pool.thr.dom = ∅) :
    (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap :=
  Proofs.alone_held here held alone

/-- Joining a non-joinable name is a reachable fault in both source machines. -/
theorem missing_join (path : Path root c es B d)
    (here : d.pool.tree i = some (SSA.Tree.node ⟨.inr .join, k⟩ f)) (bad : ¬ d.pool.Joinable k) :
    SSA.RAModelBridge.out root c = none ∧
      (SSA.Std.model Nat).Mt.withSched.Faults (SSA.run c.pool) c.mem.heap :=
  Proofs.missing_join path here bad

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
