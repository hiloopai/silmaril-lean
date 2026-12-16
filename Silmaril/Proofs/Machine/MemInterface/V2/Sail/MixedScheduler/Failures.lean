module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Pending
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Probe
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open RaceUB
open _root_.SSA (St Thr)

noncomputable section
private def again (destroy : Bool) : SchedulerRA.Tree PUnit :=
  if destroy then SSA.Tree.node ⟨.inr .destroy, (2 : Nat)⟩ fun _ => .ret .unit
  else SSA.Tree.node ⟨.inr .acquire, (2 : Nat)⟩ fun _ => .ret .unit

private theorem shape (destroy : Bool) :
    (probeStart destroy).pool.tree Thr.main =
      some (SSA.Tree.node ⟨.inr .acquire, (2 : Nat)⟩ fun _ => again destroy) := by
  have hs := SSA.Tree.forget_supports ((probe destroy).supports_den (PUnit.unit, (2 : Nat)))
  refine (St.tree_init_main ⟨_, hs⟩).trans (congrArg some ?_)
  cases destroy <;>
    simp only [probe, again, Bool.false_eq_true, ↓reduceIte, SSA.Ref.CTm.den_acquire, SSA.Ref.CTm.den_destroy]
  all_goals
    erw [SSA.Tree.forget_node, SSA.Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext x
    erw [SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext y
    simp only [SSA.Ref.CTm.den, SSA.Ref.Model.val]
    erw [SSA.Tree.forget_ret]

theorem bad_lock (destroy : Bool) :
    ∃ r d, (∀ b p, Checked b p 0 ((site (probeStart destroy), deposit 2), parent) r
      (fun _ => none) [.sync 0 (.acquire 2)] (fun _ => none)) ∧
      Path 0 (probeStart destroy) [.sync 0 (.acquire 2)] ∅ d ∧ site d = r.1.1 ∧
      Protocol.next r.2 0 (.acquire 2) = none ∧
      (if destroy then (SSA.Std.model Nat).Mt.PoolFault d.pool d.mem.heap ∧
         SSA.RAModelBridge.out 0 (probeStart destroy) = none ∧
         (SSA.Std.model Nat).Mt.withSched.Faults (SSA.run (probeStart destroy).pool) SSA.Heap.empty
       else (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap ∧
         (SSA.Std.model Nat).Mt.withSched.Blocked (SSA.run (probeStart destroy).pool) SSA.Heap.empty) := by
  let c := probeStart destroy
  let d : Source PUnit := ⟨(c.pool.setTree Thr.main (again destroy)).setLock 2 .held,
    c.mem.collect 0 (.inr 2), c.known⟩
  let w := {parent with owner := Function.update parent.owner 2 (some 0)}
  let r := ((site d, deposit 2), w)
  have node := shape destroy
  have free : c.pool.lk.val 2 = some .free := by
    simp only [c, probeStart, St.lk_setLock, SSA.FMap.val_insert_self]
  have issue : Issue 0 (site c) (.sync 0 (.acquire 2)) (site d) :=
    Issue.acquire (root := 0) (q := site c) (i := Thr.main) (k := 2) (f := fun _ => again destroy) node free
  have move : Turn 0 c (.sync 0 (.acquire 2)) ∅ d :=
    ⟨issue, ⟨⟨.acquire node free, Finset.disjoint_empty_left _, (Finset.union_empty _).symm⟩,
      .acquire node free⟩, rfl⟩
  have path : Path 0 c [.sync 0 (.acquire 2)] ∅ d := .visible move (.nil d)
  have sched : Scheduled 0 ((site c, deposit 2), parent) [.sync 0 (.acquire 2)] r :=
    prepend issue (fun _ => .inl rfl) (show Ready parent _ w from rfl) ⟨[], .refl, rfl⟩
  have held : d.pool.lk.val 2 = some .held := by simp [d, St.lk_setLock, SSA.FMap.val_insert_self]
  have here : d.pool.tree Thr.main = some (again destroy) :=
    St.tree_setTree_self (St.main_mem_threads c.pool) (Silmaril.SSA.MemoryDialects.Typed.continuation node .unit)
  refine ⟨r, d, fun _ _ => checked_iff.mpr ⟨sched, .cons rfl (.nil _)⟩, path, rfl, ?_, ?_⟩
  · simp [r, w, Protocol.next]
  · cases destroy
    · have alone : d.pool.thr.dom = ∅ := by
        simp [d, c, probeStart, St.thr_setLock, St.thr_dom_setTree, St.thr_init, SSA.FMap.empty]
      have stuck := alone_held here held alone
      exact ⟨stuck, blocked path stuck⟩
    · have bad : (SSA.Std.model Nat).Mt.PoolFault d.pool d.mem.heap :=
        .destroy here (by simp [held])
      exact ⟨bad, fault path bad⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
