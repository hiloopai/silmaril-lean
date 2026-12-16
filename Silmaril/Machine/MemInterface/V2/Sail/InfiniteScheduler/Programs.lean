module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Syntax

/-! # Lock programs in Neel Krishnaswami's concurrent λ_lab syntax -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
noncomputable section

/-- Exactly the subregion after allocation and lock creation in `Std.prog2`. -/
def forkBody : CTm (thr Nat) [Ty.base SBase.lck, Ty.base SBase.loc] (.arr (.base SBase.val)) .reg :=
  .fork halfF halfF child2 (.acquire (.var (.s .z)) rest2)

theorem prog2_body : prog2 (𝔸 := Nat) = .op SEOp.alloc (numT 0) (.newlock lockR forkBody) := rfl

def forkTree (a k : Nat) : SchedulerRA.Tree (Val Nat) :=
  Tree.forget (forkBody.den ((PUnit.unit, a), k))

/-- The allocation continuation, with the lock name still to be chosen. -/
def entryTree (a : Nat) : SchedulerRA.Tree (Val Nat) :=
  SSA.Tree.node ⟨.inr .newlock, PUnit.unit⟩ (forkTree a)

/-- Post-allocation source configuration at the chosen address. -/
def allocated (a : Nat) : MixedScheduler.Source (Val Nat) :=
  ⟨MixedScheduler.lockStart.pool.setTree Thr.main (entryTree a),
    MixedScheduler.lockStart.mem.alloc 0 a (.num 0), MixedScheduler.lockStart.known ∪ {a}⟩

/-- New looping variant of `child2`. The back edge is the second component
of the recursive label. This is sorted syntax without a CSL total derivation. -/
def worker : CTm (thr Nat) [Ty.base SBase.lck, Ty.base SBase.loc] (.arr .unit) .reg :=
  .app (.fix .stoup (.lam
    (.acquire (.var (.s .z))
      (.op SEOp.write (.pair (.var (.s (.s .z))) (numT 1))
        (.release (.var (.s (.s .z))) (.app (.snd .stoup) .unit)))))) .unit

def loop : SchedulerRA.Tree PUnit := Tree.forget (worker.den ((PUnit.unit, (1 : Nat)), (2 : Nat)))

/-- Two existing workers. The root is 0, the child 3, the mutex 2 and the byte 1. -/
def workers : MixedScheduler.Source PUnit :=
  ⟨((St.init loop).addThr 3 loop).setLock 2 .free,
    RAModelBridge.Memory.initial (Heap.single 1 (.num 1)), {0, 1, 2, 3}⟩

def start : RawState PUnit :=
  (MixedScheduler.site workers, RaceUB.Protocol.initial (fun i => i == 0 || i == 3))

end
end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
