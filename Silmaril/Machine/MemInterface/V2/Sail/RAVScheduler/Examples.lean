module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Programs

/-! # Two programs with identical slot and lock names -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open InfiniteScheduler
noncomputable section

/-- The two actual recursive regions of the pinned adapter. Only the
installed mutex starts current, so the first acquire matters. -/
def ravWorkers : Config PUnit :=
  ⟨((SSA.St.init (translate loop)).addThr 3 (translate loop)).setLock 2 .free,
    (SSA.RAV.Views.init .zero).setLock 2 (SSA.RAV.vofHeap workers.mem.heap),
    SSA.RAV.ofHeap workers.mem.heap⟩

def points : Code PUnit := fun held t =>
  (held = false ∧ t = loop) ∨ (held = true ∧ (t = writing ∨ t = releasing))

/-- Two naked accesses. The available mutex is never taken. -/
def writer : SchedulerRA.Tree PUnit :=
  SSA.Tree.node ⟨.inl (.inl .write), ((1 : Nat), SSA.Val.num 1)⟩ fun _ => SSA.Tree.ret .unit

def reader : SchedulerRA.Tree PUnit :=
  SSA.Tree.node ⟨.inl (.inl .read), (1 : Nat)⟩ fun _ => SSA.Tree.ret .unit

def naked : RawState PUnit :=
  (⟨((SSA.St.init writer).addThr 3 reader).setLock 2 .free, {0, 1, 2, 3}⟩, start.2)

def zeroHeap : SSA.Heap Nat := SSA.Heap.single 1 (.num 0)

/-- Even the reader and writer have the full initial view. -/
def ravNaked : Config PUnit :=
  let V := SSA.RAV.vofHeap zeroHeap
  ⟨((SSA.St.init (translate writer)).addThr 3 (translate reader)).setLock 2 .free,
    ((SSA.RAV.Views.init V).setView (.inl 3) V).setLock 2 V, SSA.RAV.ofHeap zeroHeap⟩

def storeTick : Tick := .effect 0 (.mem (.store 0 1 [1]))
def readTick : Tick := .effect 3 (.mem (.load 3 1 [1]))

end
end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
