module

public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Machine.RangeInit
open Core.Closure Core.Closure.Executor

structure Memory where
  heap : Heap
  frame : Generator.Frame

def cursor (range : RangeArguments) : Iterator.RangeCursor := ⟨range.start, range.stop, range.step⟩
def valueHeap (heap : Heap) (range : RangeArguments) : Heap :=
  (heap.allocate (.rangeState .value (cursor range))).2
def address (heap : Heap) (range : RangeArguments) : Nat := (valueHeap heap range).next
def allocated (heap : Heap) (range : RangeArguments) : Heap :=
  ((valueHeap heap range).allocate (.rangeState .iterator (cursor range))).2

def resume (frame : Generator.Frame) (target address : Nat) (body : List Generator.Step)
    (rest : List Generator.Clause) : Generator.Frame :=
  { frame with pending := rest, loop := some ⟨target, address, body, none⟩ }

/-- Actual guarded two-cell initialization, with explicit allocation witnesses. -/
inductive Step (globals : GlobalLookup) : Memory → Generator.Reply → Memory → Prop where
  | acquire {heap middle reached : Heap} {frame : Generator.Frame} {range : RangeArguments}
      {rangeId iteratorId : CellId} {target : Nat} {args : List Generator.Read}
      {body : List Generator.Step} {rest : List Generator.Clause}
      (idle : frame.loop = none) (pending : frame.pending = .eachRange target args body :: rest)
      (prepared : prepareGeneratorRange globals heap frame args = .ok range)
      (first : heap.allocate (.rangeState .value (cursor range)) = (rangeId, middle))
      (second : middle.allocate (.rangeState .iterator (cursor range)) = (iteratorId, reached)) :
      Step globals ⟨heap, frame⟩ (.cursor iteratorId.address)
        ⟨reached, resume frame target iteratorId.address body rest⟩

end Silmaril.Languages.Python.Machine.RangeInit
