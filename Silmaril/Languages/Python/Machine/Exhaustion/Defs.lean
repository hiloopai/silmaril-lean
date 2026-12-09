module

public import Silmaril.Languages.Python.Core.Closure.Generator.Defs
public import Silmaril.Languages.Python.Core.Closure.Iterator.Defs

/-! The actual stock range-pull exhaustion case. No lookup failure is converted
into exhaustion; a recognized iterator and an exhausted cursor are separate
premises. Exhaustion performs no heap update and no target-slot write. -/
@[expose] public section
namespace Silmaril.Languages.Python.Machine.Exhaustion
open Core.Closure

structure Memory where
  heap : Heap
  frame : Generator.Frame

def resume (frame : Generator.Frame) : Generator.Frame := { frame with loop := none }

inductive Step : Memory → Generator.Reply → Memory → Prop where
  | exhausted {heap : Heap} {frame : Generator.Frame} {active : Generator.Loop}
      {cursor : Iterator.RangeCursor}
      (suspended : frame.loop = some active) (waiting : active.pending = none)
      (recognized : Iterator.rangeCursor? heap .iterator ⟨active.iterator⟩ = some cursor)
      (finished : cursor.advance = none) :
      Step ⟨heap, frame⟩ .exhausted ⟨heap, resume frame⟩

end Silmaril.Languages.Python.Machine.Exhaustion
