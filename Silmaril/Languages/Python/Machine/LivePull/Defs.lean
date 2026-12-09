module

public import Silmaril.Languages.Python.Core.Closure.Generator.Defs
public import Silmaril.Languages.Python.Core.Closure.Iterator.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Machine.LivePull
open Core.Closure

structure Memory where
  heap : Heap
  frame : Generator.Frame

def continuation (frame : Generator.Frame) (active : Generator.Loop) : Generator.Frame :=
  { frame with loop := some { active with pending := some active.body } }

/-- Successful live pull: the actual heap write commits before the partial
frame write. Neither exhaustion nor a failed write inhabits this relation. -/
inductive Step : Memory → Generator.Reply → Memory → Prop where
  | pull {heap reached : Heap} {frame residual : Generator.Frame} {active : Generator.Loop}
      {cursor next : Iterator.RangeCursor} {value : Int}
      (suspended : frame.loop = some active) (waiting : active.pending = none)
      (recognized : Iterator.rangeCursor? heap .iterator ⟨active.iterator⟩ = some cursor)
      (advanced : cursor.advance = some (value, next))
      (written : heap.write ⟨active.iterator⟩ (.rangeState .iterator next) = some reached)
      (defined : (continuation frame active).write active.target (.int value) = .ok residual) :
      Step ⟨heap, frame⟩ (.value (.int value)) ⟨reached, residual⟩

end Silmaril.Languages.Python.Machine.LivePull
