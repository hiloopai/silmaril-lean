module

public import Silmaril.Languages.Python.Core.Closure.Generator.Defs

/-! A bounded pull-response slice of the checked Python generator machine.
The service is stateless: it observes a finite heap, never replaces it. No
allocation occurs in this slice; the incoming cursor must already be allocated.
The continuation is the actual retained loop suffix, not a host function. -/
@[expose] public section
namespace Silmaril.Languages.Python.Machine.Response
open Core.Closure.Generator

abbrev Heap := List Local
abbrev Service := Heap → Nat → Option Local

structure Memory where
  heap : Heap
  frame : Frame
  deriving DecidableEq, Repr

/-- The continuation used by `Generator.decide` for a suspended range pull. -/
def continuation (frame : Frame) (active : Loop) : Frame :=
  { frame with loop := some { active with pending := some active.body } }

/-- An incoming value response. Slot-write definedness and cursor allocation
are premises, not defaults. Heap and all unmodified frame fields survive. -/
inductive Step (service : Service) : Memory → Reply → Memory → Prop where
  | pull {heap : Heap} {frame residual : Frame} {active : Loop} {value : Local}
      (suspended : frame.loop = some active) (waiting : active.pending = none)
      (allocated : active.iterator < heap.length)
      (response : service heap active.iterator = some value)
      (defined : (continuation frame active).write active.target value = .ok residual) :
      Step service ⟨heap, frame⟩ (.value value) ⟨heap, residual⟩

end Silmaril.Languages.Python.Machine.Response
