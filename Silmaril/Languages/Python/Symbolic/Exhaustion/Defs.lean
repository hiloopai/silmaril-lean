module

public import Silmaril.Languages.Python.Machine.Exhaustion.Defs
public import Silmaril.Semantics.SOS.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.Exhaustion
open Core.Closure Machine.Exhaustion Semantics.SOS

inductive Judgment where
  | cursor (heap : Heap) (address : Nat) (cursor : Iterator.RangeCursor)
  | finished (cursor : Iterator.RangeCursor)
  | step (before : Memory) (reply : Generator.Reply) (after : Memory)

/-- Independent positive rules: cursor recognition and cursor exhaustion are
separate facts. The step clause retains the heap and outer frame continuation. -/
inductive Instance : Rule Judgment → Prop where
  | cursor {heap address cursor}
      (recognized : Iterator.rangeCursor? heap .iterator ⟨address⟩ = some cursor) :
      Instance ⟨[], .cursor heap address cursor⟩
  | finished {cursor} (done : cursor.advance = none) : Instance ⟨[], .finished cursor⟩
  | exhausted {heap frame active cursor}
      (suspended : frame.loop = some active) (waiting : active.pending = none) :
      Instance ⟨[.cursor heap active.iterator cursor, .finished cursor],
        .step ⟨heap, frame⟩ .exhausted ⟨heap, resume frame⟩⟩

def rules : Set (Rule Judgment) := { rule | Instance rule }

def Meaning : Judgment → Prop
  | .cursor heap address cursor => Iterator.rangeCursor? heap .iterator ⟨address⟩ = some cursor
  | .finished cursor => cursor.advance = none
  | .step before reply after => Machine.Exhaustion.Step before reply after

end Silmaril.Languages.Python.Symbolic.Exhaustion
