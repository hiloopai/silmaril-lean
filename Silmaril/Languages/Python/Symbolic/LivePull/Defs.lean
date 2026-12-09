module

public import Silmaril.Languages.Python.Machine.LivePull.Defs
public import Silmaril.Semantics.SOS.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.LivePull
open Core.Closure Machine.LivePull Semantics.SOS

inductive Judgment where
  | cursor (heap : Heap) (address : Nat) (cursor : Iterator.RangeCursor)
  | advance (cursor : Iterator.RangeCursor) (value : Int) (next : Iterator.RangeCursor)
  | heapWrite (heap : Heap) (address : Nat) (next : Iterator.RangeCursor) (reached : Heap)
  | frameWrite (frame : Generator.Frame) (slot : Nat) (value : Int) (residual : Generator.Frame)
  | step (before : Memory) (reply : Generator.Reply) (after : Memory)

inductive Instance : Rule Judgment → Prop where
  | cursor {heap address cursor}
      (recognized : Iterator.rangeCursor? heap .iterator ⟨address⟩ = some cursor) :
      Instance ⟨[], .cursor heap address cursor⟩
  | advance {cursor value next} (advanced : cursor.advance = some (value, next)) :
      Instance ⟨[], .advance cursor value next⟩
  | heapWrite {heap address next reached}
      (written : heap.write ⟨address⟩ (.rangeState .iterator next) = some reached) :
      Instance ⟨[], .heapWrite heap address next reached⟩
  | frameWrite {frame slot value residual}
      (defined : frame.write slot (.int value) = .ok residual) :
      Instance ⟨[], .frameWrite frame slot value residual⟩
  | pull {heap reached frame residual active cursor value next}
      (suspended : frame.loop = some active) (waiting : active.pending = none) :
      Instance ⟨[.cursor heap active.iterator cursor, .advance cursor value next,
        .heapWrite heap active.iterator next reached,
        .frameWrite (continuation frame active) active.target value residual],
        .step ⟨heap, frame⟩ (.value (.int value)) ⟨reached, residual⟩⟩

def rules : Set (Rule Judgment) := { rule | Instance rule }

def Meaning : Judgment → Prop
  | .cursor heap address cursor => Iterator.rangeCursor? heap .iterator ⟨address⟩ = some cursor
  | .advance cursor value next => cursor.advance = some (value, next)
  | .heapWrite heap address next reached => heap.write ⟨address⟩ (.rangeState .iterator next) = some reached
  | .frameWrite frame slot value residual => frame.write slot (.int value) = .ok residual
  | .step before reply after => Machine.LivePull.Step before reply after

end Silmaril.Languages.Python.Symbolic.LivePull
