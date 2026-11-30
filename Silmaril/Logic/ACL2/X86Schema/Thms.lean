module

public import Silmaril.Logic.ACL2.X86Schema.Source
public import Silmaril.Logic.ACL2.Standard.FixedLayout.Schema.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Schema

open Standard
open Object
open FixedLayout

/-- The generated foundation reader has the total NTH interpretation, even off guard. -/
theorem appView_read (state : Object) :
    Source.appViewRead state = readAt Source.appViewPosition state :=
  Schema.readAt_source Source.appViewPosition state

/-- The generated foundation writer has the total UPDATE-NTH interpretation. -/
theorem appView_write (value state : Object) :
    Source.appViewWrite value state = writeAt Source.appViewPosition value state :=
  Schema.writeAt_source Source.appViewPosition value state

theorem appView_predicate (value : Object) :
    Source.appViewPredicate value = ofBool (Source.appViewSlot.accepts value) := by
  by_cases h : value = truth
  · subst value
    decide +kernel
  · simp [Source.appViewPredicate, Source.appViewSlot, Schema.Slot.accepts, equal, ofBool, h]

theorem appView_read_write (value state : Object) :
    Source.appViewRead (Source.appViewWrite value state) = value := by
  rw [appView_read, appView_write, readAt_writeAt]

/-- Recognition preservation needs an accepted positional record and a Boolean replacement. -/
theorem appView_write_preserves (layout : List Schema.Slot) (state : Object) (value : Bool)
    (slot : layout[Source.appViewPosition]? = some Source.appViewSlot)
    (accepted : Schema.recognizes layout state = true) :
    Schema.recognizes layout (Source.appViewWrite (ofBool value) state) = true := by
  rw [appView_write]
  exact Schema.write_preserves layout Source.appViewPosition slot accepted (by cases value <;> decide)

end Silmaril.Logic.ACL2.X86Schema
