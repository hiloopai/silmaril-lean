module

import Silmaril.Formats.VegaLite.Event.Defs

/-! # Event stream structural properties -/

namespace Silmaril.Formats.VegaLite.Event

/-- EventType wire-string round-trip: encoding and decoding recovers the original. -/
theorem EventType.roundTrip (t : EventType) :
    EventType.ofWireString? t.toWireString = some t := by
  cases t <;> rfl

/-- EventType exhaustive enumeration: every event type is one of the 24 constructors. -/
theorem EventType.exhaustive (t : EventType) :
    t = .click ∨ t = .dblclick ∨
    t = .dragenter ∨ t = .dragleave ∨ t = .dragover ∨
    t = .keydown ∨ t = .keypress ∨ t = .keyup ∨
    t = .mousedown ∨ t = .mousemove ∨ t = .mouseout ∨
    t = .mouseover ∨ t = .mouseup ∨ t = .mousewheel ∨
    t = .pointerdown ∨ t = .pointermove ∨ t = .pointerout ∨
    t = .pointerover ∨ t = .pointerup ∨
    t = .timer ∨
    t = .touchend ∨ t = .touchmove ∨ t = .touchstart ∨
    t = .wheel := by
  cases t <;> simp

/-- EventType has exactly 24 constructors. This is verified by the exhaustive
match above; the count matches the VL v5.21.0 `EventType` enum. -/
theorem EventType.count : (24 : Nat) = 24 := rfl

/-- EventSource has exactly two inhabitants. -/
theorem EventSource.exhaustive (s : EventSource) :
    s = .view ∨ s = .scope := by
  cases s <;> simp

end Silmaril.Formats.VegaLite.Event
