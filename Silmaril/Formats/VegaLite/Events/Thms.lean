module

import Silmaril.Formats.VegaLite.Events.Defs

/-! # Vega event stream grammar structural properties

Theorems about the event stream AST: event type coverage, source
enumeration, selector string round-trips, and throttle parameter
invariants.
-/

namespace Silmaril.Formats.VegaLite.Events

/-! ## Event type string round-trips -/

/-- Pointer event string encoding is injective. -/
theorem PointerEventType.toEventString_injective (a b : PointerEventType)
    (h : a.toEventString = b.toEventString) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [toEventString] at h

/-- Touch event string encoding is injective. -/
theorem TouchEventType.toEventString_injective (a b : TouchEventType)
    (h : a.toEventString = b.toEventString) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [toEventString] at h

/-- Keyboard event string encoding is injective. -/
theorem KeyboardEventType.toEventString_injective (a b : KeyboardEventType)
    (h : a.toEventString = b.toEventString) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [toEventString] at h

/-- Drag event string encoding is injective. -/
theorem DragEventType.toEventString_injective (a b : DragEventType)
    (h : a.toEventString = b.toEventString) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [toEventString] at h

/-- Pointer event strings are non-empty. -/
theorem PointerEventType.toEventString_nonempty (ty : PointerEventType) :
    ty.toEventString ≠ "" := by
  cases ty <;> simp [toEventString]

/-- Keyboard event strings are non-empty. -/
theorem KeyboardEventType.toEventString_nonempty (ty : KeyboardEventType) :
    ty.toEventString ≠ "" := by
  cases ty <;> simp [toEventString]

/-- Touch event strings are non-empty. -/
theorem TouchEventType.toEventString_nonempty (ty : TouchEventType) :
    ty.toEventString ≠ "" := by
  cases ty <;> simp [toEventString]

/-- Drag event strings are non-empty. -/
theorem DragEventType.toEventString_nonempty (ty : DragEventType) :
    ty.toEventString ≠ "" := by
  cases ty <;> simp [toEventString]

/-- Pointer event string parse round-trip. -/
theorem PointerEventType.ofEventString_toEventString (ty : PointerEventType) :
    PointerEventType.ofEventString? ty.toEventString = some ty := by
  cases ty <;> simp [toEventString, ofEventString?]

/-- Touch event string parse round-trip. -/
theorem TouchEventType.ofEventString_toEventString (ty : TouchEventType) :
    TouchEventType.ofEventString? ty.toEventString = some ty := by
  cases ty <;> simp [toEventString, ofEventString?]

/-- Keyboard event string parse round-trip. -/
theorem KeyboardEventType.ofEventString_toEventString (ty : KeyboardEventType) :
    KeyboardEventType.ofEventString? ty.toEventString = some ty := by
  cases ty <;> simp [toEventString, ofEventString?]

/-- Drag event string parse round-trip. -/
theorem DragEventType.ofEventString_toEventString (ty : DragEventType) :
    DragEventType.ofEventString? ty.toEventString = some ty := by
  cases ty <;> simp [toEventString, ofEventString?]

/-! ## Mark type string round-trips -/

/-- Mark type string encoding is injective. -/
theorem MarkType.toVegaString_injective (a b : MarkType)
    (h : a.toVegaString = b.toVegaString) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [toVegaString] at h

/-- Mark type string parse round-trip. -/
theorem MarkType.ofVegaString_toVegaString (ty : MarkType) :
    MarkType.ofVegaString? ty.toVegaString = some ty := by
  cases ty <;> simp [toVegaString, ofVegaString?]

/-! ## Throttle parameter properties -/

/-- Default throttle params have no active rate-limiting. -/
theorem ThrottleParams.default_inactive :
    ({ throttle := 0, debounce := 0 : ThrottleParams }).isActive = false := rfl

/-- Zero-throttle nanosecond conversion. -/
theorem ThrottleParams.throttleNanos_zero :
    ({ throttle := 0, debounce := 0 : ThrottleParams }).throttleNanos = 0 := rfl

/-- Zero-debounce nanosecond conversion. -/
theorem ThrottleParams.debounceNanos_zero :
    ({ throttle := 0, debounce := 0 : ThrottleParams }).debounceNanos = 0 := rfl

/-- Throttle nanosecond conversion is non-negative. -/
theorem ThrottleParams.throttleNanos_nonneg (p : ThrottleParams) :
    0 ≤ p.throttleNanos := by
  simp [throttleNanos]
  omega

/-- Debounce nanosecond conversion is non-negative. -/
theorem ThrottleParams.debounceNanos_nonneg (p : ThrottleParams) :
    0 ≤ p.debounceNanos := by
  simp [debounceNanos]
  omega

/-! ## Selection embedding properties -/

variable {F : Type} in
/-- The simple selection projection preserves the name. -/
theorem SelectionDefExt.toSimple_name (ext : SelectionDefExt F) :
    ext.toSimple.name = ext.name := rfl

variable {F : Type} in
/-- The simple selection projection preserves the type. -/
theorem SelectionDefExt.toSimple_select (ext : SelectionDefExt F) :
    ext.toSimple.select = ext.select := rfl

variable {F : Type} in
/-- The simple selection projection preserves the fields. -/
theorem SelectionDefExt.toSimple_fields (ext : SelectionDefExt F) :
    ext.toSimple.fields = ext.fields := rfl

variable {F : Type} in
/-- The embedding preserves the name. -/
theorem SelectionDefExt.ofSimple_name (s : Silmaril.Formats.VegaLite.SelectionDef F) :
    (SelectionDefExt.ofSimple s).name = s.name := rfl

variable {F : Type} in
/-- The embedding sets event bindings to none (defaults). -/
theorem SelectionDefExt.ofSimple_on (s : Silmaril.Formats.VegaLite.SelectionDef F) :
    (SelectionDefExt.ofSimple s).on = none := rfl

end Silmaril.Formats.VegaLite.Events
