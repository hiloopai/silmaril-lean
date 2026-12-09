module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.SegmentAttrs.Defs

@[expose] public section

/-! # Laws of the segment-attribute check

* `check_nil`: a segment without attributes passes. Legal unannotated segments are not
  affected.
* `check_cons`: a segment with any attribute is rejected, with the diagnostic of its first
  attribute. Upstream accepts no annotation on `data` or `elem`.
* `check_eq_ok_iff`: the check passes exactly when there are no attributes.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.SegmentAttrs

theorem check_nil : check [] = .ok () := rfl

theorem check_cons (a : Attribute) (as : List Attribute) :
    check (a :: as) = .error (attrError a) := rfl

theorem check_eq_ok_iff (attrs : List Attribute) : check attrs = .ok () ↔ attrs = [] := by
  cases attrs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a as => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

end Silmaril.Wasm.Wax.Full.Lower.SegmentAttrs
