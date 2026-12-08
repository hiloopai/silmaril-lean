module

import Silmaril.Formats.VegaLite.Selection.Defs

/-! # Selection model structural properties

Properties of the simple ↔ rich selection morphisms, selection
configurations, and related invariants.
-/

namespace Silmaril.Formats.VegaLite.Selection

open Silmaril.Formats.VegaLite

/-! ## Simple ↔ Rich round-trip -/

variable {F : Type} in
/-- `restrict ∘ lift = id` on `SelectionDef`. -/
theorem restrict_lift_id (s : SelectionDef F) :
    (lift s).restrict = s :=
  restrict_lift s

variable {F : Type} in
/-- The name is preserved by lift then restrict. -/
theorem lift_restrict_name (s : SelectionDef F) :
    (lift s).restrict.name = s.name := by
  rw [restrict_lift]

variable {F : Type} in
/-- The selection type is preserved by lift then restrict. -/
theorem lift_restrict_select (s : SelectionDef F) :
    (lift s).restrict.select = s.select := by
  rw [restrict_lift]

variable {F : Type} in
/-- The fields are preserved by lift then restrict. -/
theorem lift_restrict_fields (s : SelectionDef F) :
    (lift s).restrict.fields = s.fields := by
  rw [restrict_lift]

/-! ## Selection config properties -/

variable {F : Type} in
/-- A point selection config's simple type is `point`. -/
theorem SelectionConfig.point_toSimpleType (pc : PointConfig F) :
    (SelectionConfig.point pc).toSimpleType = .point := rfl

variable {F : Type} in
/-- An interval selection config's simple type is `interval`. -/
theorem SelectionConfig.interval_toSimpleType (ic : IntervalConfig F) :
    (SelectionConfig.interval ic).toSimpleType = .interval := rfl

variable {F : Type} in
/-- Point config fields are exposed through simpleFields. -/
theorem SelectionConfig.point_simpleFields (pc : PointConfig F) :
    (SelectionConfig.point pc).simpleFields = pc.fields := rfl

variable {F : Type} in
/-- Interval config fields are exposed through simpleFields. -/
theorem SelectionConfig.interval_simpleFields (ic : IntervalConfig F) :
    (SelectionConfig.interval ic).simpleFields = ic.fields := rfl

/-! ## SelectionResolve exhaustiveness -/

/-- `SelectionResolve` has exactly three inhabitants. -/
theorem SelectionResolve.exhaustive (r : SelectionResolve) :
    r = .global ∨ r = .union ∨ r = .intersect := by
  cases r <;> simp

end Silmaril.Formats.VegaLite.Selection
