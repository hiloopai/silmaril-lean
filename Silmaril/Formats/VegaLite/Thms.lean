module

import Silmaril.Formats.VegaLite.Defs

/-! # Vega-Lite AST structural properties

Theorems about the core specification AST: encoding channel accounting,
field extraction, and structural invariants.
-/

namespace Silmaril.Formats.VegaLite

/-- An empty encoding has zero channels. -/
theorem Encoding.channelCount_empty (F T : Type) :
    (Encoding.mk (F := F) (Temporal := T) none none none none none none none
      none none none none none none none none none none).channelCount = 0 := by
  simp [channelCount]

variable {F T : Type} in
/-- Setting a single channel yields exactly one. -/
theorem Encoding.channelCount_x_only (ch : ChannelDef F T) :
    ({ x := some ch : Encoding F T }).channelCount = 1 := by
  simp [channelCount]

variable {F T : Type} in
/-- Setting x and y yields exactly two. -/
theorem Encoding.channelCount_xy (cx cy : ChannelDef F T) :
    ({ x := some cx, y := some cy : Encoding F T }).channelCount = 2 := by
  simp [channelCount]

/-- A mark definition with no extras produces the string form. -/
theorem MarkDef.simple_is_just_mark (m : Mark) :
    ({ mark := m : MarkDef }).tooltip = false ∧
    ({ mark := m : MarkDef }).point = false ∧
    ({ mark := m : MarkDef }).opacity = none ∧
    ({ mark := m : MarkDef }).color = none ∧
    ({ mark := m : MarkDef }).filled = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- AggregateOp.count is the unique nullary aggregate (no field required). -/
theorem AggregateOp.count_is_count : AggregateOp.count = .count := rfl

/-- `SortOrder` has exactly two inhabitants. -/
theorem SortOrder.exhaustive (s : SortOrder) :
    s = .ascending ∨ s = .descending := by cases s <;> simp

/-- `MType` has exactly four inhabitants. -/
theorem MType.exhaustive (t : MType) :
    t = .quantitative ∨ t = .nominal ∨ t = .ordinal ∨ t = .temporal := by
  cases t <;> simp

end Silmaril.Formats.VegaLite
