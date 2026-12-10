module

import Silmaril.Formats.VegaLite.Selection.Runtime.KeyedTransitions

/-! # Keyed transitions: checked examples and fixtures

Exercises the keyed unit/view state transition module end-to-end:
transitions, projection to `RuntimeStore`, and evaluation through
`evalRuntimePredicate` / `evalConditionTestFull`.

## Coverage

| Scenario | Functions exercised |
|---|---|
| Single-unit indicate | `keyedStep .indicate`, `toRuntimeStore`, `evalRuntimePredicate` |
| Single-unit toggle | `keyedStep .toggle`, `hasRichTuple`, `removeRichTuple` |
| Single-unit brush | `keyedStep .brush`, `resolveIntervalViews` |
| Single-unit clear | `keyedStep .clearUnit` |
| Same-unit successive | Two indicates on same unit → replacement |
| Cross-unit union | Two units, `.union`, datum in one |
| Cross-unit intersect | Two units, `.intersect`, datum matches both/one |
| Global active replacement | `.global`, indicate on second unit → replaces active |
| Shared clear | `keyedStep .clearAll` → all units emptied |
| Disjoint union gap | Interval union with gap: gap datum fails |
| Disjoint intersect | Interval intersect: datum must be in all views |
| Unknown vs declared empty | Unknown param → `none`; known empty → policy |
| Typed transitions | Point input on interval param → no-op |
| Event-fed trace | `keyedRunTraceEmpty` with sequence of keyed inputs |
| Single-unit adapter agreement | keyed vs legacy `step` via `RuntimeStore.ofSelectionStore` |
-/

namespace Silmaril.Formats.VegaLite.Examples.KeyedTransitions

open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Data
open Silmaril.Formats.VegaLite.Condition
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Selection.Runtime
open Silmaril.Formats.VegaLite.Selection.Runtime.Keyed

/-- `CellValueOrd` for `Unit` temporal (no temporal values used).

Provides numeric ordering for `Decimal` values with the same sign and
exponent (covers all `nv n` values in the checked examples).  Strings
use lexicographic ordering; booleans use `false < true`.  Cross-type
and different-exponent comparisons are `.incomparable`. -/
instance : CellValueOrd Unit where
  compare a b :=
    match a, b with
    | .number d1, .number d2 =>
      if d1.negative == d2.negative && d1.coefficient == d2.coefficient &&
         d1.exponent == d2.exponent
      then .eq
      else if d1.negative && !d2.negative then .lt
      else if !d1.negative && d2.negative then .gt
      else if d1.negative == d2.negative && d1.exponent == d2.exponent then
        if !d1.negative then
          if d1.coefficient < d2.coefficient then .lt else .gt
        else
          if d1.coefficient < d2.coefficient then .gt else .lt
      else .incomparable
    | .string s1, .string s2 =>
      if s1 == s2 then .eq
      else if s1 < s2 then .lt
      else .gt
    | .bool b1, .bool b2 =>
      if b1 == b2 then .eq
      else if !b1 && b2 then .lt
      else .gt
    | _, _ => .incomparable

/-- Helper: construct a string cell value. -/
private def sv (s : String) : CellValue Unit := .string s

/-- Helper: construct a numeric cell value from a natural number. -/
private def nv (n : Nat) : CellValue Unit :=
  .number { negative := false, coefficient := n, exponent := 0 }

/-- Helper: construct a rich tuple entry with an exact string value. -/
private def re (s : String) : TupleEntry Unit := .exact (sv s)

/-- Helper: construct a rich tuple entry with an exact numeric value. -/
private def rn (n : Nat) : TupleEntry Unit := .exact (nv n)

/-! ## 1. Single-unit indicate

After indicating on an empty store, the keyed store has one unit
with one tuple, and `evalRuntimePredicate` on the projected store
matches the indicated datum. -/

theorem ex_single_indicate_match :
    let kstore := keyedStep ([] : KeyedRuntimeStore String Unit)
      (.indicate "sel1" "unitA" [("x", rn 1)])
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some true := by rfl

theorem ex_single_indicate_miss :
    let kstore := keyedStep ([] : KeyedRuntimeStore String Unit)
      (.indicate "sel1" "unitA" [("x", rn 1)])
    evalKeyedPredicate kstore [("x", nv 2)]
      { param := "sel1", empty := true } = some false := by rfl

/-! ## 2. Single-unit toggle

Toggle on: adds the tuple.  Toggle off: removes it. -/

theorem ex_toggle_on :
    let kstore := keyedStep ([] : KeyedRuntimeStore String Unit)
      (.toggle "sel1" "unitA" [("color", re "red")])
    evalKeyedPredicate kstore [("color", sv "red")]
      { param := "sel1", empty := true } = some true := by rfl

theorem ex_toggle_on_then_off :
    let kstore₁ := keyedStep ([] : KeyedRuntimeStore String Unit)
      (.toggle "sel1" "unitA" [("color", re "red")])
    let kstore₂ := keyedStep kstore₁
      (.toggle "sel1" "unitA" [("color", re "red")])
    evalKeyedPredicate kstore₂ [("color", sv "red")]
      { param := "sel1", empty := true } = some true := by rfl

/-- Toggle two distinct tuples, then remove the first.
After: only the second tuple remains. -/
theorem ex_toggle_two_then_remove :
    let kstore := keyedRunTraceEmpty (F := String) (Temporal := Unit) [
      .toggle "sel1" "unitA" [("x", rn 1)],
      .toggle "sel1" "unitA" [("x", rn 2)],
      .toggle "sel1" "unitA" [("x", rn 1)]
    ]
    -- Datum 2 still matches
    evalKeyedPredicate kstore [("x", nv 2)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum 1 was toggled off
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl⟩

/-! ## 3. Single-unit brush

Brush sets interval bounds. -/

theorem ex_single_brush :
    let kstore := keyedStep ([] : KeyedRuntimeStore String Unit)
      (.brush "brush1" "unitA"
        [{ field := "HP", lo := nv 50, hi := nv 150 }])
    -- Datum in range matches
    evalKeyedPredicate kstore [("HP", nv 100)]
      { param := "brush1", empty := true } = some true
    ∧
    -- Datum out of range fails
    evalKeyedPredicate kstore [("HP", nv 200)]
      { param := "brush1", empty := true } = some false := by
  exact ⟨rfl, rfl⟩

/-! ## 4. Single-unit clear

Clear sets the unit's data to empty.  With `empty: true`, the
emptied selection passes; with `empty: false`, it fails. -/

theorem ex_clear_unit :
    let kstore₁ := keyedStep ([] : KeyedRuntimeStore String Unit)
      (.indicate "sel1" "unitA" [("x", rn 1)])
    let kstore₂ := keyedStep kstore₁ (.clearUnit "sel1" "unitA")
    -- empty=true → passes
    evalKeyedPredicate kstore₂ [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- empty=false → fails
    evalKeyedPredicate kstore₂ [("x", nv 1)]
      { param := "sel1", empty := false } = some false := by
  exact ⟨rfl, rfl⟩

/-! ## 5. Same-unit successive steps

Indicating twice on the same unit replaces the first tuple. -/

theorem ex_same_unit_replace :
    let kstore := keyedRunTraceEmpty (F := String) (Temporal := Unit) [
      .indicate "sel1" "unitA" [("x", rn 1)],
      .indicate "sel1" "unitA" [("x", rn 2)]
    ]
    -- Datum 2 matches (most recent)
    evalKeyedPredicate kstore [("x", nv 2)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum 1 was replaced
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl⟩

/-! ## 6. Cross-unit with union

Two units under `.union`: datum matches if it matches in EITHER unit.

Ref: `selectionResolve.js` — per-view OR under union. -/

theorem ex_cross_unit_union :
    let kstore : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        resolve := .union
        views := [
          ("unitA", [[("x", rn 1)]]),
          ("unitB", [[("x", rn 2)]])
        ]
      })]
    -- Datum 1 matches via unit A
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum 2 matches via unit B
    evalKeyedPredicate kstore [("x", nv 2)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum 3 matches neither
    evalKeyedPredicate kstore [("x", nv 3)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 7. Cross-unit with intersect

Two units under `.intersect`: datum must match in ALL non-empty views.

Ref: `selectionResolve.js` — OR entries per unit, AND units.
This is the correct predicate-level semantics that
`resolveMultiView` gets wrong for cross-field selections. -/

theorem ex_cross_unit_intersect :
    let kstore : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        resolve := .intersect
        views := [
          ("unitA", [[("color", re "red")]]),
          ("unitB", [[("shape", re "circle")]])
        ]
      })]
    -- Datum with both fields matches
    evalKeyedPredicate kstore
      [("color", sv "red"), ("shape", sv "circle")]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum with only color fails (doesn't match unit B)
    evalKeyedPredicate kstore [("color", sv "red")]
      { param := "sel1", empty := true } = some false
    ∧
    -- Datum with only shape fails (doesn't match unit A)
    evalKeyedPredicate kstore [("shape", sv "circle")]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 8. Global active replacement

With `.global` resolve, indicate replaces ALL stored views
(not just front-places the active one).  This matches VL v5.21.0
`assemble.ts` which emits `modify(store, tuple, true)` — the `true`
removes all entries before adding the new one.

The old unit's data is discarded, not hidden at a later position. -/

theorem ex_global_active_replacement :
    -- Pre-set resolve to global with unit A active
    let kstoreG : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        resolve := .global
        views := [("unitA", [[("x", rn 1)]])]
      })]
    -- Now indicate on unit B → ALL views replaced with B only
    let kstore₂ := keyedStep kstoreG
      (.indicate "sel1" "unitB" [("x", rn 5)])
    -- Datum 5 matches (unit B is the entire store)
    evalKeyedPredicate kstore₂ [("x", nv 5)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum 1 does NOT match (unit A was discarded)
    evalKeyedPredicate kstore₂ [("x", nv 1)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl⟩

/-- After global indicate replaces all views, clearing the new unit
leaves a truly empty store — the old unit's data does NOT resurface.

This distinguishes the correct "replace all" semantics from the
incorrect "front-place" approach where stale data would be hidden
at position 1 and could resurface after clearing the front. -/
theorem ex_global_no_stale_resurface :
    let kstoreG : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        resolve := .global
        views := [("unitA", [[("x", rn 1)]])]
      })]
    -- Global indicate on B: replaces all views with B
    let kstore₂ := keyedStep kstoreG
      (.indicate "sel1" "unitB" [("x", rn 5)])
    -- Clear unit B: the only view is now empty
    let kstore₃ := keyedStep kstore₂ (.clearUnit "sel1" "unitB")
    -- empty=true → passes (truly empty, no stale data)
    evalKeyedPredicate kstore₃ [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- empty=false → fails (the store is genuinely empty)
    evalKeyedPredicate kstore₃ [("x", nv 1)]
      { param := "sel1", empty := false } = some false
    ∧
    -- Datum 5 also not found (B was cleared)
    evalKeyedPredicate kstore₃ [("x", nv 5)]
      { param := "sel1", empty := false } = some false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 9. Shared clear

`clearAll` sets all units' data to empty.  Both units pass with
`empty: true` and fail with `empty: false`. -/

theorem ex_shared_clear :
    let kstore := keyedRunTraceEmpty (F := String) (Temporal := Unit) [
      .indicate "sel1" "unitA" [("x", rn 1)],
      .indicate "sel1" "unitB" [("x", rn 2)],
      .clearAll "sel1"
    ]
    -- After shared clear: empty=true → passes
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- After shared clear: empty=false → fails
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := false } = some false := by
  exact ⟨rfl, rfl⟩

/-! ## 9b. Global toggle — per-unit with unit-tagged removal

Toggle is per-unit for all resolve strategies including `.global`.
Vega 5.30.0 `modify.js` `removePredicate(props)` matches all keys
including the unit tag: `toggle(tpl_A)` removes only A's entry,
even when B has the same field values.

`toRuntimeParam` flattens all views for `.global` predicate evaluation,
so tuples from both units are visible in the membership test. -/

/-- Global toggle from two units with distinct values:
both visible after toggle-on, per-unit removal. -/
theorem ex_global_toggle_two_units :
    let kstore₀ : KeyedRuntimeStore String Unit :=
      [("sel1", .point { resolve := .global, views := [] })]
    -- Toggle x=1 from unit A
    let kstore₁ := keyedStep kstore₀
      (.toggle "sel1" "unitA" [("x", rn 1)])
    -- Toggle x=2 from unit B (per-unit: B gets its own view)
    let kstore₂ := keyedStep kstore₁
      (.toggle "sel1" "unitB" [("x", rn 2)])
    -- Both x=1 and x=2 are accessible (toRuntimeParam flattens)
    evalKeyedPredicate kstore₂ [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    evalKeyedPredicate kstore₂ [("x", nv 2)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Toggle x=1 from unit A: removes from A only
    (let kstore₃ := keyedStep kstore₂
      (.toggle "sel1" "unitA" [("x", rn 1)])
    -- x=1 removed (A's view deleted, unit key removed)
    evalKeyedPredicate kstore₃ [("x", nv 1)]
      { param := "sel1", empty := true } = some false
    ∧
    -- x=2 still present (B's view intact)
    evalKeyedPredicate kstore₃ [("x", nv 2)]
      { param := "sel1", empty := true } = some true) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Unit-tagged removal**: A and B both hold x=1 (same value,
different unit tags).  Toggle on A removes only A's entry;
B's x=1 persists.  Then toggle on B removes B's entry; no match.

This exercises the core correctness property: `removePredicate`
in Vega 5.30.0 `modify.js` matches ALL keys including the unit
tag, so identical field values in different units are distinct
store entries. -/
theorem ex_global_toggle_unit_tagged :
    let kstore₀ : KeyedRuntimeStore String Unit :=
      [("sel1", .point { resolve := .global, views := [] })]
    -- A adds x=1
    let kstore₁ := keyedStep kstore₀
      (.toggle "sel1" "unitA" [("x", rn 1)])
    -- B adds x=1 (same value, different unit)
    let kstore₂ := keyedStep kstore₁
      (.toggle "sel1" "unitB" [("x", rn 1)])
    -- x=1 matches (via both A and B)
    evalKeyedPredicate kstore₂ [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Toggle A:x=1 — removes from A only, B still has it
    (let kstore₃ := keyedStep kstore₂
      (.toggle "sel1" "unitA" [("x", rn 1)])
    evalKeyedPredicate kstore₃ [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Toggle B:x=1 — removes from B, store now empty
    (let kstore₄ := keyedStep kstore₃
      (.toggle "sel1" "unitB" [("x", rn 1)])
    -- No match (empty=false → fails)
    evalKeyedPredicate kstore₄ [("x", nv 1)]
      { param := "sel1", empty := false } = some false)) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Global toggle from same unit: standard toggle semantics. -/
theorem ex_global_toggle_same_unit :
    let kstore₀ : KeyedRuntimeStore String Unit :=
      [("sel1", .point { resolve := .global, views := [] })]
    -- Toggle x=1 on
    let kstore₁ := keyedStep kstore₀
      (.toggle "sel1" "unitA" [("x", rn 1)])
    -- Toggle x=2 on (same unit)
    let kstore₂ := keyedStep kstore₁
      (.toggle "sel1" "unitA" [("x", rn 2)])
    -- Both present
    evalKeyedPredicate kstore₂ [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    evalKeyedPredicate kstore₂ [("x", nv 2)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Toggle x=1 off
    (let kstore₃ := keyedStep kstore₂
      (.toggle "sel1" "unitA" [("x", rn 1)])
    evalKeyedPredicate kstore₃ [("x", nv 1)]
      { param := "sel1", empty := true } = some false
    ∧
    evalKeyedPredicate kstore₃ [("x", nv 2)]
      { param := "sel1", empty := true } = some true) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 9c. clearUnit preserves other units (scoped) -/

/-- `clearUnit` only clears the specified unit; the other unit's
selection remains active. -/
theorem ex_clear_unit_preserves_other :
    let kstore : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        resolve := .union
        views := [
          ("unitA", [[("x", rn 1)]]),
          ("unitB", [[("x", rn 2)]])
        ]
      })]
    let kstore₂ := keyedStep kstore (.clearUnit "sel1" "unitA")
    -- Unit B still matches datum 2
    evalKeyedPredicate kstore₂ [("x", nv 2)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Unit A was removed: datum 1 no longer matches
    -- Under union: only B's view remains, datum 1 does not match B
    evalKeyedPredicate kstore₂ [("x", nv 1)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl⟩

/-! ## 10. Disjoint union gap

Two units with non-overlapping interval bounds under union.
A datum in the gap matches neither view.

Ref: `selectionResolve.js` — the aggregate signal (bounding box)
is distinct from the predicate (per-view boolean). -/

theorem ex_disjoint_interval_union_gap :
    let kstore : KeyedRuntimeStore String Unit :=
      [("brush", .interval {
        resolve := .union
        views := [
          -- Unit A: HP in [0, 50]
          ("unitA", [{ field := "HP", lo := nv 0, hi := nv 50 }]),
          -- Unit B: HP in [100, 200]
          ("unitB", [{ field := "HP", lo := nv 100, hi := nv 200 }])
        ]
      })]
    -- Datum in first range → matches via unit A
    evalKeyedPredicate kstore [("HP", nv 25)]
      { param := "brush", empty := true } = some true
    ∧
    -- Datum in second range → matches via unit B
    evalKeyedPredicate kstore [("HP", nv 150)]
      { param := "brush", empty := true } = some true
    ∧
    -- Datum in gap → no match in either view
    evalKeyedPredicate kstore [("HP", nv 75)]
      { param := "brush", empty := true } = some false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 11. Disjoint interval intersect

Two units with intervals under intersect: datum must be in ALL
views' bounds. -/

theorem ex_interval_intersect :
    let kstore : KeyedRuntimeStore String Unit :=
      [("brush", .interval {
        resolve := .intersect
        views := [
          -- Unit A: HP in [50, 200]
          ("unitA", [{ field := "HP", lo := nv 50, hi := nv 200 }]),
          -- Unit B: HP in [100, 300]
          ("unitB", [{ field := "HP", lo := nv 100, hi := nv 300 }])
        ]
      })]
    -- Datum in overlap [100, 200] → matches both
    evalKeyedPredicate kstore [("HP", nv 150)]
      { param := "brush", empty := true } = some true
    ∧
    -- Datum in [50, 100) → matches A only → fails intersect
    evalKeyedPredicate kstore [("HP", nv 75)]
      { param := "brush", empty := true } = some false
    ∧
    -- Datum in (200, 300] → matches B only → fails intersect
    evalKeyedPredicate kstore [("HP", nv 250)]
      { param := "brush", empty := true } = some false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 11b. Global brush replacement

Global brush replaces ALL views — stale interval data from other
units does not persist. -/

theorem ex_global_brush_replacement :
    let kstore₀ : KeyedRuntimeStore String Unit :=
      [("brush", .interval {
        resolve := .global
        views := [("unitA", [{ field := "HP", lo := nv 0, hi := nv 100 }])]
      })]
    -- Global brush on unit B: replaces all views
    let kstore₁ := keyedStep kstore₀
      (.brush "brush" "unitB"
        [{ field := "HP", lo := nv 200, hi := nv 300 }])
    -- Datum in B's range matches
    evalKeyedPredicate kstore₁ [("HP", nv 250)]
      { param := "brush", empty := true } = some true
    ∧
    -- Datum in A's OLD range does NOT match (A was replaced)
    evalKeyedPredicate kstore₁ [("HP", nv 50)]
      { param := "brush", empty := true } = some false := by
  exact ⟨rfl, rfl⟩

/-! ## 12. Unknown vs declared empty

Unknown param → `none` (not silently defaulted).
Known empty selection → empty policy applies.
This validates the explicit unknown semantics from
`evalRuntimePredicate`. -/

theorem ex_unknown_vs_empty :
    let kstore : KeyedRuntimeStore String Unit :=
      [("sel1", .point { views := [] })]
    -- Known empty selection, empty=true → passes
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Known empty selection, empty=false → fails
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := false } = some false
    ∧
    -- Unknown param → none (explicit unknown)
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "unknown", empty := true } = none := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 13. Typed transitions (type mismatch → no-op)

Point inputs on interval params and brush inputs on point params
are no-ops: the existing param is preserved unchanged. -/

theorem ex_point_on_interval_noop :
    let kstore : KeyedRuntimeStore String Unit :=
      [("brush", .interval {
        views := [("unitA",
          [{ field := "HP", lo := nv 50, hi := nv 150 }])]
      })]
    -- Indicate (point input) on interval param → no-op
    let kstore₂ := keyedStep kstore
      (.indicate "brush" "unitA" [("x", rn 1)])
    -- Original interval still works
    evalKeyedPredicate kstore₂ [("HP", nv 100)]
      { param := "brush", empty := true } = some true := by rfl

theorem ex_brush_on_point_noop :
    let kstore : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        views := [("unitA", [[("x", rn 1)]])]
      })]
    -- Brush (interval input) on point param → no-op
    let kstore₂ := keyedStep kstore
      (.brush "sel1" "unitA"
        [{ field := "HP", lo := nv 50, hi := nv 150 }])
    -- Original point selection still works
    evalKeyedPredicate kstore₂ [("x", nv 1)]
      { param := "sel1", empty := true } = some true := by rfl

/-! ## 14. Event-fed trace

A complete trace of keyed inputs exercising multiple event types
and cross-unit interaction.

Scenario: Two units (scatter and bar) with a shared point selection
under union resolve.
1. Indicate on scatter: select x=1
2. Toggle on bar: add x=2
3. Toggle on bar: add x=3
4. Toggle on bar: remove x=2
5. Clear scatter unit

After: bar has x=3; scatter is empty. -/

theorem ex_event_fed_trace :
    let kstore₀ : KeyedRuntimeStore String Unit :=
      [("sel1", .point { resolve := .union, views := [] })]
    let trace : KeyedTrace String Unit := [
      .indicate "sel1" "scatter" [("x", rn 1)],
      .toggle "sel1" "bar" [("x", rn 2)],
      .toggle "sel1" "bar" [("x", rn 3)],
      .toggle "sel1" "bar" [("x", rn 2)],
      .clearUnit "sel1" "scatter"
    ]
    let kstore := keyedRunTrace trace kstore₀
    -- x=3 matches (bar has it)
    evalKeyedPredicate kstore [("x", nv 3)]
      { param := "sel1", empty := true } = some true
    ∧
    -- x=1 does NOT match (scatter was cleared)
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some false
    ∧
    -- x=2 does NOT match (toggled off on bar)
    evalKeyedPredicate kstore [("x", nv 2)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 15. Single-unit adapter agreement

For single-unit point indicate, the keyed store projected through
`toRuntimeStore` produces the same evaluation result as the legacy
`step` projected through `RuntimeStore.ofSelectionStore`.

This validates that the keyed adapter is a refinement of the
existing single-unit semantics. -/

theorem ex_adapter_agreement_indicate :
    -- Legacy path: SelectionStore → step → RuntimeStore.ofSelectionStore
    let legacyStore : SelectionStore String Unit := []
    let legacyStore' := step legacyStore (.indicate "sel1" [("x", nv 1)])
    let rstore_legacy := RuntimeStore.ofSelectionStore legacyStore'
    -- Keyed path: KeyedRuntimeStore → keyedStep → toRuntimeStore
    let kstore := keyedStep ([] : KeyedRuntimeStore String Unit)
      (.indicate "sel1" "unitA" [("x", rn 1)])
    let rstore_keyed := kstore.toRuntimeStore
    -- Both evaluate to `some true` on matching datum
    evalRuntimePredicate rstore_legacy [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    evalRuntimePredicate rstore_keyed [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Both evaluate to `some false` on non-matching datum
    evalRuntimePredicate rstore_legacy [("x", nv 2)]
      { param := "sel1", empty := true } = some false
    ∧
    evalRuntimePredicate rstore_keyed [("x", nv 2)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Adapter agreement for toggle: keyed toggle and legacy toggle
produce equivalent evaluation results for single-unit stores. -/
theorem ex_adapter_agreement_toggle :
    -- Legacy path
    let ls := step ([] : SelectionStore String Unit)
      (.toggle "sel1" [("x", nv 1)])
    let ls₂ := step ls (.toggle "sel1" [("x", nv 2)])
    let rl := RuntimeStore.ofSelectionStore ls₂
    -- Keyed path
    let ks := keyedRunTraceEmpty (F := String) (Temporal := Unit) [
      .toggle "sel1" "u" [("x", rn 1)],
      .toggle "sel1" "u" [("x", rn 2)]
    ]
    let rk := ks.toRuntimeStore
    -- Both have x=1 and x=2
    evalRuntimePredicate rl [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    evalRuntimePredicate rk [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    evalRuntimePredicate rl [("x", nv 2)]
      { param := "sel1", empty := true } = some true
    ∧
    evalRuntimePredicate rk [("x", nv 2)]
      { param := "sel1", empty := true } = some true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Adapter agreement for clear: both paths produce empty state. -/
theorem ex_adapter_agreement_clear :
    -- Legacy path
    let ls := step ([] : SelectionStore String Unit)
      (.indicate "sel1" [("x", nv 1)])
    let ls₂ := step ls (.clear "sel1")
    let rl := RuntimeStore.ofSelectionStore ls₂
    -- Keyed path
    let ks := keyedRunTraceEmpty (F := String) (Temporal := Unit) [
      .indicate "sel1" "u" [("x", rn 1)],
      .clearUnit "sel1" "u"
    ]
    let rk := ks.toRuntimeStore
    -- Legacy: empty=true → passes, empty=false → fails
    evalRuntimePredicate rl [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    evalRuntimePredicate rl [("x", nv 1)]
      { param := "sel1", empty := false } = some false
    ∧
    -- Keyed: same behavior
    evalRuntimePredicate rk [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    evalRuntimePredicate rk [("x", nv 1)]
      { param := "sel1", empty := false } = some false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 16. Intersect with empty view (vacuous pass)

**Hand-constructed edge case**: demonstrates that an empty view in
the downstream `resolvePointViews .intersect` evaluation passes
vacuously.  Well-formed keyed stores produced by `keyedStep` do not
retain empty views (the unit key is removed when the last tuple is
deleted), so this case would not arise from normal transitions.

This is retained to document the downstream evaluation behavior. -/

theorem ex_intersect_vacuous_empty :
    let kstore : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        resolve := .intersect
        views := [
          ("unitA", [[("x", rn 1)]]),
          ("unitB", [])  -- hand-constructed empty view
        ]
      })]
    -- Datum 1 matches: unit A matches, unit B passes vacuously
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum 2 fails: unit A doesn't match
    evalKeyedPredicate kstore [("x", nv 2)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl⟩

/-- **Toggle removes empty unit from intersect**: after toggling off
the last tuple in unit B, the unit key is removed.  The resulting
intersect store has only unit A, so the predicate is just A's match.

This verifies that empty views do not persist and do not weaken the
intersect predicate. -/
theorem ex_toggle_removes_empty_intersect :
    let kstore₀ : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        resolve := .intersect
        views := [
          ("unitA", [[("x", rn 1)]]),
          ("unitB", [[("x", rn 2)]])
        ]
      })]
    -- Before toggle: intersect requires both units to match
    evalKeyedPredicate kstore₀ [("x", nv 1)]
      { param := "sel1", empty := true } = some false  -- A matches, B doesn't
    ∧
    -- Toggle B:x=2 off → B's last tuple removed, unit key deleted
    (let kstore₁ := keyedStep kstore₀
      (.toggle "sel1" "unitB" [("x", rn 2)])
    -- Now only A remains; datum 1 matches A → true
    evalKeyedPredicate kstore₁ [("x", nv 1)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum 2 still doesn't match (A has only x=1)
    evalKeyedPredicate kstore₁ [("x", nv 2)]
      { param := "sel1", empty := true } = some false) := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 17. Condition test through keyed store

Exercises the full condition path: `evalConditionTestFull` through
the keyed store projection, demonstrating that the keyed adapter
integrates with the existing predicate evaluation chain. -/

theorem ex_condition_test_full :
    let kstore := keyedRunTraceEmpty (F := String) (Temporal := Unit) [
      .indicate "sel1" "scatter" [("Origin", re "USA")]
    ]
    let rstore := kstore.toRuntimeStore
    -- .param condition: matching datum
    evalConditionTestFull .opaque rstore
      [("Origin", sv "USA")]
      (.param "sel1" true) = some true
    ∧
    -- .param condition: non-matching datum
    evalConditionTestFull .opaque rstore
      [("Origin", sv "Europe")]
      (.param "sel1" true) = some false
    ∧
    -- .test with predicate comp (AND of sel1 match + opaque expr)
    -- sel1 matches but expr is opaque → Kleene AND unknown = none
    evalConditionTestFull .opaque rstore
      [("Origin", sv "USA")]
      (.test (.and [
        .leaf (.selection { param := "sel1", empty := true }),
        .leaf (.expr "opaque")
      ])) = none := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 18. Variable params through keyed store

Variable parameters use JS-style truthiness, independent of
the selection matching path. -/

theorem ex_variable_through_keyed :
    let kstore : KeyedRuntimeStore String Unit :=
      [("toggle", .variable (some (.bool true))),
       ("sel1", .point {
         views := [("u", [[("x", rn 1)]])]
       })]
    -- Variable param: truthy
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "toggle", empty := true } = some true
    ∧
    -- Selection param: matches
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some true := by
  exact ⟨rfl, rfl⟩

/-! ## 19. Rich tuple entry types in keyed store

Exercises all three `TupleEntry` types through the keyed projection:
`.exact`, `.member`, `.range`. -/

theorem ex_rich_tuple_entries :
    let kstore : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        views := [("u", [
          -- Entry 1: exact match
          [("color", .exact (sv "red"))],
          -- Entry 2: member match
          [("shape", .member [sv "circle", sv "square"])],
          -- Entry 3: range match [50, 100)
          [("HP", .range (nv 50) (nv 100))]
        ])]
      })]
    -- Exact match
    evalKeyedPredicate kstore [("color", sv "red")]
      { param := "sel1", empty := true } = some true
    ∧
    -- Member match
    evalKeyedPredicate kstore [("shape", sv "circle")]
      { param := "sel1", empty := true } = some true
    ∧
    -- Range match (in bounds)
    evalKeyedPredicate kstore [("HP", nv 75)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Range miss (at upper bound, half-open)
    evalKeyedPredicate kstore [("HP", nv 100)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 20. OR entries per unit under intersect

**Source-verified fixture:** Unit A has entries for datums 1 and 2;
Unit B has entry for datum 2.  Under intersect: OR entries per unit,
AND across units.  Only datum 2 passes.

Ref: `selectionResolve.js` — `indexed` path for intersect. -/

theorem ex_or_per_unit_and_across :
    let kstore : KeyedRuntimeStore String Unit :=
      [("sel1", .point {
        resolve := .intersect
        views := [
          ("unitA", [
            [("x", rn 1)],  -- entry 1
            [("x", rn 2)]   -- entry 2
          ]),
          ("unitB", [
            [("x", rn 2)]   -- entry for datum 2 only
          ])
        ]
      })]
    -- Datum 2: matches both units → passes intersect
    evalKeyedPredicate kstore [("x", nv 2)]
      { param := "sel1", empty := true } = some true
    ∧
    -- Datum 1: matches unit A only → fails intersect
    evalKeyedPredicate kstore [("x", nv 1)]
      { param := "sel1", empty := true } = some false := by
  exact ⟨rfl, rfl⟩

end Silmaril.Formats.VegaLite.Examples.KeyedTransitions
