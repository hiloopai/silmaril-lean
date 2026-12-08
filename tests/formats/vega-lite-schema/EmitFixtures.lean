import Silmaril.Formats.VegaLite.Json.Rich
import Silmaril.Formats.Json.Encoding.Defs

/-! # VL v5.21.0 schema regression: emit actual encoder JSON

Calls `encodeFullChannelDef` with one input per supported constructor,
renders each via the library's total `Silmaril.Formats.Json.render`,
and prints labeled NDJSON to stdout for the external schema validator.

Usage: `lake env lean --run tests/formats/vega-lite-schema/EmitFixtures.lean`

Each output line is `{"case":"<id>","channel":"<ch>","expectValid":<bool>,"encoding":<json>}`.
The JS validator wraps each `encoding` in a minimal VL spec and checks
against the pinned vega-lite@5.21.0 schema.
-/

open Silmaril.Formats.Json
open Silmaril.Formats.VegaLite
open Silmaril.Formats.VegaLite.Condition
open Silmaril.Formats.VegaLite.Selection
open Silmaril.Formats.VegaLite.Json
open Silmaril.Formats.VegaLite.Json.Rich

/-- Library-native Ast → JSON string. -/
private def rj (ast : Silmaril.Formats.Json.Ast) : String :=
  Silmaril.Formats.Json.render Silmaril.Formats.Json.Decimal.literal ast

/-- Trivial temporal encoder (Unit → null). -/
private def encT : Unit → Silmaril.Formats.Json.Ast := fun _ => jsonNull

/-- Emit one labeled test case as NDJSON. -/
private def emit (id : String) (ch : String) (valid : Bool)
    (ast : Silmaril.Formats.Json.Ast) : IO Unit :=
  -- Build the NDJSON wrapper by hand to avoid importing Lean.Json
  let vStr := if valid then "true" else "false"
  IO.println s!"\{\"case\":\"{id}\",\"channel\":\"{ch}\",\"expectValid\":{vStr},\"encoding\":{rj ast}}"

def main : IO Unit := do
  -- 1. fieldBase: field + single value condition  [FieldOrDatumDefWithCondition]
  emit "fieldBase_single" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.fieldBase
        { field := some "Origin", type := some .nominal }
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])

  -- 2. fieldBase: field + array of value conditions
  emit "fieldBase_array" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.fieldBase
        { field := some "Origin", type := some .nominal }
        [{ condition := .param "sel1", value := some (.string (stringUnits "red")) },
         { condition := .param "sel2", value := some (.string (stringUnits "blue")) }])

  -- 3. valueWithField: value outer + field condition  [ValueDefWithCondition]
  emit "valueWithField" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valueWithField
        (some (some (Atom.string (stringUnits "grey"))))
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } })

  -- 4. valueWithField: absent outer value (condition-only)
  emit "valueWithField_absent" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valueWithField none
        { condition := .param "sel1"
          encoding := { field := some "Origin", type := some .nominal } })

  -- 5. valueWithDatum: value outer + datum condition (test-based)
  emit "valueWithDatum" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valueWithDatum
        (some (some (Atom.string (stringUnits "grey"))))
        { condition := .test (.leaf (.expr "datum.x > 50"))
          datum := some (.number { negative := false, coefficient := 100, exponent := 0 }) })

  -- 6. valueWithValues: single condition
  emit "valueWithValues_single" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valueWithValues
        (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])

  -- 7. valueWithValues: array conditions
  emit "valueWithValues_array" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valueWithValues
        (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1", value := some (.string (stringUnits "red")) },
         { condition := .param "sel2", value := some (.string (stringUnits "blue")) }])

  -- 8. valueWithValues: absent value (condition-only form)
  emit "valueWithValues_absent" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valueWithValues none
        [{ condition := .param "sel1"
           value := some (.string (stringUnits "red")) }])

  -- 9. valuePlain: string
  emit "valuePlain_string" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valuePlain (some (Atom.string (stringUnits "grey"))))

  -- 10. valuePlain: explicit null
  emit "valuePlain_null" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valuePlain none)

  -- 11. empty:false (non-default param flag)
  emit "param_empty_false" "color" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valueWithValues
        (some (some (Atom.string (stringUnits "grey"))))
        [{ condition := .param "sel1" (empty := false)
           value := some (.string (stringUnits "red")) }])

  -- 12. opacity: numeric value (cross-channel positive)
  emit "opacity_numeric" "opacity" true <|
    encodeFullChannelDef encT
      (FullChannelDef.valuePlain
        (some (Atom.number { negative := false, coefficient := 5, exponent := -1 })))

  -- 13. NEGATIVE: numeric value on color channel
  emit "neg_numeric_color" "color" false <|
    encodeFullChannelDef encT
      (FullChannelDef.valuePlain
        (some (Atom.number { negative := false, coefficient := 42, exponent := 0 })))
