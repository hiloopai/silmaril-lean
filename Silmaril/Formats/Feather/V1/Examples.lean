module

import Silmaril.Formats.Feather.V1.Defs
public meta import Silmaril.Formats.Feather.V1.Defs
import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes

@[expose] public section

namespace Silmaril.Formats.Feather.V1

open Silmaril
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

private def fixture : KBytes :=
  let raw : ByteArray := include_bytes "../../../../tests/formats/feather-v1/two-int32.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

private def fixtureFraming : LegacyFraming fixture := {
  metadataStart := 24
  metadataLength := 200
  metadataBytes := fixture.slice 24 200
  minimumSize := by decide
  inputWf := by rfl
  metadataPositive := by decide
  metadataStartBound := by decide
  metadataBounds := by decide
  metadataDisjoint := by decide
  metadataWf := by rfl
  metadataExact := by decide
  metadataLengthWord := by decide
  header := by decide
  footer := by decide }

/- A 17-byte structural control with one metadata byte. The metadata is not
   interpreted as a CTable in this framing-only slice. -/
private def tiny : KBytes :=
  .leaf 17 0x3141454600000001aa0000000031414546

private def tinyFraming : LegacyFraming tiny := {
  metadataStart := 8
  metadataLength := 1
  metadataBytes := .leaf 1 0xaa
  minimumSize := by decide
  inputWf := by rfl
  metadataPositive := by decide
  metadataStartBound := by decide
  metadataBounds := by decide
  metadataDisjoint := by decide
  metadataWf := by rfl
  metadataExact := by decide
  metadataLengthWord := by decide
  header := by rfl
  footer := by rfl }

example : Nonempty (LegacyFraming tiny) := by
  exact ⟨tinyFraming⟩

#guard match readTableMetadata tinyFraming with
  | .error .malformed => true
  | _ => false

#guard match readTableMetadata fixtureFraming with
  | .ok table => decide (table.version = 2 ∧ table.numRows = 2 ∧
      table.columns.map Column.name = ["a", "b"] ∧
      table.columns.map (·.values.type) = [.int32, .int32])
  | .error _ => false

private def corrupt : KBytes :=
  fixture.slice 0 24 ++ .leaf 1 0xff ++ fixture.slice 25 (fixture.len - 25)

private def corruptFraming : LegacyFraming corrupt := {
  metadataStart := 24
  metadataLength := 200
  metadataBytes := corrupt.slice 24 200
  minimumSize := by decide
  inputWf := by rfl
  metadataPositive := by decide
  metadataStartBound := by decide
  metadataBounds := by decide
  metadataDisjoint := by decide
  metadataWf := by rfl
  metadataExact := by decide
  metadataLengthWord := by decide
  header := by decide
  footer := by decide }

#guard match readTableMetadata corruptFraming with
  | .error .malformed => true
  | _ => false

private def negativeCount : KBytes :=
  fixture.slice 0 52 ++ .leaf 8 0xffffffffffffffff ++ fixture.slice 60 (fixture.len - 60)

private def negativeCountFraming : LegacyFraming negativeCount := {
  metadataStart := 24
  metadataLength := 200
  metadataBytes := negativeCount.slice 24 200
  minimumSize := by decide
  inputWf := by rfl
  metadataPositive := by decide
  metadataStartBound := by decide
  metadataBounds := by decide
  metadataDisjoint := by decide
  metadataWf := by rfl
  metadataExact := by decide
  metadataLengthWord := by decide
  header := by decide
  footer := by decide }

#guard match readTableMetadata negativeCountFraming with
  | .error .malformed => true
  | _ => false

end Silmaril.Formats.Feather.V1
