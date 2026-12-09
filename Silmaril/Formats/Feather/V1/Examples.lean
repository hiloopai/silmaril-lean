module

import Silmaril.Formats.Feather.V1.Defs
import Silmaril.Formats.Feather.V1.Metadata.Thms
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
  fixture.slice 0 63 ++ .leaf 1 0x80 ++ fixture.slice 64 (fixture.len - 64)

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

/- Legacy CTable layout in the PyArrow fixture, at absolute file offsets. The
   metadata window starts at 24, so the root offset word there (20) selects the
   CTable at 44. Its soffset 12 selects the vtable at 32. Vtable slot 1
   (`numRows`) is the entry at 38 and holds field offset 12, so the signed
   little-endian row count occupies bytes 56 through 63 and is 2. Slot 3
   (`version`, entry at 42, field offset 8) occupies bytes 52 through 55. -/
example : fixture.read 24 4 = 20 ∧ fixture.read 44 4 = 12 ∧
    fixture.read 32 2 = 12 ∧ fixture.read 38 2 = 12 ∧ fixture.read 56 8 = 2 ∧
    fixture.read 42 2 = 8 ∧ fixture.read 52 4 = metadataVersion := by decide

/- The mutation changes byte 63 alone: the sign bit of `numRows`. The version
   field and every other byte keep their original values. -/
example : negativeCount.len = fixture.len ∧ negativeCount.wf = true := by decide
example : ∀ i < fixture.len, i ≠ 63 → negativeCount.byte i = fixture.byte i := by
  decide
example : fixture.byte 63 = 0 ∧ negativeCount.byte 63 = 0x80 ∧
    negativeCount.read 56 8 = 2 ^ 63 + 2 ∧
    negativeCount.read 52 4 = metadataVersion := by decide

/- Read with the previous unsigned `scalar`, the mutated row count is accepted
   as 2^63 + 2; the signed reader rejects it as malformed, and so does the
   whole metadata parser. -/
example : (match readFBTable negativeCountFraming.metadataBytes 20 with
    | .ok table =>
        (match scalar negativeCountFraming.metadataBytes table 1 8 with
          | .ok value => value == 2 ^ 63 + 2
          | .error _ => false) &&
        (match signedScalar negativeCountFraming.metadataBytes table 1 8 with
          | .error .malformed => true
          | _ => false)
    | .error _ => false) = true := by decide

example : (match readTableMetadata negativeCountFraming with
    | .error .malformed => true
    | _ => false) = true := by decide

/- No table satisfies the declarative metadata relation on the mutated bytes:
   the signed row count is negative. -/
example (table : Table) : ¬ Metadata.MetadataAt negativeCountFraming table := by
  intro rel
  have read := (Metadata.readTableMetadata_ok_iff _ _).mpr rel
  have : (match readTableMetadata negativeCountFraming with
    | .error .malformed => true
    | _ => false) = true := by decide
  rw [read] at this
  contradiction

end Silmaril.Formats.Feather.V1
