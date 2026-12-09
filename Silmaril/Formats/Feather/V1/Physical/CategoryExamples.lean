module

public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Physical.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/mixed-category.feather` (544 bytes) puts a CATEGORY
column between a fixed-width and a variable-width column. It has four rows:

* `x : int64`: `3`, `-4`, null, `2^63 - 1` (bytes 8–47);
* `level : dictionary<values=utf8, indices=int8>`: indices `1`, null, `0`,
  `1` (bytes 48–63), then its separate levels buffer, `"lo"` and `"hi"` with
  offsets `0, 2, 4` (bytes 64–87);
* `blob : large_binary`: `00`, null, `fe ff`, the empty value (bytes 88–143).

The metadata is at 144 with length 392. -/

namespace Silmaril.Formats.Feather.V1.Physical.CategoryExamples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/mixed-category.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 544 ∧ input.wf = true ∧ (input.slice 144 392).wf = true ∧
    (input.slice 144 392).toList = (input.toList.drop 144).take 392 ∧
    input.read 536 4 = 392 ∧ input.read 0 4 = magic ∧ input.read 540 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 144
    metadataLength := 392
    metadataBytes := input.slice 144 392
    minimumSize := by omega
    inputWf := wf
    metadataPositive := by decide
    metadataStartBound := by decide
    metadataBounds := by omega
    metadataDisjoint := by omega
    metadataWf := metadataWf
    metadataExact := exact
    metadataLengthWord := by rw [len]; exact word
    header := header
    footer := by rw [len]; exact footer }

def fixtureFraming : LegacyFraming fixture := frame fixture (by decide)

/-- The `levels` PrimitiveArray of `level`: two `utf8` values at 64, no
nulls, 24 bytes. -/
def levels : Category.Levels :=
  ⟨⟨.utf8, .plain, 64, 2, 0, 24⟩, false⟩

def expected : List PhysicalColumn := [
  ⟨"x", .int64, .fixed [some (.int64 3), some (.int64 (-4)), none,
    some (.int64 9223372036854775807)]⟩,
  ⟨"level", .int8, .category levels [some (.int8 1), none, some (.int8 0), some (.int8 1)]
    [some ⟨#[0x6c, 0x6f]⟩, some ⟨#[0x68, 0x69]⟩]⟩,
  ⟨"blob", .largeBinary, .variable [some ⟨#[0x00]⟩, none, some ⟨#[0xfe, 0xff]⟩, some ⟨#[]⟩]⟩]

def readAsExpected : Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- The fixture's exact physical columns, in metadata order. The CATEGORY
column keeps its `int8` indices, its levels and its `CategoryMetadata`. -/
theorem fixture_wire : ∃ table cells, Wire fixtureFraming table cells expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-- The CATEGORY profile does not read the file (it has no `int64` or
`large_binary` cells), and the fixed-width and variable-width layers stop at
their first column of another kind. -/
theorem other_profiles_rejected :
    (match Category.readFile fixtureFraming with
      | .error _ => true
      | .ok _ => false) = true ∧
    (match Fixed.readFile fixtureFraming with
      | .error _ => true
      | .ok _ => false) = true ∧
    (match Binary.readFile fixtureFraming with
      | .error _ => true
      | .ok _ => false) = true := by
  decide +kernel

end Silmaril.Formats.Feather.V1.Physical.CategoryExamples
