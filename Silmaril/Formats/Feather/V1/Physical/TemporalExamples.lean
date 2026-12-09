module

public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Physical.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/temporal.feather` (720 bytes) has three rows and
these columns:

* `at : timestamp[ns, tz=UTC]`, stored as `INT64` with `TimestampMetadata`
  (unit 3, timezone `"UTC"`): `-1`, null, `1700000000123456789`;
* `naive : timestamp[s]`, stored as `INT64` with `TimestampMetadata` (unit 0,
  no timezone): `0`, `86400`, null;
* `day : date32`, stored as `INT32` with `DateMetadata`: `-719162`, null,
  `19000`;
* `clock : time32[ms]`, stored as `INT32` with `TimeMetadata` (unit 1): `0`,
  `86399999`, null;
* `note : large_utf8`: `"x"`, null, `""`.

The metadata is at 168 with length 544. The cells are the stored integers.
Nothing here converts them to instants, dates or times of day. -/

namespace Silmaril.Formats.Feather.V1.Physical.TemporalExamples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/temporal.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 720 ∧ input.wf = true ∧ (input.slice 168 544).wf = true ∧
    (input.slice 168 544).toList = (input.toList.drop 168).take 544 ∧
    input.read 712 4 = 544 ∧ input.read 0 4 = magic ∧ input.read 716 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 168
    metadataLength := 544
    metadataBytes := input.slice 168 544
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

def expected : List PhysicalColumn := [
  ⟨"at", .int64, .temporal (.timestamp 3 "UTC")
    [some (.int64 (-1)), none, some (.int64 1700000000123456789)]⟩,
  ⟨"naive", .int64, .temporal (.timestamp 0 "")
    [some (.int64 0), some (.int64 86400), none]⟩,
  ⟨"day", .int32, .temporal .date [some (.int32 (-719162)), none, some (.int32 19000)]⟩,
  ⟨"clock", .int32, .temporal (.time 1) [some (.int32 0), some (.int32 86399999), none]⟩,
  ⟨"note", .largeUtf8, .variable [some ⟨#[0x78]⟩, none, some ⟨#[]⟩]⟩]

def readAsExpected : Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- The fixture's exact physical columns, in metadata order: the temporal
metadata (unit and timezone as stored) and the raw stored integers. -/
theorem fixture_wire : ∃ table cells, Wire fixtureFraming table cells expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-- The CATEGORY profile reads the same temporal metadata, and then rejects
the first column: it admits no temporal column. -/
theorem category_rejects_temporal :
    (match Category.readFile fixtureFraming with
      | .error (.temporal 0) => true
      | _ => false) = true := by
  decide +kernel

end Silmaril.Formats.Feather.V1.Physical.TemporalExamples
