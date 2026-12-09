module

public import Silmaril.Formats.Feather.V1.Fixed.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Fixed.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/fixed-width.feather` (728 bytes). It has seven
three-row columns, one per fixed-width type other than `INT32`, each with one
null and the type's extreme values. The metadata is at 160 with length 560. -/

namespace Silmaril.Formats.Feather.V1.Fixed.Examples

open Silmaril Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/fixed-width.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 728 ∧ input.wf = true ∧ (input.slice 160 560).wf = true ∧
    (input.slice 160 560).toList = (input.toList.drop 160).take 560 ∧
    input.read 720 4 = 560 ∧ input.read 0 4 = magic ∧ input.read 724 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 160
    metadataLength := 560
    metadataBytes := input.slice 160 560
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
  ⟨"i8", .int8, [some (.int8 (-128)), none, some (.int8 127)]⟩,
  ⟨"i16", .int16, [some (.int16 (-32768)), some (.int16 1), none]⟩,
  ⟨"i64", .int64,
    [none, some (.int64 (-9223372036854775808)), some (.int64 9223372036854775807)]⟩,
  ⟨"u8", .uint8, [some (.uint8 0), some (.uint8 255), none]⟩,
  ⟨"u16", .uint16, [some (.uint16 65535), none, some (.uint16 1)]⟩,
  ⟨"u32", .uint32, [some (.uint32 4294967295), some (.uint32 0), none]⟩,
  ⟨"u64", .uint64, [none, some (.uint64 18446744073709551615), some (.uint64 1)]⟩]

def readAsExpected : Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- The fixture's exact physical columns: names, legacy types, nulls and
values, including the minimum and maximum of each signed and unsigned type. -/
theorem fixture_wire : ∃ table cells, Wire fixtureFraming table cells expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

end Silmaril.Formats.Feather.V1.Fixed.Examples
