module

public import Silmaril.Formats.Feather.V1.Fixed.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Fixed.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/bool-float.feather` (400 bytes), five rows:

* `flag : bool`: `true, false, null, true, true`. Validity bitmap `0x1b`, then
  values bitmap `0x19`;
* `f32 : float`: the bit patterns `0x80000000` (−0.0), `0x3fc00000` (1.5),
  `0x7fc00001` (a quiet NaN with payload 1), `0x7f800000` (+∞), and a null;
* `f64 : double`: `0x8000000000000000` (−0.0), a null, `0xfff8000000000123`
  (a negative quiet NaN with payload `0x123`), `0xfff0000000000000` (−∞), and
  `0` (+0.0).

The metadata is at 104 with length 288. -/

namespace Silmaril.Formats.Feather.V1.Fixed.BoolFloatExamples

open Silmaril Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/bool-float.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 400 ∧ input.wf = true ∧ (input.slice 104 288).wf = true ∧
    (input.slice 104 288).toList = (input.toList.drop 104).take 288 ∧
    input.read 392 4 = 288 ∧ input.read 0 4 = magic ∧ input.read 396 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 104
    metadataLength := 288
    metadataBytes := input.slice 104 288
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
  ⟨"flag", .bool, [some (.bool true), some (.bool false), none, some (.bool true),
    some (.bool true)]⟩,
  ⟨"f32", .float32, [some (.float32 0x80000000), some (.float32 0x3fc00000),
    some (.float32 0x7fc00001), some (.float32 0x7f800000), none]⟩,
  ⟨"f64", .float64, [some (.float64 0x8000000000000000), none,
    some (.float64 0xfff8000000000123), some (.float64 0xfff0000000000000),
    some (.float64 0)]⟩]

def readAsExpected : Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- The fixture's exact physical columns: Boolean values separate from the
validity bitmap, and float bit patterns including −0.0, a NaN payload and the
infinities. -/
theorem fixture_wire : ∃ table cells, Wire fixtureFraming table cells expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

end Silmaril.Formats.Feather.V1.Fixed.BoolFloatExamples
