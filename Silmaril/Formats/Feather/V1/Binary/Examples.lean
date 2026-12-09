module

public import Silmaril.Formats.Feather.V1.Binary.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Binary.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/binary.feather` (192 bytes): one column
`blob : binary` with five rows

* `ff fe`, which is not valid UTF-8;
* the empty value;
* a null;
* `61 00 62`, with an embedded NUL byte;
* `c3 a9`, the UTF-8 encoding of `é`.

The column starts at 8 with the validity bitmap `0x1b` (padded to 8 bytes),
then the offsets `0, 2, 2, 2, 5, 7` (padded to 24 bytes), then 7 data bytes
(padded to 8). The empty value and the null slot share the offset 2 and differ
only in the bitmap. The metadata is at 48 with length 136. -/

namespace Silmaril.Formats.Feather.V1.Binary.Examples

open Silmaril Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/binary.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 192 ∧ input.wf = true ∧ (input.slice 48 136).wf = true ∧
    (input.slice 48 136).toList = (input.toList.drop 48).take 136 ∧
    input.read 184 4 = 136 ∧ input.read 0 4 = magic ∧ input.read 188 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 48
    metadataLength := 136
    metadataBytes := input.slice 48 136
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
  ⟨"blob", .binary, [some ⟨#[0xff, 0xfe]⟩, some ⟨#[]⟩, none, some ⟨#[0x61, 0x00, 0x62]⟩,
    some ⟨#[0xc3, 0xa9]⟩]⟩]

def readAsExpected : Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- The fixture's exact physical column: invalid UTF-8 and an embedded NUL are
kept byte for byte, and the empty value is distinct from the null slot. -/
theorem fixture_wire : ∃ table cells, Wire fixtureFraming table cells expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-- The first cell is not valid UTF-8, so the nullable PLAIN profile could not
read it as `utf8`; this layer keeps it. -/
theorem first_not_utf8 : String.fromUTF8? ⟨#[0xff, 0xfe]⟩ = none := by decide +kernel

end Silmaril.Formats.Feather.V1.Binary.Examples
