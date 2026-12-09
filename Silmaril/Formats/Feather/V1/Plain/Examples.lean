module

public import Silmaril.Formats.Feather.V1.Plain.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Proofs.Formats.Feather.V1.Plain

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/nullable-int32-utf8.feather` (304 bytes, hash in
`manifest.json`) under the nullable PLAIN Int32/Utf8 profile. It holds the same
table as the V2 fixtures: `n` with one null, and `text` with one null, an empty
string and a two-byte UTF-8 character.

Layout: `n` occupies bytes 8–31, an 8-byte bitmap `0x0d` followed by 16 value
bytes. `text` occupies bytes 32–71: an 8-byte bitmap `0x0b`, 24 bytes of
offsets `0, 3, 3, 3, 5`, and 8 bytes of data `"oneé"`. The metadata is at 72
with length 224. -/

namespace Silmaril.Formats.Feather.V1.Plain.Examples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/nullable-int32-utf8.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 304 ∧ input.wf = true ∧ (input.slice 72 224).wf = true ∧
    (input.slice 72 224).toList = (input.toList.drop 72).take 224 ∧
    input.read 296 4 = 224 ∧ input.read 0 4 = magic ∧ input.read 300 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 72
    metadataLength := 224
    metadataBytes := input.slice 72 224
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

def expected : V2.FlatTable where
  fields := [⟨"n", true, .int32⟩, ⟨"text", true, .utf8⟩]
  rows := [
    [some (.int32 1), some (.utf8 "one")],
    [none, some (.utf8 "")],
    [some (.int32 (-7)), none],
    [some (.int32 2147483647), some (.utf8 "é")]]

def readAsExpected : Except ProfileError V2.FlatTable → Bool
  | .ok table => decide (table = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readPlain fixtureFraming) = true := by
  decide +kernel

/-- The fixture is in the nullable PLAIN profile with the expected ordered
table: fields, nulls, signed values and UTF-8 strings. -/
theorem fixture_wire : ∃ table columns, Wire fixtureFraming table columns expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact Proofs.Formats.Feather.V1.Plain.readPlain_sound read
  · exact absurd h Bool.false_ne_true

end Silmaril.Formats.Feather.V1.Plain.Examples
