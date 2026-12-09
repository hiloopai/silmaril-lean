module

public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Physical.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/mixed.feather` (624 bytes) mixes fixed-width and
variable-width columns. It has four rows and five columns, each with one null:

* `n : int16`: `-32768`, null, `7`, `-1` (bytes 8–23);
* `flag : bool`: `true`, null, `false`, `true` (bytes 24–39);
* `s : large_utf8`: `"é"`, null, `""`, `"a\u0000"`, with 64-bit offsets
  `0, 2, 2, 2, 4` (bytes 40–95);
* `x : double`: the bits of `-0.0`, `2.5`, a null, and `+∞` (bytes 96–135);
* `b : binary`: `ff`, null, the empty value, `00 01`, with 32-bit offsets
  `0, 1, 1, 1, 3` (bytes 136–175).

The metadata is at 176 with length 440. -/

namespace Silmaril.Formats.Feather.V1.Physical.Examples

open Silmaril Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/mixed.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 624 ∧ input.wf = true ∧ (input.slice 176 440).wf = true ∧
    (input.slice 176 440).toList = (input.toList.drop 176).take 440 ∧
    input.read 616 4 = 440 ∧ input.read 0 4 = magic ∧ input.read 620 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 176
    metadataLength := 440
    metadataBytes := input.slice 176 440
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
  ⟨"n", .int16, .fixed [some (.int16 (-32768)), none, some (.int16 7), some (.int16 (-1))]⟩,
  ⟨"flag", .bool, .fixed [some (.bool true), none, some (.bool false), some (.bool true)]⟩,
  ⟨"s", .largeUtf8, .variable [some ⟨#[0xc3, 0xa9]⟩, none, some ⟨#[]⟩, some ⟨#[0x61, 0x00]⟩]⟩,
  ⟨"x", .float64, .fixed [some (.float64 0x8000000000000000), some (.float64 0x4004000000000000),
    none, some (.float64 0x7ff0000000000000)]⟩,
  ⟨"b", .binary, .variable [some ⟨#[0xff]⟩, none, some ⟨#[]⟩, some ⟨#[0x00, 0x01]⟩]⟩]

def readAsExpected : Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- The fixture's exact physical columns, in metadata order, each tagged with
its kind. -/
theorem fixture_wire : ∃ table cells, Wire fixtureFraming table cells expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-- Neither single-kind layer reads this file: the fixed-width checker stops
at the `large_utf8` column 2, and the variable-width checker at the `int16`
column 0. -/
theorem single_kind_rejected :
    (match Fixed.readFile fixtureFraming with
      | .error (.column 2) => true
      | _ => false) = true ∧
    (match Binary.readFile fixtureFraming with
      | .error (.column 0) => true
      | _ => false) = true := by
  decide +kernel

end Silmaril.Formats.Feather.V1.Physical.Examples
