module

public import Silmaril.Formats.Feather.V1.Category.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Category.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/category-widths.feather` (520 bytes). It has two
CATEGORY columns:

* `level`: `INT8` indices `[0, 1, null, 0, 2]` over the levels
  `["low", "high", "mid"]`, unordered;
* `wide`: `INT64` indices `[2, null, 1, 0, 2]` over the levels
  `["p", "q", "r"]`, ordered.

The metadata is at 128 with length 384. -/

namespace Silmaril.Formats.Feather.V1.Category.WidthsExamples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/category-widths.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 520 ∧ input.wf = true ∧ (input.slice 128 384).wf = true ∧
    (input.slice 128 384).toList = (input.toList.drop 128).take 384 ∧
    input.read 512 4 = 384 ∧ input.read 0 4 = magic ∧ input.read 516 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 128
    metadataLength := 384
    metadataBytes := input.slice 128 384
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

/-- The physical category metadata of both columns, including `ordered`. -/
def kinds : List Kind :=
  [.category ⟨⟨.utf8, .plain, 24, 3, 0, 32⟩, false⟩,
   .category ⟨⟨.utf8, .plain, 104, 3, 0, 24⟩, true⟩]

def expected : V2.FlatTable where
  fields := [⟨"level", true, .utf8⟩, ⟨"wide", true, .utf8⟩]
  rows := [
    [some (.utf8 "low"), some (.utf8 "r")],
    [some (.utf8 "high"), none],
    [none, some (.utf8 "q")],
    [some (.utf8 "low"), some (.utf8 "p")],
    [some (.utf8 "mid"), some (.utf8 "r")]]

def readAsExpected : Except ProfileError (Table × List Kind × V2.FlatTable) → Bool
  | .ok (table, found, observation) =>
    decide (found = kinds ∧ observation = expected ∧
      table.columns.map (·.values.type) = [.int8, .int64])
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- The fixture is in the CATEGORY relation with `INT8` and `INT64` index
columns, the exact physical kinds (including one ordered column) and the
projected table. -/
theorem fixture_wire : ∃ table columns,
    table.columns.map (·.values.type) = [.int8, .int64] ∧
      Wire fixtureFraming table kinds columns expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i table found observation read
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, types⟩ := h
    obtain ⟨columns, wire⟩ := readFile_sound read
    exact ⟨table, columns, types, wire⟩
  · exact absurd h Bool.false_ne_true

end Silmaril.Formats.Feather.V1.Category.WidthsExamples
