module

public import Silmaril.Formats.Feather.V1.Category.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Category.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/category-utf8.feather` (296 bytes). It holds one
dictionary-encoded column `level` with the values
`["low", "high", null, "low", "mid"]`, written by PyArrow as int32 indices
`[0, 1, null, 0, 2]` with levels `["low", "high", "mid"]`, unordered.

Layout: the indices occupy bytes 8–39, an 8-byte bitmap `0x1b` and 24 bytes of
values. The levels occupy bytes 40–71: 16 bytes of offsets `0, 3, 7, 10` and
16 bytes of data `"lowhighmid"`. The metadata is at 72 with length 216. The
`Column` table has union tag 1 (`CategoryMetadata`). -/

namespace Silmaril.Formats.Feather.V1.Category.Examples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/category-utf8.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 296 ∧ input.wf = true ∧ (input.slice 72 216).wf = true ∧
    (input.slice 72 216).toList = (input.toList.drop 72).take 216 ∧
    input.read 288 4 = 216 ∧ input.read 0 4 = magic ∧ input.read 292 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 72
    metadataLength := 216
    metadataBytes := input.slice 72 216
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

/-- The physical category metadata: `utf8` levels at offset 40, three of them,
32 bytes, unordered. -/
def kinds : List Kind :=
  [.category ⟨⟨.utf8, .plain, 40, 3, 0, 32⟩, false⟩]

def expected : V2.FlatTable where
  fields := [⟨"level", true, .utf8⟩]
  rows := [[some (.utf8 "low")], [some (.utf8 "high")], [none], [some (.utf8 "low")],
    [some (.utf8 "mid")]]

def readAsExpected : Except ProfileError (Table × List Kind × V2.FlatTable) → Bool
  | .ok (_, found, observation) => decide (found = kinds ∧ observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- The fixture is in the CATEGORY relation with the exact physical kinds
(levels array and `ordered = false`) and the projected table. -/
theorem fixture_wire : ∃ table columns, Wire fixtureFraming table kinds columns expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i table found observation read
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨table, readFile_sound read⟩
  · exact absurd h Bool.false_ne_true

/-- The union tag byte of the `Column` table (file offset 143) set to 2,
`TimestampMetadata`. -/
def timestampTagged : KBytes :=
  fixture.slice 0 143 ++ .leaf 1 2 ++ fixture.slice 144 (fixture.len - 144)

def rejectsWith (error : Error) :
    Except ProfileError (Table × List Kind × V2.FlatTable) → Bool
  | .error (.metadata found) => decide (found = error)
  | _ => false

/-- With tag 2 the union value is read as `TimestampMetadata`. The stored
table is a `CategoryMetadata`, whose slot 0 holds the `levels` offset rather
than a `TimeUnit` byte up to 3, so the metadata reader rejects it. -/
theorem timestampTag_rejected :
    rejectsWith .malformed (readFile (frame timestampTagged (by decide))) = true := by
  decide +kernel

/-- Tag 5 is outside the `TypeMetadata` union. This is a theorem about the
checker; `UnionWire` itself has no case for that tag. -/
theorem unknownTag_rejected :
    rejectsWith (.unsupportedUnion 5)
      (readFile (frame (fixture.slice 0 143 ++ .leaf 1 5 ++
        fixture.slice 144 (fixture.len - 144)) (by decide))) = true := by
  decide +kernel

end Silmaril.Formats.Feather.V1.Category.Examples
