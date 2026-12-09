module

import Silmaril.Formats.Feather.V1.Int32.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms
public meta import Silmaril.Formats.Feather.V1.Int32.Defs
public import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(version=1)` two-column INT32 fixture
(`tests/formats/feather-v1/two-int32.feather`, 232 bytes, SHA-256 in its
`manifest.json`) under the null-free PLAIN INT32 profile.

Absolute offsets in the fixture: the value buffers of `a` and `b` are at 8 and
16, with 8 bytes each. The metadata is at 24 through 223. In the PrimitiveArray
for `a`, the type byte is at 199 and the 8-byte `offset`, `length` and
`total_bytes` fields are at 200, 208 and 216. For `b` they are at 119, 120,
128 and 136. CTable `num_rows` is at 56. -/

namespace Silmaril.Formats.Feather.V1.Int32.Examples

open Silmaril Silmaril.Formats.Feather.V1 Silmaril.Formats.Feather.V1.Int32
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

def fixture : KBytes :=
  let raw : ByteArray := include_bytes "../../../../../tests/formats/feather-v1/two-int32.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

/-- Replace byte `position` with `value`. -/
def patch (bytes : KBytes) (position value : Nat) : KBytes :=
  bytes.slice 0 position ++ .leaf 1 value ++
    bytes.slice (position + 1) (bytes.len - (position + 1))

/-- The framing facts shared by the fixture and its same-length mutations. -/
abbrev Framed (input : KBytes) : Prop :=
  input.len = 232 ∧ input.wf = true ∧ (input.slice 24 200).wf = true ∧
    (input.slice 24 200).toList = (input.toList.drop 24).take 200 ∧
    input.read 224 4 = 200 ∧ input.read 0 4 = magic ∧ input.read 228 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 24
    metadataLength := 200
    metadataBytes := input.slice 24 200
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

private instance : DecidableEq (Except ProfileError Observation)
  | .ok a, .ok b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

def fixtureFraming : LegacyFraming fixture := frame fixture (by decide)

/-- Exact signed rows of the pinned fixture: `a = [1, 2]`, `b = [3, 4]`. -/
theorem fixture_read :
    readPlainInt32 fixtureFraming = .ok { fields := ["a", "b"], rows := [[1, 3], [2, 4]] } := by
  rfl

theorem fixture_wire : ∃ table columns,
    Wire fixtureFraming table columns { fields := ["a", "b"], rows := [[1, 3], [2, 4]] } :=
  readPlainInt32_sound fixture_read

/-- The legacy metadata AST of the fixture. -/
def fixtureTable : Table where
  description := ""
  numRows := 2
  columns := [
    { name := "a", userMetadata := ""
      values := { type := .int32, encoding := .plain, offset := 8, length := 2,
                  nullCount := 0, totalBytes := 8 } },
    { name := "b", userMetadata := ""
      values := { type := .int32, encoding := .plain, offset := 16, length := 2,
                  nullCount := 0, totalBytes := 8 } }]
  version := 2
  metadata := ""

theorem fixture_metadata_read : readTableMetadata fixtureFraming = .ok fixtureTable := by
  rfl

/-- The fixture's metadata bytes satisfy the declarative `MetadataAt` relation. -/
theorem fixture_metadata : Metadata.MetadataAt fixtureFraming fixtureTable :=
  (Metadata.readTableMetadata_ok_iff _ _).mp fixture_metadata_read

private theorem fixture_column (start : Nat) (column : Column) (values : List Int)
    (type : column.values.type = .int32) (encoding : column.values.encoding = .plain)
    (nullFree : column.values.nullCount = 0) (length : column.values.length = 2)
    (offset : column.values.offset = start) (aligned : start % alignment = 0)
    (totalBytes : column.values.totalBytes = 8)
    (stored : values = columnValues fixture start 2) :
    ColumnWire fixture 2 start column values :=
  ⟨type, encoding, nullFree, length, offset, aligned, totalBytes,
    fun i lo hi => absurd hi (by simp only [paddedLength]; omega), stored⟩

/-- The whole-file relation for the fixture, with each component given
explicitly: the metadata relation, both column buffers and the rows. -/
theorem fixture_wire_explicit :
    Wire fixtureFraming fixtureTable [[1, 2], [3, 4]]
      { fields := ["a", "b"], rows := [[1, 3], [2, 4]] } where
  metadata := fixture_metadata
  headerPadding := by decide
  nonempty := by decide
  layout :=
    .cons (fixture_column 8 _ _ rfl rfl rfl rfl rfl (by decide) rfl (by decide +kernel))
      (.cons (fixture_column 16 _ _ rfl rfl rfl rfl rfl (by decide) rfl (by decide +kernel))
        (.nil _))
  fields := rfl
  rows := by decide +kernel

/- Signed decoding: setting the high byte of `a[0]` (byte 11) to 0x80 turns the
   word 0x80000001 into -2147483647. -/
def negativeValue : KBytes := patch fixture 11 0x80

theorem negativeValue_read :
    readPlainInt32 (frame negativeValue (by decide)) =
      .ok { fields := ["a", "b"], rows := [[-2147483647, 3], [2, 4]] } := by
  decide +kernel

/- Typed rejections. -/

/-- Nonzero header padding (byte 4). -/
theorem headerPadding_rejected :
    readPlainInt32 (frame (patch fixture 4 1) (by decide)) = .error .headerPadding := by
  rfl

/-- Column `a` declared `utf8` (type byte 199 set to 11). The metadata parser
accepts it, and the profile rejects it. -/
theorem utf8_rejected :
    readPlainInt32 (frame (patch fixture 199 11) (by decide)) =
      .error (.unsupportedType 0 .utf8) := by
  rfl

/-- Column `b` moved to offset 24, where the metadata starts, so it is not at
the contiguous cursor 16. -/
theorem offset_rejected :
    readPlainInt32 (frame (patch fixture 120 24) (by decide)) =
      .error (.offsetMismatch 1 24) := by
  rfl

/- `num_rows`, both lengths 4 and both `total_bytes` 16, with `b` at 24: the
   counts and layout agree, but `b`'s buffer would cover the metadata. Column
   `b` is rejected before its own values are read; column `a` has already been
   checked and read. -/
def overrun : KBytes :=
  patch (patch (patch (patch (patch (patch fixture 56 4) 208 4) 128 4) 216 16) 136 16) 120 24

theorem overrun_rejected :
    readPlainInt32 (frame overrun (by decide)) = .error (.outOfBounds 1) := by
  rfl

/-- A corrupt root offset (byte 24) fails in the metadata layer. -/
theorem metadata_rejected :
    readPlainInt32 (frame (patch fixture 24 0xff) (by decide)) =
      .error (.metadata .malformed) := by
  rfl

end Silmaril.Formats.Feather.V1.Int32.Examples
