module

public import Silmaril.Formats.Feather.V1.Binary.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Binary.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixtures with 64-bit
offsets, each 216 bytes with one column, five rows, and the metadata at 72
with length 136. The column starts at 8 with an 8-byte validity bitmap, then
six 8-byte little-endian offsets (bytes 16–63), then 8 data bytes (64–71).

* `tests/formats/feather-v1/large-utf8.feather`: `text : large_utf8` holding
  `""`, a null, `"a\u0000b"`, `"é"` and `"xyz"`. Bitmap `0x1d`, offsets
  `0, 0, 0, 3, 5, 8`.
* `tests/formats/feather-v1/large-binary.feather`: `blob : large_binary`
  holding `ff fe` (not UTF-8), the empty value, a null, `61 00 62` and
  `c3 a9`. Bitmap `0x1b`, offsets `0, 2, 2, 2, 5, 7`.

Mutations of these bytes show that offsets are read as signed 64-bit words and
never truncated to 32 bits, without allocating anything near 4 GiB. -/

namespace Silmaril.Formats.Feather.V1.Binary.LargeExamples

open Silmaril Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def largeUtf8 : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/large-utf8.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

def largeBinary : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/large-binary.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

/-- Replace byte `position` with `value`. -/
def patch (bytes : KBytes) (position value : Nat) : KBytes :=
  bytes.slice 0 position ++ .leaf 1 value ++
    bytes.slice (position + 1) (bytes.len - (position + 1))

/-- The framing facts shared by both fixtures and their same-length
mutations. -/
abbrev Framed (input : KBytes) : Prop :=
  input.len = 216 ∧ input.wf = true ∧ (input.slice 72 136).wf = true ∧
    (input.slice 72 136).toList = (input.toList.drop 72).take 136 ∧
    input.read 208 4 = 136 ∧ input.read 0 4 = magic ∧ input.read 212 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 72
    metadataLength := 136
    metadataBytes := input.slice 72 136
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

def readsAs (expected : List PhysicalColumn) :
    Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

def rejectsWith (error : ProfileError) : Except ProfileError (List PhysicalColumn) → Bool
  | .error found => decide (found = error)
  | .ok _ => false

/-! ## `LARGE_UTF8` -/

def largeUtf8Framing : LegacyFraming largeUtf8 := frame largeUtf8 (by decide)

def largeUtf8Expected : List PhysicalColumn := [
  ⟨"text", .largeUtf8, [some ⟨#[]⟩, none, some ⟨#[0x61, 0x00, 0x62]⟩, some ⟨#[0xc3, 0xa9]⟩,
    some ⟨#[0x78, 0x79, 0x7a]⟩]⟩]

theorem largeUtf8_read : readsAs largeUtf8Expected (readFile largeUtf8Framing) = true := by
  decide +kernel

/-- The `LARGE_UTF8` fixture's exact physical column. -/
theorem largeUtf8_wire :
    ∃ table cells, Wire largeUtf8Framing table cells largeUtf8Expected := by
  have h := largeUtf8_read
  unfold readsAs at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-- Its cells decode as the written strings, including the empty string and
an embedded NUL. -/
theorem largeUtf8_text :
    (largeUtf8Expected.flatMap (·.cells)).map (·.bind String.fromUTF8?) =
      [some "", none, some "a\u0000b", some "é", some "xyz"] := by
  decide +kernel

/-- Byte 67, the first byte of `é`, set to `0xff`: the offsets still hold, and
the checker rejects the column's text. -/
theorem invalidText_rejected :
    rejectsWith (.text 0) (readFile (frame (patch largeUtf8 67 0xff) (by decide))) = true := by
  decide +kernel

/-! ## `LARGE_BINARY` -/

def largeBinaryFraming : LegacyFraming largeBinary := frame largeBinary (by decide)

def largeBinaryExpected : List PhysicalColumn := [
  ⟨"blob", .largeBinary, [some ⟨#[0xff, 0xfe]⟩, some ⟨#[]⟩, none, some ⟨#[0x61, 0x00, 0x62]⟩,
    some ⟨#[0xc3, 0xa9]⟩]⟩]

theorem largeBinary_read : readsAs largeBinaryExpected (readFile largeBinaryFraming) = true := by
  decide +kernel

/-- The `LARGE_BINARY` fixture's exact physical column: invalid UTF-8 and an
embedded NUL are kept, and the empty value is distinct from the null slot. -/
theorem largeBinary_wire :
    ∃ table cells, Wire largeBinaryFraming table cells largeBinaryExpected := by
  have h := largeBinary_read
  unfold readsAs at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-! ## Negative and overflowing offsets -/

/-- Byte 31 set to `0x80`: offset 1 becomes `2 + 2^63`, a negative `int64_t`. -/
def negative : KBytes := patch largeBinary 31 0x80

def negativeFraming : LegacyFraming negative := frame negative (by decide)

theorem negative_rejected :
    rejectsWith (.signedOffset 0) (readFile negativeFraming) = true := by
  decide +kernel

/-- No witness of the relation exists on the negative offset. -/
theorem negative_excluded (table : Table) (cells : List (List (Option ByteArray)))
    (observation : List PhysicalColumn) : ¬ Wire negativeFraming table cells observation := by
  intro wire
  have facts : (match readTableMetadata negativeFraming with
      | .ok table => match table.columns with
        | column :: _ => decide (1 ≤ column.values.length) &&
            !decide (offsetAt negative column.values Int32.dataStart 1 <
              2 ^ (8 * offsetWidth column.values.type - 1))
        | [] => false
      | .error _ => false) = true := by
    decide +kernel
  rw [(Metadata.readTableMetadata_ok_iff _ _).mpr wire.metadata] at facts
  dsimp only at facts
  split at facts
  · rename_i column columns first
    obtain ⟨_, _, columnWire⟩ := first_column wire first
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at facts
    exact facts.2 (columnWire.offsets.signed 1 facts.1)
  · exact absurd facts Bool.false_ne_true

/-- Byte 60 set to `0x01`: the last offset becomes `7 + 2^32`. Its low 32 bits
are still 7, the value the fixture declares. -/
def wideLast : KBytes := patch largeBinary 60 0x01

def wideLastFraming : LegacyFraming wideLast := frame wideLast (by decide)

theorem wideLast_words : wideLast.read 56 8 = 2 ^ 32 + 7 ∧ wideLast.read 56 4 = 7 := by
  decide +kernel

/-- Read at 64 bits, the data would need `paddedLength (7 + 2^32)` bytes, not
the declared 8, so the column's `total_bytes` check fails. -/
theorem wideLast_rejected : rejectsWith (.column 0) (readFile wideLastFraming) = true := by
  decide +kernel

theorem wideLast_excluded (table : Table) (cells : List (List (Option ByteArray)))
    (observation : List PhysicalColumn) : ¬ Wire wideLastFraming table cells observation := by
  intro wire
  have facts : (match readTableMetadata wideLastFraming with
      | .ok table => match table.columns with
        | column :: _ =>
            !decide (column.values.totalBytes = Plain.totalBytesOf wideLast column.values
              Int32.dataStart)
        | [] => false
      | .error _ => false) = true := by
    decide +kernel
  rw [(Metadata.readTableMetadata_ok_iff _ _).mpr wire.metadata] at facts
  dsimp only at facts
  split at facts
  · rename_i column columns first
    obtain ⟨_, _, columnWire⟩ := first_column wire first
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at facts
    exact facts columnWire.totalBytes
  · exact absurd facts Bool.false_ne_true

/-- Byte 36 set to `0x01`: offset 2 becomes `2 + 2^32`, above offset 3 (2).
Truncated to 32 bits the offsets would be `0, 2, 2, 2, 5, 7` again; at 64 bits
they decrease, and the checker rejects them. -/
theorem wideMiddle_rejected :
    rejectsWith (.offsets 0) (readFile (frame (patch largeBinary 36 0x01) (by decide))) = true := by
  decide +kernel

end Silmaril.Formats.Feather.V1.Binary.LargeExamples
