module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Thms
public import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-!
The first page header of
`data/parquet-required-v2-int32/required-v2-int32-gzip.parquet`, at file
offset 4: a data page V2 with two values, no nulls, two rows, PLAIN encoding,
no level bytes, `is_compressed = false` and an empty `statistics` struct. The
eight payload bytes that follow are the two PLAIN `INT32` values 1 and -1.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire.Examples

open ThriftCompact ThriftCompact.Wire

/-- The 24 serialized header bytes, through the outer STOP octet. -/
def headerBytes : List UInt8 :=
  [0x15, 0x06, 0x15, 0x10, 0x15, 0x10, 0x5c,
    0x15, 0x04, 0x15, 0x00, 0x15, 0x04, 0x15, 0x00, 0x15, 0x00, 0x15, 0x00,
    0x12, 0x1c, 0x00, 0x00,
    0x00]

/-- The header bytes followed by the page payload. -/
def pageBytes : List UInt8 :=
  headerBytes ++ [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff]

def header : Header where
  uncompressedSize := 8
  compressedSize := 8
  crc := none
  kind := .dataV2
    { numValues := 2, numNulls := 0, numRows := 2, encoding := 0, definitionBytes := 0,
      repetitionBytes := 0, isCompressed := false }

/-- The V2 detail struct, including the ignored empty `statistics` field 8. -/
def detailFields : List (Int × Value) :=
  [(1, .int .i32 2), (2, .int .i32 0), (3, .int .i32 2), (4, .int .i32 0),
    (5, .int .i32 0), (6, .int .i32 0), (7, .bool false), (8, .struct [])]

def headerFields : List (Int × Value) :=
  [(1, .int .i32 3), (2, .int .i32 8), (3, .int .i32 8), (8, .struct detailFields)]

theorem headerBytes_wire : FieldsWire .canonical 0 headerBytes headerFields :=
  FieldsWire.i32 0x15 0x06 1 (by decide) <|
  FieldsWire.i32 0x15 0x10 1 (by decide) <|
  FieldsWire.i32 0x15 0x10 1 (by decide) <|
  FieldsWire.struct (rest := [0x00]) 0x5c 5 (by decide)
    (FieldsWire.i32 0x15 0x04 1 (by decide) <|
      FieldsWire.i32 0x15 0x00 1 (by decide) <|
      FieldsWire.i32 0x15 0x04 1 (by decide) <|
      FieldsWire.i32 0x15 0x00 1 (by decide) <|
      FieldsWire.i32 0x15 0x00 1 (by decide) <|
      FieldsWire.i32 0x15 0x00 1 (by decide) <|
      FieldsWire.bool 0x12 1 false (by decide) <|
      FieldsWire.struct (payload := [0x00]) (rest := [0x00]) 0x1c 1 (by decide)
        (.stop 0) (.stop 8))
    (.stop 8)

/-- The actual header bytes are in the declarative relation. -/
theorem header_wire : HeaderV2Wire {} headerBytes header := by
  refine ⟨headerFields, headerBytes_wire, ?_, ?_⟩
  · simp [Fits, Value.Fits, FieldsFit, headerFields, detailFields]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      ⟨detailFields, _, rfl, rfl, ?_⟩⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

/-- Hence the checked reader consumes exactly those 24 bytes of the page. -/
theorem read_page : readHeaderPrefix {} (Bytes.ofList pageBytes) = .ok (header, 24) :=
  readHeaderPrefix_wire header_wire

private def readsAs (window : List UInt8) (expected : Header) (length : Nat) : Bool :=
  match readHeaderPrefix {} (Bytes.ofList window) with
  | .ok (actual, consumed) => actual == expected && consumed == length
  | .error _ => false

/-- An independent kernel evaluation of the reader on the same bytes agrees. -/
example : readsAs pageBytes header 24 = true := by decide +kernel

end Silmaril.Formats.Parquet.Page.HeaderWire.Examples
