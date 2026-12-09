module

public import Silmaril.Formats.Parquet.Page.Header.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Defs

/-!
# Declarative data page V2 header bytes

`HeaderV2Wire limits bytes header` says that `bytes` is exactly one Compact
`PageHeader` whose typed projection is the data page V2 `header`. It is stated
over the Compact struct grammar `ThriftCompact.Wire.FieldsWire`, not over the
header reader or `Page.readChunk`. The field rules follow the checked
projection in `Page.Header.Defs` for type code 3:

* `type` (1), `uncompressed_page_size` (2) and `compressed_page_size` (3) are
  single `i32` fields; both sizes are nonnegative counts.
* `crc` (4) is absent or a single `i32`, kept as its 32-bit pattern.
* Of the detail fields 5 to 8, only `data_page_header_v2` (8) is present.
* In that struct, `num_values` (1), `num_nulls` (2), `num_rows` (3),
  `definition_levels_byte_length` (5) and `repetition_levels_byte_length` (6)
  are nonnegative `i32` counts and `encoding` (4) is an `i32`. `is_compressed`
  (7) is absent, which defaults it to true, or a single inline boolean.
* The counts satisfy `num_nulls ≤ num_values` and `num_rows ≤ num_values`. The
  level bytes fit in both page sizes, and an uncompressed page has equal sizes.

Fields with other IDs, such as `statistics` (8) inside the V2 struct or IDs
beyond 8 in the outer struct, are ignored exactly as the reader skips them. A
field that occurs twice, has another wire type, or would need a different
detail struct is outside the relation, as the reader rejects it. Values
outside the struct grammar and traversals beyond `limits.compact` are outside
the relation too, even where the reader accepts them.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire

open ThriftCompact ThriftCompact.Wire

/-- Field `id` occurs once, as the `i32` value `value`. -/
def IntAt (fields : List (Int × Value)) (id value : Int) : Prop :=
  values fields id = [.int .i32 value]

/-- Field `id` occurs once, as an `i32` holding the nonnegative `count`. -/
def CountAt (fields : List (Int × Value)) (id : Int) (count : Nat) : Prop :=
  IntAt fields id count

/-- The fields of a `DataPageHeaderV2` struct project to `data`, given the
enclosing header's page sizes. -/
structure DataV2Fields (fields : List (Int × Value)) (compressed uncompressed : Nat)
    (data : DataV2) : Prop where
  valueCount : CountAt fields 1 data.numValues
  nullCount : CountAt fields 2 data.numNulls
  rowCount : CountAt fields 3 data.numRows
  counts : data.numNulls ≤ data.numValues ∧ data.numRows ≤ data.numValues
  encodingField : IntAt fields 4 data.encoding
  definitionField : CountAt fields 5 data.definitionBytes
  repetitionField : CountAt fields 6 data.repetitionBytes
  compressedFlag : (values fields 7 = [] ∧ data.isCompressed = true) ∨
    values fields 7 = [.bool data.isCompressed]
  lengths : data.definitionBytes + data.repetitionBytes ≤ compressed ∧
    data.definitionBytes + data.repetitionBytes ≤ uncompressed ∧
    (data.isCompressed = false → compressed = uncompressed)

/-- The fields of a `PageHeader` struct project to the data page V2 `header`. -/
structure HeaderV2Fields (fields : List (Int × Value)) (header : Header) : Prop where
  code : IntAt fields 1 3
  uncompressed : CountAt fields 2 header.uncompressedSize
  compressed : CountAt fields 3 header.compressedSize
  crcField : (values fields 4 = [] ∧ header.crc = none) ∨
    ∃ crc, values fields 4 = [.int .i32 crc] ∧ header.crc = some (UInt32.ofInt crc)
  otherDetails : values fields 5 = [] ∧ values fields 6 = [] ∧ values fields 7 = []
  detail : ∃ inner data, values fields 8 = [.struct inner] ∧ header.kind = .dataV2 data ∧
    DataV2Fields inner header.compressedSize header.uncompressedSize data

/-- `bytes` is exactly one Compact data page V2 header, through its STOP octet,
that projects to `header` within the reader limits. -/
def HeaderV2Wire (limits : HeaderLimits) (bytes : List UInt8) (header : Header) : Prop :=
  ∃ fields, FieldsWire limits.varintMode 0 bytes fields ∧ Fits limits.compact fields ∧
    HeaderV2Fields fields header

end Silmaril.Formats.Parquet.Page.HeaderWire
