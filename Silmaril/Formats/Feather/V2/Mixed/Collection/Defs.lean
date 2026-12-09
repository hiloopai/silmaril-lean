module

public import Silmaril.Formats.Feather.V2.Mixed.Defs
public import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Body.Defs

/-! # Feather V2: mixed files over a record-codec collection

`Mixed.WholeWire` fixes the record codecs to a closed list (`BodyCodec`), and
`Mixed.RelWith allowed` filters that list. Here the compressed record
witnesses come from a caller-supplied collection instead. `Mixed.Defs` is
unchanged.

A `RecordCodec` names an IPC `CompressionType` id and gives the whole
record-block witness for records under that id. There are two ways to build
one:

* `RecordCodec.ofEntry entry` composes a BUFFER `CodecEntry` with the
  codec-independent record and body obligations. `EntryRecordWire` is
  `Lz4.RecordWire` with the metadata read by `readMetadataWith entry.codec`
  and the body related by `EntryBodyWire entry`. The descriptors, length
  words, budgets and typed columns are those of the LZ4 point.
* `zstdRecord` is the ZSTD point's own `Zstd.RecordWire`, kept whole. That
  witness carries the ZSTD point's own budgets (`BodyCompression.BatchWire`),
  which are not the generic body budgets of `EntryBodyWire`. It is not
  rebuilt from `zstdEntry`.

`WholeWireWith collection` keeps the outer witnesses of `Mixed.WholeWire`.
Each indexed block, in order, has a codec slot `Option Nat`:

* `none` is an uncompressed record: `V2.RecordWire`, always available;
* `some id` needs a record codec for `id` in the collection, the first one
  found, and its witness. An id with no record codec has no witness.

`RelCollection plain collection` admits a file when some codec assignment
has a witness, and uncompressed records only when `plain` holds.

A record codec is `Named` when each of its witnesses is a record whose own
`compression` slot names its id. Over named record codecs, a block's slot is
the one its record names, so a record naming an id with no record codec has
no witness at all (`Collection.Thms`).

`standardRecordCodecs` is LZ4_FRAME through `ofEntry lz4Entry`, then
`zstdRecord`. `Collection.Thms` proves `Mixed.WholeWire`, `Mixed.Rel` and
`Mixed.RelWith allowed` equal to the collection relations over it, and its
restriction to the allowed compressed codecs. No checked reader is
parameterized here, and no type coverage is added: the typed columns are
still the flat signed `Int32` and `Utf8` of the existing points. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Mixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.BodyCompression (CodecEntry EntryBodyWire EntryExpanded BodyLimits
  lz4Entry readMetadataWith)

/-- One indexed record block whose body is under the BUFFER codec `entry`.
The fields are those of `Lz4.RecordWire`, with `readMetadataWith entry.codec`
for the metadata and `EntryBodyWire entry` for the body. -/
structure EntryRecordWire (entry : CodecEntry) (body : BodyLimits)
    (observation : ObservationLimits) (input : KBytes) (fields : List Field)
    (block : FileBlock) (rows : List Row) where
  metadataSize : Nat
  metadata : BodyCompression.Metadata
  bodyBytes : KBytes
  buffers : List EntryExpanded
  columns : List Column
  envelope : readEnvelope observation.ipc input block.offset = .ok (.metadata metadataSize)
  metadataLength : 8 + metadataSize = block.metadataLength
  metadataRead : readMetadataWith entry.codec observation.ipc fields
    (input.slice (block.offset + 8) metadataSize) = .ok metadata
  bodyLength : metadata.bodyLength = block.bodyLength
  bodyExact : bodyBytes.toList =
    (input.toList.drop (block.offset + block.metadataLength)).take block.bodyLength
  bodySize : bodyBytes.len = block.bodyLength
  layout : metadata.batch.Fits fields bodyBytes.len
  budget : Body.checkBudget observation fields.length metadata.batch.rowCount = .ok ()
  codec : EntryBodyWire entry body metadata.bodyLength bodyBytes metadata.batch.buffers buffers
  columnsWire : BodyCompression.ColumnsWireUsing BodyCompression.Lz4Frame.Expanded.bytes fields
    metadata.batch.nodes buffers columns
  rowsExact : rows = Body.rowsOfColumns metadata.batch.rowCount columns

/-- A record codec: an IPC codec id and the witness of one record block
(input, schema size, fields, block, rows) under it. -/
structure RecordCodec where
  name : String
  codec : Nat
  Wire : KBytes → Nat → List Field → FileBlock → List Row → Prop

/-- Every witness of `record` is a record whose own `compression` slot names
`record.codec`. -/
def RecordCodec.Named (ipc : Arrow.Limits) (record : RecordCodec) : Prop :=
  ∀ input schemaSize fields block rows, record.Wire input schemaSize fields block rows →
    ∃ metadataSize, readEnvelope ipc input block.offset = .ok (.metadata metadataSize) ∧
      BodyCompression.readBodyCodec ipc (input.slice (block.offset + 8) metadataSize) =
        .ok (some record.codec)

/-- A record codec built from a BUFFER codec entry. -/
def RecordCodec.ofEntry (entry : CodecEntry) (body : BodyLimits)
    (observation : ObservationLimits) : RecordCodec where
  name := entry.name
  codec := entry.codec
  Wire input _ fields block rows := Nonempty (EntryRecordWire entry body observation input fields
    block rows)

/-- The ZSTD point's own record witness, with its own budgets. -/
def zstdRecord (limits : Zstd.Limits) : RecordCodec where
  name := "ZSTD"
  codec := 1
  Wire input schemaSize fields block rows :=
    Nonempty (Zstd.RecordWire limits input schemaSize fields block rows)

/-- The record codec of `codec`, the first in the collection. -/
def lookupRecord (collection : List RecordCodec) (codec : Nat) : Option RecordCodec :=
  collection.find? (·.codec == codec)

/-- One block under the codec slot `slot`. -/
inductive BlockWireWith (collection : List RecordCodec) (observation : ObservationLimits)
    (input : KBytes) (schemaSize : Nat) (fields : List Field) (block : FileBlock)
    (rows : List Row) : Option Nat → Prop where
  | plain : Nonempty (V2.RecordWire observation input fields block rows) →
      BlockWireWith collection observation input schemaSize fields block rows none
  | coded {codec : Nat} {record : RecordCodec} :
      lookupRecord collection codec = some record →
      record.Wire input schemaSize fields block rows →
      BlockWireWith collection observation input schemaSize fields block rows (some codec)

inductive RecordsWireWith (collection : List RecordCodec) (observation : ObservationLimits)
    (input : KBytes) (schemaSize : Nat) (fields : List Field) :
    List FileBlock → List (List Row) → List (Option Nat) → Prop where
  | nil : RecordsWireWith collection observation input schemaSize fields [] [] []
  | cons {block : FileBlock} {blocks : List FileBlock} {rows : List Row}
      {observations : List (List Row)} {slot : Option Nat} {slots : List (Option Nat)} :
      BlockWireWith collection observation input schemaSize fields block rows slot →
      RecordsWireWith collection observation input schemaSize fields blocks observations slots →
      RecordsWireWith collection observation input schemaSize fields (block :: blocks)
        (rows :: observations) (slot :: slots)

/-- The outer witnesses of `Mixed.WholeWire`, with records over `collection`. -/
structure WholeWireWith (collection : List RecordCodec) (observation : ObservationLimits)
    (input : KBytes) (table : AbstractTable) (slots : List (Option Nat)) where
  span : FooterSpan input
  footer : FileFooter
  schema : SchemaWire observation.ipc input
  footerRead : readFileFooter observation.ipc (input.slice span.start span.length) =
    .ok footer
  footerSpan : readFooterSpan observation.ipc input = .ok span
  schemaMatches : footer.fields = schema.fields
  footerBlocks : BlocksFit span.start (16 + schema.size) footer.blocks
  eos : readEnvelope observation.ipc input (span.start - 8) = .ok Envelope.eos
  records : RecordsWireWith collection observation input schema.size footer.fields
    footer.blocks table.batches slots
  fieldsExact : table.fields = footer.fields

/-- Files with some codec assignment over `collection`; uncompressed records
only when `plain` holds. -/
def RelCollection (plain : Bool) (collection : List RecordCodec)
    (observation : ObservationLimits) (input : KBytes) (table : AbstractTable) : Prop :=
  ∃ slots, Nonempty (WholeWireWith collection observation input table slots) ∧
    (none ∈ slots → plain = true)

/-! ## The default collection -/

/-- The codec slot of an existing codec tag. -/
def _root_.Silmaril.Formats.Feather.V2.BodyCodec.slot : BodyCodec → Option Nat
  | .uncompressed => none
  | .lz4Frame => some 0
  | .zstd => some 1

def lz4Record (limits : Limits) : RecordCodec :=
  .ofEntry (lz4Entry limits.lz4Body) limits.lz4Body limits.observation

/-- LZ4_FRAME through the generic entry, then the ZSTD point's own record. -/
def standardRecordCodecs (limits : Limits) : List RecordCodec :=
  [lz4Record limits, zstdRecord limits.zstdBatch]

/-- The default collection restricted to the compressed codecs `allowed`
admits. -/
def allowedRecordCodecs (allowed : BodyCodec → Bool) (limits : Limits) : List RecordCodec :=
  (if allowed .lz4Frame then [lz4Record limits] else []) ++
    (if allowed .zstd then [zstdRecord limits.zstdBatch] else [])

end Silmaril.Formats.Feather.V2.Mixed
