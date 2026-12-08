module

public import Silmaril.Formats.Feather.V2.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs

/-! # Feather V2: one BUFFER/LZ4_FRAME whole-file point

A separate point of the Feather V2 relation lattice for flat, nullable,
signed `Int32` and `Utf8` columns whose record bodies use Arrow IPC
`BodyCompression { codec = LZ4_FRAME, method = BUFFER }`. It shares the
abstract carrier `V2.AbstractTable` (ordered fields, batches, rows and nulls)
with the uncompressed point `V2.WholeWire`. It does not change that point:
`V2.codecAllowed` still admits only uncompressed bodies there.

`WholeWire` keeps:

* the footer span, the parsed footer, the embedded Schema message (through the
  ordinary `V2.SchemaWire`, which requires an empty schema feature vector),
  the contiguous footer blocks and the modern EOS marker. These are the same
  outer witnesses as the uncompressed point;
* for every indexed block, in order:
  * the framed metadata;
  * the RecordBatch metadata read with `readLz4Metadata`. That read requires
    the message's own `BodyCompression` table to name `LZ4_FRAME` (codec 0)
    and `BUFFER` (method 0), so the codec comes from the source bytes;
  * the exact body bytes;
  * `Lz4Frame.BodyWire` over the original descriptors. Each buffer is related
    to its exact source slice by its signed length word:
    * `0`-length descriptors are empty;
    * a `-1` word is the Arrow passthrough: the remaining bytes are the
      logical buffer, uncompressed. It is admitted explicitly;
    * a non-negative word is the declared expanded size, and the payload is
      one LZ4 frame satisfying the declarative `Compression.Lz4Frame.Wire`
      decompression witness. That witness covers one data block at most, with
      no dictionary ID; the header checksum is checked, and a content
      checksum when its flag is set;
  * the typed columns over the expanded buffers (`ColumnsWireUsing`), and the
    rows as their transpose.

Not admitted at this point: ZSTD, multi-block or linked LZ4 frames, schema
features, dictionaries, nested types and big-endian files. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Lz4

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.BodyCompression (ColumnsWireUsing)

structure Limits where
  observation : ObservationLimits := {}
  body : BodyCompression.Lz4Frame.Limits := {}
  deriving Repr

/-- One indexed BUFFER/LZ4_FRAME record block and its ordered rows. -/
structure RecordWire (limits : Limits) (input : KBytes) (fields : List Field)
    (block : FileBlock) (rows : List Row) where
  metadataSize : Nat
  metadata : BodyCompression.Metadata
  body : KBytes
  buffers : List BodyCompression.Lz4Frame.Expanded
  columns : List Column
  envelope : readEnvelope limits.observation.ipc input block.offset =
    .ok (.metadata metadataSize)
  metadataLength : 8 + metadataSize = block.metadataLength
  metadataRead : BodyCompression.readLz4Metadata limits.observation.ipc fields
    (input.slice (block.offset + 8) metadataSize) = .ok metadata
  bodyLength : metadata.bodyLength = block.bodyLength
  bodyExact : body.toList =
    (input.toList.drop (block.offset + block.metadataLength)).take block.bodyLength
  bodySize : body.len = block.bodyLength
  layout : metadata.batch.Fits fields body.len
  budget : Body.checkBudget limits.observation fields.length metadata.batch.rowCount = .ok ()
  codec : BodyCompression.Lz4Frame.BodyWire limits.body metadata.bodyLength body
    metadata.batch.buffers buffers
  columnsWire : ColumnsWireUsing BodyCompression.Lz4Frame.Expanded.bytes fields
    metadata.batch.nodes buffers columns
  rowsExact : rows = Body.rowsOfColumns metadata.batch.rowCount columns

/-- All indexed blocks in footer order, one observation each. -/
inductive RecordsWire (limits : Limits) (input : KBytes) (fields : List Field) :
    List FileBlock → List (List Row) → Prop where
  | nil : RecordsWire limits input fields [] []
  | cons {block : FileBlock} {blocks : List FileBlock} {rows : List Row}
      {observations : List (List Row)} :
      Nonempty (RecordWire limits input fields block rows) →
      RecordsWire limits input fields blocks observations →
      RecordsWire limits input fields (block :: blocks) (rows :: observations)

/-- The whole-file witness of the BUFFER/LZ4_FRAME point. The outer framing
fields are those of `V2.WholeWire`. -/
structure WholeWire (limits : Limits) (input : KBytes) (table : AbstractTable) where
  span : FooterSpan input
  footer : FileFooter
  schema : SchemaWire limits.observation.ipc input
  footerRead : readFileFooter limits.observation.ipc (input.slice span.start span.length) =
    .ok footer
  footerSpan : readFooterSpan limits.observation.ipc input = .ok span
  schemaMatches : footer.fields = schema.fields
  footerBlocks : BlocksFit span.start (16 + schema.size) footer.blocks
  eos : readEnvelope limits.observation.ipc input (span.start - 8) = .ok Envelope.eos
  records : RecordsWire limits input footer.fields footer.blocks table.batches
  fieldsExact : table.fields = footer.fields

def Rel (limits : Limits) (input : KBytes) (table : AbstractTable) : Prop :=
  Nonempty (WholeWire limits input table)

def flattenRel (limits : Limits) (input : KBytes) (table : FlatTable) : Prop :=
  ∃ batch : AbstractTable, Rel limits input batch ∧ batch.flatten = table

/-! ## A checker for this point

`readFile` establishes witnesses. Its soundness is `readFile_sound` in
`Lz4/Thms.lean`; the relation above does not mention it. -/

inductive RecordError where
  | envelope (cause : Arrow.Error)
  | notMetadata
  | metadataLength (declared actual : Nat)
  | metadata (cause : BodyCompression.MetadataError)
  | bodyLength (declared actual : Nat)
  | extent
  | layout
  | budget (cause : Arrow.Error)
  | codec (cause : BodyCompression.Lz4Frame.Error)
  | column (cause : BodyCompression.Error)
  deriving DecidableEq, Repr

inductive Error where
  | index (cause : Arrow.Error)
  | record (ordinal : Nat) (cause : RecordError)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : RecordError) :
    Except RecordError Unit :=
  if condition then .ok () else .error error

def metadataSize (ipc : Arrow.Limits) (input : KBytes) (offset : Nat) :
    Except RecordError Nat :=
  match readEnvelope ipc input offset with
  | .error cause => .error (.envelope cause)
  | .ok .eos => .error .notMetadata
  | .ok (.metadata size) => .ok size

def readRecord (limits : Limits) (input : KBytes) (fields : List Field) (block : FileBlock) :
    Except RecordError (List Row) := do
  let ipc := limits.observation.ipc
  let size ← metadataSize ipc input block.offset
  ensure (8 + size = block.metadataLength) (.metadataLength block.metadataLength (8 + size))
  let metadata ← (BodyCompression.readLz4Metadata ipc fields
    (input.slice (block.offset + 8) size)).mapError .metadata
  ensure (metadata.bodyLength = block.bodyLength)
    (.bodyLength block.bodyLength metadata.bodyLength)
  ensure (block.offset + block.metadataLength + block.bodyLength ≤ input.len) .extent
  let body := input.slice (block.offset + block.metadataLength) block.bodyLength
  ensure (metadata.batch.Fits fields body.len) .layout
  (Body.checkBudget limits.observation fields.length metadata.batch.rowCount).mapError .budget
  let buffers ← (BodyCompression.Lz4Frame.readBody limits.body metadata.bodyLength body
    metadata.batch.buffers).mapError .codec
  let columns ← (BodyCompression.Internal.readColumnsUsing
    BodyCompression.Lz4Frame.Expanded.bytes 0 fields metadata.batch.nodes buffers).mapError .column
  return Body.rowsOfColumns metadata.batch.rowCount columns

def readRecords (limits : Limits) (input : KBytes) (fields : List Field) :
    Nat → List FileBlock → Except Error (List (List Row))
  | _, [] => .ok []
  | ordinal, block :: blocks => do
    let rows ← (readRecord limits input fields block).mapError (.record ordinal)
    let rest ← readRecords limits input fields (ordinal + 1) blocks
    return rows :: rest

def readFile (limits : Limits) (input : KBytes) : Except Error AbstractTable := do
  let index ← (FileReader.readIndex limits.observation.ipc input).mapError .index
  let batches ← readRecords limits input index.footer.fields 0 index.footer.blocks
  return ⟨index.footer.fields, batches⟩

end Silmaril.Formats.Feather.V2.Lz4
