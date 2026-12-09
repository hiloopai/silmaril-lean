module

public import Silmaril.Formats.Feather.V2.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Defs

/-! # Feather V2: one BUFFER/ZSTD whole-file point

A separate point of the Feather V2 relation lattice for flat, nullable,
signed `Int32` and `Utf8` columns whose record bodies use Arrow IPC
`BodyCompression { codec = ZSTD, method = BUFFER }`. It shares the carrier
`V2.AbstractTable` with the uncompressed point and the BUFFER/LZ4_FRAME point,
and changes neither of them.

`WholeWire` keeps the same outer witnesses as `V2.WholeWire`: footer span and
footer, embedded Schema message (`V2.SchemaWire`, with an empty schema feature
vector), contiguous footer blocks and the modern EOS marker. For every indexed
block, in order, it keeps:

* the framed metadata, and the exact record metadata and body slices;
* `BodyCompression.BatchWire` over three byte strings: the file's Schema
  message, that record slice and that body. It requires:
  * `readSchema` of the file's own Schema message;
  * `readMetadata`, whose `BodyCompression` table must name `ZSTD` (codec 1)
    and `BUFFER` (method 0);
  * the original descriptor layout;
  * for every descriptor, `BufferWire`. The signed length word gives an
    empty buffer, the `-1` passthrough (admitted explicitly, as the logical
    bytes), or a declared size whose payload satisfies the declarative Zstd
    frame witness `Huffman.FrameWire`, within the configured window;
  * the typed columns over the expanded buffers;
* rows equal to the transpose of those columns, and the batch's fields equal
  to the footer fields.

Not admitted at this point: LZ4_FRAME (a separate point), Zstd dictionaries
and the frame features `Huffman.FrameWire` does not cover, schema features,
dictionaries, nested types and big-endian files. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Zstd

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

abbrev Limits := BodyCompression.Limits

/-- One indexed BUFFER/ZSTD record block and its ordered rows. `schemaSize` is
the size of the file's Schema message at offset 16. -/
structure RecordWire (limits : Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) (block : FileBlock) (rows : List Row) where
  metadataSize : Nat
  observed : BodyCompression.Observed
  envelope : readEnvelope limits.observation.ipc input block.offset =
    .ok (.metadata metadataSize)
  metadataLength : 8 + metadataSize = block.metadataLength
  bodyInside : block.offset + block.metadataLength + block.bodyLength ≤ input.len
  batch : BodyCompression.BatchWire limits (input.slice 16 schemaSize)
    (input.slice (block.offset + 8) metadataSize)
    (input.slice (block.offset + block.metadataLength) block.bodyLength) observed
  fieldsExact : observed.fields = fields
  rowsExact : rows = Body.rowsOfColumns observed.metadata.batch.rowCount observed.columns

inductive RecordsWire (limits : Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) : List FileBlock → List (List Row) → Prop where
  | nil : RecordsWire limits input schemaSize fields [] []
  | cons {block : FileBlock} {blocks : List FileBlock} {rows : List Row}
      {observations : List (List Row)} :
      Nonempty (RecordWire limits input schemaSize fields block rows) →
      RecordsWire limits input schemaSize fields blocks observations →
      RecordsWire limits input schemaSize fields (block :: blocks) (rows :: observations)

/-- The whole-file witness of the BUFFER/ZSTD point. -/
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
  records : RecordsWire limits input schema.size footer.fields footer.blocks table.batches
  fieldsExact : table.fields = footer.fields

def Rel (limits : Limits) (input : KBytes) (table : AbstractTable) : Prop :=
  Nonempty (WholeWire limits input table)

def flattenRel (limits : Limits) (input : KBytes) (table : FlatTable) : Prop :=
  ∃ batch : AbstractTable, Rel limits input batch ∧ batch.flatten = table

/-! ## A checker for this point

`readFile` establishes witnesses. `readFile_sound` in `Zstd/Thms.lean`
proves it sound; the relation above does not mention it. -/

inductive RecordError where
  | envelope (cause : Arrow.Error)
  | notMetadata
  | metadataLength (declared actual : Nat)
  | extent
  | batch (cause : BodyCompression.Error)
  | fields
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

def readRecord (limits : Limits) (input : KBytes) (schemaSize : Nat) (fields : List Field)
    (block : FileBlock) : Except RecordError (List Row) := do
  let size ← metadataSize limits.observation.ipc input block.offset
  ensure (8 + size = block.metadataLength) (.metadataLength block.metadataLength (8 + size))
  ensure (block.offset + block.metadataLength + block.bodyLength ≤ input.len) .extent
  let observed ← (BodyCompression.readBatch limits (input.slice 16 schemaSize)
    (input.slice (block.offset + 8) size)
    (input.slice (block.offset + block.metadataLength) block.bodyLength)).mapError .batch
  ensure (observed.fields = fields) .fields
  return Body.rowsOfColumns observed.metadata.batch.rowCount observed.columns

def readRecords (limits : Limits) (input : KBytes) (schemaSize : Nat) (fields : List Field) :
    Nat → List FileBlock → Except Error (List (List Row))
  | _, [] => .ok []
  | ordinal, block :: blocks => do
    let rows ← (readRecord limits input schemaSize fields block).mapError (.record ordinal)
    let rest ← readRecords limits input schemaSize fields (ordinal + 1) blocks
    return rows :: rest

def readFile (limits : Limits) (input : KBytes) : Except Error AbstractTable := do
  let index ← (FileReader.readIndex limits.observation.ipc input).mapError .index
  let batches ← readRecords limits input (index.schemaEnd - 16) index.footer.fields 0
    index.footer.blocks
  return ⟨index.footer.fields, batches⟩

end Silmaril.Formats.Feather.V2.Zstd
