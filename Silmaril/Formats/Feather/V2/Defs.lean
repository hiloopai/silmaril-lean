module

public import Silmaril.Formats.Arrow.FileReader.Defs
public import Silmaril.Formats.Arrow.Body.Defs

/-! Feather V2 as an explicit whole-file relation over Arrow IPC V5.

This profile is the uncompressed, flat Int32/Utf8 subset.  The relation keeps
the file footer, embedded Schema, every indexed block and every ordered row
observation in its witness.  It does not identify validity with a successful
high-level reader call.
-/

@[expose] public section

namespace Silmaril.Formats.Feather.V2

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

/-- Feature policy is separate from validity. This milestone admits only the
uncompressed body representation, while later judgments can compose the
existing BUFFER/LZ4_FRAME and BUFFER/ZSTD relations. -/
inductive BodyCodec where
  | uncompressed
  | lz4Frame
  | zstd
  deriving DecidableEq, Repr

def codecAllowed : BodyCodec → Bool
  | .uncompressed => true
  | .lz4Frame | .zstd => false

/-- The abstract table exposed by this first Feather V2 profile.  Batch order
and zero-row batches are part of the observation, so row count is recoverable
without selecting a column or dropping record boundaries. -/
structure AbstractTable where
  fields : List Field
  batches : List (List Row)
  deriving DecidableEq, Repr

/-- The default abstract view forgets record-batch cuts and retains ordered
rows, nulls, schema, and multiplicity. -/
structure FlatTable where
  fields : List Field
  rows : List Row
  deriving DecidableEq, Repr

def AbstractTable.flatten (table : AbstractTable) : FlatTable :=
  ⟨table.fields, table.batches.flatten⟩

def AbstractTable.rowCount (table : AbstractTable) : Nat :=
  (table.batches.map List.length).sum

/-- The exact Schema message at the beginning of a V2 file. -/
structure SchemaWire (limits : Limits) (input : KBytes) where
  size : Nat
  fields : List Field
  envelope : readEnvelope limits input 8 = .ok (.metadata size)
  message : ∃ message, readMessage limits (input.slice 16 size) = .ok message ∧
    message.header = .schema fields ∧ message.bodyLength = 0

/-- One indexed record block and its ordered row observation.  The body
decoding is expressed by `BatchWire`, independently of `decodeBatch`. -/
structure RecordWire (limits : ObservationLimits) (input : KBytes)
    (fields : List Field) (block : FileBlock) (rows : List Row) where
  metadataSize : Nat
  metadata : RecordBatch
  body : KBytes
  envelope : readEnvelope limits.ipc input block.offset =
    .ok (.metadata metadataSize)
  metadataRead : readMessage limits.ipc (input.slice (block.offset + 8) metadataSize) =
    .ok ⟨.recordBatch metadata, block.bodyLength⟩
  bodyExact : body.toList =
    (input.toList.drop (block.offset + block.metadataLength)).take block.bodyLength
  metadataLength : 8 + metadataSize = block.metadataLength
  bodyLength : body.len = block.bodyLength
  layout : metadata.Fits fields body.len
  budget : Body.checkBatch limits ⟨metadata, body, layout⟩ = .ok ()
  wire : BatchWire ⟨metadata, body, layout⟩ rows

/-- Ordered block/body interpretation.  The two lists must have the same
length, which prevents a partial or selected-column observation from being a
whole-file witness. -/
inductive RecordsWire (limits : ObservationLimits) (input : KBytes) (fields : List Field) :
    List FileBlock → List (List Row) → Prop where
  | nil : RecordsWire limits input fields [] []
  | cons {block : FileBlock} {blocks : List FileBlock} {rows : List Row}
      {observations : List (List Row)} :
      Nonempty (RecordWire limits input fields block rows) →
      RecordsWire limits input fields blocks observations →
      RecordsWire limits input fields (block :: blocks) (rows :: observations)

/-- A compositional Feather V2 whole-file witness for the uncompressed flat
profile.  Footer, schema, EOS, contiguous block layout and all record bodies
are required before the table is related. -/
structure WholeWire (limits : ObservationLimits) (input : KBytes)
    (table : AbstractTable) where
  span : FooterSpan input
  footer : FileFooter
  schema : SchemaWire limits.ipc input
  footerRead : readFileFooter limits.ipc (input.slice span.start span.length) = .ok footer
  footerSpan : readFooterSpan limits.ipc input = .ok span
  schemaMatches : footer.fields = schema.fields
  footerBlocks : BlocksFit span.start (16 + schema.size) footer.blocks
  eos : readEnvelope limits.ipc input (span.start - 8) = .ok Envelope.eos
  records : RecordsWire limits input footer.fields footer.blocks table.batches
  fieldsExact : table.fields = footer.fields

/-! The relation is intentionally separate from `FileReader.readRows`.  A
reader may be used to establish a witness, while the public judgment remains
the conjunction above. -/
def Rel (limits : ObservationLimits) (input : KBytes) (table : AbstractTable) : Prop :=
  Nonempty (WholeWire limits input table)

def flattenRel (limits : ObservationLimits) (input : KBytes) (table : FlatTable) : Prop :=
  ∃ batch : AbstractTable, Rel limits input batch ∧ batch.flatten = table

theorem Rel.intro {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (witness : WholeWire limits input table) :
    Rel limits input table :=
  ⟨witness⟩

end Silmaril.Formats.Feather.V2
