module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Writer

open Stream.Many (Bases Batch)
open Stream.Many.Writer (RecordIndices)

/-- Bases follow schema field order. Each record supplies one index column
per field in the same order. The file writes all full bases before records. -/
structure Input where
  columns : List (Field × Stream.DictionaryValues)
  records : List RecordIndices

def Input.fields (input : Input) : List Field :=
  input.columns.map Prod.fst

def Input.bases (input : Input) : Bases :=
  input.columns.map fun (field, values) => (field.id, values)

inductive Error where
  | shape (cause : Stream.Many.Writer.Error)
  | dictionaryBytesLimit
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

/-- Interpret each supplied index column against the base paired with that
field in schema order. -/
def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (Stream.Many.Writer.referenceBatch (input.columns.map Prod.snd))

namespace Internal

open Stream.Many.Writer.Internal (Budget baseFrames checkBasesWith checkRecord debit expandRecords
  recordFrames schemaPayload schemaPayloadSize)
open File.Writer.Internal (AssemblyOf checkMetadataSize footerMetadataUsing frame)

def streamLimits (limits : Limits) : Stream.Many.Limits :=
  ⟨limits.file, limits.work⟩

def footerSizeFor (schemaBytes dictionaries records : Nat) : Nat :=
  48 + 24 * (dictionaries + records) + schemaBytes

def footerSizeWith (fields : List Field) (dictionaries records : Nat) : Nat :=
  footerSizeFor (schemaPayloadSize fields) dictionaries records

def footerSize (fields : List Field) (records : Nat) : Nat :=
  footerSizeWith fields fields.length records

def reserveFooter (ipc : Arrow.Limits) (footerBytes : Nat) (budget : Budget) :
    Except Stream.Many.Writer.Error Budget := do
  (checkMetadataSize ipc footerBytes).mapError .encoding
  let wire ← debit .wireLimit budget.wire (8 + footerBytes + 10)
  return { budget with wire }

/-- Debit the reader's file layout work, base bodies and record budgets
before serializing any frames. The stream checks already reserve EOS bytes. -/
def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  let ipc := limits.file.ipc
  if !(input.records.drop ipc.batches).isEmpty then throw (.shape (.encoding (.wire (.limit .batches))))
  let count := input.records.length
  let shared := streamLimits limits
  let (bases, dictionaryBytes) ← (checkBasesWith shared input.columns
    (fun width => Many.Internal.layoutWork (width + count))).mapError .shape
  if dictionaryBytes > limits.dictionaryBytes then throw .dictionaryBytesLimit
  let fields := input.fields
  let mut budget ← (reserveFooter ipc (footerSize fields count) bases).mapError .shape
  for indices in input.records do
    budget ← (checkRecord shared fields indices budget).mapError .shape
  if limits.file.wireBytes - budget.wire ≥ 2^63 then
    throw (.shape (.encoding (.wire (.malformed .batchLayout))))

def expectedRecords (input : Input) : Except Stream.Many.Writer.Error (List Batch) :=
  expandRecords (input.columns.map fun (field, values) => (field, values.toArray)) 0 input.records

def assembleFramesUsing {Footer : Type} (schemaTable : Nat) (schema payload : KBytes)
    (describe : List FileBlock → List FileBlock → Footer) (dictionaries records : List FileWriter.RecordFrame) :
    AssemblyOf Footer :=
  let schemaEnd := 8 + schema.len
  let (blocks, body) := FileWriter.packRecords schemaEnd (dictionaries ++ records)
  let dictionaryBlocks := blocks.take dictionaries.length
  let recordBlocks := blocks.drop dictionaries.length
  let footer := footerMetadataUsing schemaTable payload dictionaryBlocks recordBlocks
  let footerStart := schemaEnd + body.len
  let trailer := KBytes.leaf 4 footer.len ++ KBytes.leaf 6 FileReader.magic
  let bytes := KBytes.leaf 8 FileReader.magic ++ (schema ++ (body ++ (footer ++ trailer)))
  ⟨bytes.canon 4096, describe dictionaryBlocks recordBlocks, schemaEnd, footerStart, footer.len⟩

def assembleFramesWith {Footer : Type} (payload : KBytes) (describe : List FileBlock → List FileBlock → Footer)
    (dictionaries records : List FileWriter.RecordFrame) : AssemblyOf Footer :=
  let schema := frame (MetadataWriter.Wire.messagePrefix 1 56 0 ++ payload) KBytes.empty
  assembleFramesUsing 8 schema payload describe dictionaries records

def assembleFrames (fields : List Field) (dictionaries records : List FileWriter.RecordFrame) :
    AssemblyOf ManyFileFooter :=
  assembleFramesWith (schemaPayload fields) (ManyFileFooter.mk fields) dictionaries records

def assemble (limits : Limits) (input : Input) : Except Error (AssemblyOf ManyFileFooter) := do
  let fields := input.fields
  let shared := streamLimits limits
  let bases ← (baseFrames shared fields.length input.bases).mapError .shape
  let records ← (recordFrames shared fields input.records).mapError .shape
  return assembleFrames fields bases records

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (batches : List Batch) (index : Index limits wire),
    expectedRecords input = .ok batches ∧
    Many.readIndex limits wire = .ok index ∧ index.footer.fields = input.fields ∧
    index.bases = input.bases ∧ index.observe = ⟨batches, none⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match expanded : expectedRecords input with
  | .error cause => throw (.shape cause)
  | .ok batches =>
    let plan ← assemble limits input
    match checked : Many.readIndex limits plan.bytes with
    | .error cause => throw (.readback cause)
    | .ok index =>
      if exact : (index.footer = plan.footer ∧ index.schemaEnd = plan.schemaEnd ∧
          index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
          index.footer.fields = input.fields ∧ index.bases = input.bases ∧ index.observe = ⟨batches, none⟩ then
        return ⟨plan.bytes, batches, index, expanded, checked, exact.2⟩
      else
        throw .readbackMismatch

end Internal

/-- Emit full bases in schema order followed by the caller's records.
Return bytes with exact descriptors and typed readback through the indexed reader. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Many.Writer
