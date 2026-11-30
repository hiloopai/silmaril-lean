module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer

/-- The two supplied index columns of a record, in schema field order. -/
abbrev RecordIndices := Indices × Indices

/-- Fields, bases and index columns are supplied in schema order.
`firstBase` chooses which full base frame is emitted first. -/
structure Input where
  fields : Fields
  bases : Dictionaries
  records : List RecordIndices
  firstBase : Side := .first

inductive Error where
  | encoding (cause : File.Writer.Error)
  | duplicateId (id : Int)
  | wireLimit
  | recordIndex (ordinal : Nat) (id : Int) (cause : Stream.Error)
  | readback (cause : Two.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def referenceBatch (bases : Dictionaries) (indices : RecordIndices) : Option Batch := do
  let left ← referenceExpand bases.1 indices.1
  let right ← referenceExpand bases.2 indices.2
  return (⟨indices.1, left⟩, ⟨indices.2, right⟩)

/-- Expand every record against its two supplied bases in field order. -/
def reference (bases : Dictionaries) (records : List RecordIndices) : Option (List Batch) :=
  records.mapM (referenceBatch bases)

namespace Internal

open File.Writer.Internal (assembleStream checkBody checkId checkMetadataSize dictionaryFrame
  dictionaryInput dictionarySize fieldFragment fieldSize frame physicalLimits)
open MetadataWriter.Wire (batchSize halfwords messagePrefix words)

/-- The two offset slots are at 20 and 24. After padding the vector,
the field fragments start at 32 and their tables are 16 bytes in. -/
def schemaFrame (fields : Fields) : KBytes :=
  let first := fieldFragment fields.1
  let second := fieldFragment fields.2
  let schema := words [halfwords 8 8, halfwords 0 4, 8, 4, 2, 28, 24 + first.len, 0] ++
    (first ++ second)
  frame (messagePrefix 1 56 0 ++ schema) KBytes.empty

def schemaSize (fields : Fields) : Nat := 48 + 32 + fieldSize fields.1 + fieldSize fields.2

def recordSize : Nat := batchSize 2 4

def recordInput (fields : Fields) (indices : RecordIndices) : Arrow.Writer.BatchInput :=
  ⟨indices.1.length, [⟨fields.1.name, fields.1.nullable, .int32 indices.1⟩,
    ⟨fields.2.name, fields.2.nullable, .int32 indices.2⟩]⟩

def recordLimits (limits : Limits) : ObservationLimits :=
  let physical := physicalLimits limits
  { physical with totalCells := 2 * physical.totalRows }

def debitWire (remaining bytes : Nat) : Except Error Nat :=
  if bytes > remaining then .error .wireLimit else .ok (remaining - bytes)

/-- Preflight the schema and both bases, then debit every record against the
same limits. Body shape checks cover both column lengths and nullability. -/
def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  let ipc := limits.ipc
  if ipc.fields < 2 then throw (.encoding (.wire (.limit .fields)))
  (checkId input.fields.1.id).mapError .encoding
  (checkId input.fields.2.id).mapError .encoding
  if input.fields.1.id = input.fields.2.id then throw (.duplicateId input.fields.1.id)
  (checkMetadataSize ipc (schemaSize input.fields)).mapError .encoding
  (checkMetadataSize ipc dictionarySize).mapError .encoding
  let left := dictionaryInput input.bases.1
  let right := dictionaryInput input.bases.2
  if left.rowCount + right.rowCount > limits.entries then throw (.encoding .entryLimit)
  (checkBody limits left).mapError .encoding
  (checkBody limits right).mapError .encoding
  let mut wire ← debitWire limits.wireBytes
    (8 + schemaSize input.fields + 2 * (8 + dictionarySize) + left.bodySize + right.bodySize + 8)
  let mut rows := limits.totalRows
  let mut batches := ipc.batches
  for indices in input.records do
    if batches = 0 then throw (.encoding (.wire (.limit .batches)))
    let batch := recordInput input.fields indices
    if batch.rowCount > rows then throw (.encoding (.wire (.limit .totalRows)))
    (checkMetadataSize ipc recordSize).mapError .encoding
    (Arrow.Writer.checkInput (recordLimits limits) batch).mapError (.encoding ∘ .wire)
    wire ← debitWire wire (8 + recordSize + batch.bodySize)
    rows := rows - batch.rowCount
    batches := batches - 1

def expandBatch (fields : Fields) (left right : Array (Option String))
    (ordinal : Nat) (indices : RecordIndices) : Except Error Batch := do
  let first ← (Stream.Internal.expandFrom left indices.1 0).mapError
    (.recordIndex ordinal fields.1.id)
  let second ← (Stream.Internal.expandFrom right indices.2 0).mapError
    (.recordIndex ordinal fields.2.id)
  return (⟨indices.1, first⟩, ⟨indices.2, second⟩)

def expandRecords (fields : Fields) (left right : Array (Option String)) :
    Nat → List RecordIndices → Except Error (List Batch)
  | _, [] => .ok []
  | ordinal, indices :: rest => do
    let batch ← expandBatch fields left right ordinal indices
    let suffix ← expandRecords fields left right (ordinal + 1) rest
    return batch :: suffix

def assemble (limits : Limits) (input : Input) : Except File.Writer.Error KBytes := do
  let left ← dictionaryFrame limits input.fields.1.id false input.bases.1
  let right ← dictionaryFrame limits input.fields.2.id false input.bases.2
  let fields := [Stream.Internal.indexField input.fields.1, Stream.Internal.indexField input.fields.2]
  let records ← input.records.mapM fun indices =>
    (FileWriter.emitRecord (recordLimits limits) fields (recordInput input.fields indices)).mapError .wire
  let schema := schemaFrame input.fields
  return match input.firstBase with
    | .first => assembleStream schema left (right :: records)
    | .second => assembleStream schema right (left :: records)

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ batches,
    expandRecords input.fields input.bases.1.toArray input.bases.2.toArray 2 input.records =
      .ok batches ∧
    Two.read limits wire = .ok
      ⟨input.fields, (some input.bases.1, some input.bases.2), batches, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match expanded : expandRecords input.fields input.bases.1.toArray input.bases.2.toArray 2 input.records with
  | .error cause => throw cause
  | .ok batches =>
    let bytes ← (assemble limits input).mapError .encoding
    match checked : Two.read limits bytes with
    | .error cause => throw (.readback cause)
    | .ok trace =>
      let expected : Trace :=
        ⟨input.fields, (some input.bases.1, some input.bases.2), batches, .eos (bytes.len - 8)⟩
      if exact : trace = expected then
        return ⟨bytes, batches, expanded, checked.trans (congrArg Except.ok exact)⟩
      else
        throw .readbackMismatch

end Internal

/-- Write a modern V5 stream with a full base for each declared ID and the
caller's ordered records. Return bytes after the public reader certifies
the exact bases, expanded and indexed batches, and EOS. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Two.Writer
