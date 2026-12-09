module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer

abbrev RecordIndices := List Indices

/-- Supply each field and its full base in schema order. Each record has
one index column per field. The base frame order is an explicit ID list. -/
structure Input where
  columns : List (Field × DictionaryValues)
  baseOrder : List Int
  records : List RecordIndices

def Input.fields (input : Input) : List Field := input.columns.map Prod.fst

def Input.bases (input : Input) : Bases :=
  input.columns.map fun (field, values) => (field.id, values)

inductive Error where
  | encoding (cause : File.Writer.Error)
  | emptySchema
  | duplicateId
  | baseOrder
  | wireLimit
  | workLimit
  | recordIndex (ordinal : Nat) (id : Int) (cause : Stream.Error)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def referenceBatch : List DictionaryValues → RecordIndices → Option Batch
  | [], [] => some []
  | base :: bases, indices :: columns => do
    let values ← referenceExpand base indices
    let rest ← referenceBatch bases columns
    return ⟨indices, values⟩ :: rest
  | _, _ => none

/-- Reference expansion in schema order, independent of base frame order. -/
def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (referenceBatch (input.columns.map Prod.snd))

namespace Internal

open File.Writer.Internal (assembleStream checkBody checkId checkMetadataSize dictionaryFrame
  dictionarySize dictionarySizeFor fieldFragment fieldSize frame typedDictionaryInput)
open MetadataWriter.Wire (batchSize halfwords longs messagePrefix words)
open Many.Internal (baseFrameWork bindingWork forWidth recordFrameWork schemaWork)

def takeBase {α : Type} (id : Int) : List (Int × α) → Option (α × List (Int × α))
  | [] => none
  | (key, values) :: rest =>
    if id = key then some (values, rest)
    else (takeBase id rest).map fun (found, pending) => (found, (key, values) :: pending)

/-- Removing each selected base checks membership and that each is used
exactly once. At most the schema width can be selected. -/
def orderBases {α : Type} : List Int → List (Int × α) → Option (List (Int × α))
  | [], [] => some []
  | id :: order, bases => do
    let (values, pending) ← takeBase id bases
    let rest ← orderBases order pending
    return (id, values) :: rest
  | [], _ :: _ => none

def fieldOffsetsWith : Nat → Nat → List (Nat × KBytes) → List Nat
  | _, _, [] => []
  | slot, start, (table, field) :: rest =>
    (start + table - slot) :: fieldOffsetsWith (slot + 4) (start + field.len) rest

def fieldOffsets (slot start : Nat) (fields : List KBytes) : List Nat :=
  fieldOffsetsWith slot start (fields.map (16, ·))

def schemaPayloadWith (fragments : List (Nat × KBytes)) : KBytes :=
  let vectorEnd := 20 + 4 * fragments.length
  let gap := Arrow.Writer.padding vectorEnd
  let offsets := fieldOffsetsWith 20 (vectorEnd + gap) fragments
  words (halfwords 8 8 :: halfwords 0 4 :: 8 :: 4 :: fragments.length :: offsets) ++
    (KBytes.zeros gap ++ fragments.foldr (fun (_, bytes) tail => bytes ++ tail) KBytes.empty)

/-- A singleton V5 Schema feature, with the field vector beginning at byte
40 of the payload. -/
def schemaFeatureExtra : Nat := 24

/-- Serialize the supplied feature vector before the field vector. -/
def schemaPayloadWithFeatures (features : List Nat) (fragments : List (Nat × KBytes)) : KBytes :=
  let fieldsStart := 36 + 8 * features.length
  let vectorEnd := fieldsStart + 4 * fragments.length
  let gap := Arrow.Writer.padding vectorEnd
  let offsets := fieldOffsetsWith fieldsStart (vectorEnd + gap) fragments
  words [halfwords 12 12, halfwords 0 4, halfwords 0 8, 12, 16 + 8 * features.length, 8, 0, features.length] ++
    (longs features ++ (words (fragments.length :: offsets) ++
      (KBytes.zeros gap ++ fragments.foldr (fun (_, bytes) tail => bytes ++ tail) KBytes.empty)))

def schemaPayloadWithFeature (feature : Nat) (fragments : List (Nat × KBytes)) : KBytes :=
  schemaPayloadWithFeatures [feature] fragments

def schemaFrameWithFeatures (features : List Nat) (fragments : List (Nat × KBytes)) : KBytes :=
  frame (messagePrefix 1 60 0 ++ schemaPayloadWithFeatures features fragments) KBytes.empty

def schemaFrameWithFeature (feature : Nat) (fragments : List (Nat × KBytes)) : KBytes :=
  schemaFrameWithFeatures [feature] fragments

/-- Use the existing dictionary field fragments, with the table 16 bytes
into each fragment. The vector and fragments follow the Schema table. -/
def schemaPayload (fields : List Field) : KBytes :=
  schemaPayloadWith (fields.map fun field => (16, fieldFragment field))

def schemaFrame (fields : List Field) : KBytes :=
  frame (messagePrefix 1 56 0 ++ schemaPayload fields) KBytes.empty

def schemaPayloadSizeWith (fieldSizes : List Nat) : Nat :=
  let vectorEnd := 20 + 4 * fieldSizes.length
  vectorEnd + Arrow.Writer.padding vectorEnd + fieldSizes.sum

def schemaPayloadSize (fields : List Field) : Nat :=
  schemaPayloadSizeWith (fields.map fieldSize)

def schemaSize (fields : List Field) : Nat :=
  48 + schemaPayloadSize fields

def physicalBatchInput (fields : List Arrow.Field) (columns : List Arrow.Writer.ColumnValues) :
    Arrow.Writer.BatchInput :=
  ⟨(columns.head?.map Arrow.Writer.ColumnValues.length).getD 0,
    fields.zipWith (fun field column => ⟨field.name, field.nullable, column⟩) columns⟩

def physicalInput (fields : List Arrow.Field) (columns : List Indices) : Arrow.Writer.BatchInput :=
  physicalBatchInput fields (columns.map Arrow.Writer.ColumnValues.int32)

def recordInput (fields : List Field) (indices : RecordIndices) : Arrow.Writer.BatchInput :=
  physicalInput (fields.map Stream.Internal.indexField) indices

def recordLimits (limits : Limits) (width : Nat) : ObservationLimits :=
  ⟨(forWidth limits width).ipc, limits.stream.totalRows, width * limits.stream.totalRows⟩

def debit (cause : Error) (remaining amount : Nat) : Except Error Nat :=
  if amount > remaining then .error cause else .ok (remaining - amount)

structure Budget where
  wire : Nat
  work : Nat
  entries : Nat
  rows : Nat
  records : Nat

def checkSchemaWith (limits : Limits) (width : Nat) (fields : List Field)
    (schemaBytes baseMetadataBytes : Nat) : Except Error Budget := do
  let ipc := limits.stream.ipc
  let work ← debit .workLimit limits.work (schemaWork width)
  if !(decide (fields.map (·.id)).Nodup) then throw .duplicateId
  for field in fields do
    (checkId field.id).mapError .encoding
  (checkMetadataSize ipc schemaBytes).mapError .encoding
  (checkMetadataSize ipc baseMetadataBytes).mapError .encoding
  let wire ← debit .wireLimit limits.stream.wireBytes (8 + schemaBytes + 8)
  return ⟨wire, work, limits.stream.entries, limits.stream.totalRows, ipc.batches⟩

def checkSchema (limits : Limits) (width : Nat) (fields : List Field) (schemaBytes : Nat) :
    Except Error Budget :=
  checkSchemaWith limits width fields schemaBytes dictionarySize

/-- Validate the supplied fields and reserve Schema and EOS bytes. -/
def checkBaseSchema (limits : Limits) (columns : List (Field × DictionaryValues)) : Except Error Budget := do
  if columns.isEmpty then throw .emptySchema
  if !(columns.drop limits.stream.ipc.fields).isEmpty then throw (.encoding (.wire (.limit .fields)))
  let fields := columns.map Prod.fst
  checkSchema limits fields.length fields (schemaSize fields)

/-- Charge the full bases and binding after Schema and EOS bytes are reserved.
The caller supplies the complete physical width and the remaining frame work. -/
def checkBaseValues (limits : Limits) (width : Nat) (columns : List Arrow.Writer.ColumnValues)
    (initial : Budget) (reserveWork : Nat) : Except Error (Budget × Nat) := do
  let mut work := initial.work
  let mut wire := initial.wire
  let mut entries := limits.stream.entries
  let mut dictionaryBytes := 0
  for values in columns do
    let exceeds := match values with
      | .int32 cells => !(cells.drop entries).isEmpty
      | .utf8 cells => !(cells.drop entries).isEmpty
    if exceeds then throw (.encoding .entryLimit)
    let batch := typedDictionaryInput values
    work ← debit .workLimit work (baseFrameWork width + batch.rowCount)
    (checkBody (forWidth limits width) batch).mapError .encoding
    let bytes := batch.bodySize
    wire ← debit .wireLimit wire (8 + dictionarySizeFor values.type + bytes)
    entries := entries - batch.rowCount
    dictionaryBytes := dictionaryBytes + bytes
  let remaining ← debit .workLimit work
    (bindingWork width (limits.stream.entries - entries) + reserveWork)
  return ({ initial with wire, work := remaining, entries }, dictionaryBytes)

def checkBaseBodies (limits : Limits) (width : Nat) (columns : List (Field × DictionaryValues))
    (initial : Budget) (reserveWork : Nat) : Except Error (Budget × Nat) :=
  checkBaseValues limits width (columns.map (.utf8 ∘ Prod.snd)) initial reserveWork

def checkBasesWith (limits : Limits) (columns : List (Field × DictionaryValues))
    (reserveWork : Nat → Nat) : Except Error (Budget × Nat) := do
  let initial ← checkBaseSchema limits columns
  checkBaseBodies limits columns.length columns initial (reserveWork columns.length)

def checkBases (limits : Limits) (input : Input) : Except Error Budget :=
  (checkBasesWith limits input.columns recordFrameWork).map Prod.fst

/-- Check the logical row limits and physical extents before packing any buffers.
The schema determines the exact number of buffer descriptors. -/
def checkPhysicalRecordWith {α : Type} (limits : Limits) (fields : List Arrow.Field)
    (bufferCount : Nat) (columns : List α) (values : α → Arrow.Writer.ColumnValues)
    (budget : Budget) : Except Error Budget := do
  let width := fields.length
  if budget.records = 0 then throw (.encoding (.wire (.limit .batches)))
  if !(columns.drop width).isEmpty || columns.length ≠ width then
    throw (.encoding (.wire (.malformed .batchLayout)))
  let exceedsRows (rows : Nat) : Arrow.Writer.ColumnValues → Bool
    | .int32 values => !(values.drop rows).isEmpty
    | .utf8 values => !(values.drop rows).isEmpty
  let physical := columns.map values
  if physical.head?.any (exceedsRows budget.rows) then
    throw (.encoding (.wire (.limit .totalRows)))
  let batch := physicalBatchInput fields physical
  let work ← debit .workLimit budget.work (recordFrameWork width + width * batch.rowCount)
  if physical.any (exceedsRows batch.rowCount) then
    throw (.encoding (.wire (.malformed .batchLayout)))
  let metadataBytes := batchSize width bufferCount
  (checkMetadataSize limits.stream.ipc metadataBytes).mapError .encoding
  (Arrow.Writer.checkInput (recordLimits limits width) batch).mapError (.encoding ∘ .wire)
  let wire ← debit .wireLimit budget.wire (8 + metadataBytes + batch.bodySize)
  return { budget with wire, work, rows := budget.rows - batch.rowCount, records := budget.records - 1 }

def checkPhysicalRecord {α : Type} (limits : Limits) (fields : List Arrow.Field)
    (columns : List α) (slots : α → Indices) (budget : Budget) : Except Error Budget :=
  checkPhysicalRecordWith limits fields (2 * fields.length) columns (.int32 ∘ slots) budget

def checkRecord (limits : Limits) (fields : List Field) (indices : RecordIndices)
    (budget : Budget) : Except Error Budget :=
  checkPhysicalRecord limits (fields.map Stream.Internal.indexField) indices id budget

def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  let mut budget ← checkBases limits input
  let fields := input.fields
  for indices in input.records do
    budget ← checkRecord limits fields indices budget

def expandBatch (ordinal : Nat) : Many.Internal.Bindings → RecordIndices → Except Error Batch
  | [], [] => .ok []
  | (field, base) :: bindings, indices :: columns => do
    let values ← (Stream.Internal.expandFrom base indices 0).mapError (.recordIndex ordinal field.id)
    let rest ← expandBatch ordinal bindings columns
    return ⟨indices, values⟩ :: rest
  | _, _ => .error (.encoding (.wire (.malformed .batchLayout)))

def expandRecords (bindings : Many.Internal.Bindings) :
    Nat → List RecordIndices → Except Error (List Batch)
  | _, [] => .ok []
  | ordinal, indices :: rest => do
    let batch ← expandBatch ordinal bindings indices
    let suffix ← expandRecords bindings (ordinal + 1) rest
    return batch :: suffix

def expectedRecords (input : Input) : Except Error (List Batch) :=
  expandRecords (input.columns.map fun (field, base) => (field, base.toArray))
    input.columns.length input.records

def baseFrames (limits : Limits) (width : Nat) (ordered : Bases) :
    Except Error (List FileWriter.RecordFrame) :=
  ordered.mapM fun (id, base) => (dictionaryFrame (forWidth limits width) id false base).mapError .encoding

def recordFrames (limits : Limits) (fields : List Field) (records : List RecordIndices) :
    Except Error (List FileWriter.RecordFrame) :=
  let physical := fields.map Stream.Internal.indexField
  records.mapM fun indices =>
    (FileWriter.emitRecord (recordLimits limits fields.length) physical (recordInput fields indices)).mapError
      (.encoding ∘ .wire)

def assemble (limits : Limits) (input : Input) (ordered : Bases) : Except Error KBytes := do
  let fields := input.fields
  let first :: later ← baseFrames limits fields.length ordered | throw .emptySchema
  let records ← recordFrames limits fields input.records
  return assembleStream (schemaFrame fields) first (later ++ records)

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ ordered batches, orderBases input.baseOrder input.bases = some ordered ∧
    expectedRecords input = .ok batches ∧
    Many.read limits wire = .ok ⟨input.fields, ordered, batches, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match ordered : orderBases input.baseOrder input.bases with
  | none => throw .baseOrder
  | some bases =>
    match expanded : expectedRecords input with
    | .error cause => throw cause
    | .ok batches =>
      let bytes ← assemble limits input bases
      match checked : Many.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨input.fields, bases, batches, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, bases, batches, ordered, expanded, checked.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Write exactly one full base for each field, the ordered record batches,
and EOS. Bytes are returned after exact readback through the public reader. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer
