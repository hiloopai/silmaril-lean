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
  dictionaryInput dictionarySize fieldFragment fieldSize frame)
open MetadataWriter.Wire (batchSize halfwords messagePrefix words)
open Many.Internal (baseFrameWork bindingWork forWidth recordFrameWork schemaWork)

def takeBase (id : Int) : Bases → Option (DictionaryValues × Bases)
  | [] => none
  | (key, values) :: rest =>
    if id = key then some (values, rest)
    else (takeBase id rest).map fun (found, pending) => (found, (key, values) :: pending)

/-- Removing each selected base checks membership and that each is used
exactly once. At most the schema width can be selected. -/
def orderBases : List Int → Bases → Option Bases
  | [], [] => some []
  | id :: order, bases => do
    let (values, pending) ← takeBase id bases
    let rest ← orderBases order pending
    return (id, values) :: rest
  | [], _ :: _ => none

def fieldOffsets : Nat → Nat → List KBytes → List Nat
  | _, _, [] => []
  | slot, start, field :: rest =>
    (start + 16 - slot) :: fieldOffsets (slot + 4) (start + field.len) rest

/-- Use the existing dictionary field fragments, with the table 16 bytes
into each fragment. The vector and fragments follow the Schema table. -/
def schemaFrame (fields : List Field) : KBytes :=
  let fragments := fields.map fieldFragment
  let vectorEnd := 20 + 4 * fields.length
  let gap := Arrow.Writer.padding vectorEnd
  let offsets := fieldOffsets 20 (vectorEnd + gap) fragments
  let schema := words (halfwords 8 8 :: halfwords 0 4 :: 8 :: 4 :: fields.length :: offsets) ++
    (KBytes.zeros gap ++ fragments.foldr (· ++ ·) KBytes.empty)
  frame (messagePrefix 1 56 0 ++ schema) KBytes.empty

def schemaSize (fields : List Field) : Nat :=
  let vectorEnd := 20 + 4 * fields.length
  48 + vectorEnd + Arrow.Writer.padding vectorEnd + (fields.map fieldSize).sum

def recordInput (fields : List Field) (indices : RecordIndices) : Arrow.Writer.BatchInput :=
  ⟨(indices.headD []).length,
    fields.zipWith (fun field column => ⟨field.name, field.nullable, .int32 column⟩) indices⟩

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

/-- Charge Schema, the full bases, binding and EOS before any frames are
serialized. Return the remaining shared budgets for records and updates. -/
def checkBases (limits : Limits) (input : Input) : Except Error Budget := do
  let ipc := limits.stream.ipc
  if input.columns.isEmpty then throw .emptySchema
  if !(input.columns.drop ipc.fields).isEmpty then throw (.encoding (.wire (.limit .fields)))
  let fields := input.fields
  let width := fields.length
  let mut work ← debit .workLimit limits.work (schemaWork width)
  if !(decide (fields.map (·.id)).Nodup) then throw .duplicateId
  for field in fields do
    (checkId field.id).mapError .encoding
  let schemaBytes := schemaSize fields
  (checkMetadataSize ipc schemaBytes).mapError .encoding
  (checkMetadataSize ipc dictionarySize).mapError .encoding
  let mut wire ← debit .wireLimit limits.stream.wireBytes (8 + schemaBytes + 8)
  let mut entries := limits.stream.entries
  for (_, values) in input.columns do
    if !(values.drop entries).isEmpty then throw (.encoding .entryLimit)
    let batch := dictionaryInput values
    work ← debit .workLimit work (baseFrameWork width + batch.rowCount)
    (checkBody (forWidth limits width) batch).mapError .encoding
    wire ← debit .wireLimit wire (8 + dictionarySize + batch.bodySize)
    entries := entries - batch.rowCount
  let remaining ← debit .workLimit work (bindingWork width (limits.stream.entries - entries) + recordFrameWork width)
  return ⟨wire, remaining, entries, limits.stream.totalRows, ipc.batches⟩

def checkRecord (limits : Limits) (fields : List Field) (indices : RecordIndices)
    (budget : Budget) : Except Error Budget := do
  let width := fields.length
  if budget.records = 0 then throw (.encoding (.wire (.limit .batches)))
  if !(indices.drop width).isEmpty || indices.length ≠ width then
    throw (.encoding (.wire (.malformed .batchLayout)))
  if !((indices.headD []).drop budget.rows).isEmpty then
    throw (.encoding (.wire (.limit .totalRows)))
  let batch := recordInput fields indices
  let work ← debit .workLimit budget.work (recordFrameWork width + width * batch.rowCount)
  if indices.any (fun column => !(column.drop batch.rowCount).isEmpty) then
    throw (.encoding (.wire (.malformed .batchLayout)))
  let metadataBytes := batchSize width (2 * width)
  (checkMetadataSize limits.stream.ipc metadataBytes).mapError .encoding
  (Arrow.Writer.checkInput (recordLimits limits width) batch).mapError (.encoding ∘ .wire)
  let wire ← debit .wireLimit budget.wire (8 + metadataBytes + batch.bodySize)
  return { budget with wire, work, rows := budget.rows - batch.rowCount, records := budget.records - 1 }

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

def assemble (limits : Limits) (input : Input) (ordered : Bases) : Except Error KBytes := do
  let fields := input.fields
  let width := fields.length
  let first :: later ← baseFrames limits width ordered | throw .emptySchema
  let physical := fields.map Stream.Internal.indexField
  let records ← input.records.mapM fun indices =>
    (FileWriter.emitRecord (recordLimits limits width) physical (recordInput fields indices)).mapError
      (.encoding ∘ .wire)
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
