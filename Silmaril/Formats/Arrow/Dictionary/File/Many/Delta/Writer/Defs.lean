module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream (DictionaryValues)
open Stream.Many (Bases Batch)
open Stream.Many.Writer (RecordIndices)

/-- Provide one full base per schema field. All appends follow the bases in
the supplied order. Records address the resulting dictionaries. -/
structure Input where
  columns : List (Field × DictionaryValues)
  appends : List (Int × DictionaryValues)
  records : List RecordIndices

def Input.fields (input : Input) : List Field := input.columns.map Prod.fst

def Input.baseEvents (input : Input) : List Update :=
  input.columns.map fun (field, values) => ⟨field.id, false, values⟩

def Input.appendEvents (input : Input) : List Update :=
  input.appends.map fun (id, values) => ⟨id, true, values⟩

def Input.events (input : Input) : List Update :=
  input.baseEvents ++ input.appendEvents

def Input.dictionaries (input : Input) : Bases := replay input.events

def Input.finalColumns (input : Input) : Option (List (Field × DictionaryValues)) :=
  let dictionaries := input.dictionaries
  input.fields.mapM fun field => (dictionaries.lookup field.id).map (field, ·)

inductive Error where
  | shape (cause : Stream.Many.Writer.Error)
  | dictionary (ordinal : Nat) (cause : UpdateError)
  | readback (cause : Delta.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def reference (input : Input) : Option (List Batch) := do
  let columns ← input.finalColumns
  input.records.mapM (Stream.Many.Writer.referenceBatch (columns.map Prod.snd))

namespace Internal

open Stream.Many.Writer.Internal (checkBaseSchema checkRecord debit expandRecords recordFrames)
open Stream.Many.Internal (baseFrameWork bindingWork)
open File.Writer.Internal (AssemblyOf checkBody checkMetadataSize dictionaryFrame typedDictionaryInput dictionarySizeFor)
open Many.Writer.Internal (assembleFrames footerSizeWith streamLimits)
open Delta.Internal (Budget advanceSizes initialBudget previousSize)

structure DictionaryCursor where
  sizes : List (Int × Nat)
  budget : Budget
  wire : Nat

/-- Check the shared file-update budgets before measuring or serializing a
typed dictionary body. The caller checks its value layout against the schema. -/
def checkTypedUpdate (limits : File.Limits) (fields : List Field) (ordinal : Nat)
    (cursor : DictionaryCursor) (id : Int) (delta : Bool) (values : Arrow.Writer.ColumnValues) :
    Except Error DictionaryCursor := do
  let refuse := Error.dictionary ordinal
  let old ← (previousSize fields cursor.sizes id delta).mapError refuse
  let budget := cursor.budget
  let frameWork := baseFrameWork limits.ipc.fields
  -- Bound traversal of caller-supplied cells before measuring UTF-8 sizes.
  let cap := min limits.ipc.rows (min (min budget.entries budget.decoded)
    (min (budget.copies - old) (budget.work - frameWork - old)))
  let exceeds := match values with
    | .int32 cells => !(cells.drop cap).isEmpty
    | .utf8 cells => !(cells.drop cap).isEmpty
  let count := if exceeds then cap + 1 else values.length
  if count > limits.ipc.rows then throw (.shape (.encoding (.wire (.limit .rows))))
  let size := old + count
  let budget ← (budget.debit delta 0 count size frameWork).mapError refuse
  let metadataBytes := dictionarySizeFor values.type
  (checkMetadataSize limits.ipc metadataBytes).mapError (.shape ∘ .encoding)
  let batch := typedDictionaryInput values
  (checkBody limits batch).mapError (.shape ∘ .encoding)
  let bytes := batch.bodySize
  let budget ← (budget.debitBytes bytes).mapError refuse
  let wire ← (debit .wireLimit cursor.wire (8 + metadataBytes + bytes)).mapError .shape
  return ⟨advanceSizes cursor.sizes id delta size, budget, wire⟩

def checkUpdate (limits : File.Limits) (fields : List Field) (ordinal : Nat)
    (cursor : DictionaryCursor) (update : Update) : Except Error DictionaryCursor :=
  checkTypedUpdate limits fields ordinal cursor update.id update.delta (.utf8 update.values)

/-- Validate and charge every planned dictionary and record block before
constructing the final dictionaries or serializing any frames. -/
def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  let ipc := limits.many.file.ipc
  let shared := streamLimits limits.many
  let schema ← (checkBaseSchema shared input.columns).mapError .shape
  let fields := input.fields
  let width := fields.length
  if !(input.appends.drop limits.deltas).isEmpty then
    throw (.dictionary (width + limits.deltas) .deltaLimit)
  if !(input.records.drop ipc.batches).isEmpty then throw (.shape (.encoding (.wire (.limit .batches))))
  let dictionaryCount := width + input.appends.length
  let recordCount := input.records.length
  let footerBytes := footerSizeWith fields dictionaryCount recordCount
  (checkMetadataSize ipc footerBytes).mapError (.shape ∘ .encoding)
  let wire ← (debit .wireLimit schema.wire (8 + footerBytes + 10)).mapError .shape
  let work ← (debit .workLimit schema.work (Many.Internal.layoutWork (dictionaryCount + recordCount))).mapError .shape
  let initial := initialBudget limits work
  let mut cursor : DictionaryCursor := ⟨[], initial, wire⟩
  for (update, ordinal) in input.events.zipIdx do
    cursor ← checkUpdate (Many.narrow limits.many width) fields ordinal cursor update
  let work ← (debit .workLimit cursor.budget.work
    (bindingWork width (initial.entries - cursor.budget.entries))).mapError .shape
  let mut budget := { schema with wire := cursor.wire, work, entries := cursor.budget.entries }
  for record in input.records do
    budget ← (checkRecord shared fields record budget).mapError .shape
  if limits.many.file.wireBytes - budget.wire ≥ 2^63 then
    throw (.shape (.encoding (.wire (.malformed .batchLayout))))

def assemble (limits : Limits) (input : Input) : Except Error (AssemblyOf ManyFileFooter) := do
  let fields := input.fields
  let narrow := Many.narrow limits.many fields.length
  let dictionaries ← input.events.mapM fun update =>
    (dictionaryFrame narrow update.id update.delta update.values).mapError (.shape ∘ .encoding)
  let records ← (recordFrames (streamLimits limits.many) fields input.records).mapError .shape
  return assembleFrames fields dictionaries records

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (columns : List (Field × DictionaryValues)) (batches : List Batch) (index : Index limits wire),
    input.finalColumns = some columns ∧
    expandRecords (columns.map fun (field, values) => (field, values.toArray)) 0 input.records = .ok batches ∧
    Delta.readIndex limits wire = .ok index ∧ index.footer.fields = input.fields ∧
    index.events = input.events ∧ index.observe = ⟨batches, none⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match bindings : input.finalColumns with
  | none => throw .readbackMismatch
  | some columns =>
    match expanded : expandRecords (columns.map fun (field, values) => (field, values.toArray)) 0 input.records with
    | .error cause => throw (.shape cause)
    | .ok batches =>
      let plan ← assemble limits input
      match checked : Delta.readIndex limits plan.bytes with
      | .error cause => throw (.readback cause)
      | .ok index =>
        if exact : (index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
            index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
            index.footer.fields = input.fields ∧ index.events = input.events ∧ index.observe = ⟨batches, none⟩ then
          return ⟨plan.bytes, columns, batches, index, bindings, expanded, checked, exact.2⟩
        else
          throw .readbackMismatch

end Internal

/-- Emit full bases, then caller-ordered appends, then caller-ordered
records. Return bytes after exact indexed readback against the final dictionaries. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer
