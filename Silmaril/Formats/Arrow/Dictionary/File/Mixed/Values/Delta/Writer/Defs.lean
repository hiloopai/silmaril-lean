module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer

open Stream.Mixed.Values (Bases Batch physical)
open Stream.Mixed.Signed.Writer (RecordColumn referenceBatchWith)
open Stream.Mixed.Values.Writer (FieldInput basesOf)
open Stream.Mixed.Values.Writer.Internal (Binding referenceBinding)
open Arrow.Writer (ColumnValues)

structure UpdateInput where
  id : Int
  delta : Bool
  values : ColumnValues

/-- Full bases follow schema order. The supplied appends follow those bases
in dictionary-footer order. Records follow their own supplied order and
can select any live index in the resulting dictionary for their field. -/
structure Input where
  columns : List FieldInput
  appends : List (Int × ColumnValues)
  records : List (List RecordColumn)

def Input.fields (input : Input) : List MixedValueField :=
  input.columns.map FieldInput.field

def Input.updates (input : Input) : List UpdateInput :=
  ((basesOf input.columns).map fun (id, base) => ⟨id, false, base⟩) ++
    (input.appends.map fun (id, values) => ⟨id, true, values⟩)

def Input.events (input : Input) : List Update :=
  input.updates.map fun update => ⟨update.id, update.delta, ⟨update.values.type, update.values.observe⟩⟩

def Input.dictionaries (input : Input) : Bases := replay input.events

def Input.finalBindings (input : Input) : Except Stream.Mixed.Values.Error (List Binding) :=
  (Stream.Mixed.Values.Internal.bindFields input.dictionaries input.fields).map (·.val.map Binding.ofReader)

/-- Reference expansion with the dictionary footer applied before all records. -/
def reference (input : Input) : Option (List Batch) := do
  let bindings ← input.finalBindings.toOption
  input.records.mapM (referenceBatchWith referenceBinding bindings)

inductive Error where
  | shape (cause : Stream.Mixed.Values.Writer.Error)
  | budget (cause : Stream.Many.Writer.Error)
  | update (cause : Many.Delta.Writer.Error)
  | deltaType (ordinal : Nat) (id : Int) (declared supplied : Arrow.FieldType)
  | binding (cause : Stream.Mixed.Values.Error)
  | readback (cause : Delta.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open File.Many.Writer.Internal (assembleFramesWith footerSizeFor reserveFooter streamLimits)
open File.Many.Delta.Writer.Internal (DictionaryCursor checkTypedUpdate)
open File.Writer.Internal (AssemblyOf typedDictionaryFrame)
open Stream.Many.Internal (bindingWork)
open Stream.Many.Writer.Internal (debit)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan emitRecord expandRecordsWith layoutError prepareRecordList)
open Stream.Mixed.Values.Writer.Internal (expandColumn prepareSchema schemaPayload schemaPayloadSize)

def checkUpdate (limits : File.Limits) (fields : List Field) (kinds : List (Int × Arrow.FieldType))
    (ordinal : Nat) (cursor : DictionaryCursor) (update : UpdateInput) : Except Error DictionaryCursor := do
  let some kind := kinds.lookup update.id | throw (.update (.dictionary ordinal (.unknownId update.id)))
  if update.delta && (kind != update.values.type) then
    throw (.deltaType ordinal update.id kind update.values.type)
  (checkTypedUpdate limits fields ordinal cursor update.id update.delta update.values).mapError .update

/-- Validate the entire footer plan and debit all budgets before packing
frames or constructing the final dictionaries. -/
def prepareWithWork (limits : Limits) (input : Input) : Except Error (List RecordPlan × Nat) := do
  let ipc := limits.many.file.ipc
  let shared := streamLimits limits.many
  let schema ← (prepareSchema shared input.columns).mapError .shape
  let fields := input.fields
  let width := fields.length
  let dictionaries := Stream.Mixed.Values.dictionaryFields fields
  if !(input.appends.drop limits.deltas).isEmpty then
    throw (.update (.dictionary (dictionaries.length + limits.deltas) .deltaLimit))
  if !(input.records.drop ipc.batches).isEmpty then
    throw (.budget (.encoding (.wire (.limit .batches))))
  let dictionaryCount := dictionaries.length + input.appends.length
  let recordCount := input.records.length
  let footerBytes := footerSizeFor (schemaPayloadSize fields) dictionaryCount recordCount
  let schema ← (reserveFooter ipc footerBytes schema).mapError .budget
  let work ← (debit .workLimit schema.work (Many.Internal.layoutWork (dictionaryCount + recordCount))).mapError .budget
  let initial := Many.Delta.Internal.initialBudget limits work
  let kinds := Values.Internal.declarations fields
  let narrow := Many.narrow limits.many width
  let mut cursor : DictionaryCursor := ⟨[], initial, schema.wire⟩
  for (update, ordinal) in input.updates.zipIdx do
    cursor ← checkUpdate narrow dictionaries kinds ordinal cursor update
  let work ← (debit .workLimit cursor.budget.work
    (bindingWork width (initial.entries - cursor.budget.entries))).mapError .budget
  let budget := { schema with work, wire := cursor.wire, entries := cursor.budget.entries }
  let (plans, checked) ← (prepareRecordList shared (fields.map physical) input.records 0 budget).mapError
    (.shape ∘ .shape)
  if limits.many.file.wireBytes - checked.wire ≥ 2^63 then throw (.shape (.shape layoutError))
  return (plans, checked.work)

def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan) :=
  (prepareWithWork limits input).map Prod.fst

def expectedRecords (bindings : List Binding) (records : List (List RecordColumn)) :
    Except Stream.Mixed.Values.Writer.Error (List Batch) :=
  expandRecordsWith expandColumn (.shape layoutError) bindings records 0

def assemble (limits : Limits) (input : Input) (plans : List RecordPlan) :
    Except Error (AssemblyOf MixedValueFileFooter) := do
  let fields := input.fields
  let narrow := Many.narrow limits.many fields.length
  let dictionaries ← input.updates.mapM fun update =>
    (typedDictionaryFrame narrow update.id update.delta update.values).mapError (.budget ∘ .encoding)
  let records ← (plans.mapM (emitRecord narrow.ipc)).mapError (.shape ∘ .shape)
  return assembleFramesWith (schemaPayload fields) (MixedValueFileFooter.mk fields) dictionaries records

def LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire)
    (plan : AssemblyOf MixedValueFileFooter) : Prop :=
  index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
    index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plans : List RecordPlan) (plan : AssemblyOf MixedValueFileFooter) (index : Index limits wire)
    (bindings : List Binding) (batches : List Batch),
    prepare limits input = .ok plans ∧ assemble limits input plans = .ok plan ∧ plan.bytes = wire ∧
    input.finalBindings = .ok bindings ∧ expectedRecords bindings input.records = .ok batches ∧
    Delta.readIndex limits wire = .ok index ∧ LayoutMatches index plan ∧
    index.footer.fields = input.fields ∧ index.events = input.events ∧ index.observe = ⟨batches, none⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} :=
  match prepared : prepare limits input with
  | .error cause => .error cause
  | .ok plans =>
    match bound : input.finalBindings with
    | .error cause => .error (.binding cause)
    | .ok bindings =>
      match expanded : expectedRecords bindings input.records with
      | .error cause => .error (.shape cause)
      | .ok batches =>
        match assembled : assemble limits input plans with
        | .error cause => .error cause
        | .ok plan =>
          match checked : Delta.readIndex limits plan.bytes with
          | .error cause => .error (.readback cause)
          | .ok index =>
            if exact : (index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
                index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
                index.footer.fields = input.fields ∧ index.events = input.events ∧ index.observe = ⟨batches, none⟩ then
              .ok ⟨plan.bytes, plans, plan, index, bindings, batches, prepared, assembled, rfl,
                bound, expanded, checked, exact⟩
            else .error .readbackMismatch

end Internal

/-- Emit full typed bases, caller-ordered appends and caller-ordered
records, returning bytes after exact checked indexed readback. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer
