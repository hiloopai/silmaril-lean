module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values

open Many.Internal (BasePass BaseStep Cursor baseFrameWork bindingWork forWidth readBasesWith
  readBaseBodyWith nextBaseWith recordFrameWork schemaWork)
open Signed.Internal (RecordStep fail finish)

abbrev Limits := Many.Limits
abbrev Error := Signed.Error
abbrev Termination := Signed.Termination

/-- The declared value type is retained for empty and all-null bases too. -/
structure TypedColumn where
  kind : Arrow.FieldType
  cells : Column
  deriving DecidableEq, Repr

def CellHasType (kind : Arrow.FieldType) : Option Value → Prop
  | none => True
  | some (.int32 _) => kind = .int32
  | some (.utf8 _) => kind = .utf8

abbrev Bases := List (Int × TypedColumn)

inductive ObservedColumn where
  | plain (values : Column)
  | dictionary (indices : Signed.Indices) (values : TypedColumn)
  deriving DecidableEq, Repr

abbrev Batch := List ObservedColumn

structure Trace where
  fields : List MixedValueField
  bases : Bases
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

def physical : MixedValueField → SignedMixedField
  | .plain field => .plain field
  | .dictionary field _ index => .dictionary field index.width

def arity (field : MixedValueField) : Nat := Signed.arity (physical field)

def bufferIndex (fields : List MixedValueField) (position : Nat) : Nat :=
  Signed.bufferIndex (fields.map physical) position

def rowWork (fields : List MixedValueField) : Nat := Signed.rowWork (fields.map physical)

def dictionaryFields (fields : List MixedValueField) : List Field :=
  fields.filterMap MixedValueField.dictionary?

def baseDeclarations (fields : List MixedValueField) : List (Field × Arrow.FieldType) :=
  fields.filterMap fun
    | .plain _ => none
    | .dictionary field kind _ => some (field, kind)

def baseField (kind : Arrow.FieldType) : Arrow.Field := ⟨"", true, kind⟩

namespace Internal

def readBase (limits : Stream.Limits) (input : KBytes) (offset : Nat)
    (message : BatchMessage) (kind : Arrow.FieldType) : Except Stream.Error TypedColumn :=
  (Stream.Internal.readColumn limits input offset message (baseField kind)).map (TypedColumn.mk kind)

def nextBase (limits : Stream.Limits) (input : KBytes) (fields : List MixedValueField)
    (seen : Bases) (missing entries : Nat) (cursor : Cursor) : Except Many.Error (BaseStep TypedColumn) :=
  nextBaseWith limits input (baseDeclarations fields) (·.1.id) seen missing cursor fun (_, kind) size message id delta =>
    readBaseBodyWith limits cursor entries size message id delta (fun offset =>
      readBase limits input offset message kind)

inductive Binding (bases : Bases) where
  | plain (field : Arrow.Field)
  | dictionary (field : Field) (kind : Arrow.FieldType) (index : DictionaryIndexType)
      (cells : Array (Option Value)) (found : bases.lookup field.id = some ⟨kind, cells.toList⟩)

def Binding.field {bases : Bases} : Binding bases → MixedValueField
  | .plain field => .plain field
  | .dictionary field kind index .. => .dictionary field kind index

def bindField (bases : Bases) (field : MixedValueField) :
    Except Error {binding : Binding bases // binding.field = field} :=
  match field with
  | .plain plain => .ok ⟨.plain plain, rfl⟩
  | .dictionary dict kind index =>
    match found : bases.lookup dict.id with
    | none => .error (.stream (.missingBase dict.id))
    | some values =>
      if agrees : values.kind = kind then
        .ok ⟨.dictionary dict kind index values.cells.toArray (by
          simpa only [List.toList_toArray, ← agrees] using
            (show bases.lookup dict.id = some ⟨values.kind, values.cells⟩ from found)), rfl⟩
      else .error (.stream (.frame (.body (.malformed .batchLayout))))

def bindFields (bases : Bases) : (fields : List MixedValueField) →
    Except Error {bindings : List (Binding bases) // bindings.map Binding.field = fields}
  | [] => .ok ⟨[], rfl⟩
  | field :: fields => do
    let binding ← bindField bases field
    let rest ← bindFields bases fields
    return ⟨binding.val :: rest.val, by simp [binding.property, rest.property]⟩

def prepare (fields : List MixedValueField) (bases : Bases) (cursor : Cursor) (entriesUsed : Nat) :
    Except Error ({bindings : List (Binding bases) // bindings.map Binding.field = fields} × Cursor) := do
  let work := bindingWork fields.length entriesUsed
  if work > cursor.work then throw (.stream .workLimit)
  return (← bindFields bases fields, { cursor with work := cursor.work - work })

def readFieldUsing {bases : Bases} {α : Type} (bytes : α → KBytes) (position : Nat)
    (node : FieldNode) (descriptors : List α) : Binding bases → Except Error ObservedColumn
  | .plain field => do
    let some (buffers, []) := Body.nextColumnUsing bytes field.type descriptors
      | throw (.column position (.malformed .batchLayout))
    return .plain (← (Body.readColumn node buffers).mapError (.column position))
  | .dictionary field kind index cells _ => do
    let [bitmap, data] := descriptors | throw (.column position (.malformed .batchLayout))
    let indices ← (Signed.readIndicesWith index.signed index.width node
      (bytes bitmap) (bytes data)).mapError (.column position)
    let values ← (Signed.expandFrom cells 0 indices).mapError (.index position field.id)
    return .dictionary indices ⟨kind, values⟩

def readField {bases : Bases} (body : KBytes) := readFieldUsing (bases := bases) (Body.sliceBuffer body)

def readColumnsUsing {bases : Bases} {α : Type} (bytes : α → KBytes) :
    Nat → List (Binding bases) → List FieldNode → List α → Except Error Batch
  | _, [], [], [] => .ok []
  | position, binding :: bindings, node :: nodes, descriptors => do
    let count := arity binding.field
    let column ← readFieldUsing bytes position node (descriptors.take count) binding
    let rest ← readColumnsUsing bytes (position + 1) bindings nodes (descriptors.drop count)
    return column :: rest
  | position, _, _, _ => .error (.column position (.malformed .batchLayout))

def readColumns {bases : Bases} (body : KBytes) := readColumnsUsing (bases := bases) (Body.sliceBuffer body)

def decodeRecord (limits : Stream.Limits) (input : KBytes) (start : Nat) {bases : Bases}
    (bindings : List (Binding bases)) (message : BatchMessage) : Except Error Batch :=
  Signed.Internal.decodeRecordWith limits input start
    (bindings.map (Signed.layoutField ∘ physical ∘ Binding.field))
    (fun body => readColumns body 0 bindings) message

def nextRecord (limits : Stream.Limits) (input : KBytes) {bases : Bases}
    (bindings : List (Binding bases)) :=
  Signed.Internal.nextRecordWith limits input bases (fun start => decodeRecord limits input start bindings)

def afterBases (limits : Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn) : List Batch × Termination :=
  match pass.failure with
  | some cause => ([], fail pass.cursor (.stream cause))
  | none =>
    match prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => ([], fail pass.cursor cause)
    | .ok (bindings, next) =>
      Signed.Internal.readRecordsWith input (nextRecord (forWidth limits fields.length) input bindings.val
        (rowWork fields)) limits.stream.ipc.batches limits.stream.totalRows next

end Internal

/-- Read a bounded, uncompressed flat V5 stream with plain Utf8/Int32 and
Utf8/Int32 dictionary values. Each declared ID has one full base. Dictionary
indices retain their own validity separately from the selected values. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith readMixedValueFields dictionaryFields limits input
  let pass := readBasesWith (Internal.nextBase (forWidth limits fields.length) input fields)
    (dictionaryFields fields).length limits.stream.entries cursor []
  let (batches, stop) := Internal.afterBases limits input fields pass
  return ⟨fields, pass.seen.reverse, batches, stop⟩

def ColumnWireUsing {α : Type} (bases : Bases) (bytes : α → KBytes)
    (field : MixedValueField) (node : FieldNode) (descriptors : List α) (observed : ObservedColumn) : Prop :=
  match field, observed with
  | .plain field, .plain values =>
    ∃ buffers, Body.nextColumnUsing bytes field.type descriptors = some (buffers, []) ∧
      Body.ColumnWire node buffers values
  | .dictionary field kind index, .dictionary indices values =>
    ∃ bitmap data cells, descriptors = [bitmap, data] ∧ bases.lookup field.id = some ⟨kind, cells⟩ ∧
      Signed.IndexColumnWireWith index.signed index.width node (bytes bitmap) (bytes data) indices ∧
      values.kind = kind ∧ Signed.referenceExpand cells indices = some values.cells
  | _, _ => False

def ColumnWire (bases : Bases) (body : KBytes) := ColumnWireUsing bases (Body.sliceBuffer body)

inductive ColumnsWireUsing {α : Type} (bases : Bases) (bytes : α → KBytes) :
    List MixedValueField → List FieldNode → List α → Batch → Prop
  | nil : ColumnsWireUsing bases bytes [] [] [] []
  | cons {field fields node nodes descriptors observed columns}
      (column : ColumnWireUsing bases bytes field node (descriptors.take (arity field)) observed)
      (rest : ColumnsWireUsing bases bytes fields nodes (descriptors.drop (arity field)) columns) :
      ColumnsWireUsing bases bytes (field :: fields) (node :: nodes) descriptors (observed :: columns)

inductive ColumnsWire (bases : Bases) (body : KBytes) :
    List MixedValueField → List FieldNode → List Buffer → Batch → Prop
  | nil : ColumnsWire bases body [] [] [] []
  | cons {field fields node nodes descriptors observed columns}
      (column : ColumnWire bases body field node (descriptors.take (arity field)) observed)
      (rest : ColumnsWire bases body fields nodes (descriptors.drop (arity field)) columns) :
      ColumnsWire bases body (field :: fields) (node :: nodes) descriptors (observed :: columns)

def RecordWire (input : KBytes) (start : Nat) (fields : List MixedValueField) (bases : Bases)
    (message : BatchMessage) (batch : Batch) : Prop :=
  ∃ body, body.len = message.bodyLength ∧
    body.toList = (input.toList.drop start).take message.bodyLength ∧
    message.metadata.Fits (fields.map (Signed.layoutField ∘ physical)) body.len ∧
    ColumnsWire bases body fields message.metadata.nodes message.metadata.buffers batch

structure BaseWire (limits : Stream.Limits) (input : KBytes) (fields : List MixedValueField)
    (seen : Bases) (cursor : Cursor) (entries : Nat) (base : BaseStep TypedColumn) : Prop where
  declared : ∃ field, (field, base.values.kind) ∈ baseDeclarations fields ∧ field.id = base.id
  fresh : seen.lookup base.id = none
  frame : ∃ size message,
    MessageWire limits input cursor.offset size message ∧ message.kind = .dictionary base.id false ∧
    Stream.ColumnWire input (cursor.offset + 8 + size) message (baseField base.values.kind) base.values.cells ∧
    message.metadata.rowCount ≤ entries ∧ base.entries = entries - message.metadata.rowCount ∧
    baseFrameWork limits.ipc.fields + message.metadata.rowCount ≤ cursor.work ∧
    base.next = cursor.advance size message.bodyLength
      (baseFrameWork limits.ipc.fields + message.metadata.rowCount)

inductive BasesWire (limits : Stream.Limits) (input : KBytes) (fields : List MixedValueField) :
    Nat → Nat → Cursor → Bases → BasePass TypedColumn → Prop
  | complete {entries cursor seen} :
      BasesWire limits input fields 0 entries cursor seen ⟨seen, cursor, entries, none⟩
  | failed {fuel entries cursor seen cause}
      (failure : Internal.nextBase limits input fields seen (fuel + 1) entries cursor = .error cause) :
      BasesWire limits input fields (fuel + 1) entries cursor seen ⟨seen, cursor, entries, some cause⟩
  | base {fuel entries cursor seen accepted pass}
      (original : BaseWire limits input fields seen cursor entries accepted)
      (rest : BasesWire limits input fields fuel accepted.entries accepted.next
        ((accepted.id, accepted.values) :: seen) pass) :
      BasesWire limits input fields (fuel + 1) entries cursor seen pass

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Internal (Binding)

inductive FirstFieldFailure {bases : Bases} (body : KBytes) :
    Nat → List (Binding bases) → List FieldNode → List Buffer → Error → Prop
  | here {position binding bindings node nodes descriptors error}
      (failed : Internal.readField body position node (descriptors.take (arity binding.field)) binding = .error error) :
      FirstFieldFailure body position (binding :: bindings) (node :: nodes) descriptors error
  | later {position binding bindings node nodes descriptors observed error}
      (accepted : ColumnWire bases body binding.field node (descriptors.take (arity binding.field)) observed)
      (rest : FirstFieldFailure body (position + 1) bindings nodes (descriptors.drop (arity binding.field)) error) :
      FirstFieldFailure body position (binding :: bindings) (node :: nodes) descriptors error
  | missingNode {position binding bindings descriptors} :
      FirstFieldFailure body position (binding :: bindings) [] descriptors (.column position (.malformed .batchLayout))
  | extraNode {position node nodes descriptors} :
      FirstFieldFailure body position [] (node :: nodes) descriptors (.column position (.malformed .batchLayout))
  | extraBuffer {position buffer buffers} :
      FirstFieldFailure body position [] [] (buffer :: buffers) (.column position (.malformed .batchLayout))

def RecordStepWire (limits : Stream.Limits) (input : KBytes) (fields : List MixedValueField)
    (bases : Bases) (perRow : Nat) (cursor : Cursor) (rows : Nat) (accepted : RecordStep Batch) : Prop :=
  ∃ size message, MessageWire limits input cursor.offset size message ∧ message.kind = .record ∧
    RecordWire input (cursor.offset + 8 + size) fields bases message accepted.batch ∧
    message.metadata.rowCount ≤ rows ∧ accepted.rows = rows - message.metadata.rowCount ∧
    recordFrameWork limits.ipc.fields + perRow * message.metadata.rowCount ≤ cursor.work ∧
    accepted.next = cursor.advance size message.bodyLength
      (recordFrameWork limits.ipc.fields + perRow * message.metadata.rowCount)

inductive RecordsWire (limits : Stream.Limits) (input : KBytes) {bases : Bases}
    (bindings : List (Binding bases)) (perRow : Nat) : Nat → Nat → Cursor → List Batch → Termination → Prop
  | failed {fuel rows cursor cause}
      (failure : Internal.nextRecord limits input bindings perRow fuel rows cursor = .error cause) :
      RecordsWire limits input bindings perRow fuel rows cursor [] (fail cursor cause)
  | marker {fuel rows cursor} (wire : EnvelopeWire limits.ipc input.toList cursor.offset .eos) :
      RecordsWire limits input bindings perRow fuel rows cursor [] (finish input cursor)
  | record {fuel rows cursor accepted batches stop}
      (original : RecordStepWire limits input (bindings.map Binding.field) bases perRow cursor rows accepted)
      (rest : RecordsWire limits input bindings perRow fuel accepted.rows accepted.next batches stop) :
      RecordsWire limits input bindings perRow (fuel + 1) rows cursor (accepted.batch :: batches) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn) (batches : List Batch) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => batches = [] ∧ stop = fail pass.cursor (.stream cause)
  | none =>
    match Internal.prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => batches = [] ∧ stop = fail pass.cursor cause
    | .ok (bindings, next) =>
      RecordsWire (forWidth limits fields.length) input bindings.val (rowWork fields) limits.stream.ipc.batches
        limits.stream.totalRows next batches stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readMixedValueFields limits.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.work ∧
    BasesWire (forWidth limits trace.fields.length) input trace.fields
      (dictionaryFields trace.fields).length limits.stream.entries
      ⟨0, 8 + size, limits.work - schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧
    AfterBasesWire limits input trace.fields pass trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values
