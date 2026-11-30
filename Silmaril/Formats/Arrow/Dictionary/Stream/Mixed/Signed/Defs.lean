module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed

abbrev Limits := Many.Limits
abbrev Indices := List (Option Int)

structure DictionaryBatch where
  indices : Indices
  values : DictionaryValues
  deriving DecidableEq, Repr

inductive ObservedColumn where
  | plain (values : Column)
  | dictionary (batch : DictionaryBatch)
  deriving DecidableEq, Repr

abbrev Batch := List ObservedColumn

inductive IndexError where
  | negative (row : Nat) (index : Int)
  | outOfBounds (row index size : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | stream (cause : Many.Error)
  | column (field : Nat) (cause : Arrow.Error)
  | index (field : Nat) (id : Int) (cause : IndexError)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  fields : List SignedMixedField
  bases : Many.Bases
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

def dictionaryFields (fields : List SignedMixedField) : List Field :=
  fields.filterMap SignedMixedField.dictionary?

/-- The layout checker uses names, nullability and buffer counts. The
dictionary index payload width is checked separately from this projection. -/
def layoutField : SignedMixedField → Arrow.Field
  | .plain field => field
  | .dictionary field _ => ⟨field.name, field.nullable, .int32⟩

def arity (field : SignedMixedField) : Nat := (layoutField field).type.bufferCount

def bufferIndex : List SignedMixedField → Nat → Nat
  | field :: rest, index + 1 => arity field + bufferIndex rest index
  | _, _ => 0

def rowWork (fields : List SignedMixedField) : Nat :=
  fields.length + (fields.map fun
    | .plain _ => 0
    | .dictionary _ width => width.bytes).sum

def signBit (width : IndexWidth) : Nat := 2 ^ (8 * width.bytes - 1)

def signedWord (width : IndexWidth) (word : Nat) : Int :=
  if word < signBit width then Int.ofNat word
  else Int.ofNat word - Int.ofNat (2 * signBit width)

def indexValue (signed : Bool) (width : IndexWidth) (word : Nat) : Int :=
  if signed then signedWord width word else Int.ofNat word

def BitmapExtent (bitmap : KBytes) (node : FieldNode) : Prop :=
  bitmap.len = (node.length + 7) / 8 ∨ (bitmap.len = 0 ∧ node.nullCount = 0)

instance (bitmap : KBytes) (node : FieldNode) : Decidable (BitmapExtent bitmap node) := by
  unfold BitmapExtent
  infer_instance

def readIndexCellWith (signed : Bool) (width : IndexWidth) (bitmap data : KBytes) (row : Nat) :
    Except Arrow.Error (Option Int) := do
  let some valid := Body.validAt bitmap row | throw (.malformed .validityBitmap)
  let some word := data.readLE (width.bytes * row) width.bytes | throw (.malformed .bodyValues)
  if word ≥ 2 * signBit width then .error (.malformed .bodyValues)
  else .ok (if valid then some (indexValue signed width word) else none)

def readIndexCell := readIndexCellWith true

def readIndicesWith (signed : Bool) (width : IndexWidth) (node : FieldNode) (bitmap data : KBytes) :
    Except Arrow.Error Indices :=
  if ¬ BitmapExtent bitmap node then .error (.malformed .validityBitmap)
  else if data.len ≠ width.bytes * node.length then .error (.malformed .bodyValues)
  else do
    let indices ← (List.range node.length).mapM (readIndexCellWith signed width bitmap data)
    if indices.countP Option.isNone ≠ node.nullCount then .error (.malformed .validityBitmap)
    else .ok indices

def readIndices := readIndicesWith true

def IndexCellWireWith (signed : Bool) (width : IndexWidth) (bitmap data : KBytes) (row : Nat)
    (index : Option Int) : Prop :=
  ∃ valid word, Body.validAt bitmap row = some valid ∧
    data.readLE (width.bytes * row) width.bytes = some word ∧ word < 2 * signBit width ∧
    index = (if valid then some (indexValue signed width word) else none)

def IndexCellWire := IndexCellWireWith true

def IndexCellsWireWith (signed : Bool) (width : IndexWidth) (bitmap data : KBytes) : List Nat → Indices → Prop
  | [], [] => True
  | row :: rows, index :: indices =>
    IndexCellWireWith signed width bitmap data row index ∧ IndexCellsWireWith signed width bitmap data rows indices
  | _, _ => False

def IndexCellsWire := IndexCellsWireWith true

def IndexColumnWireWith (signed : Bool) (width : IndexWidth) (node : FieldNode) (bitmap data : KBytes)
    (indices : Indices) : Prop :=
  BitmapExtent bitmap node ∧ data.len = width.bytes * node.length ∧
    IndexCellsWireWith signed width bitmap data (List.range node.length) indices ∧
    indices.countP Option.isNone = node.nullCount

def IndexColumnWire := IndexColumnWireWith true

def referenceCell {α : Type} (base : List (Option α)) : Option Int → Option (Option α)
  | none => some none
  | some index => if index < 0 then none else base[index.toNat]?

def referenceExpand {α : Type} (base : List (Option α)) (indices : Indices) : Option (List (Option α)) :=
  indices.mapM (referenceCell base)

def expandCell {α : Type} (base : Array (Option α)) (row : Nat) : Option Int → Except IndexError (Option α)
  | none => .ok none
  | some index =>
    if index < 0 then .error (.negative row index)
    else
      match base[index.toNat]? with
      | none => .error (.outOfBounds row index.toNat base.size)
      | some value => .ok value

def expandFrom {α : Type} (base : Array (Option α)) (row : Nat) (indices : Indices) :
    Except IndexError (List (Option α)) :=
  (indices.zipIdx row).mapM fun (index, position) => expandCell base position index

def ColumnWireFor (indexWire : IndexWidth → FieldNode → KBytes → KBytes → Indices → Prop)
    (bases : Many.Bases) (body : KBytes) (field : SignedMixedField)
    (node : FieldNode) (descriptors : List Buffer) (observed : ObservedColumn) : Prop :=
  match field, observed with
  | .plain field, .plain values =>
    ∃ buffers, Body.nextColumn body field.type descriptors = some (buffers, []) ∧
      Body.ColumnWire node buffers values
  | .dictionary field width, .dictionary batch =>
    ∃ bitmap data base, descriptors = [bitmap, data] ∧ bases.lookup field.id = some base ∧
      indexWire width node (Body.sliceBuffer body bitmap) (Body.sliceBuffer body data) batch.indices ∧
      referenceExpand base batch.indices = some batch.values
  | _, _ => False

def ColumnWireWith (signed : Bool) := ColumnWireFor (IndexColumnWireWith signed)

def ColumnWire := ColumnWireFor IndexColumnWire

inductive ColumnsWire (bases : Many.Bases) (body : KBytes) :
    List SignedMixedField → List FieldNode → List Buffer → Batch → Prop
  | nil : ColumnsWire bases body [] [] [] []
  | cons {field fields node nodes descriptors observed columns}
      (column : ColumnWire bases body field node (descriptors.take (arity field)) observed)
      (rest : ColumnsWire bases body fields nodes (descriptors.drop (arity field)) columns) :
      ColumnsWire bases body (field :: fields) (node :: nodes) descriptors (observed :: columns)

def RecordWire (input : KBytes) (start : Nat) (fields : List SignedMixedField) (bases : Many.Bases)
    (message : BatchMessage) (batch : Batch) : Prop :=
  ∃ body, body.len = message.bodyLength ∧
    body.toList = (input.toList.drop start).take message.bodyLength ∧
    message.metadata.Fits (fields.map layoutField) body.len ∧
    ColumnsWire bases body fields message.metadata.nodes message.metadata.buffers batch

namespace Internal

open Many.Internal (BasePass Cursor bindingWork forWidth nextRecordFrame readBases recordFrameWork)

def fail (cursor : Cursor) (cause : Error) : Termination :=
  .failed cursor.ordinal cursor.offset cause

def finish (input : KBytes) (cursor : Cursor) : Termination :=
  if cursor.offset + 8 = input.len then .eos cursor.offset
  else fail cursor (.stream (.frame .trailingBytes))

inductive Binding (bases : Many.Bases) where
  | plain (field : Arrow.Field)
  | dictionary (field : Field) (width : IndexWidth) (entries : Array (Option String))
      (lookup : bases.lookup field.id = some entries.toList)

def Binding.field {bases : Many.Bases} : Binding bases → SignedMixedField
  | .plain field => .plain field
  | .dictionary field width .. => .dictionary field width

def bindField (bases : Many.Bases) (field : SignedMixedField) :
    Except Many.Error {binding : Binding bases // binding.field = field} :=
  match field with
  | .plain field => .ok ⟨.plain field, rfl⟩
  | .dictionary field width =>
    match found : bases.lookup field.id with
    | none => .error (.missingBase field.id)
    | some cells =>
      .ok ⟨.dictionary field width cells.toArray (by simpa only [List.toList_toArray] using found), rfl⟩

def bindFields (bases : Many.Bases) : (fields : List SignedMixedField) →
    Except Many.Error {bindings : List (Binding bases) // bindings.map Binding.field = fields}
  | [] => .ok ⟨[], rfl⟩
  | field :: fields => do
    let binding ← bindField bases field
    let rest ← bindFields bases fields
    return ⟨binding.val :: rest.val, by simp [binding.property, rest.property]⟩

def prepare (fields : List SignedMixedField) (bases : Many.Bases) (cursor : Cursor) (entriesUsed : Nat) :
    Except Many.Error ({bindings : List (Binding bases) // bindings.map Binding.field = fields} × Cursor) := do
  let work := bindingWork fields.length entriesUsed
  if work > cursor.work then throw .workLimit
  return (← bindFields bases fields, { cursor with work := cursor.work - work })

def readFieldWith {bases : Many.Bases} (signed : Bool) (body : KBytes) (position : Nat) (node : FieldNode)
    (descriptors : List Buffer) : Binding bases → Except Error ObservedColumn
  | .plain field => do
    let some (buffers, []) := Body.nextColumn body field.type descriptors
      | throw (.column position (.malformed .batchLayout))
    return .plain (← (Body.readColumn node buffers).mapError (.column position))
  | .dictionary field width entries _ => do
    let [bitmap, data] := descriptors | throw (.column position (.malformed .batchLayout))
    let indices ← (readIndicesWith signed width node (Body.sliceBuffer body bitmap) (Body.sliceBuffer body data)).mapError
      (.column position)
    let values ← (expandFrom entries 0 indices).mapError (.index position field.id)
    return .dictionary ⟨indices, values⟩

def readField {bases : Many.Bases} := @readFieldWith bases true

def readColumnsWith {bases : Many.Bases} {α : Type} (resolve : α → Binding bases × Bool) (body : KBytes) :
    Nat → List α → List FieldNode → List Buffer → Except Error Batch
  | _, [], [], [] => .ok []
  | position, binding :: bindings, node :: nodes, descriptors => do
    let (physical, signed) := resolve binding
    let count := arity physical.field
    let column ← readFieldWith signed body position node (descriptors.take count) physical
    let columns ← readColumnsWith resolve body (position + 1) bindings nodes (descriptors.drop count)
    return column :: columns
  | position, _, _, _ => .error (.column position (.malformed .batchLayout))

def readColumns {bases : Many.Bases} := readColumnsWith (fun binding : Binding bases => (binding, true))

def decodeRecordWith {α : Type} (limits : Stream.Limits) (input : KBytes) (start : Nat)
    (fields : List Arrow.Field) (read : KBytes → List FieldNode → List Buffer → Except Error α)
    (message : BatchMessage) : Except Error α := do
  let body ← (readBody limits.ipc input start message.bodyLength).mapError (.stream ∘ .frame ∘ .body)
  let frame ← (validateBatch fields message.metadata body).mapError (.stream ∘ .frame ∘ .body)
  read body frame.metadata.nodes frame.metadata.buffers

def decodeRecord (limits : Stream.Limits) (input : KBytes) (start : Nat) {bases : Many.Bases}
    (bindings : List (Binding bases)) (message : BatchMessage) : Except Error Batch :=
  decodeRecordWith limits input start (bindings.map (layoutField ∘ Binding.field))
    (fun body => readColumns body 0 bindings) message

structure RecordStep (α : Type := Batch) (σ : Type := Cursor) where
  batch : α
  rows : Nat
  next : σ

def nextRecordWith {α β : Type} (limits : Stream.Limits) (input : KBytes) (bases : List (Int × β))
    (decode : Nat → BatchMessage → Except Error α) (perRow fuel rows : Nat) (cursor : Cursor) :
    Except Error (Option (RecordStep α)) := do
  let some (size, message) ← (nextRecordFrame limits input bases fuel cursor).mapError .stream
    | return none
  let count := message.metadata.rowCount
  let work := recordFrameWork limits.ipc.fields + perRow * count
  if count > rows then throw (.stream (.frame .rowLimit))
  if work > cursor.work then throw (.stream .workLimit)
  let batch ← decode (cursor.offset + 8 + size) message
  return some ⟨batch, rows - count, cursor.advance size message.bodyLength work⟩

def nextRecord (limits : Stream.Limits) (input : KBytes) {bases : Many.Bases}
    (bindings : List (Binding bases)) :=
  nextRecordWith limits input bases (fun start => decodeRecord limits input start bindings)

def readRecordsUsing {α σ ε τ : Type} (refuse : σ → ε → τ) (finish : σ → τ) (limit : ε)
    (nextRecord : Nat → Nat → σ → Except ε (Option (RecordStep α σ))) :
    Nat → Nat → σ → List α × τ
  | fuel, rows, cursor =>
    match nextRecord fuel rows cursor with
    | .error cause => ([], refuse cursor cause)
    | .ok none => ([], finish cursor)
    | .ok (some accepted) =>
      match fuel with
      | 0 => ([], refuse cursor limit)
      | more + 1 =>
        let (batches, stop) := readRecordsUsing refuse finish limit nextRecord more accepted.rows accepted.next
        (accepted.batch :: batches, stop)

def readRecordsWith {α : Type} (input : KBytes)
    (nextRecord : Nat → Nat → Cursor → Except Error (Option (RecordStep α))) :=
  readRecordsUsing fail (finish input) (.stream (.frame .batchLimit)) nextRecord

def readRecords (limits : Stream.Limits) (input : KBytes) {bases : Many.Bases}
    (bindings : List (Binding bases)) (perRow : Nat) :=
  readRecordsWith input (nextRecord limits input bindings perRow)

def afterBases (limits : Limits) (input : KBytes) (fields : List SignedMixedField) (pass : BasePass) :
    List Batch × Termination :=
  match pass.failure with
  | some cause => ([], fail pass.cursor (.stream cause))
  | none =>
    match prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => ([], fail pass.cursor (.stream cause))
    | .ok (bindings, next) =>
      readRecords (forWidth limits fields.length) input bindings.val (rowWork fields)
        limits.stream.ipc.batches limits.stream.totalRows next

def readAfterSchema (limits : Limits) (input : KBytes) (fields : List SignedMixedField) (cursor : Cursor) : Trace :=
  let dictionaries := dictionaryFields fields
  let pass := readBases (forWidth limits fields.length) input dictionaries dictionaries.length
    limits.stream.entries cursor []
  let (batches, stop) := afterBases limits input fields pass
  ⟨fields, pass.seen.reverse, batches, stop⟩

end Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Internal (Binding)

/-- All preceding fields decode successfully before the reported field
failure. A missing node or leftover vector terminates at that position. -/
inductive FirstFieldFailure {bases : Many.Bases} (body : KBytes) :
    Nat → List (Binding bases) → List FieldNode → List Buffer → Error → Prop
  | here {position binding bindings node nodes descriptors error}
      (failed : Internal.readField body position node (descriptors.take (arity binding.field)) binding =
        .error error) :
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

/-- Read flat primitive and dictionary columns with a signed index width
per dictionary field. All full bases precede records, and EOS is exact. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith readSignedMixedFields dictionaryFields limits input
  return Internal.readAfterSchema limits input fields cursor

open Many.Internal (BasePass Cursor forWidth recordFrameWork schemaWork)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Internal (RecordStep)

def RecordStepWire (limits : Stream.Limits) (input : KBytes) (fields : List SignedMixedField)
    (bases : Many.Bases) (perRow : Nat) (cursor : Cursor) (rows : Nat) (accepted : RecordStep) : Prop :=
  ∃ size message, MessageWire limits input cursor.offset size message ∧ message.kind = .record ∧
    RecordWire input (cursor.offset + 8 + size) fields bases message accepted.batch ∧
    message.metadata.rowCount ≤ rows ∧ accepted.rows = rows - message.metadata.rowCount ∧
    recordFrameWork limits.ipc.fields + perRow * message.metadata.rowCount ≤ cursor.work ∧
    accepted.next = cursor.advance size message.bodyLength
      (recordFrameWork limits.ipc.fields + perRow * message.metadata.rowCount)

inductive RecordsWire (limits : Stream.Limits) (input : KBytes) {bases : Many.Bases}
    (bindings : List (Binding bases)) (perRow : Nat) : Nat → Nat → Cursor → List Batch → Termination → Prop
  | failed {fuel rows cursor cause}
      (failure : Internal.nextRecord limits input bindings perRow fuel rows cursor = .error cause) :
      RecordsWire limits input bindings perRow fuel rows cursor [] (Internal.fail cursor cause)
  | marker {fuel rows cursor} (wire : EnvelopeWire limits.ipc input.toList cursor.offset .eos) :
      RecordsWire limits input bindings perRow fuel rows cursor [] (Internal.finish input cursor)
  | record {fuel rows cursor accepted batches stop}
      (original : RecordStepWire limits input (bindings.map Binding.field) bases perRow cursor rows accepted)
      (rest : RecordsWire limits input bindings perRow fuel accepted.rows accepted.next batches stop) :
      RecordsWire limits input bindings perRow (fuel + 1) rows cursor (accepted.batch :: batches) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List SignedMixedField)
    (pass : BasePass) (batches : List Batch) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => batches = [] ∧ stop = Internal.fail pass.cursor (.stream cause)
  | none =>
    match Internal.prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => batches = [] ∧ stop = Internal.fail pass.cursor (.stream cause)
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
    readSignedMixedFields limits.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.work ∧
    Many.BasesWire (forWidth limits trace.fields.length) input (dictionaryFields trace.fields)
      (dictionaryFields trace.fields).length limits.stream.entries
      ⟨0, 8 + size, limits.work - schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧
    AfterBasesWire limits input trace.fields pass trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed
