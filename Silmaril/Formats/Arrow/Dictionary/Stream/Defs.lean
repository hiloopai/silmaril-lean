module

public import Silmaril.Formats.Arrow.Body.Defs

/-! One little-endian V5 dictionary field in a modern IPC stream. The reader
retains the complete prefix and reports the first failed post-Schema frame. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream

structure Limits where
  ipc : Arrow.Limits := {}
  wireBytes : Nat := 64 * 1024 * 1024
  entries : Nat := 1024 * 1024
  totalRows : Nat := 1024 * 1024
  deriving Repr

inductive OpenError where
  | wireLimit
  | sourceRepresentation
  | envelope (cause : Arrow.Error)
  | schema (cause : Arrow.Error)
  deriving DecidableEq, Repr

inductive Error where
  | envelope (cause : Arrow.Error)
  | metadata (cause : Arrow.Error)
  | body (cause : Arrow.Error)
  | column (cause : Arrow.Error)
  | wrongId (expected actual : Int)
  | delta
  | replacement
  | missingDictionary
  | entryLimit
  | batchLimit
  | rowLimit
  | negativeIndex (row : Nat) (index : Int32)
  | indexOutOfBounds (row : Nat) (index size : Nat)
  | trailingBytes
  deriving DecidableEq, Repr

/-- The zero-based ordinal counts post-Schema messages, including the
dictionary. An envelope or EOS error uses the ordinal of that position. -/
inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

def Termination.AtOrdinal (termination : Termination) (expected : Nat) : Prop :=
  match termination with
  | .eos _ => True
  | .failed ordinal _ _ => ordinal = expected

abbrev DictionaryValues := List (Option String)
abbrev Indices := List (Option Int32)

structure Batch where
  indices : Indices
  values : List (Option String)
  deriving DecidableEq, Repr

structure Trace where
  field : Field
  dictionary : Option DictionaryValues
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

def utf8? : Option Value → Option String
  | some (.utf8 value) => some value
  | _ => none

def int32? : Option Value → Option Int32
  | some (.int32 value) => some value
  | _ => none

/-- List-based reference interpretation of valid signed indices. Lookup has
two optional layers so a present null dictionary entry still satisfies bounds. -/
def referenceCell (dictionary : DictionaryValues) : Option Int32 → Option (Option String)
  | none => some none
  | some index =>
    if index.toInt < 0 then none else dictionary[index.toInt.toNat]?

def referenceExpand (dictionary : DictionaryValues) (indices : Indices) :
    Option (List (Option String)) :=
  indices.mapM (referenceCell dictionary)

namespace Internal

/-- Bound work on the byte representation before walking it. Positive children
and checked lengths also bound the number of nodes by the wire length. -/
def boundedSource : Nat → KBytes → Bool
  | _, .leaf size value => size ≤ 4096 && value >>> (8 * 4096) == 0
  | depth + 1, .node size left right =>
    left.len != 0 && right.len != 0 && size == left.len + right.len &&
      boundedSource depth left && boundedSource depth right
  | 0, .node .. => false

def expandCell (dictionary : Array (Option String)) (row : Nat) :
    Option Int32 → Except Error (Option String)
  | none => .ok none
  | some index =>
    if index.toInt < 0 then .error (.negativeIndex row index)
    else
      let slot := index.toInt.toNat
      match dictionary[slot]? with
      | none => .error (.indexOutOfBounds row slot dictionary.size)
      | some value => .ok value

def expandFrom (dictionary : Array (Option String)) (indices : Indices) (row : Nat) :
    Except Error (List (Option String)) :=
  (indices.zipIdx row).mapM fun (index, row) => expandCell dictionary row index

def readColumnUsing {α : Type} (bytes : α → KBytes) (kind : Arrow.FieldType)
    (nodes : List FieldNode) (descriptors : List α) : Except Error Column := do
  let [node] := nodes | throw (.body (.malformed .batchLayout))
  let some (buffers, []) := Body.nextColumnUsing bytes kind descriptors
    | throw (.body (.malformed .batchLayout))
  (Body.readColumn node buffers).mapError .column

def readColumn (limits : Limits) (input : KBytes) (offset : Nat) (message : BatchMessage)
    (field : Arrow.Field) : Except Error Column := do
  let body ← (readBody limits.ipc input offset message.bodyLength).mapError .body
  let frame ← (validateBatch [field] message.metadata body).mapError .body
  readColumnUsing (Body.sliceBuffer frame.body) field.type frame.metadata.nodes frame.metadata.buffers

def valueField : Arrow.Field := ⟨"", true, .utf8⟩

def indexField (field : Field) : Arrow.Field := ⟨field.name, field.nullable, .int32⟩

def checkId (field : Field) (id : Int) : Except Error Unit :=
  if field.id = id then .ok () else .error (.wrongId field.id id)

def readDictionary (limits : Limits) (input : KBytes) (offset : Nat)
    (field : Field) (message : BatchMessage) : Except Error DictionaryValues := do
  let .dictionary id delta := message.kind | .error .missingDictionary
  checkId field id
  if delta then .error .delta
  else if message.metadata.rowCount > limits.entries then .error .entryLimit
  else return (← readColumn limits input offset message valueField).map utf8?

def readRecord (limits : Limits) (input : KBytes) (offset : Nat) (field : Field)
    (dictionary : Array (Option String)) (rows : Nat) (message : BatchMessage) :
    Except Error Batch :=
  if message.metadata.rowCount > rows then .error .rowLimit
  else do
    let indices := (← readColumn limits input offset message (indexField field)).map int32?
    return ⟨indices, ← expandFrom dictionary indices 0⟩

def readNextUsing (parse : Arrow.Limits → KBytes → Except Arrow.Error BatchMessage)
    (limits : Limits) (input : KBytes) (offset : Nat) :
    Except Error (Option (Nat × BatchMessage)) := do
  match ← (readEnvelope limits.ipc input offset).mapError .envelope with
  | .eos => return none
  | .metadata size =>
    let message ← (parse limits.ipc (input.slice (offset + 8) size)).mapError .metadata
    return some (size, message)

def readNext := readNextUsing readBatchMessage

def finish (input : KBytes) (ordinal offset : Nat) : Termination :=
  if offset + 8 = input.len then .eos offset else .failed ordinal offset .trailingBytes

def dictionaryAfterLoad (field : Field) (id : Int) (delta : Bool) : Error :=
  if field.id ≠ id then .wrongId field.id id else if delta then .delta else .replacement

def readRecords (limits : Limits) (input : KBytes) (field : Field)
    (dictionary : Array (Option String)) :
    Nat → Nat → Nat → Nat → List Batch × Termination
  | fuel, ordinal, offset, rows =>
    match readNext limits input offset with
    | .error cause => ([], .failed ordinal offset cause)
    | .ok none => ([], finish input ordinal offset)
    | .ok (some (size, message)) =>
      match message.kind with
      | .dictionary id delta => ([], .failed ordinal offset (dictionaryAfterLoad field id delta))
      | .record =>
        match fuel with
        | 0 => ([], .failed ordinal offset .batchLimit)
        | more + 1 =>
          let bodyStart := offset + 8 + size
          match readRecord limits input bodyStart field dictionary rows message with
          | .error cause => ([], .failed ordinal offset cause)
          | .ok record =>
            let (rest, stop) := readRecords limits input field dictionary more (ordinal + 1)
              (bodyStart + message.bodyLength) (rows - message.metadata.rowCount)
            (record :: rest, stop)

def readAfterSchema (limits : Limits) (input : KBytes) (field : Field) (offset : Nat) : Trace :=
  let suffix : Option DictionaryValues × (List Batch × Termination) :=
    match readNext limits input offset with
    | .error cause => (none, [], .failed 0 offset cause)
    | .ok none => (none, [], finish input 0 offset)
    | .ok (some (size, message)) =>
      let bodyStart := offset + 8 + size
      match readDictionary limits input bodyStart field message with
      | .error cause => (none, [], .failed 0 offset cause)
      | .ok dictionary =>
        (some dictionary, readRecords limits input field dictionary.toArray limits.ipc.batches
          1 (bodyStart + message.bodyLength) limits.totalRows)
  ⟨field, suffix.1, suffix.2.1, suffix.2.2⟩

def openWith {α : Type} (schema : Arrow.Limits → KBytes → Except Arrow.Error α)
    (limits : Limits) (input : KBytes) : Except OpenError (Nat × α) :=
  if input.len > limits.wireBytes then .error .wireLimit
  else if !Internal.boundedSource 32 input then .error .sourceRepresentation
  else do
    let .metadata size ← (readEnvelope limits.ipc input 0).mapError .envelope
      | .error (.envelope (.malformed .schemaOrder))
    let field ← (schema limits.ipc (input.slice 8 size)).mapError .schema
    return (size, field)

def openSchemaFor (replacement : Bool) (limits : Limits) (input : KBytes) :
    Except OpenError (Nat × Field) :=
  openWith (readSchemaFor replacement) limits input

def openSchema (limits : Limits) (input : KBytes) : Except OpenError (Nat × Field) :=
  openSchemaFor false limits input

end Internal

/-- Open the Schema and read a stream through exact EOS or its first failure.
The entire wire is bounded before metadata or body decoding. Every admitted
record debits the same row and record budgets. -/
def read (limits : Limits) (input : KBytes) : Except OpenError Trace := do
  let (size, field) ← Internal.openSchema limits input
  return Internal.readAfterSchema limits input field (8 + size)

structure SchemaWire (limits : Limits) (input : KBytes) (size : Nat) (field : Field)
    (replacement : Bool := false) : Prop where
  wireBound : input.len ≤ limits.wireBytes
  source : input.wf = true
  envelope : EnvelopeWire limits.ipc input.toList 0 (.metadata size)
  metadataBytes : (input.slice 8 size).toList = (input.toList.drop 8).take size
  metadata : readSchemaFor replacement limits.ipc (input.slice 8 size) = .ok field

/-- An original metadata envelope and its typed message. -/
structure MessageWireUsing (parse : Arrow.Limits → KBytes → Except Arrow.Error BatchMessage)
    (limits : Limits) (input : KBytes) (offset size : Nat)
    (message : BatchMessage) : Prop where
  envelope : EnvelopeWire limits.ipc input.toList offset (.metadata size)
  metadataBytes : (input.slice (offset + 8) size).toList =
    (input.toList.drop (offset + 8)).take size
  metadata : parse limits.ipc (input.slice (offset + 8) size) = .ok message

structure MessageWire (limits : Limits) (input : KBytes) (offset size : Nat)
    (message : BatchMessage) : Prop where
  envelope : EnvelopeWire limits.ipc input.toList offset (.metadata size)
  metadataBytes : (input.slice (offset + 8) size).toList =
    (input.toList.drop (offset + 8)).take size
  metadata : readBatchMessage limits.ipc (input.slice (offset + 8) size) = .ok message

/-- The checked single column is interpreted from exactly the declared body. -/
def ColumnWire (input : KBytes) (offset : Nat) (message : BatchMessage)
    (field : Arrow.Field) (column : Column) : Prop :=
  ∃ (body : KBytes) (node : FieldNode) (buffers : Body.ColumnBuffers),
    body.len = message.bodyLength ∧
    body.toList = (input.toList.drop offset).take message.bodyLength ∧
    message.metadata.Fits [field] body.len ∧ message.metadata.nodes = [node] ∧
    Body.nextColumn body field.type message.metadata.buffers = some (buffers, []) ∧
    Body.ColumnWire node buffers column

/-- The marker is at the next frame boundary and ends the original carrier.
A failed suffix also points to the next frame boundary. -/
inductive StopsAt (limits : Limits) (input : KBytes) (ordinal offset : Nat) : Termination → Prop
  | eos (envelope : EnvelopeWire limits.ipc input.toList offset .eos)
      (endOfInput : offset + 8 = input.len) : StopsAt limits input ordinal offset (.eos offset)
  | failed (cause : Error) : StopsAt limits input ordinal offset (.failed ordinal offset cause)

/-- Every completed record consumes one ordinal and debits the remaining rows
and record count. Its values refine expansion of its physically read indices. -/
inductive RecordsWire (limits : Limits) (input : KBytes) (field : Field)
    (dictionary : DictionaryValues) : Nat → Nat → Nat → Nat → List Batch → Termination → Prop
  | stop {fuel ordinal offset rows termination}
      (stop : StopsAt limits input ordinal offset termination) :
      RecordsWire limits input field dictionary fuel ordinal offset rows [] termination
  | record {fuel ordinal offset rows size message batch rest stop}
      (wire : MessageWire limits input offset size message)
      (kind : message.kind = .record)
      (rowBound : message.metadata.rowCount ≤ rows)
      (indices : ∃ column, ColumnWire input (offset + 8 + size) message
        (Internal.indexField field) column ∧ batch.indices = column.map int32?)
      (expansion : referenceExpand dictionary batch.indices = some batch.values)
      (suffix : RecordsWire limits input field dictionary fuel (ordinal + 1)
        (offset + 8 + size + message.bodyLength) (rows - message.metadata.rowCount) rest stop) :
      RecordsWire limits input field dictionary (fuel + 1) ordinal offset rows (batch :: rest) stop

inductive SuffixWire (limits : Limits) (input : KBytes) (field : Field) (offset : Nat) :
    Option DictionaryValues → List Batch → Termination → Prop
  | stop {termination} (stop : StopsAt limits input 0 offset termination) :
    SuffixWire limits input field offset none [] termination
  | loaded {size message dictionary batches stop}
      (wire : MessageWire limits input offset size message)
      (kind : message.kind = .dictionary field.id false)
      (entryBound : message.metadata.rowCount ≤ limits.entries)
      (values : ∃ column, ColumnWire input (offset + 8 + size) message
        Internal.valueField column ∧ dictionary = column.map utf8?)
      (suffix : RecordsWire limits input field dictionary limits.ipc.batches 1
        (offset + 8 + size + message.bodyLength) limits.totalRows batches stop) :
      SuffixWire limits input field offset (some dictionary) batches stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.wireBytes
  source : input.wf = true
  schema : ∃ size,
    EnvelopeWire limits.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readSchema limits.ipc (input.slice 8 size) = .ok trace.field ∧
    SuffixWire limits input trace.field (8 + size) trace.dictionary trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream
