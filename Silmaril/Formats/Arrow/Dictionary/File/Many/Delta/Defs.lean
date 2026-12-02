module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Delta

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream (DictionaryValues)
open Stream.Many (Bases Batch)

structure Limits where
  many : Many.Limits := {}
  deltas : Nat := 4096
  /-- Entries decoded from all dictionary bodies, including bases. -/
  decodedEntries : Nat := 1024 * 1024
  /-- Sum of the updated dictionary's resulting size at each footer block. -/
  dictionaryWork : Nat := 8 * 1024 * 1024
  deriving Repr

inductive UpdateError where
  | message (cause : Stream.Error)
  | unknownId (id : Int)
  | deltaWithoutBase (id : Int)
  | replacement (id : Int)
  | deltaLimit
  | dictionaryBytesLimit
  | decodedEntriesLimit
  | dictionaryWorkLimit
  | workLimit
  deriving DecidableEq, Repr

inductive OpenError where
  | file (cause : Many.OpenError)
  | dictionary (ordinal offset : Nat) (cause : UpdateError)
  deriving DecidableEq, Repr

structure Update where
  id : Int
  delta : Bool
  values : DictionaryValues
  deriving DecidableEq, Repr

def appendValues (id : Int) (added : DictionaryValues) : Bases → Bases
  | [] => []
  | (key, values) :: rest =>
    if id = key then (key, values ++ added) :: rest
    else (key, values) :: appendValues id added rest

def applyUpdate (active : Bases) (update : Update) : Bases :=
  if update.delta then appendValues update.id update.values active
  else (update.id, update.values) :: active

/-- Final dictionaries are the result of the dictionary footer vector.
The record footer vector never participates in this fold. -/
def replay (updates : List Update) : Bases :=
  updates.foldl applyUpdate []

def applyToId (values : Option DictionaryValues) (update : Update) : Option DictionaryValues :=
  if update.delta then values.map (· ++ update.values) else some update.values

structure UpdateBlock (limits : File.Limits) (input : KBytes) (parse : BatchParser := readBatchMessage) where
  descriptor : FileBlock
  block : CheckedBlock limits input descriptor parse
  id : Int
  delta : Bool
  kind : block.message.kind = .dictionary id delta

inductive UpdatesDecoded {limits : File.Limits} {input : KBytes} :
    List (UpdateBlock limits input) → List Update → Prop
  | nil : UpdatesDecoded [] []
  | cons {update rest column tail}
      (decoded : Stream.Internal.readColumn limits input
        (update.descriptor.offset + update.descriptor.metadataLength) update.block.message
        Stream.Internal.valueField = .ok column)
      (more : UpdatesDecoded rest tail) :
      UpdatesDecoded (update :: rest) (⟨update.id, update.delta, column.map Stream.utf8?⟩ :: tail)

/-- Original dictionary message and its exact typed column, before appending. -/
def UpdateBlock.Wire {limits : File.Limits} {input : KBytes}
    (block : UpdateBlock limits input) (event : Update) : Prop :=
  Stream.MessageWire limits input block.descriptor.offset
    (block.descriptor.metadataLength - 8) block.block.message ∧
  block.block.message.bodyLength = block.descriptor.bodyLength ∧
  block.block.message.kind = .dictionary event.id event.delta ∧
  ∃ column, Stream.ColumnWire input (block.descriptor.offset + block.descriptor.metadataLength)
    block.block.message Stream.Internal.valueField column ∧ event.values = column.map Stream.utf8?

structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.many.file.wireBytes
  span : FileReader.FooterSpan input
  footer : ManyFileFooter
  footerRead : readManyFileFooterWith limits.many.file.ipc limits.deltas
    (input.slice span.start span.length) = .ok footer
  layout : Many.Layout limits.many input span footer
  updates : List (UpdateBlock (Many.narrow limits.many footer.fields.length) input)
  updateOrder : updates.map (·.descriptor) = footer.dictionaries
  events : List Update
  decoded : UpdatesDecoded updates events
  dictionaries : Bases
  final : dictionaries = replay events
  recordIndex : Many.RecordIndex (Many.narrow limits.many footer.fields.length)
    input footer.fields dictionaries footer.records

namespace Internal

open Stream.Many.Internal (baseFrameWork bindingWork)

structure Budget where
  bytes : Nat
  entries : Nat
  decoded : Nat
  copies : Nat
  work : Nat
  deltas : Nat

def initialBudget (limits : Limits) (work : Nat) : Budget :=
  ⟨limits.many.dictionaryBytes, limits.many.file.entries, limits.decodedEntries,
    limits.dictionaryWork, work, limits.deltas⟩

def Budget.debitBytes (budget : Budget) (bytes : Nat) : Except UpdateError Budget :=
  if bytes > budget.bytes then .error .dictionaryBytesLimit
  else .ok { budget with bytes := budget.bytes - bytes }

def Budget.debit (budget : Budget) (delta : Bool) (bytes count size frameWork : Nat) :
    Except UpdateError Budget := do
  if delta && budget.deltas = 0 then throw .deltaLimit
  let budget ← budget.debitBytes bytes
  if count > budget.entries then throw (.message .entryLimit)
  if count > budget.decoded then throw .decodedEntriesLimit
  if size > budget.copies then throw .dictionaryWorkLimit
  if frameWork + size > budget.work then throw .workLimit
  return ⟨budget.bytes, budget.entries - count, budget.decoded - count, budget.copies - size,
    budget.work - (frameWork + size), budget.deltas - (if delta then 1 else 0)⟩

def previousSize (fields : List Field) (sizes : List (Int × Nat)) (id : Int) (delta : Bool) :
    Except UpdateError Nat :=
  match sizes.lookup id with
  | some size => if delta then .ok size else .error (.replacement id)
  | none =>
    if !(fields.any (fun field => field.id == id)) then .error (.unknownId id)
    else if delta then .error (.deltaWithoutBase id)
    else .ok 0

def advanceSizes (sizes : List (Int × Nat)) (id : Int) (delta : Bool) (size : Nat) : List (Int × Nat) :=
  if delta then sizes.map fun (key, n) => (key, if key = id then size else n)
  else (id, size) :: sizes

structure UpdatePass (limits : File.Limits) (input : KBytes) (parse : BatchParser := readBatchMessage) where
  blocks : List (UpdateBlock limits input parse)
  budget : Budget

/-- Preflight all dictionary descriptors in footer order using per-ID sizes
and shared balances. No body is decoded until the records also fit. -/
def checkUpdatesUsing (parse : BatchParser) (limits : File.Limits) (input : KBytes) (fields : List Field) :
    Nat → List Field → List (Int × Nat) → Budget → (descriptors : List FileBlock) →
      Except OpenError {pass : UpdatePass limits input parse // pass.blocks.map (·.descriptor) = descriptors}
  | _, pending, _, budget, [] =>
    match pending with
    | field :: _ => .error (.file (.missingBase field.id))
    | [] => .ok ⟨⟨[], budget⟩, rfl⟩
  | ordinal, pending, sizes, budget, descriptor :: rest => do
    let refuse := OpenError.dictionary ordinal descriptor.offset
    let frameWork := baseFrameWork limits.ipc.fields
    if frameWork > budget.work then throw (refuse .workLimit)
    let block ← (Many.Internal.checkBlockUsing parse limits input (.dictionary ordinal) descriptor).mapError .file
    match kind : block.message.kind with
    | .record => throw (refuse (.message .missingDictionary))
    | .dictionary id delta =>
      let old ← (previousSize fields sizes id delta).mapError refuse
      let count := block.message.metadata.rowCount
      let size := old + count
      let next ← (budget.debit delta block.message.bodyLength count size frameWork).mapError refuse
      let sizes := advanceSizes sizes id delta size
      let pending := if delta then pending else pending.filter (·.id != id)
      let suffix ← checkUpdatesUsing parse limits input fields (ordinal + 1) pending sizes next rest
      return ⟨⟨⟨descriptor, block, id, delta, kind⟩ :: suffix.val.blocks, suffix.val.budget⟩,
        congrArg (descriptor :: ·) suffix.property⟩

def checkUpdates := checkUpdatesUsing readBatchMessage

structure FrameHeaders (limits : Limits) (input : KBytes) (width : Nat)
    (dictionaries records : List FileBlock) (parse : BatchParser := readBatchMessage) where
  updateBlocks : List (UpdateBlock (Many.narrow limits.many width) input parse)
  updateOrder : updateBlocks.map (·.descriptor) = dictionaries
  recordBlocks : List (RecordBlock (Many.narrow limits.many width) input parse)
  recordOrder : recordBlocks.map (·.descriptor) = records
  rowBudget : (recordBlocks.map (·.block.message.metadata.rowCount)).sum ≤ limits.many.file.totalRows

/-- Check both footer vectors and reserve final binding and record work
before either profile decodes any dictionary bodies. -/
def checkFrameHeadersUsing (parse : BatchParser) (limits : Limits) (input : KBytes) (width perRow : Nat)
    (fields : List Field) (work : Nat) (dictionaries records : List FileBlock) :
    Except OpenError (FrameHeaders limits input width dictionaries records parse × Nat) := do
  let narrowLimits := Many.narrow limits.many width
  let initial := initialBudget limits work
  let pass ← checkUpdatesUsing parse narrowLimits input fields 0 fields [] initial dictionaries
  let budget := pass.val.budget
  let bindingsWork := bindingWork width (initial.entries - budget.entries)
  if bindingsWork > budget.work then throw (.file .workLimit)
  let checked ← (Many.Internal.checkRecordsUsing parse narrowLimits input perRow 0 narrowLimits.totalRows
    (budget.work - bindingsWork) records).mapError .file
  return (⟨pass.val.blocks, pass.property, checked.val.1, checked.property.1, checked.property.2⟩, checked.val.2)

def checkFrameHeaders (limits : Limits) (input : KBytes) (width perRow : Nat) (fields : List Field)
    (work : Nat) (dictionaries records : List FileBlock) :
    Except OpenError (FrameHeaders limits input width dictionaries records) :=
  (checkFrameHeadersUsing readBatchMessage limits input width perRow fields work dictionaries records).map Prod.fst

def loadUpdates {limits : File.Limits} {input : KBytes} (ordinal : Nat) :
    (blocks : List (UpdateBlock limits input)) →
    Except OpenError {events : List Update // UpdatesDecoded blocks events}
  | [] => .ok ⟨[], .nil⟩
  | update :: rest => do
    let descriptor := update.descriptor
    match decoded : Stream.Internal.readColumn limits input (descriptor.offset + descriptor.metadataLength)
        update.block.message Stream.Internal.valueField with
    | .error cause => throw (.dictionary ordinal descriptor.offset (.message cause))
    | .ok column =>
      let suffix ← loadUpdates (ordinal + 1) rest
      return ⟨⟨update.id, update.delta, column.map Stream.utf8?⟩ :: suffix.val, .cons decoded suffix.property⟩

end Internal

/-- Open a bounded file with one full base per ID and append-only deltas.
Every record is read against the final dictionaries in footer semantics. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.many.file input).mapError (.file ∘ .file)
  match footerRead : readManyFileFooterWith limits.many.file.ipc limits.deltas
      (input.slice span.start span.length) with
  | .error cause => throw (.file (.file (.footer cause)))
  | .ok footer =>
    let layout ← (Many.Internal.checkLayout limits.many input span footer).mapError .file
    let width := footer.fields.length
    let frames ← Internal.checkFrameHeaders limits input width width footer.fields layout.work
      footer.dictionaries footer.records
    let events ← Internal.loadUpdates 0 frames.updateBlocks
    let dictionaries := replay events.val
    match bindingRead : Stream.Many.Internal.bindFields dictionaries footer.fields with
    | .error (.missingBase id) => throw (.file (.missingBase id))
    | .error _ => throw (.file (.file (.schema (.malformed .batchLayout))))
    | .ok bindings =>
      return ⟨wireBound, span, footer, footerRead, layout, frames.updateBlocks, frames.updateOrder,
        events.val, events.property, dictionaries, rfl, ⟨span.source, bindings, bindingRead,
          frames.recordBlocks, frames.recordOrder, frames.rowBudget⟩⟩

def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (n : Nat) :
    Except Many.BatchError (Option Batch) :=
  index.recordIndex.readBatchAt n

def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Many.Observation :=
  index.recordIndex.observe

end Silmaril.Formats.Arrow.Dictionary.File.Many.Delta
