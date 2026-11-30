module

public import Silmaril.Formats.Arrow.Dictionary.File.Defs
import Init.Data.List.Sort.Basic

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Delta

structure Limits where
  file : File.Limits := {}
  deltas : Nat := 4096
  /-- Total padded body bytes across the base and all deltas. The file's
  wire cap separately bounds the entire carrier. -/
  dictionaryBytes : Nat := 64 * 1024 * 1024
  /-- The sum of the dictionary sizes after the base and each append.
  This allows for copying the accumulated array on every append. -/
  dictionaryWork : Nat := 8 * 1024 * 1024
  deriving Repr

inductive DictionaryError where
  | descriptor (cause : Arrow.Error)
  | message (cause : Stream.Error)
  | deltaWithoutBase
  | dictionaryBytesLimit
  | dictionaryWorkLimit
  deriving DecidableEq, Repr

inductive OpenError where
  | file (cause : File.OpenError)
  | dictionary (ordinal offset : Nat) (cause : DictionaryError)
  deriving DecidableEq, Repr

inductive BlockRole where
  | dictionary (ordinal : Nat)
  | record (ordinal : Nat)

/-- Physical block coverage is checked independently of the order in which
dictionary entries are appended. Record descriptors retain their footer order. -/
def physicalLayout (footer : DeltaFileFooter) : List (BlockRole × FileBlock) :=
  let dictionaries := (footer.base :: footer.deltas).zipIdx.map fun (block, n) =>
    (BlockRole.dictionary n, block)
  let records := footer.records.zipIdx.map fun (block, n) => (BlockRole.record n, block)
  let earlier := fun (a b : BlockRole × FileBlock) => decide (a.2.offset ≤ b.2.offset)
  (dictionaries.mergeSort earlier).merge records earlier

structure Update (limits : File.Limits) (input : KBytes) (field : Field) (delta : Bool) where
  descriptor : FileBlock
  block : CheckedBlock limits input descriptor
  kind : block.message.kind = .dictionary field.id delta

def Update.Decoded {limits : File.Limits} {input : KBytes} {field : Field} {delta : Bool}
    (update : Update limits input field delta) (values : Stream.DictionaryValues) : Prop :=
  ∃ column, Stream.Internal.readColumn limits input
    (update.descriptor.offset + update.descriptor.metadataLength)
    update.block.message Stream.Internal.valueField = .ok column ∧ values = column.map Stream.utf8?

/-- The update checked against the original frame and typed Utf8 column. -/
def Update.Wire {limits : File.Limits} {input : KBytes} {field : Field} {delta : Bool}
    (update : Update limits input field delta) (values : Stream.DictionaryValues) : Prop :=
  Stream.MessageWire limits input update.descriptor.offset
    (update.descriptor.metadataLength - 8) update.block.message ∧
  update.block.message.bodyLength = update.descriptor.bodyLength ∧
  update.block.message.kind = .dictionary field.id delta ∧
  ∃ column, Stream.ColumnWire input (update.descriptor.offset + update.descriptor.metadataLength)
    update.block.message Stream.Internal.valueField column ∧ values = column.map Stream.utf8?

/-- A sequence of decoded updates aligned with its dictionary descriptors. -/
inductive UpdateSequence {limits : File.Limits} {input : KBytes} {field : Field}
    (observe : Update limits input field true → Stream.DictionaryValues → Prop) :
    List (Update limits input field true) → List Stream.DictionaryValues → Prop where
  | nil : UpdateSequence observe [] []
  | cons {update values updates additions} (head : observe update values)
      (tail : UpdateSequence observe updates additions) :
      UpdateSequence observe (update :: updates) (values :: additions)

structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.file.wireBytes
  span : FileReader.FooterSpan input
  footer : DeltaFileFooter
  footerRead : readDeltaFileFooter limits.file.ipc limits.deltas
    (input.slice span.start span.length) = .ok footer
  schemaEnd : Nat
  fits : FileReader.BlocksFit span.start schemaEnd ((physicalLayout footer).map Prod.snd)
  base : Update limits.file input footer.field false
  baseDescriptor : base.descriptor = footer.base
  deltas : List (Update limits.file input footer.field true)
  deltaOrder : deltas.map (·.descriptor) = footer.deltas
  recordIndex : RecordIndex limits.file input footer.field footer.records
  loaded : ∃ baseValues additions, base.Decoded baseValues ∧
    UpdateSequence Update.Decoded deltas additions ∧
    recordIndex.dictionary.toList = baseValues ++ additions.flatten

namespace Internal

structure Budget where
  bytes : Nat
  entries : Nat
  work : Nat
  size : Nat

def Budget.debitSize (budget : Budget) (bytes entries : Nat) : Except DictionaryError Budget := do
  let size := budget.size + entries
  if bytes > budget.bytes then throw .dictionaryBytesLimit
  if entries > budget.entries then throw (.message .entryLimit)
  if size > budget.work then throw .dictionaryWorkLimit
  return ⟨budget.bytes - bytes, budget.entries - entries, budget.work - size, size⟩

def Budget.debit (budget : Budget) (message : BatchMessage) : Except DictionaryError Budget :=
  budget.debitSize message.bodyLength message.metadata.rowCount

def checkLayout (start cursor : Nat) (footer : DeltaFileFooter) :
    Except OpenError (PLift (FileReader.BlocksFit start cursor ((physicalLayout footer).map Prod.snd))) :=
  File.Internal.checkLayoutWith (fun offset cause => .file (.eos offset cause))
    (fun role offset cause => match role with
      | .dictionary n => .dictionary n offset (.descriptor cause)
      | .record n => .file (.descriptor (.record n) offset cause))
    start cursor (physicalLayout footer)

def checkUpdate (limits : File.Limits) (input : KBytes) (field : Field) (delta : Bool)
    (ordinal : Nat) (descriptor : FileBlock) (budget : Budget) :
    Except OpenError ({update : Update limits input field delta // update.descriptor = descriptor} × Budget) := do
  let fail := OpenError.dictionary ordinal descriptor.offset
  let block ← File.Internal.checkBlockWith (fail ∘ .descriptor) (fail ∘ .message) limits input descriptor
  match kind : block.message.kind with
  | .record => throw (fail (.message .missingDictionary))
  | .dictionary id isDelta =>
    if sameId : id = field.id then
      if sameKind : isDelta = delta then
        if block.message.bodyLength > limits.ipc.bodyBytes then
          throw (fail (.message (.body (.limit .bodyBytes))))
        let next ← (budget.debit block.message).mapError fail
        return (⟨⟨descriptor, block, sameId ▸ sameKind ▸ kind⟩, rfl⟩, next)
      else
        throw (fail (if delta then .message .replacement else .deltaWithoutBase))
    else
      throw (fail (.message (.wrongId field.id id)))

def checkDeltas (limits : File.Limits) (input : KBytes) (field : Field) (ordinal : Nat)
    (budget : Budget) : (descriptors : List FileBlock) →
    Except OpenError {updates : List (Update limits input field true) //
      updates.map (·.descriptor) = descriptors}
  | [] => .ok ⟨[], rfl⟩
  | descriptor :: rest => do
    let (update, next) ← checkUpdate limits input field true ordinal descriptor budget
    let suffix ← checkDeltas limits input field (ordinal + 1) next rest
    return ⟨update.val :: suffix.val, by rw [List.map_cons, update.property, suffix.property]⟩

def decode {limits : File.Limits} {input : KBytes} {field : Field} {delta : Bool}
    (ordinal : Nat) (update : Update limits input field delta) :
    Except OpenError {values : Stream.DictionaryValues // update.Decoded values} := do
  let descriptor := update.descriptor
  match read : Stream.Internal.readColumn limits input (descriptor.offset + descriptor.metadataLength)
      update.block.message Stream.Internal.valueField with
  | .error cause => throw (.dictionary ordinal descriptor.offset (.message cause))
  | .ok column => return ⟨column.map Stream.utf8?, column, read, rfl⟩

def loadDeltas {limits : File.Limits} {input : KBytes} {field : Field} (ordinal : Nat)
    (dictionary : Array (Option String)) : (updates : List (Update limits input field true)) →
    Except OpenError {final : Array (Option String) //
      ∃ additions, UpdateSequence Update.Decoded updates additions ∧
        final.toList = dictionary.toList ++ additions.flatten}
  | [] => .ok ⟨dictionary, [], .nil, by simp⟩
  | update :: rest => do
    let values ← decode ordinal update
    let final ← loadDeltas (ordinal + 1) (dictionary ++ values.val) rest
    return ⟨final.val, by
      obtain ⟨additions, reads, appended⟩ := final.property
      exact ⟨values.val :: additions, .cons values.property reads, by
        simpa only [Array.toList_appendList, List.flatten_cons, List.append_assoc] using appended⟩⟩

def readIndexed (limits : Limits) (input : KBytes) (span : FileReader.FooterSpan input)
    (wireBound : input.len ≤ limits.file.wireBytes) : Except OpenError (Index limits input) := do
  match footerRead : readDeltaFileFooter limits.file.ipc limits.deltas (input.slice span.start span.length) with
  | .error cause => throw (.file (.footer cause))
  | .ok footer =>
    let schemaEnd ← (File.Internal.checkSchema limits.file input span.start footer.field).mapError .file
    let fits ← Internal.checkLayout span.start schemaEnd footer
    (File.Internal.checkEos limits.file input span.start).mapError .file
    let budget : Internal.Budget := ⟨limits.dictionaryBytes, limits.file.entries, limits.dictionaryWork, 0⟩
    let (base, next) ← Internal.checkUpdate limits.file input footer.field false 0 footer.base budget
    let deltas ← Internal.checkDeltas limits.file input footer.field 1 next footer.deltas
    let records ← (File.Internal.checkRecords limits.file input footer.field 0
      limits.file.totalRows footer.records).mapError .file
    let values ← Internal.decode 0 base.val
    let final ← Internal.loadDeltas 1 values.val.toArray deltas.val
    return ⟨wireBound, span, footer, footerRead, schemaEnd, fits.down, base.val, base.property,
      deltas.val, deltas.property, ⟨span.source, final.val, records.val, records.property.1, records.property.2⟩,
      by
        obtain ⟨additions, reads, appended⟩ := final.property
        exact ⟨values.val, additions, values.property, reads, by
          simpa only [List.toList_toArray] using appended⟩⟩

end Internal

/-- Open a single-dictionary IPC file and load the final dictionary in footer
order. Validate the layout and debit every dictionary update before decoding
any dictionary body. Each indexed record uses the final array. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.file input).mapError .file
  Internal.readIndexed limits input span wireBound

def Index.dictionary {limits : Limits} {input : KBytes} (index : Index limits input) :
    Array (Option String) :=
  index.recordIndex.dictionary

def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (n : Nat) :
    Except BatchError (Option Stream.Batch) :=
  index.recordIndex.readBatchAt n

def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  index.recordIndex.observe

end Silmaril.Formats.Arrow.Dictionary.File.Delta
