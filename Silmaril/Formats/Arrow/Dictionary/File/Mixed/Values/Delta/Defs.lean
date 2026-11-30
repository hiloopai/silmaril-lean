module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta

open Stream.Mixed.Values (Bases Batch TypedColumn baseField)
open Many.Delta (UpdateBlock)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta (appendBases)

abbrev Limits := Many.Delta.Limits
abbrev OpenError := Many.Delta.OpenError

structure Update where
  id : Int
  delta : Bool
  values : TypedColumn
  deriving DecidableEq, Repr

def applyUpdate (active : Bases) (update : Update) : Bases :=
  if update.delta then appendBases update.id update.values.cells active
  else (update.id, update.values) :: active

/-- Fold the dictionary footer vector. Record descriptors and physical
offsets play no role in the resulting dictionaries. -/
def replay (updates : List Update) : Bases :=
  updates.foldl applyUpdate []

def applyToId (active : Option TypedColumn) (update : Update) : Option TypedColumn :=
  if update.delta then active.map (fun base => { base with cells := base.cells ++ update.values.cells })
  else some update.values

inductive UpdatesDecoded (kinds : List (Int × Arrow.FieldType)) {limits : File.Limits} {input : KBytes} :
    List (UpdateBlock limits input) → List Update → Prop
  | nil : UpdatesDecoded kinds [] []
  | cons {block rest kind values tail}
      (declared : kinds.lookup block.id = some kind)
      (decoded : Stream.Mixed.Values.Internal.readBase limits input
        (block.descriptor.offset + block.descriptor.metadataLength) block.block.message kind = .ok values)
      (suffix : UpdatesDecoded kinds rest tail) :
      UpdatesDecoded kinds (block :: rest) (⟨block.id, block.delta, values⟩ :: tail)

/-- The update's original envelope, declared layout and value buffers. -/
def UpdateWire {limits : File.Limits} {input : KBytes} (kinds : List (Int × Arrow.FieldType))
    (block : UpdateBlock limits input) (event : Update) : Prop :=
  kinds.lookup event.id = some event.values.kind ∧
  Stream.MessageWire limits input block.descriptor.offset
    (block.descriptor.metadataLength - 8) block.block.message ∧
  block.block.message.bodyLength = block.descriptor.bodyLength ∧
  block.block.message.kind = .dictionary event.id event.delta ∧
  Stream.ColumnWire input (block.descriptor.offset + block.descriptor.metadataLength)
    block.block.message (baseField event.values.kind) event.values.cells

structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.many.file.wireBytes
  span : FileReader.FooterSpan input
  footer : MixedValueFileFooter
  footerRead : readMixedValueFileFooterWith limits.many.file.ipc limits.deltas
    (input.slice span.start span.length) = .ok footer
  layout : Many.Internal.LayoutFor readMixedValueFields limits.many input span footer.fields
    footer.dictionaries footer.records
  updates : List (UpdateBlock (Many.narrow limits.many footer.fields.length) input)
  updateOrder : updates.map (·.descriptor) = footer.dictionaries
  events : List Update
  decoded : UpdatesDecoded (Values.Internal.declarations footer.fields) updates events
  dictionaries : Bases
  final : dictionaries = replay events
  recordIndex : Values.RecordIndex (Many.narrow limits.many footer.fields.length)
    input footer.fields dictionaries footer.records

namespace Internal

def loadUpdates {limits : File.Limits} {input : KBytes} (kinds : List (Int × Arrow.FieldType))
    (ordinal : Nat) : (blocks : List (UpdateBlock limits input)) →
    Except OpenError {events : List Update // UpdatesDecoded kinds blocks events}
  | [] => .ok ⟨[], .nil⟩
  | block :: rest => do
    let descriptor := block.descriptor
    let refuse := Many.Delta.OpenError.dictionary ordinal descriptor.offset
    match declared : kinds.lookup block.id with
    | none => throw (refuse (.unknownId block.id))
    | some kind =>
      match decoded : Stream.Mixed.Values.Internal.readBase limits input
          (descriptor.offset + descriptor.metadataLength) block.block.message kind with
      | .error cause => throw (refuse (.message cause))
      | .ok values =>
        let suffix ← loadUpdates kinds (ordinal + 1) rest
        return ⟨⟨block.id, block.delta, values⟩ :: suffix.val, .cons declared decoded suffix.property⟩

end Internal

/-- Open a bounded typed dictionary file with one full base per ID and
append-only updates. All record reads use the final per-ID dictionaries. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.many.file input).mapError (.file ∘ .file)
  match footerRead : readMixedValueFileFooterWith limits.many.file.ipc limits.deltas
      (input.slice span.start span.length) with
  | .error cause => throw (.file (.file (.footer cause)))
  | .ok footer =>
    let fields := Stream.Mixed.Values.dictionaryFields footer.fields
    let layout ← (Many.Internal.checkLayoutFor readMixedValueFields limits.many input span footer.fields
      fields footer.dictionaries footer.records).mapError .file
    let width := footer.fields.length
    let frames ← Many.Delta.Internal.checkFrameHeaders limits input width (Stream.Mixed.Values.rowWork footer.fields)
      fields layout.work footer.dictionaries footer.records
    let events ← Internal.loadUpdates (Values.Internal.declarations footer.fields) 0 frames.updateBlocks
    let dictionaries := replay events.val
    let bindings ← (Stream.Mixed.Values.Internal.bindFields dictionaries footer.fields).mapError fun
      | .stream (.missingBase id) => .file (.missingBase id)
      | _ => .file (.file (.schema (.malformed .batchLayout)))
    return ⟨wireBound, span, footer, footerRead, layout, frames.updateBlocks, frames.updateOrder,
      events.val, events.property, dictionaries, rfl, ⟨span.source, bindings, frames.recordBlocks,
        frames.recordOrder, frames.rowBudget⟩⟩

/-- Select the original record by footer ordinal independently of body errors
in any other record. -/
def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (ordinal : Nat) :
    Except Values.BatchError (Option Batch) :=
  index.recordIndex.readBatchAt ordinal

def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Values.Observation :=
  index.recordIndex.observe

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta
