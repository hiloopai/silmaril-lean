module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Defs

/-! Bounded typed V5 files with BUFFER/ZSTD and append-only dictionary updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta

open Stream.Mixed.Values (Bases Batch TypedColumn baseField dictionaryFields rowWork)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open BodyCompression (ExpandedBuffer)
open Values.Delta (Update replay)
open Zstd.Internal (Allowance PlannedRecord)
open Many (narrow)
open Many.Delta (UpdateBlock)

structure Limits where
  typed : Values.Delta.Limits := {}
  body : BodyCompression.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

inductive OpenError where
  | indexed (cause : Zstd.OpenError)
  | lifecycle (cause : Values.Delta.OpenError)
  deriving DecidableEq, Repr

namespace Internal

def codec (limits : Limits) : Zstd.Limits :=
  ⟨limits.typed.many, limits.body, limits.physicalBytes⟩

def profile (limits : Limits) : Compressed.Profile Allowance ExpandedBuffer Zstd.BodyError :=
  { Zstd.Internal.profile (codec limits) with
    footer := fun ipc => readZstdMixedValueFileFooterWith limits.body.schemaNameBytes ipc limits.typed.deltas }

def reservation (limits : Limits) :
    Compressed.Reservation Allowance Zstd.BodyError Zstd.Internal.Remaining Zstd.OpenError :=
  Zstd.Internal.reservation (codec limits)

structure PlannedUpdate (limits : Limits) (kinds : List (Int × Arrow.FieldType)) (frameLimits : File.Limits) (input : KBytes) where
  original : UpdateBlock frameLimits input (profile limits).parse
  kind : Arrow.FieldType
  declared : kinds.lookup original.id = some kind
  allowance : Allowance

def reserveUpdates (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    (kinds : List (Int × Arrow.FieldType)) (ordinal : Nat) (budget : Zstd.Internal.Remaining) :
    (blocks : List (UpdateBlock frameLimits input (profile limits).parse)) →
      Except OpenError ({plans : List (PlannedUpdate limits kinds frameLimits input) //
        plans.map (·.original) = blocks} × Zstd.Internal.Remaining)
  | [] => .ok (⟨[], rfl⟩, budget)
  | update :: rest => do
    let role := Many.BlockRole.dictionary ordinal
    match declared : kinds.lookup update.id with
    | none => throw (.lifecycle (.dictionary ordinal update.descriptor.offset (.unknownId update.id)))
    | some kind =>
      let policy := reservation limits
      let (prepared, next) ← (policy.reserve frameLimits.ipc input [baseField kind] role
        update.descriptor update.block.message budget).mapError .indexed
      let allowance ← prepared.mapError (.indexed ∘ policy.bodyError role update.descriptor.offset)
      let (tail, remaining) ← reserveUpdates limits kinds (ordinal + 1) next rest
      return (⟨⟨update, kind, declared, allowance⟩ :: tail.val,
        congrArg (update :: ·) tail.property⟩, remaining)

def readUpdate (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (plan : PlannedUpdate limits kinds frameLimits input) :
    Except Zstd.BodyError TypedColumn :=
  Compressed.Internal.readDictionary (profile limits) frameLimits.ipc input plan.kind
    plan.original.descriptor plan.original.block.message plan.allowance

inductive UpdatesDecoded (limits : Limits) {kinds : List (Int × Arrow.FieldType)}
    {frameLimits : File.Limits} {input : KBytes} :
    List (PlannedUpdate limits kinds frameLimits input) → List Update → Prop
  | nil : UpdatesDecoded limits [] []
  | cons {plan rest values tail} (decoded : readUpdate limits plan = .ok values)
      (suffix : UpdatesDecoded limits rest tail) :
      UpdatesDecoded limits (plan :: rest) (⟨plan.original.id, plan.original.delta, values⟩ :: tail)

def loadUpdates (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (ordinal : Nat) :
    (plans : List (PlannedUpdate limits kinds frameLimits input)) →
    Except OpenError {events : List Update // UpdatesDecoded limits plans events}
  | [] => .ok ⟨[], .nil⟩
  | plan :: rest =>
    match decoded : readUpdate limits plan with
    | .error cause => .error (.indexed (.body (.dictionary ordinal) plan.original.descriptor.offset cause))
    | .ok values => do
      let tail ← loadUpdates limits (ordinal + 1) rest
      return ⟨⟨plan.original.id, plan.original.delta, values⟩ :: tail.val, .cons decoded tail.property⟩

end Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Internal
  (profile codec PlannedUpdate UpdatesDecoded)

structure Index (limits : Limits) (input : KBytes) where
  opened : Compressed.Opened (profile limits) limits.typed.many input
  updates : List (PlannedUpdate limits (Values.Internal.declarations opened.footer.fields)
    (narrow limits.typed.many opened.footer.fields.length) input)
  updateOrder : updates.map (·.original.descriptor) = opened.footer.dictionaries
  events : List Update
  decoded : UpdatesDecoded limits updates events
  dictionaries : Bases
  final : dictionaries = replay events
  recordIndex : Compressed.RecordIndex (profile limits) limits.typed.many input opened.footer dictionaries

abbrev Index.footer {limits : Limits} {input : KBytes} (index : Index limits input) := index.opened.footer

/-- Check the two footer vectors, then reserve codec costs for all bodies
before decoding updates. Records use the final dictionary footer fold. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let policy := Internal.reservation limits
  let opened ← (Compressed.openLayout (profile limits) policy limits.typed.many input).mapError .indexed
  let footer := opened.footer
  let fields := footer.fields
  let (frames, work) ← (Many.Delta.Internal.checkFrameHeadersUsing (profile limits).parse limits.typed input
    fields.length (rowWork fields) (dictionaryFields fields) opened.layout.work footer.dictionaries
    footer.records).mapError .lifecycle
  let (plans, remaining) ← Internal.reserveUpdates limits (Values.Internal.declarations fields)
    0 (policy.initial work) frames.updateBlocks
  let records ← (Compressed.Internal.reserveRecords policy (layoutFields fields)
    0 remaining frames.recordBlocks).mapError .indexed
  let events ← Internal.loadUpdates limits 0 plans.val
  let dictionaries := replay events.val
  let bindings ← (Stream.Mixed.Values.Internal.bindFields dictionaries fields).mapError fun
    | .stream (.missingBase id) => .lifecycle (.file (.missingBase id))
    | _ => .lifecycle (.file (.file (.schema (.malformed .batchLayout))))
  let recordIndex : Compressed.RecordIndex (profile limits) limits.typed.many input footer dictionaries :=
    ⟨opened.span.source, bindings, records.val,
      by simpa only [List.map_map, Function.comp_def] using
        (congrArg (List.map (·.descriptor)) records.property).trans frames.recordOrder,
      by simpa only [← records.property, List.map_map, Function.comp_def] using frames.rowBudget⟩
  return ⟨opened, plans.val,
    by
      change _ = footer.dictionaries
      simpa only [List.map_map, Function.comp_def] using
        (congrArg (List.map (·.descriptor)) plans.property).trans frames.updateOrder,
    events.val, events.property, dictionaries, rfl, recordIndex⟩

abbrev Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) :=
  index.recordIndex.readBatchAt

abbrev Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) :=
  index.recordIndex.observe

/-- Original dictionary descriptor and checked logical value buffers at one
footer ordinal. The message identifies its schema ID and append flag. -/
def UpdateWire (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (plan : PlannedUpdate limits kinds frameLimits input) (event : Update) : Prop :=
  kinds.lookup event.id = some event.values.kind ∧
  Stream.MessageWireUsing readZstdBatchMessage frameLimits input plan.original.descriptor.offset
    (plan.original.descriptor.metadataLength - 8) plan.original.block.message ∧
  plan.original.block.message.bodyLength = plan.original.descriptor.bodyLength ∧
  plan.original.block.message.kind = .dictionary event.id event.delta ∧
  ∃ logical, Zstd.BodyWire (codec limits) input [baseField event.values.kind]
      plan.original.descriptor plan.original.block.message plan.allowance logical ∧
    Stream.Mixed.Values.Compressed.BaseColumnWire ExpandedBuffer.bytes event.values.kind
      plan.original.block.message.metadata.nodes logical event.values.cells

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta
