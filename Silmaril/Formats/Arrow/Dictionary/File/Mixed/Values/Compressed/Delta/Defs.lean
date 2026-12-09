module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Defs

/-! Shared indexed traversal for bounded typed dictionary appends with per-buffer compression. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta

open Stream.Mixed.Values (Bases Batch TypedColumn baseField dictionaryFields rowWork)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open Values.Delta (Update replay)
open Many (narrow)
open Many.Delta (UpdateBlock)

inductive OpenError (ζ : Type) where
  | indexed (cause : ζ)
  | lifecycle (cause : Values.Delta.OpenError)
  deriving DecidableEq, Repr

variable {α β ε γ ζ : Type}

namespace Internal

structure PlannedUpdate (parse : File.BatchParser) (α : Type) (kinds : List (Int × Arrow.FieldType))
    (frameLimits : File.Limits) (input : KBytes) where
  original : UpdateBlock frameLimits input parse
  kind : Arrow.FieldType
  declared : kinds.lookup original.id = some kind
  allowance : α

def reserveUpdates {parse : File.BatchParser} (policy : Compressed.Reservation α ε γ ζ) {frameLimits : File.Limits} {input : KBytes}
    (kinds : List (Int × Arrow.FieldType)) (ordinal : Nat) (budget : γ) :
    (blocks : List (UpdateBlock frameLimits input parse)) →
      Except (OpenError ζ) ({plans : List (PlannedUpdate parse α kinds frameLimits input) //
        plans.map (·.original) = blocks} × γ)
  | [] => .ok (⟨[], rfl⟩, budget)
  | update :: rest => do
    let role := Many.BlockRole.dictionary ordinal
    match declared : kinds.lookup update.id with
    | none => throw (.lifecycle (.dictionary ordinal update.descriptor.offset (.unknownId update.id)))
    | some kind =>
      let (prepared, next) ← (policy.reserve frameLimits.ipc input [baseField kind] role
        update.descriptor update.block.message budget).mapError .indexed
      let allowance ← prepared.mapError (.indexed ∘ policy.bodyError role update.descriptor.offset)
      let (tail, remaining) ← reserveUpdates policy kinds (ordinal + 1) next rest
      return (⟨⟨update, kind, declared, allowance⟩ :: tail.val,
        congrArg (update :: ·) tail.property⟩, remaining)

def readUpdate (profile : Compressed.Profile α β ε) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (plan : PlannedUpdate profile.parse α kinds frameLimits input) :
    Except ε TypedColumn :=
  Compressed.Internal.readDictionary profile frameLimits.ipc input plan.kind
    plan.original.descriptor plan.original.block.message plan.allowance

inductive UpdatesDecoded (profile : Compressed.Profile α β ε) {kinds : List (Int × Arrow.FieldType)}
    {frameLimits : File.Limits} {input : KBytes} :
    List (PlannedUpdate profile.parse α kinds frameLimits input) → List Update → Prop
  | nil : UpdatesDecoded profile [] []
  | cons {plan rest values tail} (decoded : readUpdate profile plan = .ok values)
      (suffix : UpdatesDecoded profile rest tail) :
      UpdatesDecoded profile (plan :: rest) (⟨plan.original.id, plan.original.delta, values⟩ :: tail)

def loadUpdates (profile : Compressed.Profile α β ε)
    (bodyError : Many.BlockRole → Nat → ε → ζ) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (ordinal : Nat) :
    (plans : List (PlannedUpdate profile.parse α kinds frameLimits input)) →
    Except (OpenError ζ) {events : List Update // UpdatesDecoded profile plans events}
  | [] => .ok ⟨[], .nil⟩
  | plan :: rest =>
    match decoded : readUpdate profile plan with
    | .error cause => .error (.indexed (bodyError (.dictionary ordinal) plan.original.descriptor.offset cause))
    | .ok values => do
      let tail ← loadUpdates profile bodyError (ordinal + 1) rest
      return ⟨⟨plan.original.id, plan.original.delta, values⟩ :: tail.val, .cons decoded tail.property⟩

end Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Internal
  (PlannedUpdate UpdatesDecoded)

structure Index (profile : Compressed.Profile α β ε) (limits : Values.Delta.Limits) (input : KBytes) where
  opened : Compressed.Opened profile limits.many input
  updates : List (PlannedUpdate profile.parse α (Values.Internal.declarations opened.footer.fields)
    (narrow limits.many opened.footer.fields.length) input)
  updateOrder : updates.map (·.original.descriptor) = opened.footer.dictionaries
  events : List Update
  decoded : UpdatesDecoded profile updates events
  dictionaries : Bases
  final : dictionaries = replay events
  recordIndex : Compressed.RecordIndex profile limits.many input opened.footer dictionaries

abbrev Index.footer {profile : Compressed.Profile α β ε} {limits : Values.Delta.Limits} {input : KBytes} (index : Index profile limits input) := index.opened.footer

/-- Check the two footer vectors, then reserve codec costs for all bodies
before decoding updates. Records use the final dictionary footer fold. -/
def readIndex (profile : Compressed.Profile α β ε) (policy : Compressed.Reservation α ε γ ζ)
    (limits : Values.Delta.Limits) (input : KBytes) : Except (OpenError ζ) (Index profile limits input) := do
  let opened ← (Compressed.openLayout profile policy limits.many input).mapError .indexed
  let footer := opened.footer
  let fields := footer.fields
  let (frames, work) ← (Many.Delta.Internal.checkFrameHeadersUsing profile.parse limits input
    fields.length (rowWork fields) (dictionaryFields fields) opened.layout.work footer.dictionaries
    footer.records).mapError .lifecycle
  let (plans, remaining) ← Internal.reserveUpdates policy (Values.Internal.declarations fields)
    0 (policy.initial work) frames.updateBlocks
  let records ← (Compressed.Internal.reserveRecords policy (layoutFields fields)
    0 remaining frames.recordBlocks).mapError .indexed
  let events ← Internal.loadUpdates profile policy.bodyError 0 plans.val
  let dictionaries := replay events.val
  let bindings ← (Stream.Mixed.Values.Internal.bindFields dictionaries fields).mapError fun
    | .stream (.missingBase id) => .lifecycle (.file (.missingBase id))
    | _ => .lifecycle (.file (.file (.schema (.malformed .batchLayout))))
  let recordIndex : Compressed.RecordIndex profile limits.many input footer dictionaries :=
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

abbrev Index.readBatchAt {profile : Compressed.Profile α β ε} {limits : Values.Delta.Limits} {input : KBytes} (index : Index profile limits input) :=
  index.recordIndex.readBatchAt

abbrev Index.observe {profile : Compressed.Profile α β ε} {limits : Values.Delta.Limits} {input : KBytes} (index : Index profile limits input) :=
  index.recordIndex.observe

/-- Original dictionary descriptor and checked logical value buffers at one
footer ordinal. The message identifies its schema ID and append flag. -/
def UpdateWire (profile : Compressed.Profile α β ε) (wire : Compressed.BodyRelation α β) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (plan : PlannedUpdate profile.parse α kinds frameLimits input) (event : Update) : Prop :=
  kinds.lookup event.id = some event.values.kind ∧
  Stream.MessageWireUsing profile.parse frameLimits input plan.original.descriptor.offset
    (plan.original.descriptor.metadataLength - 8) plan.original.block.message ∧
  plan.original.block.message.bodyLength = plan.original.descriptor.bodyLength ∧
  plan.original.block.message.kind = .dictionary event.id event.delta ∧
  ∃ logical, wire input [baseField event.values.kind]
      plan.original.descriptor plan.original.block.message plan.allowance logical ∧
    Stream.Mixed.Values.Compressed.BaseColumnWire profile.bytes event.values.kind
      plan.original.block.message.metadata.nodes logical event.values.cells

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta
