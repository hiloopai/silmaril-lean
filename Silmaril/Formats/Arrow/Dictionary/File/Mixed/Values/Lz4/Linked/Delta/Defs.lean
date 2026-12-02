module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Defs

/-! Opt-in indexed V5 typed dictionary files with append-only dictionaries and
BUFFER/LZ4_FRAME linked/independent dispatch. Replacements remain refused. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta

open Values.Delta (Update)
open File.Mixed.Values.Lz4.Linked.Internal (Allowance Budget)
open BodyCompression.Lz4Frame (Plan)
open BodyCompression.Lz4Frame.Multi (Expanded Quota)
abbrev BodyError := Stream.Mixed.Values.Lz4.Linked.Error

structure Limits where
  typed : Values.Delta.Limits := {}
  body : BodyCompression.Lz4Frame.Multi.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

abbrev OpenError := Compressed.Delta.OpenError File.Mixed.Values.Lz4.Linked.OpenError

namespace Internal

def codec (limits : Limits) : File.Mixed.Values.Lz4.Linked.Limits :=
  ⟨limits.typed.many, limits.body, limits.physicalBytes⟩

def profile (limits : Limits) : Compressed.Profile Allowance
    BodyCompression.Lz4Frame.Multi.Expanded Stream.Mixed.Values.Lz4.Linked.Error :=
  { File.Mixed.Values.Lz4.Linked.Internal.profile (codec limits) with
    footer := fun ipc => readLz4MixedValueFileFooterWith ipc limits.typed.deltas }

/-- The opening scan counts frame envelopes, leaving actual expansion to
the selected read. It uses the same mode check and fuel as counted decoding. -/
def countFrame (source : KBytes) (index : Nat) (available : Quota) (byteWork : Nat) :
    Except BodyCompression.Lz4Frame.Multi.Error Nat := do
  let workBlocks := available.work - byteWork
  let fuel := min available.blocks workBlocks
  let workLimited := workBlocks < available.blocks
  if BodyCompression.Lz4Frame.Multi.Internal.linkedPayload source then
    let parsed ← (Compression.Lz4Frame.Linked.parseWith fuel
      (if workLimited then .workLimit else .blockLimit) source.toList).mapError (.linkedFrame index)
    return parsed.val.blocks.length
  else
    let parsed ← (Compression.Lz4Frame.Multi.Internal.parse fuel
      (if workLimited then .workLimit else .blockLimit) source.toList).mapError (.frame index)
    return parsed.val.blocks.length

def countBuffers (body : KBytes) (index : Nat) (available : Quota) :
    List Plan → Except BodyCompression.Lz4Frame.Multi.Error Quota
  | [] => .ok ⟨0, 0⟩
  | plan :: tail => do
    let byteWork := plan.compressedLength + plan.expandedLength
    if available.work < byteWork then throw (.workLimit index byteWork available.work)
    let blocks ← match plan.lengthPrefix with
      | .compressed _ => countFrame (BodyCompression.payload body plan.wire) index available byteWork
      | _ => pure 0
    let used : Quota := ⟨blocks, byteWork + blocks⟩
    let rest ← countBuffers body (index + 1) (available.remaining used) tail
    return ⟨used.blocks + rest.blocks, used.work + rest.work⟩

def quotaError : BodyError → Bool
  | .buffer (.workLimit ..) | .buffer (.frame _ .blockLimit) | .buffer (.frame _ .workLimit)
  | .buffer (.linkedFrame _ .blockLimit) | .buffer (.linkedFrame _ .workLimit) => true
  | _ => false

def reserve (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (role : Many.BlockRole) (descriptor : FileBlock) (message : BatchMessage) (before : Budget) :
    Except Linked.OpenError (Except BodyError Allowance × Budget) := do
  let refuse := Linked.OpenError.budget role descriptor.offset
  let scan ← Compressed.Internal.reserveFixed (refuse .physicalBytes) (refuse .work)
    descriptor message before.physical before.work
  let fixed := 2 * scan
  let planned : Except BodyError (Nat × Quota) := do
    let body ← Stream.Mixed.Values.Lz4.Linked.Internal.openBody ipc input fields
      (descriptor.offset + descriptor.metadataLength) message
    let plans ← (BodyCompression.Lz4Frame.Internal.prepare
      { limits.body.body with expandedBytes := min before.expanded (before.work - fixed) }
      message.bodyLength body message.metadata.buffers).mapError (.buffer ∘ .body)
    let charge ← (countBuffers body 0 before.quota plans).mapError .buffer
    return ((plans.map Plan.expandedLength).sum, charge)
  match planned with
  | .error (.buffer (.body (.expansionLimit charged _))) =>
    if before.expanded < charged then throw (refuse .expandedBytes charged before.expanded)
    else throw (refuse .work (fixed + charged) before.work)
  | .error cause =>
    if quotaError cause then throw (.body role descriptor.offset cause)
    else return (.error cause, before.debit descriptor.bodyLength 0 fixed ⟨0, 0⟩)
  | .ok (expanded, charge) =>
    return (.ok ⟨expanded, scan + expanded, charge⟩,
      before.debit descriptor.bodyLength expanded (fixed + expanded) charge)

def reservation (limits : Limits) : Compressed.Reservation Allowance BodyError Budget Linked.OpenError :=
  { Linked.Internal.reservation (codec limits) with reserve := reserve limits }

abbrev PlannedUpdate (limits : Limits) :=
  Compressed.Delta.Internal.PlannedUpdate (profile limits).parse Allowance

end Internal

abbrev Index (limits : Limits) := Compressed.Delta.Index (Internal.profile limits) limits.typed

/-- Validate the footer vectors and reserve one cumulative linked/independent
allowance across every base, append and record body before loading updates. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) :=
  Compressed.Delta.readIndex (Internal.profile limits) (Internal.reservation limits) limits.typed input

abbrev Index.footer {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.footer index
abbrev Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.readBatchAt index
abbrev Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.observe index

abbrev UpdateWire (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (plan : Internal.PlannedUpdate limits kinds frameLimits input)
    (event : Update) :=
  Compressed.Delta.UpdateWire (Internal.profile limits)
    (File.Mixed.Values.Lz4.Linked.BodyWire (Internal.codec limits)) plan event

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta
