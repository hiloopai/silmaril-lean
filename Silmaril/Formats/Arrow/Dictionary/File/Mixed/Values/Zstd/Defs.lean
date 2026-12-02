module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Defs

/-! Bounded indexed files with full typed bases and BUFFER/ZSTD bodies. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd

open BodyCompression (ExpandedBuffer)
open BodyCompression.Stream (Budget)
abbrev BodyError := Stream.Mixed.Values.Zstd.Error
open Stream.Mixed.Values.Zstd.Internal (State)

structure Limits where
  typed : Values.Limits := {}
  /-- Codec budgets are shared by full bases and records. The IPC
  framing and metadata limits come from `typed.file.ipc`. -/
  body : BodyCompression.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

inductive BudgetKind where
  | physicalBytes | expandedBytes | work
  deriving DecidableEq, Repr

inductive OpenError where
  | file (cause : Values.OpenError)
  | budget (role : Many.BlockRole) (offset : Nat) (kind : BudgetKind) (charged available : Nat)
  | body (role : Many.BlockRole) (offset : Nat) (cause : BodyError)
  deriving DecidableEq, Repr

abbrev BatchError := Compressed.BatchError BodyError
abbrev Observation := Compressed.Observation BodyError

namespace Internal

structure Remaining where
  physical : Nat
  work : Nat
  codec : Budget

structure Allowance where
  work : Nat
  codec : Budget

def Allowance.state (allowance : Allowance) (descriptor : FileBlock) : State :=
  ⟨⟨0, descriptor.offset, allowance.work⟩, descriptor.bodyLength, allowance.codec⟩

def streamLimits (limits : Limits) : Stream.Mixed.Values.Zstd.Limits :=
  { body := limits.body }

/-- Resource refusals stop index opening. Other body-plan
failures can be retained at a single record ordinal. -/
def resourceError : BodyError → Bool
  | .buffer (.compressedBytesLimit ..) | .buffer (.historyWorkLimit ..) |
    .buffer (.blockLimit ..) | .buffer (.entropyWorkLimit ..) |
    .buffer (.bufferBytesLimit ..) | .budget .. => true
  | .typed (.stream (.frame (.body (.limit .totalRows)))) |
    .typed (.stream (.frame (.body (.limit .totalCells)))) => true
  | _ => false

def reserve (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (role : Many.BlockRole) (descriptor : FileBlock) (message : BatchMessage) (before : Remaining) :
    Except OpenError (Except BodyError Allowance × Remaining) := do
  let refuse := OpenError.budget role descriptor.offset
  let bodyError := OpenError.body role descriptor.offset
  let scan ← Compressed.Internal.reserveFixed (refuse .physicalBytes) (refuse .work)
    descriptor message before.physical before.work
  let fixed := 2 * scan
  let state : State := ⟨⟨0, descriptor.offset, before.work⟩, before.physical, before.codec⟩
  let planned : Except BodyError (BodyCompression.Internal.Prepared × Budget) := do
    let body ← (Stream.Mixed.Values.Compressed.Internal.openBody ipc input fields
      (descriptor.offset + descriptor.metadataLength) message)
        |>.mapError (.typed ∘ .stream ∘ .frame ∘ .body)
    Stream.Mixed.Values.Zstd.Internal.prepare (streamLimits limits) fields state fixed message body
  let remaining : Remaining := ⟨before.physical - descriptor.bodyLength, before.work - fixed, before.codec⟩
  match planned with
  | .error (.buffer (.expansionLimit charged _)) =>
    if charged > before.codec.expanded then throw (refuse .expandedBytes charged before.codec.expanded)
    else throw (refuse .work (fixed + charged) before.work)
  | .error cause =>
    if resourceError cause then throw (bodyError cause)
    else return (.error cause, remaining)
  | .ok (_, charge) =>
    return (.ok ⟨scan + charge.expanded, charge⟩,
      { remaining with work := remaining.work - charge.expanded, codec := before.codec.subtract charge })

def expandBlock (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (descriptor : FileBlock) (message : BatchMessage) (allowance : Allowance) :
    Except BodyError (List ExpandedBuffer) :=
  (Stream.Mixed.Values.Zstd.Internal.expandStep (streamLimits limits) ipc input fields
    (allowance.state descriptor) 0 (descriptor.metadataLength - 8) message).map Prod.fst

def profile (limits : Limits) : Compressed.Profile Allowance ExpandedBuffer BodyError where
  schema := Stream.Mixed.Values.Zstd.Internal.readNormalizedSchema limits.body.schemaNameBytes
  footer := readZstdMixedValueFileFooter limits.body.schemaNameBytes
  parse := readZstdBatchMessage
  expand := expandBlock limits
  bytes := ExpandedBuffer.bytes
  typedError := .typed

def reservation (limits : Limits) : Compressed.Reservation Allowance BodyError Remaining OpenError where
  initial := fun work => ⟨limits.physicalBytes, work, Budget.ofLimits limits.body⟩
  fileError := .file
  bodyError := .body
  reserve := reserve limits

abbrev PlannedBase := Compressed.Internal.PlannedBase readZstdBatchMessage Allowance
abbrev PlannedRecord := Compressed.Internal.PlannedRecord readZstdBatchMessage Allowance BodyError

end Internal

abbrev Index (limits : Limits) := Compressed.Index (Internal.profile limits) limits.typed

/-- Open the original footer and embedded schema, reserve all body
budgets, then load the typed bases. Records can be read independently. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) :=
  Compressed.readIndex (Internal.profile limits) (Internal.reservation limits) limits.typed input

abbrev Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.readRecord index

abbrev Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.readBatchAt index

abbrev Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.observe index

def BodyWire (limits : Limits) (input : KBytes) (fields : List Arrow.Field)
    (descriptor : FileBlock) (message : BatchMessage) (allowance : Internal.Allowance)
    (logical : List ExpandedBuffer) : Prop :=
  ∃ charge, Stream.Mixed.Values.Zstd.BodyWire (Internal.streamLimits limits) input fields
    (allowance.state descriptor) 0 (descriptor.metadataLength - 8) message logical charge

abbrev BaseWire (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} :=
  Compressed.BaseWire (Internal.profile limits) (BodyWire limits)
    (frameLimits := frameLimits) (input := input) (kinds := kinds)

abbrev RecordWire {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.RecordWire (BodyWire limits) index

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd
