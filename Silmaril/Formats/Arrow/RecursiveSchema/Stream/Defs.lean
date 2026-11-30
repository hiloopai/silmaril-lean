module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs

/-! Native recursive IPC streams with one checked Schema, ordered logical
RecordBatches and exact modern EOS. A terminal failure retains the completed
prefix and the original failing ordinal and cursor. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Stream

@[expose] public section

structure Completed (O : Type := Batch.Rows.Observation) where
  ordinal : Nat
  offset : Nat
  metadataSize : Nat
  bodyLength : Nat
  observed : O
  deriving BEq, Repr

def Completed.next {O : Type} (batch : Completed O) : Nat :=
  batch.offset + 8 + batch.metadataSize + batch.bodyLength

def Completed.ofFrame {K O : Type} [Batch.LayoutKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {offset : Nat}
    (ordinal : Nat) (frame : Batch.Frame limits schema input offset)
    (observed : O) : Completed O :=
  ⟨ordinal, offset, frame.metadataSize, frame.header.bodyLength, observed⟩

inductive Cause (E : Type := Batch.Rows.Error) where
  | envelope (original : Arrow.Error)
  | batchLimit
  | trailingBytes
  | batch (original : Batch.Error)
  | rows (original : E)
  deriving DecidableEq, Repr

inductive End (E : Type := Batch.Rows.Error) where
  | eos (ordinal offset : Nat)
  | failed (ordinal offset : Nat) (cause : Cause E)
  deriving DecidableEq, Repr

def End.offset {E : Type} : End E → Nat
  | .eos _ offset | .failed _ offset _ => offset

structure Trace (K : Type := Wire.Kind) (O : Type := Batch.Rows.Observation)
    (E : Type := Batch.Rows.Error) where
  schema : Schema K
  schemaEnd : Nat
  batches : List (Completed O)
  terminal : End E
  deriving Repr

instance {K O E : Type} [BEq K] [BEq O] [DecidableEq E] : BEq (Trace K O E) where
  beq left right :=
    left.schema == right.schema && left.schemaEnd == right.schemaEnd &&
      left.batches == right.batches && left.terminal == right.terminal

/-- A frame's semantic reader and the proposition it must certify.
The strict stream owns framing, cursor progression, and the completed prefix. -/
structure Observer (K O E : Type) [Batch.LayoutKind K] where
  decode : ∀ {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {offset : Nat},
    Batch.Frame limits schema input offset → Except E O
  wire : ∀ {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {offset : Nat},
    Batch.Frame limits schema input offset → O → Prop

def Observer.Sound {K O E : Type} [Batch.LayoutKind K] (observer : Observer K O E) : Prop :=
  ∀ {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {offset : Nat}
    {frame : Batch.Frame limits schema input offset} {observed : O},
    observer.decode frame = .ok observed → observer.wire frame observed

def rowObserver (K : Type) [IpcKind K] : Observer K Batch.Rows.Observation Batch.Rows.Error :=
  ⟨Batch.Rows.decode, Batch.Rows.ObservationWire⟩

/-- A completed batch spends one unit of fuel. Envelope inspection,
including the exact EOS check, still runs at zero remaining batches. -/
inductive StepWith (O E : Type) : Nat → Type where
  | stop {remaining : Nat} (terminal : End E) : StepWith O E remaining
  | yield {remaining : Nat} (batch : Completed O) : StepWith O E (remaining + 1)

abbrev Step := StepWith Batch.Rows.Observation Batch.Rows.Error

namespace Step
abbrev stop := @StepWith.stop Batch.Rows.Observation Batch.Rows.Error
abbrev yield := @StepWith.yield Batch.Rows.Observation Batch.Rows.Error
end Step

def pollRecordWith {K O E : Type} [Batch.LayoutKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (schema : Schema K) (input : KBytes) (wf : input.wf = true)
    (ordinal offset size : Nat)
    (envelope : Arrow.readEnvelope limits.schema.ipc input offset = .ok (.metadata size)) :
    (remaining : Nat) → StepWith O E remaining
  | 0 => .stop (.failed ordinal offset .batchLimit)
  | fuel + 1 =>
    match Batch.readMetadataFrame limits schema input offset size wf envelope with
    | .error cause => .stop (.failed ordinal offset (.batch cause))
    | .ok frame =>
      match observer.decode frame with
      | .error cause => .stop (.failed ordinal offset (.rows cause))
      | .ok observed => .yield (remaining := fuel) (Completed.ofFrame ordinal frame observed)

def pollWith {K O E : Type} [Batch.LayoutKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (schema : Schema K) (input : KBytes) (wf : input.wf = true)
    (ordinal offset remaining : Nat) : StepWith O E remaining :=
  match envelope : Arrow.readEnvelope limits.schema.ipc input offset with
  | .error cause => .stop (.failed ordinal offset (.envelope cause))
  | .ok .eos =>
    if offset + 8 = input.len then .stop (.eos ordinal offset)
    else .stop (.failed ordinal offset .trailingBytes)
  | .ok (.metadata size) =>
    pollRecordWith observer limits schema input wf ordinal offset size envelope remaining

/-- Accumulate complete batches in reverse so the drain is tail recursive. -/
def drainWith {K O E : Type} [Batch.LayoutKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (schema : Schema K) (input : KBytes) (wf : input.wf = true) :
    Nat → Nat → Nat → List (Completed O) → List (Completed O) × End E
  | 0, ordinal, offset, completed =>
    match pollWith observer limits schema input wf ordinal offset 0 with
    | .stop terminal => (completed.reverse, terminal)
  | fuel + 1, ordinal, offset, completed =>
    match pollWith observer limits schema input wf ordinal offset (fuel + 1) with
    | .stop terminal => (completed.reverse, terminal)
    | .yield batch => drainWith observer limits schema input wf fuel (ordinal + 1) batch.next (batch :: completed)

/-- A failed open yields the original schema error. Once it opens, the
result always contains a trace, even if its first record fails. -/
def readTraceWith {K O E : Type} [Batch.LayoutKind K] [SchemaKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (input : KBytes) : Except RecursiveSchema.Error (Trace K O E) :=
  match opened : RecursiveSchema.readFrameFor K limits.schema input with
  | .error error => .error error
  | .ok (schema, offset) =>
    let (batches, terminal) := drainWith observer limits schema input (RecursiveSchema.readFrameFor_source opened)
      limits.schema.ipc.batches 0 offset []
    .ok ⟨schema, offset, batches, terminal⟩

def pollRecord {K : Type} [IpcKind K] (limits : Batch.Limits) (schema : Schema K)
    (input : KBytes) (wf : input.wf = true) (ordinal offset size : Nat)
    (envelope : Arrow.readEnvelope limits.schema.ipc input offset = .ok (.metadata size)) :
    (remaining : Nat) → Step remaining :=
  pollRecordWith (rowObserver K) limits schema input wf ordinal offset size envelope

def poll {K : Type} [IpcKind K] (limits : Batch.Limits) (schema : Schema K)
    (input : KBytes) (wf : input.wf = true) (ordinal offset remaining : Nat) : Step remaining :=
  pollWith (rowObserver K) limits schema input wf ordinal offset remaining

def drain {K : Type} [IpcKind K] (limits : Batch.Limits) (schema : Schema K)
    (input : KBytes) (wf : input.wf = true) :
    Nat → Nat → Nat → List Completed → List Completed × End :=
  drainWith (rowObserver K) limits schema input wf

def readTraceFor (K : Type) [IpcKind K] (limits : Batch.Limits) (input : KBytes) :
    Except RecursiveSchema.Error (Trace K) :=
  readTraceWith (rowObserver K) limits input

def readTrace (limits : Batch.Limits) (input : KBytes) : Except RecursiveSchema.Error Trace :=
  readTraceFor Wire.Kind limits input

inductive Error (E : Type := Batch.Rows.Error) where
  | schema (original : RecursiveSchema.Error)
  | failed (ordinal offset : Nat) (cause : Cause E)
  deriving DecidableEq, Repr

/-- Strict success requires the explicit modern EOS to exhaust the input.
Use `readTrace` to retain completed batches after a terminal failure. -/
def readWith {K O E : Type} [Batch.LayoutKind K] [SchemaKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (input : KBytes) : Except (Error E) (Trace K O E) := do
  let trace ← (readTraceWith observer limits input).mapError .schema
  match trace.terminal with
  | .eos .. => return trace
  | .failed ordinal offset cause => .error (.failed ordinal offset cause)

def readFor (K : Type) [IpcKind K] (limits : Batch.Limits) (input : KBytes) :
    Except Error (Trace K) :=
  readWith (rowObserver K) limits input

def read (limits : Batch.Limits) (input : KBytes) : Except Error Trace :=
  readFor Wire.Kind limits input

/-- A complete batch binds to the original frame at this cursor and to the
single-batch logical and physical wire witnesses. -/
def RecordWireWith {K O E : Type} [Batch.LayoutKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (schema : Schema K) (input : KBytes) (ordinal offset : Nat)
    (record : Completed O) : Prop :=
  ∃ (frame : Batch.Frame limits schema input offset) (observed : O),
    Batch.readFrame limits schema input offset = .ok frame ∧
    observer.decode frame = .ok observed ∧
    observer.wire frame observed ∧
    record = Completed.ofFrame ordinal frame observed

/-- The terminal cause at an original cursor, with the stage's exact result.
The budget is checked after the envelope and before any record metadata. -/
inductive FailureWireWith {K O E : Type} [Batch.LayoutKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (schema : Schema K) (input : KBytes) (offset : Nat) :
    Nat → Cause E → Prop where
  | envelope {remaining cause} :
      Arrow.readEnvelope limits.schema.ipc input offset = .error cause →
      FailureWireWith observer limits schema input offset remaining (.envelope cause)
  | trailingBytes {remaining} :
      EnvelopeWire limits.schema.ipc input.toList offset .eos →
      offset + 8 ≠ input.len →
      FailureWireWith observer limits schema input offset remaining .trailingBytes
  | batchLimit {size} :
      EnvelopeWire limits.schema.ipc input.toList offset (.metadata size) →
      FailureWireWith observer limits schema input offset 0 .batchLimit
  | batch {remaining size cause} :
      EnvelopeWire limits.schema.ipc input.toList offset (.metadata size) →
      Batch.readFrame limits schema input offset = .error cause →
      FailureWireWith observer limits schema input offset (remaining + 1) (.batch cause)
  | rows {remaining} {frame : Batch.Frame limits schema input offset} {cause} :
      Batch.readFrame limits schema input offset = .ok frame →
      observer.decode frame = .error cause →
      FailureWireWith observer limits schema input offset (remaining + 1) (.rows cause)

def EndWireWith {K O E : Type} [Batch.LayoutKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (schema : Schema K) (input : KBytes)
    (remaining ordinal offset : Nat) : End E → Prop
  | .eos ended atByte =>
    ended = ordinal ∧ atByte = offset ∧
      EnvelopeWire limits.schema.ipc input.toList offset .eos ∧ offset + 8 = input.len
  | .failed failed atByte cause =>
    failed = ordinal ∧ atByte = offset ∧ FailureWireWith observer limits schema input offset remaining cause

def StepWireWith {K O E : Type} [Batch.LayoutKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (schema : Schema K) (input : KBytes)
    (ordinal offset : Nat) {remaining : Nat} : StepWith O E remaining → Prop
  | .stop terminal => EndWireWith observer limits schema input remaining ordinal offset terminal
  | .yield batch => RecordWireWith observer limits schema input ordinal offset batch

/-- Consecutive completed records before the first terminal outcome.
Each step consumes one batch and advances to its exact frame end. -/
inductive CursorChainWith {K O E : Type} [Batch.LayoutKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (schema : Schema K) (input : KBytes) :
    Nat → Nat → Nat → List (Completed O) → End E → Prop where
  | stop {remaining ordinal offset terminal} :
      EndWireWith observer limits schema input remaining ordinal offset terminal →
      CursorChainWith observer limits schema input remaining ordinal offset [] terminal
  | more {remaining ordinal offset batch batches terminal} :
      RecordWireWith observer limits schema input ordinal offset batch →
      CursorChainWith observer limits schema input remaining (ordinal + 1) batch.next batches terminal →
      CursorChainWith observer limits schema input (remaining + 1) ordinal offset (batch :: batches) terminal

structure TraceWireWith {K O E : Type} [Batch.LayoutKind K] [SchemaKind K]
    (observer : Observer K O E) (limits : Batch.Limits) (input : KBytes) (trace : Trace K O E) : Prop where
  source : input.wf = true
  schema :
    ∃ size, trace.schemaEnd = 8 + size ∧
      EnvelopeWire limits.schema.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      SchemaWire limits.schema (input.slice 8 size) trace.schema
  chain : CursorChainWith observer limits trace.schema input limits.schema.ipc.batches 0 trace.schemaEnd
    trace.batches trace.terminal

abbrev RecordWire {K : Type} [IpcKind K] := RecordWireWith (rowObserver K)
abbrev FailureWire {K : Type} [IpcKind K] := FailureWireWith (rowObserver K)
abbrev EndWire {K : Type} [IpcKind K] := EndWireWith (rowObserver K)
abbrev StepWire {K : Type} [IpcKind K] := StepWireWith (rowObserver K)
abbrev CursorChain {K : Type} [IpcKind K] := CursorChainWith (rowObserver K)
abbrev TraceWire {K : Type} [IpcKind K] := TraceWireWith (rowObserver K)

namespace FailureWire
abbrev envelope {K : Type} [IpcKind K] := @FailureWireWith.envelope K _ _ _ (rowObserver K)
abbrev trailingBytes {K : Type} [IpcKind K] := @FailureWireWith.trailingBytes K _ _ _ (rowObserver K)
abbrev batchLimit {K : Type} [IpcKind K] := @FailureWireWith.batchLimit K _ _ _ (rowObserver K)
abbrev batch {K : Type} [IpcKind K] := @FailureWireWith.batch K _ _ _ (rowObserver K)
abbrev rows {K : Type} [IpcKind K] := @FailureWireWith.rows K _ _ _ (rowObserver K)
end FailureWire

namespace CursorChain
abbrev stop {K : Type} [IpcKind K] := @CursorChainWith.stop K _ _ _ (rowObserver K)
abbrev more {K : Type} [IpcKind K] := @CursorChainWith.more K _ _ _ (rowObserver K)
end CursorChain

namespace TraceWire
abbrev mk {K : Type} [IpcKind K] := @TraceWireWith.mk K _ _ _ _ (rowObserver K)
abbrev source {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {trace : Trace K}
    (wire : TraceWire limits input trace) := TraceWireWith.source wire
abbrev schema {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {trace : Trace K}
    (wire : TraceWire limits input trace) := TraceWireWith.schema wire
abbrev chain {K : Type} [IpcKind K] {limits : Batch.Limits} {input : KBytes} {trace : Trace K}
    (wire : TraceWire limits input trace) := TraceWireWith.chain wire
end TraceWire

end

end Silmaril.Formats.Arrow.RecursiveSchema.Stream
