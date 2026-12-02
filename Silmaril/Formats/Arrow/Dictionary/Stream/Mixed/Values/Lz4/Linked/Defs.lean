module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Defs

/-! Bounded flat V5 streams with typed dictionaries and BUFFER/LZ4_FRAME
bodies. One full base per ID. Empty, literal and compressed descriptors
share a physical body, and column decoding consumes their logical bytes. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked

open BodyCompression.Lz4Frame.Multi (Expanded Quota)
open Many.Internal (BasePass BaseStep Cursor)
open Signed.Internal (RecordStep)
open Values.Internal (Binding)

structure Limits where
  typed : Values.Limits := {}
  body : BodyCompression.Lz4Frame.Multi.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

inductive Error where
  | typed (cause : Values.Error)
  | physicalLimit (charged available : Nat)
  | buffer (cause : BodyCompression.Lz4Frame.Multi.Error)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  fields : List MixedValueField
  bases : Bases
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

namespace Internal

structure State where
  cursor : Cursor
  physical : Nat
  expanded : Nat
  quota : Quota

def initial (limits : Limits) (cursor : Cursor) : State :=
  ⟨cursor, limits.physicalBytes, limits.body.body.expandedBytes, limits.body.quota⟩

def fail (state : State) (cause : Error) : Termination :=
  .failed state.cursor.ordinal state.cursor.offset cause

def finish (input : KBytes) (state : State) : Termination :=
  if state.cursor.offset + 8 = input.len then .eos state.cursor.offset
  else fail state (.typed (.stream (.frame .trailingBytes)))

def openFrame :=
  Stream.Internal.readNextUsing readLz4BatchMessage

abbrev layoutFields := Compressed.Internal.layoutFields
abbrev bufferWork := Compressed.Internal.bufferWork
abbrev workBeforeExpansion := Compressed.Internal.workBeforeExpansion

def bodyLimits (limits : Limits) (state : State) (work : Nat) : BodyCompression.Lz4Frame.Multi.Limits :=
  { limits.body with body.expandedBytes := min state.expanded (state.cursor.work - work), quota := state.quota }

def expandedBytes (buffers : List Expanded) : Nat := (buffers.map (·.bytes.len)).sum
def bufferCharge (buffers : List Expanded) : Quota := BodyCompression.Lz4Frame.Multi.totalCharge buffers

def advance (state : State) (size body work expanded : Nat) (charge : Quota) : State :=
  ⟨state.cursor.advance size body (work + expanded), state.physical - body, state.expanded - expanded, state.quota.remaining charge⟩

def bodyError (cause : Arrow.Error) : Error := .typed (.stream (.frame (.body cause)))

def openBody (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (start : Nat) (message : BatchMessage) : Except Error KBytes :=
  (Compressed.Internal.openBody ipc input fields start message).mapError bodyError

def expandBody (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (state : State) (structural size : Nat) (message : BatchMessage) : Except Error (List Expanded) :=
  Compressed.Internal.expandBodyUsing .typed .physicalLimit (fun work body =>
    (BodyCompression.Lz4Frame.Multi.readBodyLinked (bodyLimits limits state work) message.bodyLength body
      message.metadata.buffers).mapError .buffer) ipc input fields state.cursor state.physical structural size message

def decodeBase := Compressed.Internal.decodeBase Expanded.bytes Error.typed

def expandStep (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (state : State) (structural size : Nat) (message : BatchMessage) : Except Error (List Expanded × State) := do
  let logical ← expandBody limits ipc input fields state structural size message
  return (logical, advance state size message.bodyLength (workBeforeExpansion structural size message)
    (expandedBytes logical) (bufferCharge logical))

def profile (limits : Limits) : Compressed.Profile State Expanded Error Termination where
  schema := readMixedValueLz4Fields
  parse := readLz4BatchMessage
  cursor := State.cursor
  withCursor := fun state cursor => { state with cursor }
  bytes := Expanded.bytes
  typedError := .typed
  fail := fail
  finish := finish
  expand := expandStep limits

abbrev readBase (limits : Limits) := Compressed.Internal.readBase (profile limits)
abbrev selectBase (limits : Limits) := Compressed.Internal.selectBase (profile limits)
abbrev nextBase (limits : Limits) := Compressed.Internal.nextBase (profile limits)
abbrev readRecord (limits : Limits) := Compressed.Internal.readRecord (profile limits)
abbrev nextRecord (limits : Limits) := Compressed.Internal.nextRecord (profile limits)
abbrev afterBases (limits : Limits) := Compressed.Internal.afterBases (profile limits) limits.typed

end Internal

def Trace.toCompressed (trace : Trace) : Compressed.Trace Termination :=
  ⟨trace.fields, trace.bases, trace.batches, trace.termination⟩

/-- Open the mixed typed schema once. The reader retains only the complete
base and record prefix and the original offset and ordinal of any refusal. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace :=
  (Compressed.read (Internal.profile limits) limits.typed (Internal.initial limits) input).map
    fun trace => ⟨trace.fields, trace.bases, trace.batches, trace.termination⟩

abbrev MessageWire := Stream.MessageWireUsing readLz4BatchMessage

/-- Physical descriptors still refer to the original carrier. The logical
byte buffers are separate and use the already-checked LZ4 body relation. -/
structure BodyWire (limits : Limits) (input : KBytes) (fields : List Arrow.Field)
    (state : Internal.State) (structural size : Nat) (message : BatchMessage)
    (logical : List Expanded) : Prop where
  original : ∃ body, body.len = message.bodyLength ∧
    body.toList = (input.toList.drop (state.cursor.offset + 8 + size)).take message.bodyLength ∧
    message.metadata.Fits fields body.len ∧
    BodyCompression.Lz4Frame.Multi.BodyWire
      (Internal.bodyLimits limits state (Internal.workBeforeExpansion structural size message))
      message.bodyLength body message.metadata.buffers logical
  physicalBound : message.bodyLength ≤ state.physical
  expandedBound : Internal.expandedBytes logical ≤ state.expanded
  workBound : Internal.workBeforeExpansion structural size message + Internal.expandedBytes logical ≤
    state.cursor.work

abbrev BaseColumnWire := Compressed.BaseColumnWire Expanded.bytes

def Internal.spec (limits : Limits) : Compressed.WireSpec State Expanded where
  body := _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.BodyWire limits
  next := fun _ _ state structural size message logical next =>
    next = advance state size message.bodyLength (workBeforeExpansion structural size message)
      (expandedBytes logical) (BodyCompression.Lz4Frame.Multi.totalCharge logical)

abbrev BaseWire (limits : Limits) := Compressed.BaseWire (Internal.profile limits) (Internal.spec limits)
abbrev BasesWire (limits : Limits) := Compressed.BasesWire (Internal.profile limits) (Internal.spec limits)
abbrev RecordWire (limits : Limits) := Compressed.RecordWire (Internal.profile limits) (Internal.spec limits)
abbrev RecordsWire (limits : Limits) := Compressed.RecordsWire (Internal.profile limits) (Internal.spec limits)
abbrev AfterBasesWire (limits : Limits) :=
  Compressed.AfterBasesWire (Internal.profile limits) (Internal.spec limits) limits.typed

abbrev TraceWire (limits : Limits) (input : KBytes) (trace : Trace) :=
  Compressed.TraceWire (Internal.profile limits) (Internal.spec limits) limits.typed
    (Internal.initial limits) input trace.toCompressed

-- Keep the named constructors and projections of the LZ4 wire witnesses.
namespace BaseWire

variable {limits : Limits}

@[match_pattern] abbrev mk := @Compressed.BaseWire.mk Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)
abbrev declared := @Compressed.BaseWire.declared Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)
abbrev fresh := @Compressed.BaseWire.fresh Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)
abbrev frame := @Compressed.BaseWire.frame Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)

end BaseWire

namespace BasesWire

variable {limits : Limits}

@[match_pattern] abbrev complete := @Compressed.BasesWire.complete Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)
@[match_pattern] abbrev failed := @Compressed.BasesWire.failed Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)
@[match_pattern] abbrev base := @Compressed.BasesWire.base Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)

end BasesWire

namespace RecordsWire

variable {limits : Limits}

@[match_pattern] abbrev failed := @Compressed.RecordsWire.failed Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)
@[match_pattern] abbrev marker := @Compressed.RecordsWire.marker Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)
@[match_pattern] abbrev record := @Compressed.RecordsWire.record Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits)

end RecordsWire

namespace TraceWire

variable {limits : Limits} {input : KBytes} {trace : Trace}

@[match_pattern] abbrev mk := @Compressed.TraceWire.mk Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits) limits.typed (Internal.initial limits) input trace.toCompressed
abbrev wireBound := @Compressed.TraceWire.wireBound Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits) limits.typed (Internal.initial limits) input trace.toCompressed
abbrev source := @Compressed.TraceWire.source Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits) limits.typed (Internal.initial limits) input trace.toCompressed
abbrev distinct := @Compressed.TraceWire.distinct Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits) limits.typed (Internal.initial limits) input trace.toCompressed
abbrev schema := @Compressed.TraceWire.schema Internal.State Expanded Error Termination
  (Internal.profile limits) (Internal.spec limits) limits.typed (Internal.initial limits) input trace.toCompressed

end TraceWire

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked
