module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Stream.Defs

/-! Bounded flat V5 typed dictionary streams using BUFFER/ZSTD. Full bases
and record columns share traversal with BUFFER/LZ4_FRAME. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd

open BodyCompression (ExpandedBuffer)
open BodyCompression.Stream (Budget)
open Many.Internal (Cursor)

structure Limits where
  typed : Values.Limits := {}
  /-- The codec caps and cumulative body observation budget. IPC framing
  and schema shape use `typed.stream.ipc`. -/
  body : BodyCompression.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

inductive Error where
  | typed (cause : Values.Error)
  | physicalLimit (charged available : Nat)
  | buffer (cause : BodyCompression.Error)
  | budget (charged available : Budget)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

abbrev Trace := Compressed.Trace Termination

namespace Internal

open Compressed.Internal (expandBodyUsing workBeforeExpansion)
open BodyCompression.Internal (checkSource prepareBuffers expandBuffers)

structure State where
  cursor : Cursor
  physical : Nat
  budget : Budget

def initial (limits : Limits) (cursor : Cursor) : State :=
  ⟨cursor, limits.physicalBytes, Budget.ofLimits limits.body⟩

def fail (state : State) (cause : Error) : Termination :=
  .failed state.cursor.ordinal state.cursor.offset cause

def finish (input : KBytes) (state : State) : Termination :=
  if state.cursor.offset + 8 = input.len then .eos state.cursor.offset
  else fail state (.typed (.stream (.frame .trailingBytes)))

def readNormalizedSchema (nameCap : Nat) (ipc : Arrow.Limits) (bytes : KBytes) :
    Except Arrow.Error (Bool × List MixedValueField) := do
  let nameBytes ← BodyCompression.schemaNameBytes ipc bytes
  if nameCap < nameBytes then throw (.limit .metadataBytes)
  readMixedValueCompressedSchema ipc bytes

def readSchema (limits : Limits) (ipc : Arrow.Limits) (bytes : KBytes) :
    Except Arrow.Error (List MixedValueField) :=
  (readNormalizedSchema limits.body.schemaNameBytes ipc bytes).map Prod.snd

def available (state : State) (work : Nat) : Budget :=
  { state.budget with expanded := min state.budget.expanded (state.cursor.work - work) }

def bodyLimits (limits : Limits) (state : State) (work : Nat) : BodyCompression.Limits :=
  (available state work).apply limits.body

def advance (state : State) (size body fixed : Nat) (charge : Budget) : State :=
  ⟨state.cursor.advance size body (fixed + charge.expanded), state.physical - body, state.budget.subtract charge⟩

/-- Reserve the codec work without decoding a payload. The indexed file
reader can run this before loading any base or exposing any record. -/
def prepare (limits : Limits) (fields : List Arrow.Field) (state : State) (fixed : Nat)
    (message : BatchMessage) (body : KBytes) : Except Error (BodyCompression.Internal.Prepared × Budget) := do
  checkSource .body body |>.mapError .buffer
  let caps := bodyLimits limits state fixed
  Body.checkBudget caps.observation fields.length message.metadata.rowCount
    |>.mapError (.typed ∘ .stream ∘ .frame ∘ .body)
  let prepared ← (prepareBuffers caps body message.metadata.buffers).mapError .buffer
  let charge := Budget.charge fields ⟨message.metadata, message.bodyLength⟩ prepared
  let budget := available state fixed
  if charge.Within budget then return (prepared, charge)
  else throw (.budget charge budget)

def expand (limits : Limits) (fields : List Arrow.Field) (state : State) (fixed : Nat)
    (message : BatchMessage) (body : KBytes) : Except Error (List ExpandedBuffer × Budget) := do
  let (prepared, charge) ← prepare limits fields state fixed message body
  let logical ← (expandBuffers (bodyLimits limits state fixed) body 0 prepared.plans).mapError .buffer
  return (logical, charge)

def expandStep (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (state : State) (structural size : Nat) (message : BatchMessage) :
    Except Error (List ExpandedBuffer × State) := do
  let (logical, charge) ← expandBodyUsing .typed .physicalLimit
    (fun work => expand limits fields state work message)
    ipc input fields state.cursor state.physical structural size message
  return (logical, advance state size message.bodyLength (workBeforeExpansion structural size message) charge)

def profile (limits : Limits) : Compressed.Profile State ExpandedBuffer Error Termination where
  schema := readSchema limits
  parse := readZstdBatchMessage
  cursor := State.cursor
  withCursor := fun state cursor => { state with cursor }
  bytes := ExpandedBuffer.bytes
  typedError := .typed
  fail := fail
  finish := finish
  expand := expandStep limits

end Internal

/-- Keep the complete base and record prefix through exact EOS or the first
refusal, at the original ordinal and byte offset. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace :=
  Compressed.read (Internal.profile limits) limits.typed (Internal.initial limits) input

structure BodyWire (limits : Limits) (input : KBytes) (fields : List Arrow.Field)
    (state : Internal.State) (structural size : Nat) (message : BatchMessage)
    (logical : List ExpandedBuffer) (charge : Budget) : Prop where
  original :
    let fixed := Compressed.Internal.workBeforeExpansion structural size message
    let caps := Internal.bodyLimits limits state fixed
    ∃ body prepared, body.len = message.bodyLength ∧
      body.toList = (input.toList.drop (state.cursor.offset + 8 + size)).take message.bodyLength ∧
      message.metadata.Fits fields body.len ∧
      BodyCompression.Internal.prepareBuffers caps body message.metadata.buffers = .ok prepared ∧
      BodyCompression.BuffersWire caps body message.metadata.buffers logical ∧
      charge = Budget.charge fields ⟨message.metadata, message.bodyLength⟩ prepared
  physicalBound : message.bodyLength ≤ state.physical
  chargeBound : charge.Within (Internal.available state (Compressed.Internal.workBeforeExpansion structural size message))
  expandedExact : charge.expanded = (logical.map (·.bytes.len)).sum
  workBound : Compressed.Internal.workBeforeExpansion structural size message + charge.expanded ≤ state.cursor.work

def Internal.spec (limits : Limits) : Compressed.WireSpec State ExpandedBuffer where
  body := fun input fields state structural size message logical =>
    ∃ charge, BodyWire limits input fields state structural size message logical charge
  next := fun input fields state structural size message logical next =>
    ∃ charge, BodyWire limits input fields state structural size message logical charge ∧
      next = advance state size message.bodyLength
        (Compressed.Internal.workBeforeExpansion structural size message) charge

abbrev BaseWire (limits : Limits) := Compressed.BaseWire (Internal.profile limits) (Internal.spec limits)
abbrev RecordWire (limits : Limits) := Compressed.RecordWire (Internal.profile limits) (Internal.spec limits)
abbrev TraceWire (limits : Limits) :=
  Compressed.TraceWire (Internal.profile limits) (Internal.spec limits) limits.typed (Internal.initial limits)

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd
