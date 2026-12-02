module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Writer.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Defs

/-! Emit full typed bases and ordered record batches with bounded BUFFER/ZSTD
bodies. The stream reader supplies the codec and cumulative budget contract. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer

open Arrow.Writer (ColumnValues)
open MetadataWriter.Wire (zstdBatchBytes zstdBatchPayload zstdBatchSize)
open File.Writer.Internal (assembleStream checkMetadataSize dictionaryMetadataWith frame)
open Many.Writer.Internal (orderBases)
open Signed.Writer.Internal (RecordPlan)
open Values.Writer (observeBase)
open BodyCompression.Stream (Budget)
open Compressed.Writer (FramePlan padded schemaFrame schemaSize)
open Compressed.Internal (bufferWork)

inductive Policy where
  | literal
  | uniformRuns
  deriving Inhabited

inductive Resource where
  | wireBytes | physicalBytes | expandedBytes | work | bufferBytes | schemaNameBytes | codecRows | codecCells
  deriving DecidableEq, Repr

inductive Error where
  | typed (cause : Values.Writer.Error)
  | metadata (ordinal : Nat) (cause : Arrow.Error)
  | limit (ordinal : Nat) (resource : Resource) (charged available : Nat)
  | buffer (ordinal : Nat) (cause : BodyCompression.Zstd.Writer.Error)
  | readback (cause : Many.OpenError)
  | readbackFrame (ordinal offset : Nat) (cause : Zstd.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open BodyCompression.Zstd.Writer.Internal (wireSize)

def selectBuffer (policy : Policy) (bytes : KBytes) : BodyCompression.Zstd.Writer.Input :=
  if bytes.len = 0 then .empty
  else
    match policy with
    | .literal => .literal bytes
    | .uniformRuns =>
      let count := bytes.len
      if count ≤ 13 || 131072 < count ||
          padded (wireSize (.run 0 count)) ≥ padded (wireSize (.literal bytes)) then .literal bytes
      else
        match bytes.toList with
        | [] => .literal bytes
        | first :: rest => if rest.all (· == first) then .run first count else .literal bytes

def metadataSize (plan : FramePlan) (nodes buffers : Nat) : Nat :=
  zstdBatchSize nodes buffers + match plan with | .base .. => 40 | .record .. => 0

def metadataFor (delta : Bool) (plan : FramePlan) (batch : RecordBatch) (bodyLength : Nat) : KBytes :=
  match plan with
  | .base id _ => dictionaryMetadataWith id delta (zstdBatchPayload batch) bodyLength
  | .record _ => zstdBatchBytes batch bodyLength

def metadata (plan : FramePlan) (batch : RecordBatch) (bodyLength : Nat) : KBytes :=
  metadataFor false plan batch bodyLength

def logicalLimits (limits : Limits) : Values.Limits :=
  Compressed.Writer.logicalLimits limits.typed limits.body.expandedBytes
    (BodyCompression.descriptorCap { limits.body with observation.ipc := limits.typed.stream.ipc })

def nameBytes (fields : List MixedValueField) : Nat :=
  (fields.map fun
    | .plain field => field.name.utf8ByteSize
    | .dictionary field _ _ => field.name.utf8ByteSize).sum

structure Remaining where
  wire : Nat
  work : Nat
  physical : Nat
  codec : Budget

def debit (ordinal : Nat) (resource : Resource) (charged available : Nat) : Except Error Nat :=
  if available < charged then .error (.limit ordinal resource charged available) else .ok (available - charged)

/-- The typed planning pass has reserved structural work and EOS. Check
logical sizes before packing, then exact physical and codec charges before
emitting the encoded body. Indexed reads reserve two body scans and
streams reserve one. Single RLE blocks have zero history and entropy charges. -/
def encodeFrameUsing (scans : Nat) (limits : BodyCompression.Limits) (ipc : Arrow.Limits) (policy : Policy)
    (before : Remaining) (ordinal : Nat) (delta : Bool) (plan : FramePlan) :
    Except Error (FileWriter.RecordFrame × Remaining) := do
  let (rows, nodes, sizes) := plan.layout
  let count := sizes.length
  let size := metadataSize plan nodes.length count
  (checkMetadataSize ipc size).mapError fun cause => .typed (.shape (.shape (.encoding cause)))
  let expanded := sizes.sum
  let cells := nodes.length * rows
  let _ ← debit ordinal .expandedBytes expanded before.codec.expanded
  let _ ← debit ordinal .codecRows rows before.codec.rows
  let _ ← debit ordinal .codecCells cells before.codec.cells
  let _ ← debit ordinal .bufferBytes (sizes.foldl max 0) limits.bufferBytes
  let _ ← debit ordinal .work (scans * bufferWork size 0 count + expanded) before.work
  let inputs := plan.buffers.map (selectBuffer policy)
  let bodyLimits : BodyCompression.Zstd.Writer.Limits :=
    ⟨{ before.codec.apply limits with observation.ipc := ipc, expandedBytes := expanded }, 2 * before.work⟩
  let charge ← (BodyCompression.Zstd.Writer.Internal.measure bodyLimits 0 {} inputs).mapError (.buffer ordinal)
  if charge.expanded ≠ expanded then throw .readbackMismatch
  let physical ← debit ordinal .physicalBytes charge.physical before.physical
  let wire ← debit ordinal .wireBytes (8 + size + charge.physical) before.wire
  let work ← debit ordinal .work (scans * bufferWork size charge.physical count + expanded) before.work
  let used : Budget := ⟨rows, cells, expanded, charge.compressed, charge.blocks, 0, 0⟩
  let body ← (BodyCompression.Zstd.Writer.emit bodyLimits inputs).mapError (.buffer ordinal)
  let batch := ⟨rows, nodes, body.descriptors⟩
  let bytes := metadataFor delta plan batch body.bytes.len
  if bytes.len ≠ size || body.bytes.len ≠ charge.physical then throw .readbackMismatch
  let decoded ← (readZstdBatchMessage ipc bytes).mapError (.metadata ordinal)
  if decoded ≠ ⟨plan.kindWith delta, batch, body.bytes.len⟩ then throw .readbackMismatch
  return (⟨frame bytes body.bytes, 8 + size, body.bytes.len⟩,
    ⟨wire, work, physical, before.codec.subtract used⟩)

def encodeFrameWith (scans : Nat) (limits : BodyCompression.Limits) (ipc : Arrow.Limits) (policy : Policy)
    (before : Remaining) (ordinal : Nat) (plan : FramePlan) :
    Except Error (FileWriter.RecordFrame × Remaining) :=
  encodeFrameUsing scans limits ipc policy before ordinal false plan

def encodeFrame (limits : Limits) (ipc : Arrow.Limits) (policy : Policy)
    (before : Remaining) (ordinal : Nat) (plan : FramePlan) :
    Except Error (FileWriter.RecordFrame × Remaining) :=
  encodeFrameWith 1 limits.body ipc policy before ordinal plan

def assembleFramesUsing (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (size : Nat) (schema : Unit → KBytes)
    (plans : List (Bool × FramePlan)) (work : Nat) : Except Error KBytes := do
  let ipc := (Many.Internal.forWidth limits.typed fields.length).ipc
  (checkMetadataSize ipc size).mapError fun cause => .typed (.shape (.shape (.encoding cause)))
  let _ ← debit 0 .schemaNameBytes (nameBytes fields) limits.body.schemaNameBytes
  let wire ← debit 0 .wireBytes (8 + size + 8) limits.typed.stream.wireBytes
  let mut remaining : Remaining := ⟨wire, work, limits.physicalBytes, Budget.ofLimits limits.body⟩
  let mut frames := []
  for ((delta, plan), ordinal) in plans.zipIdx do
    let (encoded, next) ← encodeFrameUsing 1 limits.body ipc policy remaining ordinal delta plan
    frames := encoded :: frames
    remaining := next
  let first :: rest := frames.reverse | throw (.typed (.shape .schemaKinds))
  let opening := schema ()
  if opening.len ≠ 8 + size then throw .readbackMismatch
  return assembleStream opening first rest

def assembleFrames (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (plans : List (Bool × FramePlan)) (work : Nat) : Except Error KBytes :=
  assembleFramesUsing limits policy fields (schemaSize fields) (fun () => schemaFrame fields) plans work

def assemble (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (bases : List (Int × ColumnValues)) (plans : List RecordPlan) (work : Nat) : Except Error KBytes :=
  assembleFrames limits policy fields
    (Compressed.Writer.orderedFramesUsing bases plans (fun plan => (false, .record plan))) work

def Readback (limits : Limits) (input : Values.Writer.Input) (wire : KBytes) : Prop :=
  ∃ (bases : List (Int × ColumnValues)) (batches : List Batch),
    orderBases input.baseOrder input.bases = some bases ∧
    Values.Writer.Internal.expectedRecords input = .ok batches ∧
    Stream.Internal.openWith (Zstd.Internal.readNormalizedSchema limits.body.schemaNameBytes) limits.typed.stream wire =
      .ok (schemaSize input.fields, (true, input.fields)) ∧
    Zstd.read limits wire = .ok ⟨input.fields, bases.map observeBase, batches, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (policy : Policy) (input : Values.Writer.Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  let (plans, budget) ← (Compressed.Writer.prepareRecords (logicalLimits limits) input).mapError .typed
  match ordered : orderBases input.baseOrder input.bases with
  | none => throw (.typed (.shape (.shape .baseOrder)))
  | some bases =>
    match expanded : Values.Writer.Internal.expectedRecords input with
    | .error cause => throw (.typed cause)
    | .ok batches => do
      let wire ← assemble limits policy input.fields bases plans budget.work
      match schema : Stream.Internal.openWith (Zstd.Internal.readNormalizedSchema limits.body.schemaNameBytes)
          limits.typed.stream wire with
      | .error cause => throw (.readback (.frame cause))
      | .ok header =>
        if exactHeader : header = (schemaSize input.fields, (true, input.fields)) then
          match checked : Zstd.read limits wire with
          | .error cause => throw (.readback cause)
          | .ok trace =>
            if let .failed ordinal offset cause := trace.termination then throw (.readbackFrame ordinal offset cause)
            else
              let expected : Trace := ⟨input.fields, bases.map observeBase, batches, .eos (wire.len - 8)⟩
              if exact : trace = expected then
                return ⟨wire, bases, batches, ordered, expanded, schema.trans (congrArg Except.ok exactHeader),
                  checked.trans (congrArg Except.ok exact)⟩
              else throw .readbackMismatch
        else throw .readbackMismatch

end Internal

/-- Write an exact modern EOS after the full bases and ordered records. -/
def emit (limits : Limits) (policy : Policy) (input : Values.Writer.Input) : Except Error KBytes :=
  (Internal.emitChecked limits policy input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer
