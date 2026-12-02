module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer.Defs

/-! Write bounded typed Arrow V5 streams with BUFFER/LZ4_FRAME. The full
bases and record columns use the existing typed writer's physical packing. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer

open Arrow.Writer (ColumnValues)
open MetadataWriter.Wire (lz4BatchBytes lz4BatchPayload lz4BatchSize)
open File.Writer.Internal (assembleStream checkMetadataSize dictionaryMetadataWith frame)
open Many.Writer.Internal (Budget orderBases schemaFeatureExtra schemaFrameWithFeature)
open Signed.Writer.Internal (PhysicalColumn RecordPlan prepareRecordList)
open Values.Writer (observeBase)

/-- Choose literal sentinels for nonempty buffers or compress uniform runs
when the run form reduces the padded body extent. -/
inductive Policy where
  | literal
  | uniformRuns
  deriving Inhabited

inductive Resource where
  | wireBytes | physicalBytes | expandedBytes | work | descriptors | bufferBytes
  deriving DecidableEq, Repr

inductive Error where
  | typed (cause : Values.Writer.Error)
  | metadata (ordinal : Nat) (cause : Arrow.Error)
  | limit (ordinal : Nat) (resource : Resource) (charged available : Nat)
  | buffer (ordinal : Nat) (cause : BodyCompression.Lz4Frame.Writer.Error)
  | readback (cause : Many.OpenError)
  | readbackFrame (ordinal offset : Nat) (cause : Lz4.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open BodyCompression.Lz4Frame.Writer.Internal (blockDescriptor wireSize)

def padded (size : Nat) : Nat := size + Arrow.Writer.padding size

def selectBuffer (policy : Policy) (bytes : KBytes) : BodyCompression.Lz4Frame.Writer.Input :=
  if bytes.len = 0 then .empty
  else
    match policy with
    | .literal => .literal bytes
    | .uniformRuns =>
      let count := bytes.len
      if count < 13 || count > Compression.Lz4Frame.blockMaximum blockDescriptor ||
          padded (wireSize (.run 0 count)) ≥ padded (wireSize (.literal bytes)) then .literal bytes
      else
        match bytes.toList with
        | [] => .literal bytes
        | first :: rest => if rest.all (· == first) then .run first count else .literal bytes

inductive FramePlan where
  | base (id : Int) (values : ColumnValues)
  | record (plan : RecordPlan)

def FramePlan.layout : FramePlan → Nat × List FieldNode × List Nat
  | .base _ values => (values.length, [⟨values.length, values.nullCount⟩], values.bufferSizes)
  | .record plan => (plan.rows, plan.columns.map PhysicalColumn.node, plan.columns.flatMap PhysicalColumn.bufferSizes)

def FramePlan.buffers : FramePlan → List KBytes
  | .base _ values => values.emit
  | .record plan => plan.columns.flatMap PhysicalColumn.emit

def FramePlan.metadataSize (plan : FramePlan) (nodes buffers : Nat) : Nat :=
  lz4BatchSize nodes buffers + match plan with | .base .. => 40 | .record .. => 0

def FramePlan.kind : FramePlan → BatchKind
  | .base id _ => .dictionary id false
  | .record _ => .record

def FramePlan.metadata (plan : FramePlan) (batch : RecordBatch) (bodyLength : Nat) : KBytes :=
  match plan with
  | .base id _ => dictionaryMetadataWith id false (lz4BatchPayload batch) bodyLength
  | .record _ => lz4BatchBytes batch bodyLength

/-- The shape pass prices logical, padded frames. Each nonempty logical
buffer has at most seven padding bytes, covered by the corresponding
physical prefix. The second pass charges exact compressed wire costs. -/
def logicalLimits (limits : Limits) : Values.Limits :=
  { limits.typed with
    stream.wireBytes := limits.typed.stream.wireBytes + limits.body.expandedBytes
    stream.ipc.bodyBytes := limits.body.expandedBytes + 7 * limits.body.buffers }

def schemaSize (fields : List MixedValueField) : Nat :=
  48 + Values.Writer.Internal.schemaPayloadSize fields + schemaFeatureExtra

def schemaFrame (fields : List MixedValueField) : KBytes :=
  schemaFrameWithFeature 2 (fields.map Values.Writer.Internal.fragment)

structure Remaining where
  wire : Nat
  work : Nat
  physical : Nat
  expanded : Nat

def debit (ordinal : Nat) (resource : Resource) (charged available : Nat) : Except Error Nat :=
  if available < charged then .error (.limit ordinal resource charged available) else .ok (available - charged)

/-- Charge logical sizes before packing and exact wire sizes before
encoding a compressed body. The indexed file reserves two buffer scans,
and the stream reserves one. -/
def encodeFrameWith (scans : Nat) (limits : BodyCompression.Lz4Frame.Limits)
    (ipc : Arrow.Limits) (policy : Policy) (before : Remaining)
    (ordinal : Nat) (plan : FramePlan) : Except Error (FileWriter.RecordFrame × Remaining) := do
  let (rows, nodes, sizes) := plan.layout
  let count := sizes.length
  let metadataSize := plan.metadataSize nodes.length count
  (checkMetadataSize ipc metadataSize).mapError fun cause => .typed (.shape (.shape (.encoding cause)))
  let _ ← debit ordinal .descriptors count limits.buffers
  let expanded := sizes.sum
  let expandedLeft ← debit ordinal .expandedBytes expanded before.expanded
  let _ ← debit ordinal .bufferBytes (sizes.foldl max 0) limits.bufferBytes
  let _ ← debit ordinal .work (scans * Lz4.Internal.bufferWork metadataSize 0 count + expanded) before.work
  let inputs := plan.buffers.map (selectBuffer policy)
  let bufferLimits : BodyCompression.Lz4Frame.Writer.Limits :=
    ⟨{ limits with bodyBytes := min limits.bodyBytes ipc.bodyBytes, expandedBytes := expanded },
      2 * before.work⟩
  let charge ← (BodyCompression.Lz4Frame.Writer.Internal.measure bufferLimits 0 {} inputs).mapError (.buffer ordinal)
  if charge.expanded ≠ expanded then throw .readbackMismatch
  let physicalLeft ← debit ordinal .physicalBytes charge.physical before.physical
  let wireLeft ← debit ordinal .wireBytes (8 + metadataSize + charge.physical) before.wire
  let workLeft ← debit ordinal .work
    (scans * Lz4.Internal.bufferWork metadataSize charge.physical count + expanded) before.work
  let body ← (BodyCompression.Lz4Frame.Writer.emit bufferLimits inputs).mapError (.buffer ordinal)
  let batch := ⟨rows, nodes, body.descriptors⟩
  let metadata := plan.metadata batch body.bytes.len
  if metadata.len ≠ metadataSize || body.bytes.len ≠ charge.physical then throw .readbackMismatch
  let decoded ← (readLz4BatchMessage ipc metadata).mapError (.metadata ordinal)
  if decoded ≠ ⟨plan.kind, batch, body.bytes.len⟩ then throw .readbackMismatch
  return (⟨frame metadata body.bytes, 8 + metadataSize, body.bytes.len⟩,
    ⟨wireLeft, workLeft, physicalLeft, expandedLeft⟩)

def encodeFrame (limits : Limits) (ipc : Arrow.Limits) (policy : Policy) (before : Remaining)
    (ordinal : Nat) (plan : FramePlan) : Except Error (FileWriter.RecordFrame × Remaining) :=
  encodeFrameWith 1 limits.body ipc policy before ordinal plan

def assemble (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (bases : List (Int × ColumnValues)) (plans : List RecordPlan) (budget : Budget) : Except Error KBytes := do
  let ipc := (Many.Internal.forWidth limits.typed fields.length).ipc
  let size := schemaSize fields
  (checkMetadataSize ipc size).mapError fun cause => .typed (.shape (.shape (.encoding cause)))
  let wire ← debit 0 .wireBytes (8 + size + 8) limits.typed.stream.wireBytes
  let mut remaining : Remaining := ⟨wire, budget.work, limits.physicalBytes, limits.body.expandedBytes⟩
  let mut frames := []
  for (plan, ordinal) in ((bases.map (fun (id, values) => FramePlan.base id values)) ++
      plans.map FramePlan.record).zipIdx do
    let (encoded, next) ← encodeFrame limits ipc policy remaining ordinal plan
    frames := encoded :: frames
    remaining := next
  let first :: rest := frames.reverse | throw (.typed (.shape .schemaKinds))
  let schema := schemaFrame fields
  if schema.len ≠ 8 + size then throw .readbackMismatch
  return assembleStream schema first rest

def Readback (limits : Limits) (input : Values.Writer.Input) (wire : KBytes) : Prop :=
  ∃ (bases : List (Int × ColumnValues)) (batches : List Batch),
    orderBases input.baseOrder input.bases = some bases ∧
    Values.Writer.Internal.expectedRecords input = .ok batches ∧
    Stream.Internal.openWith readMixedValueLz4Schema limits.typed.stream wire =
      .ok (schemaSize input.fields, (true, input.fields)) ∧
    Lz4.read limits wire = .ok ⟨input.fields, bases.map observeBase, batches, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (policy : Policy) (input : Values.Writer.Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  let logical := logicalLimits limits
  let (initial, _) ← (Values.Writer.Internal.prepareBases logical input).mapError .typed
  let (plans, budget) ← (prepareRecordList logical (input.fields.map physical) input.records
    input.bases.length initial).mapError (.typed ∘ .shape)
  match ordered : orderBases input.baseOrder input.bases with
  | none => throw (.typed (.shape (.shape .baseOrder)))
  | some bases =>
    match expanded : Values.Writer.Internal.expectedRecords input with
    | .error cause => throw (.typed cause)
    | .ok batches => do
      let wire ← assemble limits policy input.fields bases plans budget
      match schema : Stream.Internal.openWith readMixedValueLz4Schema limits.typed.stream wire with
      | .error cause => throw (.readback (.frame cause))
      | .ok header =>
        if exactHeader : header = (schemaSize input.fields, (true, input.fields)) then
          match checked : Lz4.read limits wire with
          | .error cause => throw (.readback cause)
          | .ok trace =>
            if let .failed ordinal offset cause := trace.termination then
              throw (.readbackFrame ordinal offset cause)
            else
              let expected : Trace := ⟨input.fields, bases.map observeBase, batches, .eos (wire.len - 8)⟩
              if exact : trace = expected then
                return ⟨wire, bases, batches, ordered, expanded, schema.trans (congrArg Except.ok exactHeader),
                  checked.trans (congrArg Except.ok exact)⟩
              else throw .readbackMismatch
        else throw .readbackMismatch

end Internal

/-- Emit the caller's full typed bases and ordered records with one checked
LZ4 body per data message and an exact modern EOS. -/
def emit (limits : Limits) (policy : Policy) (input : Values.Writer.Input) : Except Error KBytes :=
  (Internal.emitChecked limits policy input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer
