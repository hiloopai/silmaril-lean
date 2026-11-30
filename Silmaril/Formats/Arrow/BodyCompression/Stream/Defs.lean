module

public import Silmaril.Formats.Arrow.BodyCompression.Defs

/-! Bounded, in-memory modern V5 BUFFER/ZSTD streams over the flat Int32/Utf8
profile. Opening failures are separate from the terminal outcome of a
completed prefix. The ordinary Arrow readers use their original metadata path. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression.Stream

/-- The batch policy also supplies the initial stream-wide budgets for rows,
cells, expanded bytes, compressed bytes and each frame-work counter. The
other batch limits retain their existing scope. -/
structure Limits where
  batch : BodyCompression.Limits := {}
  wireBytes : Nat := 64 * 1024 * 1024
  deriving Repr

structure Budget where
  rows : Nat
  cells : Nat
  expanded : Nat
  compressed : Nat
  blocks : Nat
  history : Nat
  entropy : Nat
  deriving DecidableEq, Repr

def Budget.Within (used available : Budget) : Prop :=
  used.rows ≤ available.rows ∧ used.cells ≤ available.cells ∧
    used.expanded ≤ available.expanded ∧ used.compressed ≤ available.compressed ∧
    used.blocks ≤ available.blocks ∧ used.history ≤ available.history ∧ used.entropy ≤ available.entropy

instance (used available : Budget) : Decidable (used.Within available) := by
  unfold Budget.Within
  infer_instance

def Budget.add (left right : Budget) : Budget :=
  ⟨left.rows + right.rows, left.cells + right.cells,
    left.expanded + right.expanded, left.compressed + right.compressed,
    left.blocks + right.blocks, left.history + right.history, left.entropy + right.entropy⟩

def Budget.subtract (available used : Budget) : Budget :=
  ⟨available.rows - used.rows, available.cells - used.cells,
    available.expanded - used.expanded, available.compressed - used.compressed,
    available.blocks - used.blocks, available.history - used.history, available.entropy - used.entropy⟩

def Budget.ofLimits (limits : BodyCompression.Limits) : Budget :=
  ⟨limits.observation.totalRows, limits.observation.totalCells, limits.expandedBytes,
    limits.compressedBytes, limits.blocks, limits.historyWork, limits.entropyWork⟩

def Budget.apply (available : Budget) (base : BodyCompression.Limits) : BodyCompression.Limits :=
  { base with
    observation := { base.observation with totalRows := available.rows, totalCells := available.cells }
    expandedBytes := available.expanded
    compressedBytes := available.compressed
    blocks := available.blocks
    historyWork := available.history
    entropyWork := available.entropy }

def Budget.charge (fields : List Field) (metadata : Metadata) (prepared : Internal.Prepared) : Budget :=
  ⟨metadata.batch.rowCount, fields.length * metadata.batch.rowCount,
    (prepared.plans.map BufferPlan.expandedLength).sum, prepared.compressed,
    prepared.work.blocks, prepared.work.history, prepared.work.entropy⟩

inductive OpenError where
  | wireLimit (actual limit : Nat)
  | sourceRepresentation
  | source
  | envelope (cause : Arrow.Error)
  | schema (cause : BodyCompression.Error)
  deriving DecidableEq, Repr

inductive RecordError where
  | envelope (cause : Arrow.Error)
  | trailingBytes
  | batchLimit
  | batch (cause : BodyCompression.Error)
  | body (cause : Arrow.Error)
  | budget (charge available : Budget)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : RecordError)
  deriving DecidableEq, Repr

structure Record where
  offset : Nat
  metadataBytes : Nat
  batch : Observed
  charge : Budget

def Record.endOffset (record : Record) : Nat :=
  record.offset + 8 + record.metadataBytes + record.batch.metadata.bodyLength

def totalCharge (records : List Record) : Budget :=
  records.foldr (fun record rest => record.charge.add rest) ⟨0, 0, 0, 0, 0, 0, 0⟩

structure Trace where
  fields : List Field
  records : List Record
  termination : Termination

namespace Internal

def checkSource (limits : Limits) (input : KBytes) : Except OpenError Unit :=
  if limits.wireBytes < input.len then .error (.wireLimit input.len limits.wireBytes)
  else if !BodyCompression.Internal.compactSource 32 input then .error .sourceRepresentation
  else if !input.wf then .error .source
  else .ok ()

def readRecord (limits : Limits) (input : KBytes) (fields : List Field)
    (offset size : Nat) (available : Budget) : Except RecordError Record := do
  let batchLimits := available.apply limits.batch
  let ipc := batchLimits.observation.ipc
  let record := input.slice (offset + 8) size
  let metadata ← (BodyCompression.Internal.openRecord ipc fields record).mapError .batch
  let body ← (readBody ipc input (offset + 8 + size) metadata.bodyLength).mapError .body
  let prepared ← (BodyCompression.Internal.prepare batchLimits fields metadata body).mapError .batch
  let charge := Budget.charge fields metadata prepared
  if charge.Within available then
    let batch ← (BodyCompression.Internal.decodePrepared batchLimits fields metadata body prepared).mapError .batch
    return ⟨offset, size, batch, charge⟩
  else .error (.budget charge available)

def finish (input : KBytes) (ordinal offset : Nat) : Termination :=
  if offset + 8 = input.len then .eos offset else .failed ordinal offset .trailingBytes

def readSuffix (limits : Limits) (input : KBytes) (fields : List Field) :
    Nat → Nat → Nat → Budget → List Record × Termination
  | fuel, ordinal, offset, available =>
    match readEnvelope limits.batch.observation.ipc input offset with
    | .error cause => ([], .failed ordinal offset (.envelope cause))
    | .ok .eos => ([], finish input ordinal offset)
    | .ok (.metadata size) =>
      match fuel with
      | 0 => ([], .failed ordinal offset .batchLimit)
      | more + 1 =>
        match readRecord limits input fields offset size available with
        | .error cause => ([], .failed ordinal offset cause)
        | .ok record =>
          let (rest, stop) := readSuffix limits input fields more (ordinal + 1)
            record.endOffset (available.subtract record.charge)
          (record :: rest, stop)

end Internal

/-- Open the single Schema once, then retain all and only the complete
records before exact EOS or an indexed refusal on the original carrier. -/
def read (limits : Limits) (input : KBytes) : Except OpenError Trace := do
  Internal.checkSource limits input
  let .metadata size ← (readEnvelope limits.batch.observation.ipc input 0).mapError .envelope
    | throw (.envelope (.malformed .schemaOrder))
  let fields ← (BodyCompression.Internal.openSchema limits.batch (input.slice 8 size)).mapError .schema
  let (records, stop) := Internal.readSuffix limits input fields limits.batch.observation.ipc.batches
    0 (8 + size) (Budget.ofLimits limits.batch)
  return ⟨fields, records, stop⟩

/-- Exact wire interval and typed interpretation of one original record. The
charge is taken from the same preflight whose plans were decoded. -/
structure RecordWire (limits : Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) (offset : Nat) (available : Budget) (record : Record) : Prop where
  offsetExact : record.offset = offset
  envelope : EnvelopeWire limits.batch.observation.ipc input.toList offset (.metadata record.metadataBytes)
  metadataBytesExact : (input.slice (offset + 8) record.metadataBytes).toList =
    (input.toList.drop (offset + 8)).take record.metadataBytes
  fieldsExact : record.batch.fields = fields
  chargeWithin : record.charge.Within available
  expandedExact : record.charge.expanded = (record.batch.buffers.map (·.bytes.len)).sum
  decoded :
    let batchLimits := available.apply limits.batch
    let bodyStart := offset + 8 + record.metadataBytes
    let bodyLength := record.batch.metadata.bodyLength
    ∃ body prepared,
      readBody limits.batch.observation.ipc input bodyStart bodyLength = .ok body ∧
      body.toList = (input.toList.drop bodyStart).take bodyLength ∧
      BodyCompression.BatchWire batchLimits (input.slice 8 schemaSize)
        (input.slice (offset + 8) record.metadataBytes) body record.batch ∧
      BodyCompression.Internal.prepare batchLimits fields record.batch.metadata body = .ok prepared ∧
      record.charge = Budget.charge fields record.batch.metadata prepared

/-- A contiguous record prefix, with the exact marker or the first refusal at
the next original wire position. Every record advances the ordinal and
debits the same stream budget. -/
inductive SuffixWire (limits : Limits) (input : KBytes) (schemaSize : Nat) (fields : List Field) :
    Nat → Nat → Nat → Budget → List Record → Termination → Prop where
  | eos {fuel ordinal offset available}
      (envelope : EnvelopeWire limits.batch.observation.ipc input.toList offset .eos)
      (atEnd : offset + 8 = input.len) :
      SuffixWire limits input schemaSize fields fuel ordinal offset available [] (.eos offset)
  | trailing {fuel ordinal offset available}
      (envelope : EnvelopeWire limits.batch.observation.ipc input.toList offset .eos)
      (extra : offset + 8 ≠ input.len) :
      SuffixWire limits input schemaSize fields fuel ordinal offset available [] (.failed ordinal offset .trailingBytes)
  | envelopeError {fuel ordinal offset available cause}
      (failed : readEnvelope limits.batch.observation.ipc input offset = .error cause) :
      SuffixWire limits input schemaSize fields fuel ordinal offset available [] (.failed ordinal offset (.envelope cause))
  | batchLimit {ordinal offset available size}
      (envelope : EnvelopeWire limits.batch.observation.ipc input.toList offset (.metadata size)) :
      SuffixWire limits input schemaSize fields 0 ordinal offset available [] (.failed ordinal offset .batchLimit)
  | recordError {fuel ordinal offset available size cause}
      (envelope : EnvelopeWire limits.batch.observation.ipc input.toList offset (.metadata size))
      (failed : Internal.readRecord limits input fields offset size available = .error cause) :
      SuffixWire limits input schemaSize fields (fuel + 1) ordinal offset available [] (.failed ordinal offset cause)
  | record {fuel ordinal offset available record rest stop}
      (wire : RecordWire limits input schemaSize fields offset available record)
      (suffix : SuffixWire limits input schemaSize fields fuel (ordinal + 1) record.endOffset
        (available.subtract record.charge) rest stop) :
      SuffixWire limits input schemaSize fields (fuel + 1) ordinal offset available (record :: rest) stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  source : input.wf = true
  wireBound : input.len ≤ limits.wireBytes
  schema : ∃ size,
    EnvelopeWire limits.batch.observation.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    BodyCompression.readSchema limits.batch.observation.ipc (input.slice 8 size) = .ok trace.fields ∧
    SuffixWire limits input size trace.fields limits.batch.observation.ipc.batches
      0 (8 + size) (Budget.ofLimits limits.batch) trace.records trace.termination

end Silmaril.Formats.Arrow.BodyCompression.Stream
