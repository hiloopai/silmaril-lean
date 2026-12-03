module

public import Silmaril.Formats.Arrow.StreamWriter.Defs
public import Silmaril.Formats.Arrow.Writer.Rows.Defs

/-! Bounded concatenation of two complete, uncompressed flat Arrow IPC V5 streams. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.StreamConcat

structure SourceLimits where
  observation : ObservationLimits := {}
  bytes : Nat := 64 * 1024 * 1024
  deriving Repr

structure Limits where
  left : SourceLimits := {}
  right : SourceLimits := {}
  output : ObservationLimits := {}
  outputBytes : Nat := 128 * 1024 * 1024
  work : Nat := 160 * 1024 * 1024
  deriving Repr

inductive SourceError where
  | bytes
  | ipc (cause : Arrow.Error)
  deriving DecidableEq, Repr

inductive Error where
  | left (cause : SourceError)
  | right (cause : SourceError)
  | schemaMismatch
  | output (cause : Arrow.Error)
  | outputBytes (maximum actual : Nat)
  | work (maximum actual : Nat)
  deriving DecidableEq, Repr

/-- Check a complete source with its own byte, framing and observation limits. -/
def readSource (limits : SourceLimits) (input : KBytes) : Except SourceError ObservedStream :=
  if input.len > limits.bytes then .error .bytes
  else (readRows limits.observation input).mapError .ipc

/-- The structural charge covers the schema, each batch, each field per batch,
    each row and each cell, including empty batches and zero-column rows. -/
def structuralWork (fields batches rows : Nat) : Nat :=
  fields + (fields + 1) * (batches + rows)

def recordBytes (fields : List Field) (batch : Writer.BatchInput) : Nat :=
  8 + MetadataWriter.Wire.batchSize fields.length (fields.map (·.type.bufferCount)).sum + batch.bodySize

/-- Exact canonical emitted extent in bytes for batches of this schema. -/
def wireBytes (fields : List Field) (inputs : List Writer.BatchInput) : Nat :=
  8 + MetadataWriter.wireSize ⟨.schema fields, 0⟩ + (inputs.map (recordBytes fields)).sum + 8

namespace Internal

def checkOutput (limits : Limits) (fields batches rows : Nat) : Except Error Unit := do
  if batches > limits.output.ipc.batches then throw (.output (.limit .batches))
  if fields > limits.output.ipc.fields then throw (.output (.limit .fields))
  (Body.checkBudget limits.output fields rows).mapError .output
  let work := structuralWork fields batches rows
  if work > limits.work then throw (.work limits.work work)

def packBatch (limits : ObservationLimits) (fields : List Field)
    (rows : List Row) : Except Arrow.Error Writer.BatchInput := do
  if rows.length > limits.ipc.rows then throw (.limit .rows)
  Writer.packRows fields rows

def rowCount (batches : List (List Row)) : Nat :=
  (batches.map List.length).sum

/-- Charge structure before transposition, then measure the stock writer's
    canonical wire, including each padded buffer and every frame, before emission. -/
def emit (limits : Limits) (left right : ObservedStream) : Except Error KBytes := do
  if left.fields ≠ right.fields then throw .schemaMismatch
  let fields := left.fields
  let batches := left.batches.length + right.batches.length
  let rows := rowCount left.batches + rowCount right.batches
  checkOutput limits fields.length batches rows
  let inputs ← ((left.batches ++ right.batches).mapM (packBatch limits.output fields)).mapError .output
  let size := wireBytes fields inputs
  if size > limits.outputBytes then throw (.outputBytes limits.outputBytes size)
  let work := structuralWork fields.length batches rows + size
  if work > limits.work then throw (.work limits.work work)
  (StreamWriter.emit limits.output fields inputs).mapError .output

end Internal

/-- Read left, then right, through each source's exact EOS before comparing
    schemas. Re-emit one schema, all observed batches in order, and one EOS. -/
def concat (limits : Limits) (left right : KBytes) : Except Error KBytes := do
  let first ← (readSource limits.left left).mapError .left
  let second ← (readSource limits.right right).mapError .right
  Internal.emit limits first second

end Silmaril.Formats.Arrow.StreamConcat
