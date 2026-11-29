module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Defs

/-! Canonical uncompressed recursive V5 emission with ordinary Binary. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer

@[expose] public section

abbrev Observation := Rows.Observation

inductive Error where
  | batchLimit (actual limit : Nat)
  | schema (original : RecursiveSchema.Writer.Error)
  | batch (ordinal : Nat) (original : RecursiveSchema.Batch.Writer.Error)
  | readback (original : Stream.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

def access : RecursiveSchema.Batch.Writer.Access Kind Rows.Value where
  kind := id
  boolean | .boolean value => some value | _ => none
  int32 | .int32 value => some value | _ => none
  int64 | .int64 value => some value | _ => none
  binary | .binary value => some value | _ => none
  struct | .struct values => some values | _ => none
  list | .list values => some values | _ => none

abbrev serializeSchema := RecursiveSchema.Writer.serializeFrameWith (id : Kind → Kind)
abbrev serializeBatch := RecursiveSchema.Batch.Writer.serializeWith access

def serialize (limits : Limits) (schema : Schema) (batches : List Observation) :
    Except Error KBytes := do
  if batches.length > limits.schema.ipc.batches then
    throw (.batchLimit batches.length limits.schema.ipc.batches)
  let header ← (serializeSchema limits.schema schema).mapError .schema
  let records ← (RecursiveSchema.Stream.Writer.writeRecordsWith (serializeBatch limits schema) 0 batches)
    |>.mapError fun (ordinal, cause) => .batch ordinal cause
  return RecursiveSchema.Stream.Writer.assemble header records

def equalCell : Nat → Rows.Cell → Rows.Cell → Bool
  | _, none, none => true
  | depth + 1, some left, some right =>
    match left, right with
    | .boolean a, .boolean b => a == b
    | .int32 a, .int32 b => a == b
    | .int64 a, .int64 b => a == b
    | .binary a, .binary b => a == b
    | .struct a, .struct b | .list a, .list b => List.isEqv a b (equalCell depth)
    | _, _ => false
  | _, _, _ => false

def equalBatch (depth : Nat) (left right : Observation) : Bool :=
  left.rowCount == right.rowCount &&
    List.isEqv left.rows right.rows (fun row other => List.isEqv row other (equalCell depth))

def agrees (depth : Nat) (schema : Schema) (batches : List Observation) (trace : Stream.Trace) : Bool :=
  RecursiveSchema.Writer.equalFields (RecursiveSchema.Writer.equalFieldFor depth) schema.fields trace.schema.fields &&
    batches.isEqv (trace.batches.map RecursiveSchema.Stream.Completed.observed) (equalBatch depth)

/-- A successful write has a strict readback under the same declared limits. -/
def emit (limits : Limits) (schema : Schema) (batches : List Observation) :
    Except Error KBytes := do
  let bytes ← serialize limits schema batches
  let trace ← (Stream.read limits bytes).mapError .readback
  if agrees limits.schema.depth schema batches trace then return bytes
  else throw .readbackMismatch

def BatchWire (limits : Limits) (schema : Schema) (batch : Observation) (frame : KBytes) : Prop :=
  ∃ plan, RecursiveSchema.Batch.Writer.planWith access limits schema batch = .ok plan ∧
    let record := RecursiveSchema.Batch.Writer.encode batch.rowCount plan
    RecursiveSchema.Batch.Writer.EncodingWire batch.rowCount plan record ∧
      StreamWriter.emitFrame limits.schema.ipc record.message record.body = .ok frame

structure Construction (limits : Limits) (schema : Schema) (batches : List Observation)
    (bytes : KBytes) : Prop where
  batchLimit : batches.length ≤ limits.schema.ipc.batches
  pieces : ∃ budget frames,
    RecursiveSchema.Writer.planWith id limits.schema schema = .ok budget ∧
    budget.bytes = (RecursiveSchema.Writer.Wire.metadataWith id schema).len ∧
    budget.bytes < 2^31 ∧ budget.bytes ≤ limits.schema.ipc.metadataBytes ∧
    List.Forall₂ (BatchWire limits schema) batches frames ∧
    bytes = RecursiveSchema.Stream.Writer.assemble
      (StreamWriter.envelopeBytes budget.bytes ++ RecursiveSchema.Writer.Wire.metadataWith id schema) frames

structure Readback (limits : Limits) (schema : Schema) (batches : List Observation)
    (bytes : KBytes) : Prop where
  result : ∃ checked offset,
    Stream.read limits bytes = .ok checked ∧ Stream.TraceWire limits bytes checked ∧
    checked.schema = schema ∧ checked.batches.map RecursiveSchema.Stream.Completed.observed = batches ∧
    checked.terminal = .eos batches.length offset ∧
    EnvelopeWire limits.schema.ipc bytes.toList offset .eos ∧ offset + 8 = bytes.len

end

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer
