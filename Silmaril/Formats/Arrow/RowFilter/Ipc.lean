module

public import Silmaril.Formats.Arrow.RowFilter.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Defs

/-! Wire adapter for the bounded, uncompressed flat IPC V5 stream profile. -/

public section

namespace Silmaril.Formats.Arrow.RowFilter.Ipc

open Silmaril.Relational

/-- Preserve names and nullability in addition to the type at each position. -/
@[expose] def schema (fields : List Field) : Scan.Schema (String × Bool) FieldType :=
  ⟨fields.length, fun i => ((fields[i].name, fields[i].nullable), fields[i].type)⟩

private def decodeCell : (kind : FieldType) → Option Value → Except Error (Option (Scalar kind))
  | _, none => .ok none
  | .int32, some (.int32 n) => .ok (some n)
  | .utf8, some (.utf8 s) => .ok (some s)
  | _, _ => .error (.malformed .batchLayout)

private def decodeRow : (fields : List Field) → Row → Except Error (Scan.Row (schema fields) Scalar)
  | [], [] => .ok fun i => Fin.elim0 i
  | field :: fields, value :: values => do
    let cell ← decodeCell field.type value
    let cells ← decodeRow fields values
    return Fin.cases cell cells
  | _, _ => .error (.malformed .batchLayout)

private def encodeColumn : (kind : FieldType) → List (Option (Scalar kind)) → Writer.ColumnValues
  | .int32, values => .int32 values
  | .utf8, values => .utf8 values

private def encodeBatch (fields : List Field) (batch : Events.Batch (schema fields) Scalar) :
    Writer.BatchInput :=
  ⟨batch.rowCount, List.ofFn fun i =>
    let field := fields[i.val]'i.isLt
    ⟨field.name, field.nullable, encodeColumn field.type (batch.values i)⟩⟩

/-- Read to exact EOS under the input budgets, bind the typed predicate, and
emit one batch per input ordinal under the output budgets. Any read, binding
or write error refuses the entire conversion. -/
def filter (inputLimits outputLimits : ObservationLimits) (input : KBytes)
    (bind : (fields : List Field) → Except Error (Predicate (schema fields))) :
    Except Error KBytes := do
  let decoded ← readRows inputLimits input
  let predicate ← bind decoded.fields
  let batches ← decoded.batches.mapM fun rows => do
    let typed ← rows.mapM (decodeRow decoded.fields)
    return encodeBatch decoded.fields (batchOfSelectedRows predicate typed)
  StreamWriter.emit outputLimits decoded.fields batches

end Silmaril.Formats.Arrow.RowFilter.Ipc
