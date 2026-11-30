module

public import Silmaril.Formats.Arrow.RowSlice.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Defs

/-! Ordered row slicing for bounded flat Int32/Utf8 Arrow IPC V5 streams. -/

public section

namespace Silmaril.Formats.Arrow.RowSlice.Ipc

private def packColumn (field : Field) (slots : Column) : Except Error Writer.NamedColumn := do
  let values ← match field.type with
    | .int32 =>
      (slots.mapM (Option.mapM fun
        | Value.int32 n => Except.ok n
        | _ => Except.error (Error.malformed .batchLayout))).map Writer.ColumnValues.int32
    | .utf8 =>
      (slots.mapM (Option.mapM fun
        | Value.utf8 s => Except.ok s
        | _ => Except.error (Error.malformed .batchLayout))).map Writer.ColumnValues.utf8
  return ⟨field.name, field.nullable, values⟩

private def sliceRecord (limits : ObservationLimits) (window : Window) {fields : List Field}
    (frame : BatchFrame fields) : Except Error Writer.BatchInput := do
  Body.checkBatch limits frame
  let columns ← Body.readColumns frame.body fields frame.metadata.nodes frame.metadata.buffers
  let selected ← (fields.zip columns).mapM fun (field, slots) =>
    packColumn field (window.select slots)
  return ⟨window.keptCount frame.metadata.rowCount, selected⟩

/-- Validate the entire input through exact EOS and emit the clipped row window
under independent output limits. All input record bodies are checked, including
those outside the window. Any failure refuses the entire IPC conversion. -/
def slice (inputLimits outputLimits : ObservationLimits) (window : Window) (input : KBytes) :
    Except Error KBytes := do
  let stream ← readStream inputLimits.ipc input
  let counts := stream.batches.map (·.metadata.rowCount)
  Body.checkBudget inputLimits stream.fields.length counts.sum
  let batches ← ((window.batchWindows counts).zip stream.batches).mapM fun (localWindow, frame) =>
    sliceRecord inputLimits localWindow frame
  StreamWriter.emit outputLimits stream.fields batches

end Silmaril.Formats.Arrow.RowSlice.Ipc
