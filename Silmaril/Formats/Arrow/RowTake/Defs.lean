module

public import Silmaril.Formats.Arrow.StreamWriter.Defs
import Silmaril.Formats.Arrow.Writer.Rows.Defs

/-! Bounded positional take for uncompressed flat Arrow IPC V5 streams. -/

public section

namespace Silmaril.Formats.Arrow.RowTake

structure Limits where
  input : ObservationLimits := {}
  output : ObservationLimits := {}
  inputBytes : Nat := 64 * 1024 * 1024
  indices : Nat := 1024 * 1024
  deriving Repr

inductive Error where
  | inputBytes
  | indices
  | input (cause : Arrow.Error)
  | rowOutOfRange (ordinal rowCount : Nat)
  | output (cause : Arrow.Error)
  deriving DecidableEq, Repr

/-- Use the table's optional ordinal lookup on a dense array. A missing row
refuses the entire request and identifies the first missing ordinal. -/
def select {α : Type _} (rows : List α) (ordinals : Array Nat) : Except Error (List α) :=
  let index := rows.toArray
  ordinals.toList.mapM fun ordinal =>
    (index[ordinal]?).elim (.error (.rowOutOfRange ordinal index.size)) Except.ok

private def checkOutput (limits : ObservationLimits) (fields rows : Nat) : Except Arrow.Error Unit :=
  if limits.ipc.batches = 0 then .error (.limit .batches)
  else if fields > limits.ipc.fields then .error (.limit .fields)
  else if rows > limits.ipc.rows then .error (.limit .rows)
  else Body.checkBudget limits fields rows

/-- Check the entire source through EOS. Select global zero-based row ordinals
in request order and write one batch, including for an empty request. Output
keeps schema order, names, kinds and nullability. The output row/cell budgets
are checked before gathering. The writer checks padded body and metadata
extents before materializing the corresponding buffers and frames. -/
def take (limits : Limits) (ordinals : Array Nat) (input : KBytes) : Except Error KBytes :=
  if ordinals.size > limits.indices then .error .indices
  else if input.len > limits.inputBytes then .error .inputBytes
  else do
    let stream ← (readRows limits.input input).mapError .input
    (checkOutput limits.output stream.fields.length ordinals.size).mapError .output
    let rows ← select stream.batches.flatten ordinals
    let batch ← (Writer.packRows stream.fields rows).mapError .output
    (StreamWriter.emit limits.output stream.fields [batch]).mapError .output

end Silmaril.Formats.Arrow.RowTake
