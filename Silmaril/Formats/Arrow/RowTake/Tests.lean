module

public import Silmaril.Prelude.Bytes.Defs
import Silmaril.Formats.Arrow.RowTake.Defs

namespace Silmaril.Formats.Arrow.RowTake.Tests

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def expectError (label : String) (result : Except RowTake.Error KBytes)
    (cause : RowTake.Error) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: expected a refusal")
  | .error actual => require s!"{label}: {repr actual}" (actual == cause)

private def result (label : String) (outcome : Except RowTake.Error KBytes) : IO KBytes :=
  match outcome with
  | .ok wire => pure wire
  | .error actual => throw (IO.userError s!"{label}: {repr actual}")

private def expectRows (label : String) (limits : ObservationLimits) (wire : KBytes)
    (expected : ObservedStream) : IO Unit :=
  match readRows limits wire with
  | .ok actual => require label (decide (actual = expected))
  | .error cause => throw (IO.userError s!"{label}: {repr cause}")

/-- Use the existing independently produced Int32/Utf8 stream, with input
batch counts [4, 0, 1, 1]. -/
public def run (input : KBytes) (output : Option System.FilePath) : IO Unit := do
  let request := #[5, 2, 4, 0, 2, 0]
  let budget : ObservationLimits :=
    { totalRows := 6, totalCells := 12,
      ipc := { fields := 2, rows := 6, batches := 1, bodyBytes := 80 } }
  let limits : RowTake.Limits := { inputBytes := input.len, indices := request.size, output := budget }
  let fields : List Field := [⟨"n", true, .int32⟩, ⟨"téxt", true, .utf8⟩]
  let first : Row := [some (.int32 (-2147483648)), some (.utf8 "é")]
  let third : Row := [some (.int32 2147483647), none]
  let rows : List Row := [[some (.int32 17), some (.utf8 "")],
    third, [none, none], first, third, first]
  let taken ← result "reordered and repeated take at exact limits" (RowTake.take limits request input)
  expectRows "take readback preserves nullable rows and schema" limits.output taken ⟨fields, [rows]⟩

  let empty ← result "empty request" (RowTake.take {} #[] input)
  expectRows "empty take emits a single zero-row batch with the original schema" {} empty ⟨fields, [[]]⟩

  expectError "first missing ordinal refuses take"
    (RowTake.take {} #[5, 6, 7, 0] input) (.rowOutOfRange 6 6)
  expectError "request cap"
    (RowTake.take {limits with indices := 5} request input) .indices
  expectError "input byte cap"
    (RowTake.take {limits with inputBytes := input.len - 1} request input) .inputBytes
  expectError "input row cap applies before selection"
    (RowTake.take {limits with input.totalRows := 5} #[0] input) (.input (.limit .totalRows))
  expectError "output row cap"
    (RowTake.take {limits with output.totalRows := 5} request input) (.output (.limit .totalRows))
  expectError "output cell cap"
    (RowTake.take {limits with output.totalCells := 11} request input) (.output (.limit .totalCells))
  expectError "padded output body cap"
    (RowTake.take {limits with output.ipc.bodyBytes := 79} request input) (.output (.limit .bodyBytes))
  expectError "empty selection still reads the input suffix"
    (RowTake.take {} #[] (input.slice 0 (input.len - 8))) (.input (.malformed .truncated))

  let .ok zeroWidth := StreamWriter.emit {} [] [⟨2, []⟩, ⟨1, []⟩]
    | throw (IO.userError "zero-column source")
  let selected ← result "zero-column take" (RowTake.take {} #[2, 0, 2, 1] zeroWidth)
  expectRows "positive row count without columns" {} selected ⟨[], [[[], [], [], []]]⟩

  if let some dir := output then
    IO.FS.writeBinFile (dir / "row-take-reordered.arrows") taken.toByteArray
    IO.FS.writeBinFile (dir / "row-take-empty.arrows") empty.toByteArray
  IO.println "Arrow row take: global order, repeats, nulls, empty and zero-column output, and independent limits passed"

end Silmaril.Formats.Arrow.RowTake.Tests
