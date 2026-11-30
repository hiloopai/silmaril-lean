module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Tests

open Signed.Writer (RecordColumn)

private def numericField : Field := ⟨"amount", true, 0, false⟩
private def numericIndex : DictionaryIndexType := ⟨.i8, false⟩

private def input : Input :=
  ⟨[.plain ⟨"label", true, .utf8⟩,
    .dictionary numericField .int32 numericIndex (.int32 [some (-2147483648), none, some 2147483647, some (-7)]),
    .plain ⟨"count", true, .int32⟩,
    .dictionary ⟨"name", false, 1, false⟩ .utf8 ⟨.i16, true⟩ (.utf8 [some "é", none, some ""])],
   [1, 0],
   [[.utf8 [some "α", some "", none, some "雪", some "z"],
     .indices [some 0, some 1, none, some 2, some 3],
     .int32 [some (-1), none, some 0, some 1, some 2],
     .indices [some 1, some 0, some 2, some 0, some 1]],
    [.utf8 [none, some "β"], .indices [some 3, some 0],
     .int32 [some (-2), some 7], .indices [some 2, some 0]]]⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"mixed dictionary value writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def observe (wire : KBytes) (limits : Limits) : IO Trace :=
  match Values.read limits wire with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening written mixed dictionary values: {repr cause}")

private def replaceFirst (column : Nat) (value : RecordColumn) : Input :=
  { input with records := [(input.records.headD []).set column value] }

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := { work := 217, stream := {
    entries := 7, totalRows := 7, wireBytes := bytes.len,
    ipc := { fields := 4, batches := 2, rows := 5 } } }
  let exactBytes ← write input exact
  check "exact wire, entry, row, record and work caps preserve emitted bytes" (bytes.beq exactBytes)
  let expected := Values.Tests.expected
  let trace ← observe exactBytes exact
  check "public readback matches both value types and both null routes in PyArrow's fixture"
    (trace == { expected with bases := expected.bases.reverse, termination := .eos (exactBytes.len - 8) })
  let other ← write { input with baseOrder := [0, 1] } exact
  check "reordering bases changes arrival order and preserves both record batches"
    ((← observe other exact) == { trace with bases := trace.bases.reverse })

  let wrong := input.columns.set 1 (.dictionary numericField .int32 numericIndex (.utf8 [some "0"]))
  expectFailure "wrong typed base under the right ID" { input with columns := wrong } (.baseType 0 .int32 .utf8)
  expectFailure "required index refuses a null slot even with a nullable base"
    (replaceFirst 3 (.indices [none, some 0, some 2, some 0, some 1])) (.shape Signed.Writer.Internal.layoutError)
  let longBase := List.replicate 257 (some (0 : Int32))
  let tooWide := { (replaceFirst 1 (.indices [some 256, some 1, none, some 2, some 3])) with
    columns := input.columns.set 1 (.dictionary numericField .int32 numericIndex (.int32 longBase)) }
  expectFailure "UInt8 256 would select a real numeric cell but cannot be encoded"
    tooWide (.indexWidth 2 1 0 0 numericIndex 256)
  expectFailure "representable live index above its own numeric base"
    (replaceFirst 1 (.indices [some 4, some 1, none, some 2, some 3]))
    (.shape (.index 2 1 0 (.outOfBounds 0 4 4)))
  expectFailure "dictionary base order uses each declared ID exactly once"
    { input with baseOrder := [0, 0] } (.shape (.shape .baseOrder))
  expectFailure "base order refuses an undeclared ID"
    { input with baseOrder := [1, 2] } (.shape (.shape .baseOrder))
  let duplicate := input.columns.set 3
    (.dictionary ⟨"name", false, 0, false⟩ .utf8 ⟨.i16, true⟩ (.utf8 [some "é", none, some ""]))
  expectFailure "dictionary IDs must be distinct across value kinds"
    { input with columns := duplicate } (.shape (.shape .duplicateId))
  expectFailure "entry cap spans UTF-8 and Int32 bases"
    input (.shape (.shape (.encoding .entryLimit))) { exact with stream.entries := 6 }
  expectFailure "row cap spans both records"
    input (.shape (.shape (.encoding (.wire (.limit .totalRows))))) { exact with stream.totalRows := 6 }
  expectFailure "work cap spans both bases and both records"
    input (.shape (.shape .workLimit)) { exact with work := 216 }
  expectFailure "wire cap includes both base layouts and EOS"
    input (.shape (.shape .wireLimit)) { exact with stream.wireBytes := bytes.len - 1 }

  let empty : Input := ⟨[.dictionary numericField .int32 numericIndex (.int32 [])], [0], [[.indices [none]]]⟩
  let emptyBytes ← write empty { stream.entries := 0 }
  check "empty Int32 dictionary retains its value type and null index"
    ((← observe emptyBytes {}) ==
      ⟨empty.fields, [(0, ⟨.int32, []⟩)], [[.dictionary [none] ⟨.int32, [none]⟩]], .eos (emptyBytes.len - 8)⟩)
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-dictionary-values-writer.arrows") exactBytes.toByteArray
  IO.println "Arrow IPC V5 mixed dictionary value writer: exact typed bases, index validity and preflight passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Tests
