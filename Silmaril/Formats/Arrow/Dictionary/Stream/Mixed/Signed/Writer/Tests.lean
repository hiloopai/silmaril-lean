module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Tests

private def smallBase : DictionaryValues :=
  [some "first"] ++ List.replicate 126 (some "") ++ [some "edge"]

/-- Shared logical input for the independently checked stream and file fixtures. -/
public def input : Input :=
  ⟨[.plain ⟨"label", true, .utf8⟩, .dictionary ⟨"small", true, 0, false⟩ .i8 smallBase,
    .plain ⟨"count", false, .int32⟩, .dictionary ⟨"wide", true, 1, false⟩ .i64 [some "東京", none, some "雪"],
    .dictionary ⟨"middle", true, 2, false⟩ .i16 (List.replicate 256 (some "") ++ [some "256", some "257"]),
    .dictionary ⟨"regular", false, 3, false⟩ .i32 [some "normal", some "é"]],
   [3, 1, 0, 2],
   [[.utf8 [some "", none, some "α", some "🍐"], .indices [some 127, none, some 0, some 127],
     .int32 [some (-1), some 4, some (-2147483648), some 2147483647],
     .indices [some 2, some 1, none, some 0], .indices [some 257, some 256, none, some 0],
     .indices [some 1, some 0, some 0, some 1]],
    [.utf8 [], .indices [], .int32 [], .indices [], .indices [], .indices []],
    [.utf8 [some "été", none], .indices [some 0, some 127], .int32 [some 7, some (-10)],
     .indices [some 0, none], .indices [some 257, some 256], .indices [some 0, some 1]]]⟩

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"mixed signed dictionary writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkTrace (input : Input) (bytes : KBytes) (limits : Limits := {}) : IO Unit := do
  let some expected := reference input | throw (IO.userError "fixture expansion failed")
  let trace ← match Signed.read limits bytes with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"opening written stream: {repr cause}")
  let bases := input.baseOrder.filterMap fun id => (input.bases.lookup id).map (id, ·)
  check "exact schema widths, ordered bases, typed batches and EOS"
    (trace == ⟨input.fields, bases, expected, .eos (bytes.len - 8)⟩)
  check "original signed slots through public readback"
    (trace.batches.map (List.map ObservedColumn.indices?) == input.records.map (List.map RecordColumn.indices?))

private def replaceFirst (input : Input) (column : Nat) (value : RecordColumn) : Input :=
  { input with records := [(input.records.headD []).set column value] }

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := {
    work := 1265
    stream := {
      entries := 391
      totalRows := 6
      wireBytes := bytes.len
      ipc := { fields := 6, batches := 3, rows := 258, bodyBytes := 1088 } } }
  let exactBytes ← write input exact
  check "exact shared limits preserve emitted bytes" (bytes.beq exactBytes)
  checkTrace input exactBytes exact
  let reordered := { input with baseOrder := [0, 1, 2, 3] }
  let other ← write reordered exact
  check "explicit base order changes frame locations" (!other.beq exactBytes)
  checkTrace reordered other exact
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-signed-dictionary-writer.arrows") exactBytes.toByteArray

  let empty : Input := ⟨[.plain ⟨"", false, .utf8⟩, .dictionary ⟨"empty", true, 1, false⟩ .i64 []], [1], []⟩
  let noRecords : Limits := { stream := { entries := 0, totalRows := 0, ipc.batches := 0 } }
  checkTrace empty (← write empty noRecords) noRecords
  check "strict Int32-only profile retains its contract" (!(Utf8.read {} bytes).isOk)

  let oversized := replaceFirst input 1 (.indices [some 128, none, some 0, some 127])
  let oversized := { oversized with
    columns := input.columns.set 1 (.dictionary ⟨"small", true, 0, false⟩ .i8 (smallBase ++ [some "valid cell"])) }
  expectFailure "index 128 exists in a 129-entry base but exceeds signed Int8" oversized
    (.indexWidth 4 1 0 0 .i8 128)
  expectFailure "value one past the signed Int64 maximum"
    (replaceFirst input 3 (.indices [some 9223372036854775808, none, none, none]))
    (.indexWidth 4 3 1 0 .i64 9223372036854775808)
  expectFailure "representable Int64 index cannot narrow to a valid zero"
    (replaceFirst input 3 (.indices [some 4294967296, some 1, none, some 0]))
    (.index 4 3 1 (.outOfBounds 0 4294967296 3))
  expectFailure "representable Int64 minimum is still a negative index"
    (replaceFirst input 3 (.indices [some (-9223372036854775808), none, none, none]))
    (.index 4 3 1 (.negative 0 (-9223372036854775808)))

  expectFailure "invalid base-frame permutation" { input with baseOrder := [3, 1, 0, 0] } (.shape .baseOrder)
  expectFailure "field cap counts plain columns" input (.shape (.encoding (.wire (.limit .fields))))
    { exact with stream.ipc.fields := 5 }
  expectFailure "wire cap includes width-dependent payloads and EOS" input (.shape .wireLimit)
    { exact with stream.wireBytes := bytes.len - 1 }
  expectFailure "shared work charges exact index widths" input (.shape .workLimit) { exact with work := 1264 }
  expectFailure "shared entry cap" input (.shape (.encoding .entryLimit)) { exact with stream.entries := 390 }
  expectFailure "shared row cap" input (.shape (.encoding (.wire (.limit .totalRows))))
    { exact with stream.totalRows := 5 }
  expectFailure "batch cap includes the empty record" input (.shape (.encoding (.wire (.limit .batches))))
    { exact with stream.ipc.batches := 2 }
  expectFailure "per-message body cap" input (.shape (.encoding (.wire (.limit .bodyBytes))))
    { exact with stream.ipc.bodyBytes := 1087 }

  let layout := Internal.layoutError
  expectFailure "equal lengths for signed and plain columns"
    (replaceFirst input 3 (.indices [some 0])) layout
  expectFailure "required signed index column"
    (replaceFirst input 5 (.indices [none, some 0, some 0, some 1])) layout
  expectFailure "required plain Int32 column"
    (replaceFirst input 2 (.int32 [none, some 0, some 0, some 1])) layout
  expectFailure "a dictionary column cannot take ordinary Int32 values"
    (replaceFirst input 1 (.int32 [some 0, some 0, some 0, some 0])) (.columnKind 4 1)
  let text := (List.range 20).foldl (fun acc _ => acc ++ acc) "é"
  expectFailure "signed UTF-8 offset overflow in a plain column"
    { empty with records := [[.utf8 (List.replicate 1024 (some text)), .indices (List.replicate 1024 none)]] }
    (.shape (.encoding (.wire (.malformed .stringOffsets))))
  IO.println "Arrow IPC V5 mixed signed dictionary writer: exact widths, ordered readback and preflight refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Tests
