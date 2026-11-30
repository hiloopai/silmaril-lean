module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Tests

private def input : Input :=
  ⟨[.plain ⟨"label", true, .utf8⟩,
    .dictionary ⟨"fruit", true, 17, true⟩ [some "été", none, some "🍐"],
    .plain ⟨"count", true, .int32⟩, .plain ⟨"note", false, .utf8⟩,
    .dictionary ⟨"port", false, 2, false⟩ [some "雪", some "Paris"],
    .plain ⟨"required", false, .int32⟩],
   [2, 17],
   [[.utf8 [some "", none, some "α", some "🍐"], .indices [some 2, none, some 1, some 0],
     .int32 [some (-1), none, some 17, some (-2147483648)], .utf8 [some "雪", some "", some "東京", some "é"],
     .indices [some 1, some 0, some 1, some 0], .int32 [some 0, some (-8), some 12, some 2147483647]],
    [.utf8 [], .indices [], .int32 [], .utf8 [], .indices [], .int32 []],
    [.utf8 [none, some "été"], .indices [some 0, some 2], .int32 [some 7, some (-10)],
     .utf8 [some "", some "β"], .indices [some 1, some 0], .int32 [some 9, some 0]]]⟩

private def plainUtf8 (values : List (Option String)) : ObservedColumn :=
  .plain (values.map (Option.map Value.utf8))

private def plainInt32 (values : List (Option Int32)) : ObservedColumn :=
  .plain (values.map (Option.map Value.int32))

private def expected : List Batch :=
  [[plainUtf8 [some "", none, some "α", some "🍐"],
    .dictionary ⟨[some 2, none, some 1, some 0], [some "🍐", none, none, some "été"]⟩,
    plainInt32 [some (-1), none, some 17, some (-2147483648)],
    plainUtf8 [some "雪", some "", some "東京", some "é"],
    .dictionary ⟨[some 1, some 0, some 1, some 0], [some "Paris", some "雪", some "Paris", some "雪"]⟩,
    plainInt32 [some 0, some (-8), some 12, some 2147483647]],
   [.plain [], .dictionary ⟨[], []⟩, .plain [], .plain [], .dictionary ⟨[], []⟩, .plain []],
   [plainUtf8 [none, some "été"],
    .dictionary ⟨[some 0, some 2], [some "été", some "🍐"]⟩,
    plainInt32 [some 7, some (-10)], plainUtf8 [some "", some "β"],
    .dictionary ⟨[some 1, some 0], [some "Paris", some "雪"]⟩, plainInt32 [some 9, some 0]]]

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"mixed Utf8 stream writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkTrace (input : Input) (batches : List Batch) (bytes : KBytes) (limits : Limits := {}) :
    IO Unit :=
  match Utf8.read limits bytes with
  | .error cause => throw (IO.userError s!"opening written mixed Utf8 stream: {repr cause}")
  | .ok trace => do
    let bases := input.baseOrder.filterMap fun id => (input.bases.lookup id).map (id, ·)
    check "exact schema, ordered bases, typed batches and EOS"
      (trace == ⟨input.fields, bases, batches, .eos (bytes.len - 8)⟩)
    check "original plain values and physical indices"
      (trace.batches.map (List.map originalPhysical) ==
        input.records.map (List.map (Arrow.Writer.ColumnValues.observe ∘ RecordColumn.physical)))

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := { work := 329, stream := {
    entries := 5, totalRows := 6, wireBytes := bytes.len,
    ipc := { fields := 6, batches := 3, rows := 4, bodyBytes := 184 } } }
  let exactBytes ← write input exact
  check "exact shared limits preserve emitted bytes" (bytes.beq exactBytes)
  checkTrace input expected exactBytes exact
  let reordered := { input with baseOrder := [17, 2] }
  let otherBytes ← write reordered exact
  check "the opposite base frame order changes the bytes" (!otherBytes.beq exactBytes)
  checkTrace reordered expected otherBytes exact
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-utf8-int32-dictionary-writer.arrows") exactBytes.toByteArray

  let empty : Input := ⟨[.plain ⟨"", false, .utf8⟩, .dictionary ⟨"empty", true, 0, false⟩ []], [0], []⟩
  let noRecords : Limits := { stream := { entries := 0, totalRows := 0, ipc := { batches := 0 } } }
  checkTrace empty [] (← write empty noRecords) noRecords
  let three := { input with
    columns := input.columns.take 3, baseOrder := [17], records := input.records.map (·.take 3) }
  checkTrace three (expected.map (·.take 3)) (← write three)
  check "existing Int32-only reader retains its profile" (!(Mixed.read {} bytes).isOk)

  expectFailure "ordinary fields only" { empty with columns := empty.columns.take 1 } .schemaKinds
  expectFailure "dictionary fields only" { empty with columns := empty.columns.drop 1 } .schemaKinds
  expectFailure "duplicate dictionary IDs"
    { empty with columns := empty.columns ++ empty.columns.drop 1 } (.shape .duplicateId)
  for order in [[2], [2, 2], [2, 9], [2, 17, 9]] do
    expectFailure "invalid base permutation" { input with baseOrder := order } (.shape .baseOrder)
  expectFailure "field cap includes each plain field" input (.shape (.encoding (.wire (.limit .fields))))
    { exact with stream.ipc.fields := 5 }
  expectFailure "shared wire cap includes actual mixed arity and EOS" input (.shape .wireLimit)
    { exact with stream.wireBytes := bytes.len - 1 }
  expectFailure "shared entry cap" input (.shape (.encoding .entryLimit))
    { exact with stream.entries := 4 }
  expectFailure "shared work cap" input (.shape .workLimit) { exact with work := 328 }
  expectFailure "shared row cap" input (.shape (.encoding (.wire (.limit .totalRows))))
    { exact with stream.totalRows := 5 }
  expectFailure "zero-row batch still consumes a slot" input (.shape (.encoding (.wire (.limit .batches))))
    { exact with stream.ipc.batches := 2 }
  expectFailure "body cap accounts for encoded multibyte strings" input (.shape (.encoding (.wire (.limit .bodyBytes))))
    { exact with stream.ipc.bodyBytes := 183 }

  -- Share a 2 MiB string 1024 times. The logical offset reaches 2^31
  -- while the preflight input occupies only a few MiB.
  let text := (List.range 20).foldl (fun acc _ => acc ++ acc) "é"
  let oversized := { empty with
    records := [[.utf8 (List.replicate 1024 (some text)), .indices (List.replicate 1024 none)]] }
  expectFailure "Utf8 offset overflow is refused before writing the body" oversized
    (.shape (.encoding (.wire (.malformed .stringOffsets))))

  let layout : Error := .shape (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "missing physical column" { three with records := [[.utf8 [], .indices []]] } layout
  expectFailure "unequal UTF-8 and Int32 row counts"
    { three with records := [[.utf8 [none], .indices [some 0], .int32 []]] } layout
  expectFailure "required plain Utf8 field"
    { empty with records := [[.utf8 [none], .indices [none]]] } layout
  expectFailure "required dictionary index"
    { input with records := [[.utf8 [none], .indices [none], .int32 [none],
      .utf8 [some ""], .indices [none], .int32 [some 0]]] } layout
  expectFailure "plain Utf8 column rejects an Int32 column"
    { three with records := [[.int32 [], .indices [], .int32 []]] } (.columnKind 1 0)
  expectFailure "dictionary column rejects a plain Int32 column"
    { three with records := [[.utf8 [], .int32 [], .int32 []]] } (.columnKind 1 1)
  expectFailure "signed index below zero after a valid record"
    { three with records := three.records.take 1 ++ [[.utf8 [none], .indices [some (-1)], .int32 [some (-1)]]] }
    (.shape (.recordIndex 2 17 (.negativeIndex 0 (-1))))
  expectFailure "later dictionary cannot borrow an earlier ID's larger base"
    { input with records := [[.utf8 [none], .indices [some 2], .int32 [none],
      .utf8 [some ""], .indices [some 2], .int32 [some 0]]] }
    (.shape (.recordIndex 2 2 (.indexOutOfBounds 0 2 2)))
  IO.println "Arrow IPC V5 mixed Utf8, Int32 and dictionary writer: exact readback, UTF-8 offsets and bounds passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Tests
