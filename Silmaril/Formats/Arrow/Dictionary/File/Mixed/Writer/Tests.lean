module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer.Tests

open Stream.Mixed.Utf8 (Batch ObservedColumn)
open Stream.Mixed.Utf8.Writer (RecordColumn originalPhysical)

private def input : Input :=
  ⟨[.dictionary ⟨"fruit", true, 17, true⟩ [some "été", none, some "🍐"],
    .plain ⟨"label", true, .utf8⟩, .plain ⟨"count", true, .int32⟩,
    .dictionary ⟨"port", false, 2, false⟩ [some "雪", some "Paris"],
    .plain ⟨"note", false, .utf8⟩, .plain ⟨"required", false, .int32⟩],
   [[.indices [some 2, none, some 1, some 0], .utf8 [some "", none, some "α", some "🍐"],
     .int32 [some (-1), none, some 17, some (-2147483648)], .indices [some 1, some 0, some 1, some 0],
     .utf8 [some "雪", some "", some "東京", some "é"], .int32 [some 0, some (-8), some 12, some 2147483647]],
    [.indices [], .utf8 [], .int32 [], .indices [], .utf8 [], .int32 []],
    [.indices [some 0, some 2], .utf8 [none, some "été"], .int32 [some 7, some (-10)],
     .indices [some 1, some 0], .utf8 [some "", some "β"], .int32 [some 9, some 0]]]⟩

private def plainUtf8 (values : List (Option String)) : ObservedColumn :=
  .plain (values.map (Option.map Value.utf8))

private def plainInt32 (values : List (Option Int32)) : ObservedColumn :=
  .plain (values.map (Option.map Value.int32))

private def expected : List Batch :=
  [[.dictionary ⟨[some 2, none, some 1, some 0], [some "🍐", none, none, some "été"]⟩,
    plainUtf8 [some "", none, some "α", some "🍐"], plainInt32 [some (-1), none, some 17, some (-2147483648)],
    .dictionary ⟨[some 1, some 0, some 1, some 0], [some "Paris", some "雪", some "Paris", some "雪"]⟩,
    plainUtf8 [some "雪", some "", some "東京", some "é"], plainInt32 [some 0, some (-8), some 12, some 2147483647]],
   [.dictionary ⟨[], []⟩, .plain [], .plain [], .dictionary ⟨[], []⟩, .plain [], .plain []],
   [.dictionary ⟨[some 0, some 2], [some "été", some "🍐"]⟩,
    plainUtf8 [none, some "été"], plainInt32 [some 7, some (-10)],
    .dictionary ⟨[some 1, some 0], [some "Paris", some "雪"]⟩,
    plainUtf8 [some "", some "β"], plainInt32 [some 9, some 0]]]

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"mixed dictionary file writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkReads (input : Input) (batches : List Batch) (bytes : KBytes)
    (limits : Limits := {}) : IO (Index limits bytes) :=
  match Mixed.readIndex limits bytes with
  | .error cause => throw (IO.userError s!"opening written mixed dictionary file: {repr cause}")
  | .ok index => do
    check "exact schema and schema-ordered bases"
      (index.footer.fields == input.fields && index.bases == input.bases)
    check "exact sequential observation" (index.observe == ⟨batches, none⟩)
    for (batch, ordinal) in batches.zipIdx.reverse do
      match index.readBatchAt ordinal with
      | .ok (some actual) =>
        check "typed batch by footer ordinal" (actual == batch)
        check "exact original physical columns by footer ordinal"
          (actual.map originalPhysical ==
            (input.records[ordinal]?.getD []).map (Arrow.Writer.ColumnValues.observe ∘ RecordColumn.physical))
      | _ => throw (IO.userError "missing indexed mixed batch")
    check "out-of-range footer ordinal" (match index.readBatchAt batches.length with | .ok none => true | _ => false)
    return index

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := {
    dictionaryBytes := 72
    work := 339
    file := {
      wireBytes := bytes.len
      entries := 5
      totalRows := 6
      ipc := { fields := 6, batches := 3, rows := 4, bodyBytes := 184, metadataBytes := 696 } } }
  let exactBytes ← write input exact
  check "exact file budgets preserve emitted bytes" (bytes.beq exactBytes)
  let index ← checkReads input expected exactBytes exact
  check "canonical physical layout and footer ordinals"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.fst ==
      [.dictionary 0, .dictionary 1, .record 0, .record 1, .record 2])
  check "exact emitted header, footer vectors and trailer extents"
    (index.layout.schemaEnd == 592 && index.span.start == 2728 && index.span.length == 696 &&
      index.footer.dictionaries == [⟨592, 216, 40⟩, ⟨848, 216, 32⟩] &&
      index.footer.records == [⟨1096, 432, 184⟩, ⟨1712, 432, 16⟩, ⟨2160, 432, 128⟩])
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-utf8-int32-dictionary-writer.arrow") exactBytes.toByteArray

  let empty : Input := ⟨[.plain ⟨"", false, .utf8⟩, .dictionary ⟨"empty", true, 0, false⟩ []], []⟩
  let noRecords : Limits := { file := { entries := 0, totalRows := 0, ipc.batches := 0 } }
  let _ ← checkReads empty [] (← write empty noRecords) noRecords
  let three := { input with columns := input.columns.take 3, records := input.records.map (·.take 3) }
  let _ ← checkReads three (expected.map (·.take 3)) (← write three)

  expectFailure "ordinary fields only" { empty with columns := empty.columns.take 1 } (.shape .schemaKinds)
  expectFailure "duplicate dictionary IDs"
    { empty with columns := empty.columns ++ empty.columns.drop 1 } (.shape (.shape .duplicateId))
  expectFailure "field cap counts plain columns"
    input (.shape (.shape (.encoding (.wire (.limit .fields))))) { exact with file.ipc.fields := 5 }
  expectFailure "wire cap includes the complete footer"
    input (.shape (.shape .wireLimit)) { exact with file.wireBytes := bytes.len - 1 }
  expectFailure "shared entry cap"
    input (.shape (.shape (.encoding .entryLimit))) { exact with file.entries := 4 }
  expectFailure "padded dictionary bytes share the cap"
    input .dictionaryBytesLimit { exact with dictionaryBytes := 71 }
  expectFailure "structural work includes the file layout"
    input (.shape (.shape .workLimit)) { exact with work := 338 }
  expectFailure "shared row cap"
    input (.shape (.shape (.encoding (.wire (.limit .totalRows))))) { exact with file.totalRows := 5 }
  expectFailure "record cap includes the zero-row batch"
    input (.shape (.shape (.encoding (.wire (.limit .batches))))) { exact with file.ipc.batches := 2 }
  expectFailure "body byte cap accounts for multibyte text"
    input (.shape (.shape (.encoding (.wire (.limit .bodyBytes))))) { exact with file.ipc.bodyBytes := 183 }
  expectFailure "footer metadata byte cap"
    input (.shape (.shape (.encoding (.wire (.limit .metadataBytes))))) { exact with file.ipc.metadataBytes := 695 }

  let layout : Error := .shape (.shape (.encoding (.wire (.malformed .batchLayout))))
  expectFailure "column lengths must match"
    { three with records := [[.indices [some 0], .utf8 [], .int32 [none]]] } layout
  expectFailure "required UTF-8 field" { empty with records := [[.utf8 [none], .indices [none]]] } layout
  expectFailure "wrong physical column kind"
    { three with records := [[.indices [], .int32 [], .int32 []]] } (.shape (.columnKind 0 1))
  expectFailure "negative dictionary index after a valid record"
    { three with records := three.records.take 1 ++ [[.indices [some (-1)], .utf8 [none], .int32 [some (-1)]]] }
    (.shape (.shape (.recordIndex 1 17 (.negativeIndex 0 (-1)))))
  expectFailure "another ID's larger base cannot satisfy an index"
    { input with records := [[.indices [some 2], .utf8 [none], .int32 [none], .indices [some 2],
        .utf8 [some ""], .int32 [some 0]]] }
    (.shape (.shape (.recordIndex 0 2 (.indexOutOfBounds 0 2 2))))

  -- Share a 2 MiB string rather than materializing the logical 2 GiB column.
  let text := (List.range 20).foldl (fun acc _ => acc ++ acc) "é"
  expectFailure "signed UTF-8 offset overflow"
    { empty with records := [[.utf8 (List.replicate 1024 (some text)), .indices (List.replicate 1024 none)]] }
    (.shape (.shape (.encoding (.wire (.malformed .stringOffsets)))))
  IO.println "Arrow IPC V5 indexed mixed dictionary file writer: exact descriptors, ordinal readback and bounds passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer.Tests
