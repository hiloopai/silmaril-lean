module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Tests

open Stream.Mixed.Values (Batch TypedColumn)
open Stream.Mixed.Signed.Writer (RecordColumn)

private def numericIndex : DictionaryIndexType := ⟨.i8, false⟩

private def first : List RecordColumn :=
  [.utf8 [some "雪", none], .indices [some 4, some 2], .int32 [some (-1), none], .indices [some 1, some 3]]

private def input : Input :=
  ⟨[.plain ⟨"label", true, .utf8⟩,
    .dictionary ⟨"amount", true, 0, false⟩ .int32 numericIndex (.int32 [some (-2147483648), none]),
    .plain ⟨"count", true, .int32⟩,
    .dictionary ⟨"name", false, 1, false⟩ .utf8 ⟨.i16, true⟩ (.utf8 [some "é", none])],
   [(0, .int32 [some 2147483647, none]), (1, .utf8 [some "", some "雪"]), (0, .int32 [some (-7)])],
   [first,
    [.utf8 [some "α", some "", none], .indices [some 0, some 1, none],
     .int32 [some (-1), none, some 1], .indices [some 1, some 0, some 1]],
    [.utf8 [some "δ", some ""], .indices [some 1, some 2], .int32 [some 9, some 0], .indices [some 3, some 2]],
    [.utf8 [none, some "β"], .indices [some 2, some 3], .int32 [some (-2), some 7], .indices [some 0, some 1]]]⟩

private def utf8 (cells : List (Option String)) : TypedColumn :=
  ⟨.utf8, cells.map (Option.map Value.utf8)⟩

private def int32 (cells : List (Option Int32)) : TypedColumn :=
  ⟨.int32, cells.map (Option.map Value.int32)⟩

private def expected : List Batch :=
  [[.plain (utf8 [some "雪", none]).cells, .dictionary [some 4, some 2] (int32 [some (-7), some 2147483647]),
    .plain (int32 [some (-1), none]).cells, .dictionary [some 1, some 3] (utf8 [none, some "雪"])],
   [.plain (utf8 [some "α", some "", none]).cells, .dictionary [some 0, some 1, none] (int32 [some (-2147483648), none, none]),
    .plain (int32 [some (-1), none, some 1]).cells, .dictionary [some 1, some 0, some 1] (utf8 [none, some "é", none])],
   [.plain (utf8 [some "δ", some ""]).cells, .dictionary [some 1, some 2] (int32 [none, some 2147483647]),
    .plain (int32 [some 9, some 0]).cells, .dictionary [some 3, some 2] (utf8 [some "雪", some ""])],
   [.plain (utf8 [none, some "β"]).cells, .dictionary [some 2, some 3] (int32 [some 2147483647, none]),
    .plain (int32 [some (-2), some 7]).cells, .dictionary [some 0, some 1] (utf8 [some "é", none])]]

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (supplied : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits supplied with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"indexed typed dictionary delta writer: {repr cause}")

private def expectFailure (label : String) (supplied : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits supplied with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def read (limits : Limits) (bytes : KBytes) : IO (Index limits bytes) :=
  match Delta.readIndex limits bytes with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening indexed typed dictionary delta output: {repr cause}")

private def batchMatches (actual : Except Values.BatchError (Option Batch)) (expected : Option Batch) : Bool :=
  match actual with
  | .ok batch => batch == expected
  | .error _ => false

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := {
    deltas := 3, decodedEntries := 9, dictionaryWork := 17
    many := { dictionaryBytes := 112, work := 430, file := {
      wireBytes := bytes.len, entries := 9, totalRows := 9,
      ipc := { fields := 4, batches := 4, rows := 3, bodyBytes := 88 } } } }
  let capped ← write input exact
  check "exact cumulative entry, decode, copy, work, row and wire caps" (capped.beq bytes)
  let index ← read exact capped
  check "schema preserves original field order, value types and index widths" (index.footer.fields == input.fields)
  check "base order and interleaved appends are preserved" (index.events == input.events)
  check "footer vectors describe the canonical placement"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.fst ==
      [.dictionary 0, .dictionary 1, .dictionary 2, .dictionary 3, .dictionary 4, .record 0, .record 1, .record 2, .record 3])
  check "final Int32 values include ordered appends and null cells"
    (index.dictionaries.lookup 0 == some (int32 [some (-2147483648), none, some 2147483647, none, some (-7)]))
  check "final UTF-8 values include null, empty and multibyte cells"
    (index.dictionaries.lookup 1 == some (utf8 [some "é", none, some "", some "雪"]))
  for (batch, ordinal) in expected.zipIdx.reverse do
    check "arbitrary ordinal recovers raw slots and final typed cells" (batchMatches (index.readBatchAt ordinal) (some batch))
  check "reading past the records returns none" (batchMatches (index.readBatchAt 4) none)
  check "sequential observation agrees with record-footer order" (index.observe == ⟨expected, none⟩)

  let stream : Stream.Mixed.Values.Delta.Writer.Input :=
    ⟨input.columns, [0, 1], .record first :: input.appends.map (fun (id, cells) => .append id cells)⟩
  check "the same first record cannot address future cells in a stream"
    (match Stream.Mixed.Values.Delta.Writer.emit {} stream with
     | .error (.baseOrRecord (.shape (.index 2 1 0 (.outOfBounds 0 4 2)))) => true
     | _ => false)

  expectFailure "typed delta layout must match its declared schema ID"
    { input with appends := [(0, .utf8 [some "wrong"])] } (.deltaType 2 0 .int32 .utf8)
  expectFailure "unknown delta ID" { input with appends := [(7, .int32 [some 0])] }
    (.update (.dictionary 2 (.unknownId 7)))
  expectFailure "representable slot outside the final numeric dictionary"
    { input with records := [first.set 1 (.indices [some 5, some 2])] }
    (.shape (.shape (.index 0 1 0 (.outOfBounds 0 5 5))))
  expectFailure "final numeric dictionary has a cell at 256 but UInt8 cannot encode it"
    { input with
      appends := [(0, .int32 (List.replicate 255 (some 0)))]
      records := [first.set 1 (.indices [some 256, some 2])] }
    (.shape (.indexWidth 0 1 0 0 numericIndex 256))
  expectFailure "a required index can select a null cell but its own index cannot be null"
    { input with records := [first.set 3 (.indices [none, some 3])] } (.shape (.shape Stream.Mixed.Signed.Writer.Internal.layoutError))
  expectFailure "shared delta limit includes both IDs" input
    (.update (.dictionary 4 .deltaLimit)) { exact with deltas := 2 }
  expectFailure "shared decoded entry limit includes typed bases and deltas" input
    (.update (.dictionary 4 .decodedEntriesLimit)) { exact with decodedEntries := 8 }
  expectFailure "shared copy cap charges the size of the updated ID" input
    (.update (.dictionary 4 .dictionaryWorkLimit)) { exact with dictionaryWork := 16 }
  expectFailure "shared dictionary byte cap includes typed padding" input
    (.update (.dictionary 4 .dictionaryBytesLimit)) { exact with many.dictionaryBytes := 111 }
  expectFailure "shared work covers the final record" input
    (.shape (.shape (.shape .workLimit))) { exact with many.work := 429 }
  expectFailure "wire budget includes footer, full bases, appends and records" input
    (.shape (.shape (.shape .wireLimit))) { exact with many.file.wireBytes := bytes.len - 1 }

  let empty : Input := ⟨[.dictionary ⟨"number", true, 0, false⟩ .int32 numericIndex (.int32 [])],
    [(0, .int32 [some 7])], [[.indices [some 0, none]]]⟩
  let emptyWire ← write empty
  let emptyIndex ← read {} emptyWire
  check "an empty full typed base admits an append and retains null index validity"
    (emptyIndex.events == empty.events &&
      emptyIndex.observe == ⟨[[.dictionary [some 0, none] (int32 [some 7, none])]], none⟩)

  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-dictionary-value-delta-writer.arrow") capped.toByteArray
  IO.println "Arrow IPC V5 indexed typed dictionary delta writer: final per-ID dictionaries, footer order and bounds passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Tests
