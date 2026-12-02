module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.Tests

open Stream.Mixed.Signed.Writer (RecordColumn)
open Stream.Mixed.Values (ObservedColumn)
open Stream.Mixed.Values.Zstd.Writer (Policy)
open Values.Delta.Writer (Input)

private def numericIndex : DictionaryIndexType := ⟨.i8, false⟩

private def runText := String.ofList (List.replicate 64 'z')

private def repeatRows {α : Type} (pattern : List α) : List α := (List.replicate 8 pattern).flatten

private def record (amount name : List (Option Int)) (label : List (Option String)) : List RecordColumn :=
  [.utf8 (repeatRows label), .indices (repeatRows amount), .int32 (List.replicate 32 (some 0)),
    .indices (repeatRows name)]

private def first : List RecordColumn :=
  record [some 36, some 35, none, some 1] [some 2, some 3, some 4, some 1] [some "雪", none, some "", some "é"]

private def input : Input :=
  ⟨[.plain ⟨"label", true, .utf8⟩,
    .dictionary ⟨"amount", true, 0, false⟩ .int32 numericIndex
      (.int32 [some (-2147483648), none, some 2147483647, some (-7)]),
    .plain ⟨"count", false, .int32⟩,
    .dictionary ⟨"name", false, 1, false⟩ .utf8 ⟨.i16, true⟩ (.utf8 [some "α", none])],
   [(0, .int32 (List.replicate 32 (some (-1)))),
    (1, .utf8 [some runText, none, some ""]),
    (0, .int32 [some 17, none])],
   [first, record [some 0, some 1, none, some 2] [some 1, some 0, some 2, some 3]
    [some "", some "雪", none, some "α"], [.utf8 [], .indices [], .int32 [], .indices []]]⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (source : Input) (limits : Limits := {}) (policy : Policy := .uniformRuns) : IO KBytes :=
  match emit limits policy source with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"indexed typed ZSTD delta writer: {repr cause}")

private def read (limits : Limits) (bytes : KBytes) : IO (Index limits bytes) :=
  match Delta.readIndex limits bytes with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening indexed typed ZSTD delta output: {repr cause}")

private def expectFailure (label : String) (source : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits .uniformRuns source with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let tight : Limits := {
    typed := {
      many := {
        dictionaryBytes := 232
        work := 8222
        file := {
          entries := 43, totalRows := 64, wireBytes := bytes.len
          ipc := { fields := 4, batches := 3, rows := 32, bodyBytes := 392, metadataBytes := 672 } } }
      decodedEntries := 43
      dictionaryWork := 85
      deltas := 3 }
    body := {
      observation := { totalRows := 107, totalCells := 299 }
      schemaNameBytes := 20
      bufferBytes := 141
      expandedBytes := 1082
      compressedBytes := 52
      zstdWindow := 128
      blocks := 4
      historyWork := 0
      entropyWork := 0
      commandsPerBlock := 0 }
    physicalBytes := 1032 }
  let exact ← write input tight
  check "exact indexed limits preserve the same output bytes" (bytes.beq exact)
  let index ← read tight exact
  let .ok plain := Values.Delta.Writer.emit {} input | throw (IO.userError "write uncompressed reference")
  let .ok reference := Values.Delta.readIndex {} plain | throw (IO.userError "read uncompressed reference")
  let expected := reference.observe.batches
  check "schema features, ordered updates and final dictionaries recover exactly"
    (index.footer.compressedBody && index.footer.fields == input.fields && index.events == input.events &&
      index.events == reference.events && index.dictionaries == reference.dictionaries)
  check "canonical physical order accounts for every dictionary and record footer block"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.fst ==
      [.dictionary 0, .dictionary 1, .dictionary 2, .dictionary 3, .dictionary 4, .record 0, .record 1, .record 2])
  check "sequential observations match uncompressed typed batches" (reference.observe.failure.isNone &&
    expected.length == 3 && index.observe == ⟨expected, none⟩)
  for (batch, ordinal) in expected.zipIdx.reverse do
    check s!"direct read by footer ordinal {ordinal}" ((index.readBatchAt ordinal).toOption == some (some batch))
  check "beyond the record vector" ((index.readBatchAt 3).toOption == some none)
  let [_, ObservedColumn.dictionary indices ints, _, ObservedColumn.dictionary required names] := expected.headD []
    | throw (IO.userError "first typed record")
  check "first record addresses the final appends and preserves both null routes"
    (indices.take 4 == [some 36, some 35, none, some 1] &&
      ints.cells.take 4 == [some (.int32 17), some (.int32 (-1)), none, none] &&
      required.take 4 == [some 2, some 3, some 4, some 1] &&
      names.cells.take 4 == [some (.utf8 runText), none, some (.utf8 ""), none])

  let stream : Stream.Mixed.Values.Delta.Writer.Input :=
    ⟨input.columns, [0, 1], .record first :: input.appends.map (fun (id, cells) => .append id cells)⟩
  check "the same first record exceeds the active dictionary in the stream profile"
    (match Stream.Mixed.Values.Zstd.Delta.Writer.emit {} .uniformRuns stream with
     | .error (.planning (.baseOrRecord (.shape (.index 2 1 0 (.outOfBounds 0 36 4))))) => true
     | _ => false)
  let literal ← write input {} .literal
  let literalIndex ← read {} literal
  check "literal policy preserves the typed observations" (bytes.len < literal.len &&
    literalIndex.events == index.events && literalIndex.observe == index.observe)

  expectFailure "wrong typed delta" { input with appends := [(0, .utf8 [some "wrong"])] }
    (.planning (.deltaType 2 0 .int32 .utf8))
  expectFailure "unknown delta ID" { input with appends := [(7, .int32 [])] }
    (.planning (.update (.dictionary 2 (.unknownId 7))))
  expectFailure "live index beyond the final dictionary" { input with records :=
    [first.set 1 (.indices (List.replicate 32 (some 38)))] }
    (.planning (.shape (.shape (.index 0 1 0 (.outOfBounds 0 38 38)))))
  expectFailure "wire width even when the final dictionary has a cell at index 256"
    { input with
      appends := [(0, .int32 (List.replicate 253 (some 0)))]
      records := [first.set 1 (.indices (List.replicate 32 (some 256)))] }
    (.planning (.shape (.indexWidth 0 1 0 0 numericIndex 256)))
  expectFailure "required-index validity is separate from selected null cells"
    { input with records := [first.set 3 (.indices (List.replicate 32 none))] }
    (.planning (.shape (.shape Stream.Mixed.Signed.Writer.Internal.layoutError)))

  expectFailure "shared delta allowance" input (.planning (.update (.dictionary 4 .deltaLimit)))
    { tight with typed.deltas := 2 }
  expectFailure "shared entry allowance" input (.planning (.update (.dictionary 4 (.message .entryLimit))))
    { tight with typed.many.file.entries := 42 }
  expectFailure "shared decoded entry allowance" input (.planning (.update (.dictionary 4 .decodedEntriesLimit)))
    { tight with typed.decodedEntries := 42 }
  expectFailure "shared copy-work allowance" input (.planning (.update (.dictionary 4 .dictionaryWorkLimit)))
    { tight with typed.dictionaryWork := 84 }
  expectFailure "measured padded dictionary bodies consume the shared dictionary byte budget" input
    (.encoding (.frame (.dictionary 4) (.buffer 4 (.limit 1 .bodyBytes 32 31))))
    { tight with typed.many.dictionaryBytes := 231 }
  expectFailure "file wire includes the two schemas, footer descriptors and EOS" input
    (.encoding (.frame (.record 2) (.limit 2 .wireBytes 352 351)))
    { tight with typed.many.file.wireBytes := bytes.len - 1 }
  expectFailure "cumulative physical budget" input (.encoding (.frame (.record 2) (.limit 2 .physicalBytes 16 15)))
    { tight with physicalBytes := 1031 }
  expectFailure "cumulative expansion budget" input (.encoding (.frame (.record 2) (.limit 2 .expandedBytes 4 3)))
    { tight with body.expandedBytes := 1081 }
  expectFailure "shared lifecycle and doubled indexed scan work" input
    (.encoding (.frame (.record 2) (.limit 2 .work 710 709)))
    { tight with typed.many.work := 8221 }
  expectFailure "window limit at a compressed Int32 delta" input
    (.encoding (.frame (.dictionary 2) (.buffer 2 (.limit 1 .window 128 127))))
    { tight with body.zstdWindow := 127 }
  expectFailure "cumulative payload cap" input
    (.encoding (.frame (.record 1) (.buffer 1 (.limit 6 .compressedBytes 13 12))))
    { tight with body.compressedBytes := 51 }

  if let some path := directory then
    IO.FS.writeBinFile (path / "typed-zstd-delta-file-writer.arrow") exact.toByteArray
    IO.FS.writeBinFile (path / "typed-zstd-delta-file-writer-plain.arrow") plain.toByteArray
  IO.println "Arrow IPC typed ZSTD delta file writer: final dictionaries, typed slots and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.Tests
