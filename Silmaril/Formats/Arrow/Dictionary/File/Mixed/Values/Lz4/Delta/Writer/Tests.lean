module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer.TestFixture
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Writer.Tests

open Stream.Mixed.Values (ObservedColumn)
open Stream.Mixed.Values.Lz4.Writer (Policy)
open Values.Delta.Writer (Input)

open Compressed.Delta.Writer.TestFixture (input first runText numericIndex)

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (source : Input) (limits : Limits := {}) (policy : Policy := .uniformRuns) : IO KBytes :=
  match emit limits policy source with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"indexed typed LZ4 delta writer: {repr cause}")

private def read (limits : Limits) (bytes : KBytes) : IO (Index limits bytes) :=
  match Delta.readIndex limits bytes with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening indexed typed LZ4 delta output: {repr cause}")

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
        dictionaryBytes := 264
        work := 8222
        file := {
          entries := 43, totalRows := 64, wireBytes := bytes.len
          ipc := { fields := 4, batches := 3, rows := 32, bodyBytes := 408, metadataBytes := 672 } } }
      decodedEntries := 43
      dictionaryWork := 85
      deltas := 3 }
    body := { buffers := 9, bodyBytes := 408, bufferBytes := 154, expandedBytes := 1082, compressedBytes := 26 }
    physicalBytes := 1096 }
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
    (match Stream.Mixed.Values.Lz4.Delta.Writer.emit {} .uniformRuns stream with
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
  expectFailure "padded dictionary bodies consume the shared dictionary byte budget" input
    (.encoding (.frame (.dictionary 4) (.buffer 4 (.limit 1 .bodyBytes 32 31))))
    { tight with typed.many.dictionaryBytes := 263 }
  expectFailure "wire includes both schemas, footer descriptors and EOS" input
    (.encoding (.frame (.record 2) (.limit 2 .wireBytes 344 343)))
    { tight with typed.many.file.wireBytes := bytes.len - 1 }
  expectFailure "cumulative physical budget" input (.encoding (.frame (.record 2) (.limit 2 .physicalBytes 16 15)))
    { tight with physicalBytes := 1095 }
  expectFailure "cumulative expansion budget" input (.encoding (.frame (.record 2) (.limit 2 .expandedBytes 4 3)))
    { tight with body.expandedBytes := 1081 }
  expectFailure "shared lifecycle and two indexed scans" input
    (.encoding (.frame (.record 2) (.limit 2 .work 694 693)))
    { tight with typed.many.work := 8221 }
  let .error workError := Delta.readIndex { tight with typed.many.work := 8221 } exact
    | throw (IO.userError "indexed reader accepted one-under work")
  let some last := index.footer.records[2]? | throw (IO.userError "missing final record")
  check "writer and reader agree on the final work debit"
    (workError == .indexed (.budget (.record 2) last.offset .work 694 693))
  expectFailure "per-body compressed payload cap" input
    (.encoding (.frame (.dictionary 2) (.buffer 2 (.limit 1 .compressedBytes 26 25))))
    { tight with body.compressedBytes := 25 }

  if let some path := directory then
    IO.FS.writeBinFile (path / "typed-lz4-delta-file-writer.arrow") exact.toByteArray
    IO.FS.writeBinFile (path / "typed-lz4-delta-file-writer-plain.arrow") plain.toByteArray
  IO.println "Arrow IPC typed LZ4 delta file writer: final dictionaries, typed slots and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Writer.Tests
