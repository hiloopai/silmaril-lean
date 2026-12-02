module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Tests

open Stream.Mixed.Values (ObservedColumn)
open MetadataWriter.Wire (words)

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-values-zstd.arrow")

private def plain : KBytes :=
  pack (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-values-lz4-reference.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  pack <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def openIndex (source : KBytes) (limits : Limits := {}) : IO (Index limits source) :=
  match readIndex limits source with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening the PyArrow typed ZSTD file: {repr cause}")

private def expectOpenError (label : String) (source : KBytes) (expected : OpenError)
    (limits : Limits := {}) : IO Unit :=
  match readIndex limits source with
  | .ok _ => throw (IO.userError (label ++ " unexpectedly accepted"))
  | .error cause => check s!"{label}: expected {repr expected}, got {repr cause}" (cause == expected)

private def checkReads {limits : Limits} {input : KBytes} (index : Index limits input)
    (expected : List Stream.Mixed.Values.Batch) : IO Unit := do
  check "sequential typed observations" (index.observe == ⟨expected, none⟩)
  for (batch, ordinal) in expected.zipIdx do
    check s!"indexed typed record {ordinal}" (match index.readBatchAt ordinal with
      | .ok (.some actual) => actual == batch
      | _ => false)
  check "beyond the footer returns none" (match index.readBatchAt expected.length with
    | .ok none => true
    | _ => false)

-- Move record 2 before the dictionaries, and list records 1, 0, 2 in the
-- footer. The original messages and their sizes remain intact.
private def relocated : KBytes :=
  let moved := wire.slice 0 392 ++ wire.slice 2352 520 ++ wire.slice 392 1960 ++ wire.slice 2872 (wire.len - 2872)
  let moved := patch (patch moved 3000 8 912) 3024 8 1264
  let moved := patch (patch moved 2920 8 2288) 2944 8 1536
  -- Entries 0 and 1 have the same metadata size but different body sizes.
  patch (patch (patch moved 2936 8 256) 2960 8 424) 2968 8 392

private def withFeatures {limits : Limits} {input : KBytes} (index : Index limits input)
    (opening footerFeature : Option Nat) : KBytes :=
  let schemaWith := fun feature : Option Nat => match feature with
    | none => Stream.Mixed.Values.Writer.Internal.schemaFrame index.footer.fields
    | some flag => patch (Stream.Many.Replacement.Writer.Internal.schemaFrameWith
        (index.footer.fields.map Stream.Mixed.Values.Writer.Internal.fragment)) 88 8 flag
  let leading := schemaWith opening
  let schema := schemaWith footerFeature
  let schemaTable := schema.slice 56 (schema.len - 56)
  let move := fun block : FileBlock => { block with offset := block.offset - 384 + leading.len }
  let dictionaries := index.footer.dictionaries.map move
  let records := index.footer.records.map move
  let footer := File.Writer.Internal.footerMetadataWith schemaTable dictionaries records
  -- The test schema includes a 12-byte vtable instead of the writer's
  -- usual eight-byte vtable. Point the footer at the same schema table.
  let footer := if footerFeature.isSome then patch footer 24 4 ((footer.readLE 24 4).getD 0 + 4) else footer
  wire.slice 0 8 ++ leading ++ wire.slice 392 2488 ++ footer ++ words [footer.len] ++ wire.slice (wire.len - 6) 6

private def checkRefusal (expected : List Stream.Mixed.Values.Batch) (source : KBytes)
    (cause : BodyError) : IO Unit := do
  let index ← openIndex source
  let error : BatchError := ⟨1768, cause⟩
  check "sequential opening retains the first record and stops at the second"
    (index.observe == ⟨expected.take 1, some error⟩)
  check "indexed refusal selects the same original block"
    (match index.readBatchAt 1 with | .error actual => actual == error | _ => false)
  check "later selected record remains readable"
    (match index.readBatchAt 2 with | .ok (.some batch) => some batch == expected[2]? | _ => false)

public def run : IO Unit := do
  let index ← openIndex wire
  let .ok reference := Values.readIndex {} plain | throw (IO.userError "open PyArrow uncompressed file")
  let expected := reference.observe.batches
  check "producer omitted both compression feature vectors"
    (!index.footer.compressedBody && index.footer.fields == reference.footer.fields)
  check "exact loaded base values and declaration order" (index.bases == reference.bases)
  check "expected three record blocks and no reference failures" (expected.length == 3 && reference.observe.failure.isNone)
  checkReads index expected
  let some [_, ObservedColumn.dictionary indices strings, _, ObservedColumn.dictionary intIndices ints] :=
    expected[0]? | throw (IO.userError "mixed typed ZSTD record shape")
  check "null indices and live selections of a null cell"
    (indices.take 4 == [some 0, none, some 1, some 31] &&
      strings.cells[1]? == some none && strings.cells[2]? == some none &&
      intIndices.take 4 == [some 0, some 1, some 2, some 127] &&
      ints.cells.take 3 == [some (.int32 (-2147483648)), none, some (.int32 2147483647)])
  let relocatedIndex ← openIndex relocated
  let [first, second, third] := expected | throw (IO.userError "reference batch count")
  check "physical record before any dictionary retained as footer ordinal two"
    ((relocatedIndex.footer.records.map (·.offset)) == [2288, 1536, 392])
  checkReads relocatedIndex [second, first, third]
  let explicit ← openIndex (withFeatures index (some 2) (some 2))
  check "matching COMPRESSED_BODY feature vectors accepted" explicit.footer.compressedBody
  checkReads explicit expected
  expectOpenError "unsupported feature in opening schema" (withFeatures index (some 1) (some 2))
    (.file (.file (.schema (.unsupported .schemaFeatures))))
  expectOpenError "unsupported feature in footer schema" (withFeatures index (some 2) (some 1))
    (.file (.file (.footer (.unsupported .schemaFeatures))))

  expectOpenError "opening and footer Schema feature mismatch" (withFeatures index (some 2) none)
    (.file (.file (.schema (.malformed .schemaOrder))))

  let tight : Limits := {
    typed.dictionaryBytes := 232
    typed.file.entries := 160
    typed.file.totalRows := 144
    typed.work := 22747
    physicalBytes := 1120
    body := {
      observation := { totalRows := 304, totalCells := 736 }
      expandedBytes := 16280
      compressedBytes := 857
      blocks := 20
      historyWork := 0
      bufferBytes := 10273 }
  }
  checkReads (← openIndex wire tight) expected
  expectOpenError "cumulative physical cap" wire (.budget (.record 2) 2352 .physicalBytes 208 207)
    { tight with physicalBytes := 1119 }
  expectOpenError "cumulative expanded cap" wire (.budget (.record 2) 2352 .expandedBytes 516 515)
    { tight with body.expandedBytes := 16279 }
  expectOpenError "shared structural and ZSTD work cap" wire (.budget (.record 2) 2352 .work 1558 1557)
    { tight with typed.work := 22746 }
  expectOpenError "cumulative compressed payload cap" wire
    (.body (.record 2) 2352 (.buffer (.compressedBytesLimit 195 194)))
    { tight with body.compressedBytes := 856 }
  expectOpenError "cumulative block cap" wire
    (.body (.record 2) 2352 (.buffer (.blockLimit 1 0))) { tight with body.blocks := 19 }
  -- Only the base bitmap descriptor and its original payload are edited.
  let bitmap := (plain.readLE 568 4).getD 0
  let literal := patch (patch (patch (patch wire 528 8 12) 592 8 (2^64 - 1)) 600 4 bitmap) 604 9 0
  checkReads (← openIndex literal) expected
  checkRefusal expected (patch wire 2096 8 (2^63)) (.buffer (.buffer 0 (.invalidLengthWord (2^63))))
  checkRefusal expected (patch wire 2104 4 0) (.buffer (.buffer 0 (.zstd (.frame .badMagic))))
  check "uncompressed typed reader still refuses the ZSTD file" (match Values.readIndex {} wire with
    | .error (.block (.dictionary 0) 392 (.message (.metadata (.unsupported .compression)))) => true
    | _ => false)
  check "ZSTD requires matching codec metadata on every body" (match readIndex {} plain with
    | .error (.file (.block (.dictionary 0) 392 (.message (.metadata (.unsupported .compression))))) => true
    | _ => false)
  IO.println "Arrow IPC typed ZSTD file: exact footer order, both null routes, budgets and independent indexed reads passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Tests
