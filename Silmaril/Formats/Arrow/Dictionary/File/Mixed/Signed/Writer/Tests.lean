module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Writer.Tests

open Stream.Mixed.Signed.Writer (FieldInput RecordColumn)

private def input : Input :=
  let fixture := Stream.Mixed.Signed.Writer.Tests.input
  let order := [4, 0, 1, 2, 5, 3]
  ⟨order.filterMap (fixture.columns[·]?), fixture.records.map (fun batch => order.filterMap (batch[·]?))⟩

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"indexed mixed signed dictionary writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkReads (input : Input) (bytes : KBytes) (limits : Limits) : IO (Index limits bytes) := do
  let some batches := reference input | throw (IO.userError "fixture expansion failed")
  let index ← match Signed.readIndex limits bytes with
    | .ok index => pure index
    | .error cause => throw (IO.userError s!"opening written signed dictionary file: {repr cause}")
  check "exact schema widths and schema-ordered bases"
    (index.footer.fields == input.fields && index.bases == input.bases)
  check "exact sequential observation" (index.observe == ⟨batches, none⟩)
  for (batch, ordinal) in batches.zipIdx.reverse do
    match index.readBatchAt ordinal with
    | .ok (some actual) =>
      check "exact typed batch by footer ordinal" (actual == batch)
      check "original signed slots by footer ordinal"
        (actual.map Stream.Mixed.Signed.Writer.ObservedColumn.indices? ==
          input.records[ordinal]!.map RecordColumn.indices?)
    | _ => throw (IO.userError "missing indexed signed dictionary batch")
  check "absent footer ordinal" (match index.readBatchAt batches.length with | .ok none => true | _ => false)
  return index

private def replaceFirst (column : Nat) (value : RecordColumn) : Input :=
  { input with records := [(input.records.headD []).set column value] }

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := {
    dictionaryBytes := 1712
    work := 1291
    file := {
      wireBytes := 5658
      entries := 391
      totalRows := 6
      ipc := { fields := 6, batches := 3, rows := 258, bodyBytes := 1088, metadataBytes := 840 } } }
  let exactBytes ← write input exact
  check "exact file budgets preserve emitted bytes" (bytes.beq exactBytes && exactBytes.len == 5658)
  let index ← checkReads input exactBytes exact
  check "canonical physical layout"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.fst ==
      [.dictionary 0, .dictionary 1, .dictionary 2, .dictionary 3, .record 0, .record 1, .record 2])
  check "exact planned footer vectors and extents"
    (index.layout.schemaEnd == 688 && index.span.start == 4808 && index.span.length == 840 &&
      index.footer.dictionaries == [⟨688, 216, 1088⟩, ⟨1992, 216, 552⟩, ⟨2760, 216, 32⟩, ⟨3008, 216, 40⟩] &&
      index.footer.records == [⟨3264, 416, 160⟩, ⟨3840, 416, 8⟩, ⟨4264, 416, 120⟩])
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-signed-dictionary-writer.arrow") exactBytes.toByteArray

  let empty : Input := ⟨[.plain ⟨"", false, .utf8⟩, .dictionary ⟨"empty", true, 1, false⟩ .i64 []], []⟩
  let noRecords : Limits := { file := { entries := 0, totalRows := 0, ipc.batches := 0 } }
  let _ ← checkReads empty (← write empty noRecords) noRecords

  let some (FieldInput.dictionary field IndexWidth.i8 base) := input.columns[2]?
    | throw (IO.userError "fixture lacks the Int8 field")
  let oversized := replaceFirst 2 (.indices [some 128, none, some 0, some 127])
  let oversized := { oversized with columns := input.columns.set 2 (.dictionary field .i8 (base ++ [some "cell"])) }
  check "index 128 names a real base cell" (reference oversized).isSome
  expectFailure "in-base index exceeds signed Int8"
    oversized (.shape (.indexWidth 0 2 0 0 .i8 128))
  expectFailure "full Int64 value exceeds the active base"
    (replaceFirst 5 (.indices [some 4294967296, some 1, none, some 0]))
    (.shape (.index 0 5 1 (.outOfBounds 0 4294967296 3)))
  expectFailure "Int64 minimum is a negative index"
    (replaceFirst 5 (.indices [some (-9223372036854775808), none, none, none]))
    (.shape (.index 0 5 1 (.negative 0 (-9223372036854775808))))
  expectFailure "required signed indices" (replaceFirst 4 (.indices [none, some 0, some 0, some 1]))
    (.shape Stream.Mixed.Signed.Writer.Internal.layoutError)
  expectFailure "unequal column lengths" (replaceFirst 5 (.indices [some 0]))
    (.shape Stream.Mixed.Signed.Writer.Internal.layoutError)
  expectFailure "duplicate dictionary ID" { empty with columns := empty.columns ++ empty.columns.drop 1 }
    (.shape (.shape .duplicateId))
  expectFailure "width-dependent file work cap" input (.shape (.shape .workLimit)) { exact with work := 1290 }
  expectFailure "complete footer counts against the wire cap" input (.shape (.shape .wireLimit))
    { exact with file.wireBytes := 5657 }
  expectFailure "footer metadata cap" input (.shape (.shape (.encoding (.wire (.limit .metadataBytes)))))
    { exact with file.ipc.metadataBytes := 839 }
  expectFailure "padded dictionary bodies share the cap" input .dictionaryBytesLimit
    { exact with dictionaryBytes := 1711 }
  expectFailure "entries share the cap across IDs" input (.shape (.shape (.encoding .entryLimit)))
    { exact with file.entries := 390 }
  expectFailure "record cap counts the empty batch" input (.shape (.shape (.encoding (.wire (.limit .batches)))))
    { exact with file.ipc.batches := 2 }
  IO.println "Arrow IPC V5 indexed mixed signed dictionary writer: exact footer, ordered readback and bounds passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Writer.Tests
