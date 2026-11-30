module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Tests

open Signed.Writer (RecordColumn indexWord)

private def fieldInput (bases : Many.Bases) : IntegerMixedField → FieldInput
  | .plain field => .plain field
  | .dictionary field indexType => .dictionary field indexType ((bases.lookup field.id).getD [])

private def recordColumn (field : IntegerMixedField) : Signed.ObservedColumn → RecordColumn
  | .plain values =>
    match field with
    | .plain ⟨_, _, .int32⟩ => .int32 (values.map Stream.int32?)
    | _ => .utf8 (values.map Stream.utf8?)
  | .dictionary batch => .indices batch.indices

/-- Logical input shared by the stream and file writer fixture checks. -/
public def input : Input :=
  let fixture := Integer.Tests.expected
  ⟨fixture.fields.map (fieldInput fixture.bases), [4, 1, 0, 3, 2],
    fixture.batches.map (fixture.fields.zipWith recordColumn)⟩

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"mixed integer dictionary writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkTrace (input : Input) (bytes : KBytes) (limits : Limits := {}) : IO Unit := do
  let some expected := reference input | throw (IO.userError "fixture expansion failed")
  let trace ← match Integer.read limits bytes with
    | .ok trace => pure trace
    | .error cause => throw (IO.userError s!"opening written stream: {repr cause}")
  let bases := input.baseOrder.filterMap fun id => (input.bases.lookup id).map (id, ·)
  check "exact schema types, ordered bases, typed batches and EOS"
    (trace == ⟨input.fields, bases, expected, .eos (bytes.len - 8)⟩)
  check "original live indices and null slots through public readback"
    (trace.batches.map (List.map Signed.Writer.ObservedColumn.indices?) ==
      input.records.map (List.map RecordColumn.indices?))

private def replaceFirst (column : Nat) (value : RecordColumn) : Input :=
  { input with records := [(input.records.headD []).set column value] }

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := { work := 1398, stream := {
    entries := 394, totalRows := 6, wireBytes := bytes.len,
    ipc := { fields := 7, batches := 3, rows := 258, bodyBytes := 1088 } } }
  let exactBytes ← write input exact
  check "exact caps preserve emitted bytes" (bytes.beq exactBytes)
  checkTrace input exactBytes exact
  check "logical round-trip agrees with the independent fixture oracle"
    (reference input == some Integer.Tests.expected.batches)
  let reordered := { input with baseOrder := [0, 1, 2, 3, 4] }
  let other ← write reordered exact
  check "caller base order changes frame locations" (!other.beq exactBytes)
  checkTrace reordered other exact
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-integer-dictionary-writer.arrows") exactBytes.toByteArray

  for (width, high) in [(IndexWidth.i8, 128), (.i16, 32768), (.i32, 2^31), (.i64, 2^63)] do
    let unsigned : DictionaryIndexType := ⟨width, false⟩
    let signed : DictionaryIndexType := ⟨width, true⟩
    let maximum := Int.ofNat (2 * high - 1)
    check "unsigned endpoints are exact at every width"
      (decide (Representable unsigned 0 ∧ Representable unsigned maximum) &&
        indexWord width maximum == 2 * high - 1 &&
        Signed.indexValue false width (indexWord width maximum) == maximum)
    check "unsigned wire limits reject adjacent values"
      (decide (¬ Representable unsigned (-1) ∧ ¬ Representable unsigned (maximum + 1)))
    check "signed endpoints retain the existing range"
      (decide (Representable signed (-Int.ofNat high) ∧ Representable signed (Int.ofNat high - 1) ∧
        ¬ Representable signed (Int.ofNat high)))

  let some (FieldInput.dictionary field indexType base) := input.columns[1]?
    | throw (IO.userError "fixture lacks the UInt8 field")
  let columns := input.columns.set 1 (.dictionary field indexType (base ++ List.replicate 128 (some "cell")))
  let atMax := { (replaceFirst 1 (.indices [some 255, none, some 0, some 128])) with columns }
  checkTrace atMax (← write atMax)
  let tooWide := { (replaceFirst 1 (.indices [some 256, none, some 0, some 128])) with columns }
  check "index 256 names a real cell in the 257-entry base" (reference tooWide).isSome
  expectFailure "in-base index exceeds UInt8" tooWide (.indexWidth 5 1 0 0 ⟨.i8, false⟩ 256)
  expectFailure "negative UInt8 cannot be encoded"
    (replaceFirst 1 (.indices [some (-1), none, some 0, some 128])) (.indexWidth 5 1 0 0 ⟨.i8, false⟩ (-1))
  expectFailure "positive high-bit UInt64 is representable but above the field's base"
    (replaceFirst 3 (.indices [some 9223372036854775809, some 1, none, some 0]))
    (.shape (.index 5 3 1 (.outOfBounds 0 9223372036854775809 3)))
  expectFailure "the first out-of-width UInt64 word is refused before packing"
    (replaceFirst 3 (.indices [some 18446744073709551616, some 1, none, some 0]))
    (.indexWidth 5 3 1 0 ⟨.i64, false⟩ 18446744073709551616)
  expectFailure "the signed field still checks its own wire range"
    (replaceFirst 6 (.indices [some 128, none, some 0, some 0])) (.indexWidth 5 6 4 0 ⟨.i8, true⟩ 128)
  expectFailure "required UInt32 column refuses a null index"
    (replaceFirst 5 (.indices [some 1, none, some 0, some 1])) (.shape Signed.Writer.Internal.layoutError)

  expectFailure "base order is an exact permutation" { input with baseOrder := [4, 1, 0, 3, 0] }
    (.shape (.shape .baseOrder))
  expectFailure "width work uses the reader's exact charge" input (.shape (.shape .workLimit))
    { exact with work := 1397 }
  expectFailure "total wire cap includes EOS" input (.shape (.shape .wireLimit))
    { exact with stream.wireBytes := bytes.len - 1 }
  expectFailure "shared entry cap" input (.shape (.shape (.encoding .entryLimit)))
    { exact with stream.entries := 393 }
  expectFailure "shared row cap" input (.shape (.shape (.encoding (.wire (.limit .totalRows)))))
    { exact with stream.totalRows := 5 }
  let empty : Input := ⟨[.plain ⟨"", false, .utf8⟩, .dictionary ⟨"empty", true, 0, false⟩ ⟨.i64, false⟩ []],
    [0], []⟩
  let noRecords : Limits := { stream := { entries := 0, totalRows := 0, ipc.batches := 0 } }
  checkTrace empty (← write empty noRecords) noRecords
  IO.println "Arrow IPC V5 mixed integer dictionary writer: exact signedness, slots, bases and preflight refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Tests
