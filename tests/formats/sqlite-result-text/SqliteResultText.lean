module

import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Defs
import Silmaril.Formats.Arrow.MixedFlat.Stream.Events.Defs
import Batteries.Data.Except

open Silmaril.Formats.Arrow
open Silmaril.Formats.Csv.Utf8 (Dialect)
open Silmaril.Formats.Sqlite.ResultInterop.Utf8
open Silmaril.SQLite.Relational (SqlValue Text)

private def descriptor (textFirst : Bool) : Descriptor := ⟨textFirst, ("id", true), ("名'前", true)⟩
private def nul : String := String.singleton (Char.ofNat 0)
private def multibyte : String := "雪🙂e" ++ String.singleton (Char.ofNat 0x301)
private def nulText : String := "雪" ++ nul ++ "🙂"

private def fixture : List (List SqlValue) :=
  [[.integer (-2147483648), .null], [.integer 0, .text (.utf8 "")],
   [.integer 2147483647, .text (.utf8 nulText)], [.null, .text (.utf8 "café,'\n雪")],
   [.integer 7, .text (.utf8 multibyte)], [.null, .null], [.integer 7, .text (.utf8 multibyte)]]

private def check (name : String) (holds : Prop) [Decidable holds] : IO Unit :=
  unless holds do throw (IO.userError s!"SQLite UTF-8 result: {name}")

private def inspectTable (desc : Descriptor) (rows : List (List SqlValue)) : IO Unit := do
  let .ok table := toTable desc rows | throw (IO.userError "expected a typed table")
  check "typed table readback" (fromTable desc table = .ok rows)
  check "Arrow event readback" (fromArrow desc (toArrow desc rows) = .ok rows)

private def nativeChecks : IO Unit := do
  let intFirst := descriptor false
  let textFirst := descriptor true
  let required := { intFirst with text := ("名'前", false) }
  inspectTable intFirst fixture
  inspectTable textFirst (fixture.map List.reverse)
  inspectTable textFirst []
  check "UTF-8 bytes including embedded NUL"
    ((Text.utf8 nulText).bytes.data.toList = [0xE9, 0x9B, 0xAA, 0x00, 0xF0, 0x9F, 0x99, 0x82])
  check "wrong ordered schema"
    (fromArrow intFirst (toArrow textFirst []) = .error (.observation .schemaMismatch))
  check "wrong nullability schema"
    (fromArrow intFirst (toArrow required []) = .error (.observation .schemaMismatch))
  let badTable : Table intFirst := [fun _ => some (.primitive (.int32 0))]
  check "wrong Arrow cell kind" (fromTable intFirst badTable = .error (.row 0 (.arrowCell .text)))
  let closed : Stream String := .ok ⟨intFirst.schema, ⟨[], .closed⟩⟩
  check "early close" (fromArrow intFirst closed = .error (.termination .closed))
  let failed : Stream String := .ok ⟨intFirst.schema, ⟨[], .readError "short input"⟩⟩
  check "read error" (fromArrow intFirst failed = .error (.termination (.readError "short input")))
  check "wrong row width" (encodeRow intFirst [.null] = .error (.sqlite (.width 1)))
  check "integer narrowing" (encodeRow intFirst [.integer 2147483648, .null] =
    .error (.sqlite (.integerOutOfRange 2147483648)))
  check "integer storage class" (encodeRow intFirst [.text (.utf8 "7"), .null] =
    .error (.sqlite (.storageClass .integer .text)))
  check "text storage class" (encodeRow intFirst [.null, .blob (Text.utf8 multibyte).bytes] =
    .error (.sqlite (.storageClass .text .blob)))
  check "UTF-16 tag" (encodeRow intFirst [.null, .text ⟨.utf16le, ⟨#[0x41, 0]⟩⟩] = .error (.textEncoding .utf16le))
  check "malformed UTF-8" (encodeRow intFirst [.null, .text ⟨.utf8, ⟨#[0xC0, 0xAF]⟩⟩] = .error .invalidUtf8)
  check "required TEXT" (encodeRow required [.null, .null] = .error (.requiredNull .text))
  check "CSV and TSV refuse embedded NUL"
    (Csv.encode {} intFirst fixture = .error (.wire .unrepresentableWire) ∧
      Csv.encode {} intFirst fixture .tsv = .error (.wire .unrepresentableWire))
  let rows := fixture.take 2
  let header := "\"id\",\"名'前\"\r\n"
  let wire := (header ++ "\"T-2147483648\",\"N\"\r\n\"T0\",\"T\"\r\n").toUTF8.data.toList
  let exact : Csv.Limits := ⟨wire.length, 2⟩
  check "default CSV bytes and exact limits" (Csv.encode exact intFirst rows = .ok wire ∧
    (Csv.decode exact intFirst wire).map Csv.Readback.rows = .ok rows)
  let short := { exact with maxBytes := wire.length - 1 }
  check "CSV byte refusal" (Csv.encode short intFirst rows = .error (.byteLimit short.maxBytes wire.length) ∧
    (Csv.decode short intFirst wire).map Csv.Readback.rows =
    .error (.byteLimit short.maxBytes wire.length))
  let fewer := { exact with maxRows := 1 }
  check "CSV row refusal" (Csv.encode fewer intFirst rows = .error (.rowLimit 1) ∧
    (Csv.decode fewer intFirst wire).map Csv.Readback.rows = .error (.rowLimit 1))
  let nulWire := (header ++ "\"T0\",\"T" ++ nulText ++ "\"\r\n").toUTF8.data.toList
  check "CSV refuses NUL on input" ((Csv.decode {} intFirst nulWire).map Csv.Readback.rows = .error (.wire .malformedWire))
  IO.println "SQLite UTF-8 result native regressions passed"

private def checkArrow (textFirst : Bool) (input : System.FilePath) : IO Unit := do
  let desc := descriptor textFirst
  let expected := if textFirst then fixture.map List.reverse else fixture
  let bytes ← IO.FS.readBinFile input
  let wire := Silmaril.KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)
  let events := MixedFlat.Stream.Events.readAll {} wire
  let .ok observed := fromArrow desc events | throw (IO.userError "SQLite TEXT rejected PyArrow events")
  check "SQLite rows from independent Arrow IPC events" (observed = expected)
  let .ok opened := events | throw (IO.userError "missing PyArrow event stream")
  check "PyArrow batch partition" (opened.2.batches.map (·.rowCount) = [2, 0, 5])
  inspectTable desc observed

private def checkCsv (input output : System.FilePath) : IO Unit := do
  let desc := descriptor true
  let some dialect := ({ Dialect.tsv with recordEnding := .lf }).withQuote 0x27
    | throw (IO.userError "invalid oracle dialect")
  let wire := (← IO.FS.readBinFile input).data.toList
  let expected := (fixture.take 2 ++ fixture.drop 3).map List.reverse
  let limits : Csv.Limits := ⟨wire.length, expected.length⟩
  let .ok observed := Csv.decode limits desc wire dialect | throw (IO.userError "Lean rejected CPython wire")
  check "SQLite rows from independent TSV" (observed.rows = expected)
  check "typed TSV rows" (fromTable desc observed.table = .ok expected)
  let .ok encoded := Csv.encode limits desc expected dialect | throw (IO.userError "Lean rejected TSV source")
  IO.FS.writeBinFile output encoded.toByteArray

public def main : List String → IO Unit
  | [] => nativeChecks
  | ["int-first", input] => checkArrow false input
  | ["text-first", input] => checkArrow true input
  | ["tsv", input, output] => checkCsv input output
  | _ => throw (IO.userError "expected no arguments, an Arrow order and path, or tsv and input/output paths")
