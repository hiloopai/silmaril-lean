module

import Silmaril.Formats.Sqlite.ResultInterop.Csv.Defs
import Batteries.Data.Except

open Silmaril.Formats.Sqlite.ResultInterop
open Silmaril.Formats.Relational.NamedTable.MixedIpc (Descriptor)
open Silmaril.Formats.Relational.NamedTable.MixedIpc.Export (rowPair)
open Silmaril.Formats.Csv (Bytes)
open Silmaril.Formats.Csv.Utf8 (Dialect)
open Silmaril.SQLite.Relational (SqlValue)

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private def standard : Descriptor := ⟨false, ("i", true), ("b", true)⟩
private def required : Descriptor := ⟨false, ("i", false), ("b", false)⟩
private def nondefault : Descriptor := ⟨true, ("序,号", true), ("包'\t\n", true)⟩

private def fixture : List (List SqlValue) :=
  let blob := SqlValue.blob ⟨#[0, 255, 128, 9, 10, 39]⟩
  [[.integer (-2147483648), .null], [.integer 0, .blob ByteArray.empty],
   [.integer 2147483647, blob], [.integer (-1), .blob ⟨#[78]⟩], [.null, .null],
   [.integer 2147483647, blob]]

private def check (name : String) (passed : Prop) [Decidable passed] : IO Unit :=
  unless passed do throw (IO.userError s!"SQLite result CSV: {name}")

private def rejects (name : String) (wire : Bytes) (error : Csv.Error) : IO Unit :=
  check name ((Csv.decode {} standard wire).map Csv.Readback.rows = .error error)

private def nativeChecks : IO Unit := do
  let source : List (List SqlValue) := [[.integer 7, .blob ByteArray.empty], [.null, .null], [.integer 7, .blob ByteArray.empty]]
  let header := "\"i\",\"b\"\r\n"
  let expected := bytes (header ++ "\"T7\",\"T\"\r\n\"N\",\"N\"\r\n\"T7\",\"T\"\r\n")
  let exact : Csv.Limits := ⟨expected.length, source.length⟩
  check "default dialect and inclusive output caps" (Csv.encode exact standard source = .ok expected)
  check "default dialect and inclusive input caps"
    ((Csv.decode exact standard expected).map Csv.Readback.rows = .ok source)
  check "standard TSV"
    (Csv.encode {} standard source .tsv = .ok (bytes "\"i\"\t\"b\"\r\n\"T7\"\t\"T\"\r\n\"N\"\t\"N\"\r\n\"T7\"\t\"T\"\r\n"))
  check "header only at zero rows"
    (Csv.encode { maxRows := 0 } standard [] = .ok (bytes header) ∧
      (Csv.decode { maxRows := 0 } standard (bytes header)).map Csv.Readback.rows = .ok [])
  let shortBytes : Csv.Limits := { exact with maxBytes := exact.maxBytes - 1 }
  let byteError := Csv.Error.byteLimit shortBytes.maxBytes expected.length
  check "output byte cap" (Csv.encode shortBytes standard source = .error byteError)
  check "input byte cap" ((Csv.decode shortBytes standard expected).map Csv.Readback.rows = .error byteError)
  check "output row cap" (Csv.encode { maxRows := 2 } standard source = .error (.rowLimit 2))
  check "input row cap" ((Csv.decode { maxRows := 2 } standard expected).map Csv.Readback.rows = .error (.rowLimit 2))
  check "row cap before another record"
    ((Csv.decode { maxRows := 0 } standard (bytes (header ++ "\""))).map Csv.Readback.rows = .error (.rowLimit 0))
  check "integer narrowing"
    (Csv.encode {} standard [[.integer 7, .null], [.integer 2147483648, .null]] ==
      .error (.result (.row 1 (.integerOutOfRange 2147483648))))
  check "actual storage class"
    (Csv.encode {} standard [[.integer 7, .text (.utf8 "00")]] ==
      .error (.result (.row 0 (.storageClass .blob .text))))
  check "input nullability"
    ((Csv.decode {} required (bytes (header ++ "\"T7\",\"N\"\r\n"))).map Csv.Readback.rows ==
      .error (.result (.row 0 (.requiredNull .binaryView))))
  check "output nullability"
    (Csv.encode {} required [[.null, .blob ByteArray.empty]] = .error (.result (.row 0 (.requiredNull .int32))))
  rejects "missing header" [] (.csv .missingHeader)
  rejects "field order" (bytes "b,i\r\n") (.csv .headerMismatch)
  rejects "row width" (bytes (header ++ "T7\r\n")) (.csv (.width 2 1))
  rejects "missing tag" (bytes (header ++ "T7,\r\n")) (.csv (.invalidTag 1))
  rejects "noncanonical decimal" (bytes (header ++ "T07,N\r\n")) (.csv (.parseCell 0))
  rejects "decimal outside Int32" (bytes (header ++ "T-2147483649,N\r\n")) (.csv (.parseCell 0))
  rejects "lowercase hex" (bytes (header ++ "N,Tff\r\n")) (.csv (.parseCell 1))
  rejects "odd hex length" (bytes (header ++ "N,TF\r\n")) (.csv (.parseCell 1))
  rejects "invalid UTF-8" (bytes (header ++ "T1,T") ++ [0xC0, 0xAF]) (.csv .malformedWire)
  rejects "unterminated quote" (bytes (header ++ "\"T7,N")) (.csv .malformedWire)
  rejects "LF under default CRLF" (bytes "i,b\n") (.csv .malformedWire)
  IO.println "SQLite result CSV native regressions passed"

private def exchange (input output : System.FilePath) : IO Unit := do
  let some dialect := ({ Dialect.tsv with recordEnding := .lf }).withQuote 0x27
    | throw (IO.userError "invalid oracle dialect")
  let wire := (← IO.FS.readBinFile input).data.toList
  let limits : Csv.Limits := ⟨wire.length, fixture.length⟩
  let expected := fixture.map List.reverse
  let .ok readback := Csv.decode limits nondefault wire dialect
    | throw (IO.userError "Lean rejected CPython wire")
  let observe := fun table => table.map (fun row => rowPair nondefault row)
  let .ok table := toTable nondefault expected | throw (IO.userError "invalid SQLite oracle fixture")
  check "CPython to typed and SQLite observations" (readback.rows = expected ∧ observe readback.table = observe table)
  let .ok exported := Csv.encode limits nondefault expected dialect
    | throw (IO.userError "Lean rejected SQLite oracle result")
  IO.FS.writeBinFile output exported.toByteArray

public def main : List String → IO Unit
  | [] => nativeChecks
  | [input, output] => exchange input output
  | _ => throw (IO.userError "expected zero arguments or an input and output path")
