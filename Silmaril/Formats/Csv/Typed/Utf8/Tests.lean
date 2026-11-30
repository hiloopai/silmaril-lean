module

import Silmaril.Formats.Csv.Typed.Utf8.Thms
import Silmaril.Formats.Csv.Typed.Codecs.Thms
meta import Silmaril.Formats.Csv.Typed.Utf8.Defs
meta import Silmaril.Formats.Csv.Typed.Codecs.Defs

/-! Regressions for typed UTF-8 wire admission and nullable tagging. -/

open Silmaril.Formats.Csv (Bytes Field)
open Silmaril.Formats.Csv.Typed (CellCodec Schema Table)
open Silmaril.Formats.Csv.Typed.Utf8 (encode decode string)

private def bytes (text : String) : Field := text.toUTF8.data.toList

private inductive Kind where
  | text
  | int32

private def Value : Kind → Type
  | .text => String
  | .int32 => Int32

private def schema : Schema Kind :=
  ⟨2, Fin.cases (bytes "名前", .text) (fun _ => (bytes "i32", .int32))⟩

private def codecs : (k : Kind) → CellCodec (Value k)
  | .text => string
  | .int32 => Silmaril.Formats.Csv.Typed.Codecs.int32

private def row (label : Option String) (number : Option Int32) :
    Silmaril.Relational.Scan.Row schema Value := Fin.cases label (fun _ => number)

private def observe (table : Table schema Value) : List (Option String × Option Int32) :=
  table.map fun item => (item (0 : Fin 2), item (1 : Fin 2))

private def data : Table schema Value :=
  [row none (some Int32.minValue), row (some "") none,
    row (some "N") (some 0), row (some "é,界\"🙂\r\n") (some Int32.maxValue)]

private def wire : Bytes := bytes <|
  "\"名前\",\"i32\"\r\n\"N\",\"T-2147483648\"\r\n\"T\",\"N\"\r\n\"TN\",\"T0\"\r\n" ++
    "\"Té,界\"\"🙂\r\n\",\"T2147483647\"\r\n"

#guard encode schema codecs data = .ok wire
#guard (decode schema codecs wire).map observe = .ok (observe data)
#guard (decode schema codecs (bytes "名前,i32\r\nT漢,T-1")).map observe = .ok [(some "漢", some (-1))]
#guard (decode schema codecs (bytes "名前,i32")).map observe = .ok []
#guard (decode schema codecs []).map observe = .error .missingHeader
#guard (decode schema codecs (bytes "i32,名前\r\nN,N")).map observe = .error .headerMismatch
#guard (decode schema codecs (bytes "名前,i32\r\nN")).map observe = .error (.width 2 1)
#guard (decode schema codecs (bytes "名前,i32\r\nN,N,N")).map observe = .error (.width 2 3)
#guard (decode schema codecs (bytes "名前,i32\r\n,N")).map observe = .error (.invalidTag 0)
#guard (decode schema codecs (bytes "名前,i32\r\nN,")).map observe = .error (.invalidTag 1)
#guard (decode schema codecs (bytes "名前,i32\r\nNé,N")).map observe = .error (.invalidTag 0)
#guard (decode schema codecs (bytes "名前,i32\r\nTé,T")).map observe = .error (.parseCell 1)
#guard (decode schema codecs (bytes "名前,i32\r\nN,T2147483648")).map observe = .error (.parseCell 1)
#guard (decode schema codecs (bytes "名前,i32\r\nN,T-2147483649")).map observe = .error (.parseCell 1)
#guard (decode schema codecs (bytes "名前,i32\r\nN,T+1")).map observe = .error (.parseCell 1)
#guard (decode schema codecs (bytes "名前,i32\r\nN,T01")).map observe = .error (.parseCell 1)
#guard (decode schema codecs (bytes "名前,i32\nN,N")).map observe = .error .malformedWire
#guard (decode schema codecs (bytes "名前,i32\r\nT" ++ [0xC0, 0xAF] ++ bytes ",N")).map observe =
  .error .malformedWire
#guard (decode schema codecs (bytes "名前,i32\r\n\"Té\t\",N")).map observe = .error .malformedWire

-- Valid UTF-8 text can still be outside the wire alphabet.
#guard string.print "é\t" = some (bytes "é\t")
#guard string.parse (bytes "é\t") = some "é\t"
#guard string.parse [0xED, 0xA0, 0x80] = none
#guard encode schema codecs [row (some "é\t") none] = .error .unrepresentableWire
#guard encode schema codecs [row (some (String.singleton (Char.ofNat 0))) none] =
  .error .unrepresentableWire
#guard Silmaril.Formats.Csv.Typed.encode schema codecs data = .error .unrepresentableWire

private def zero : Schema Kind := ⟨0, fun i => i.elim0⟩
private def zeroRows : Table zero Value := [fun i => i.elim0, fun i => i.elim0]

#guard encode zero codecs zeroRows = .ok (bytes "\"\"\r\n\"\"\r\n\"\"\r\n")
#guard (decode zero codecs (bytes "\"\"\r\n\"\"\r\n\"\"\r\n")).map List.length = .ok 2
#guard (decode zero codecs (bytes "\"\"\r\nN")).map List.length = .error .zeroColumnMarker
#guard encode zero codecs zeroRows = Silmaril.Formats.Csv.Typed.encode zero codecs zeroRows

-- The dialect feeds the same ordered nullable Scan table.
private def tabData : Table schema Value := data ++ [row (some "é\t界") none]
private def tabWire : Bytes := bytes <|
  "\"名前\"\t\"i32\"\r\n\"N\"\t\"T-2147483648\"\r\n\"T\"\t\"N\"\r\n\"TN\"\t\"T0\"\r\n" ++
    "\"Té,界\"\"🙂\r\n\"\t\"T2147483647\"\r\n\"Té\t界\"\t\"N\"\r\n"

#guard encode schema codecs tabData .tsv = .ok tabWire
#guard (decode schema codecs tabWire .tsv).map observe = .ok (observe tabData)
#guard (decode schema codecs (bytes "名前\ti32\r\nN\t") .tsv).map observe = .error (.invalidTag 1)
#guard (decode schema codecs (bytes "名前\ti32\r\nN") .tsv).map observe = .error (.width 2 1)
#guard (decode schema codecs (bytes "名前\ti32\r\nN\tT01") .tsv).map observe = .error (.parseCell 1)
#guard (decode schema codecs (bytes "名前\ti32\r\nN\t\"T1") .tsv).map observe = .error .malformedWire
#guard (decode schema codecs (bytes "i32\t名前") .tsv).map observe = .error .headerMismatch
#guard (decode zero codecs (bytes "\"\"\r\n\"\"\r\n") .tsv).map List.length = .ok 1

private def lfTsv : Silmaril.Formats.Csv.Utf8.Dialect :=
  { Silmaril.Formats.Csv.Utf8.Dialect.tsv with recordEnding := .lf }
private def lfWire : Bytes := bytes <|
  "\"名前\"\t\"i32\"\n\"N\"\t\"T-2147483648\"\n\"T\"\t\"N\"\n\"TN\"\t\"T0\"\n" ++
    "\"Té,界\"\"🙂\r\n\"\t\"T2147483647\"\n\"Té\t界\"\t\"N\"\n"

#guard encode schema codecs tabData lfTsv = .ok lfWire
#guard (decode schema codecs lfWire lfTsv).map observe = .ok (observe tabData)
#guard (decode schema codecs lfWire .tsv).map observe = .error .malformedWire
#guard (decode schema codecs tabWire lfTsv).map observe = .error .malformedWire
#guard (decode schema codecs (bytes "名前\ti32\nN\tT+1") lfTsv).map observe = .error (.parseCell 1)
#guard (decode schema codecs (bytes "名前\ti32\nN\tT+1\nN\tN\r\n") lfTsv).map observe =
  .error .malformedWire
#guard (decode schema codecs (bytes "i32\t名前\nN\tN\r\n") lfTsv).map observe =
  .error .malformedWire
#guard (decode schema codecs (bytes "i32\t名前\nN\tN") lfTsv).map observe = .error .headerMismatch

private def apostropheTsv : Silmaril.Formats.Csv.Utf8.Dialect :=
  { lfTsv with quotePolicy := ⟨0x27, by decide⟩ }

private def apostropheData : Table schema Value :=
  [row (some "a'b\t\"é\r\n") none, row (some "") (some 0), row none (some (-1))]

private def apostropheWire : Bytes :=
  bytes "'名前'\t'i32'\n'Ta''b\t\"é\r\n'\t'N'\n'T'\t'T0'\n'N'\t'T-1'\n"

#guard encode schema codecs apostropheData apostropheTsv = .ok apostropheWire
#guard (decode schema codecs apostropheWire apostropheTsv).map observe = .ok (observe apostropheData)
#guard (decode schema codecs apostropheWire lfTsv).map observe = .error .malformedWire
#guard (decode schema codecs (bytes "名前\ti32\nTbad'quote\tN") apostropheTsv).map observe =
  .error .malformedWire
#guard (decode schema codecs (bytes "名前\ti32\n'N'\t'T01'") apostropheTsv).map observe =
  .error (.parseCell 1)

example {table : Table schema Value} {output : Bytes} (h : encode schema codecs table = .ok output) :
    decode schema codecs output = .ok table :=
  Silmaril.Formats.Csv.Typed.Utf8.decode_encode
    (fun k => match k with
      | .text => Silmaril.Formats.Csv.Typed.Utf8.string_parsePrint
      | .int32 => Silmaril.Formats.Csv.Typed.Codecs.int32_parsePrint) h

example {table : Table schema Value} {input : Bytes} (h : decode schema codecs input = .ok table) :
    ∃ output, encode schema codecs table = .ok output ∧
      Silmaril.Formats.Csv.Utf8.decode output = Silmaril.Formats.Csv.Utf8.decode input :=
  Silmaril.Formats.Csv.Typed.Utf8.encode_of_decode
    (fun k => match k with
      | .text => Silmaril.Formats.Csv.Typed.Utf8.string_printParse
      | .int32 => Silmaril.Formats.Csv.Typed.Codecs.int32_printParse) h
