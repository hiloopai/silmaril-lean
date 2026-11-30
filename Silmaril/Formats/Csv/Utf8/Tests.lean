module

import Silmaril.Formats.Csv.Utf8.Thms
meta import Silmaril.Formats.Csv.Utf8.Defs

/-! Executable controls for byte preservation, delimiter handling, and validation. -/

open Silmaril.Formats.Csv (Bytes)
open Silmaril.Formats.Csv.Utf8

private meta def bytes (s : String) : Bytes := s.toUTF8.data.toList

#guard decode (bytes "café,東京,🙂") = some [[bytes "café", bytes "東京", bytes "🙂"]]
#guard decode (bytes "\"а,б\",\"🙂\"\"é\",\"界\r\n字\",\"é\rà\",\"β\nγ\"\r\n") =
  some [[bytes "а,б", bytes "🙂\"é", bytes "界\r\n字", bytes "é\rà", bytes "β\nγ"]]
#guard decode (bytes "é,\r\n界\r\n") = some [[bytes "é", []], [bytes "界"]]
#guard encode [[bytes "café", bytes "東\"京", bytes "β\nγ"]] =
  some (bytes "\"café\",\"東\"\"京\",\"β\nγ\"\r\n")
#guard decode [0xEF, 0xBB, 0xBF, 0x61] = some [[[0xEF, 0xBB, 0xBF, 0x61]]]
#guard decode [0x65, 0xCC, 0x81] = some [[[0x65, 0xCC, 0x81]]]

#guard decode [] = some []
#guard decode (bytes "\"\"") = some [[[]]]
#guard decode (bytes "\r\n") = some [[[]]]
#guard encode [] = some []
#guard encode [[[]]] = some (bytes "\"\"\r\n")
#guard encode [[]] = none
#guard decode (bytes "é\nà") = none
#guard decode (bytes "é\r") = none
#guard decode (bytes "\"é\"x") = none
#guard decode (bytes "\"é\t\"") = none
#guard encode [[bytes "é\t"]] = none

-- UTF-8 must be well formed within a single unescaped field.
#guard decode [0x80] = none
#guard decode [0xC0, 0xAF] = none
#guard decode [0xED, 0xA0, 0x80] = none
#guard decode [0xF4, 0x90, 0x80, 0x80] = none
#guard decode [0xC3, 0x2C, 0xA9] = none
#guard decode [0x22, 0xE2, 0x82, 0x22] = none
#guard decode [0x22, 0xC3, 0x22, 0x22, 0xA9, 0x22] = none
#guard encode [[[0xC3], [0xA9]]] = none
#guard encode [[[0xED, 0xA0, 0x80]]] = none

#guard decode (bytes "\"a,b\",c\r\n") = Silmaril.Formats.Csv.decode (bytes "\"a,b\",c\r\n")
#guard decode (bytes "a\nb") = Silmaril.Formats.Csv.decode (bytes "a\nb")
#guard encode [[bytes "a,b", []]] = Silmaril.Formats.Csv.encode [[bytes "a,b", []]]
#guard Silmaril.Formats.Csv.decode (bytes "café") = none

-- Tab is structural in TSV and is data inside quotes. Comma is ordinary data.
#guard decode (bytes "α,β\t\"a\tb\"\t\"x\"\"y\r\nz\"\t\r\n\t") .tsv =
  some [[bytes "α,β", bytes "a\tb", bytes "x\"y\r\nz", []], [[], []]]
#guard encode [[bytes "α,β", bytes "a\tb", bytes "x\"y\r\nz", []]] .tsv =
  some (bytes "\"α,β\"\t\"a\tb\"\t\"x\"\"y\r\nz\"\t\"\"\r\n")
#guard decode [] .tsv = some []
#guard decode (bytes "\r\n") .tsv = some [[[]]]
#guard decode (bytes "a\tb\n") .tsv = none
#guard decode (bytes "a\rb") .tsv = none
#guard decode (bytes "\"a\"x\tb") .tsv = none
#guard decode (bytes "\"a\tb") .tsv = none
#guard decode (bytes "a\"b\t") .tsv = none
#guard decode [0xC3, 0x09, 0xA9] .tsv = none
#guard encode [[]] .tsv = none
#guard encode [[[0x00]]] .tsv = none

-- Runtime selection rejects collisions and invalid byte classes.
#guard ([0x22, 0x0D, 0x0A, 0x00, 0x1F, 0x7F, 0x80] : List UInt8).all
  (fun separator => (Dialect.ofSeparator separator).isNone)
#guard (Dialect.ofSeparator 0x3B).bind (decode (bytes "a,b;\"c;d\";") ·) =
  some [[bytes "a,b", bytes "c;d", []]]
#guard (Dialect.ofSeparator 0x20).bind (decode (bytes "a  b") ·) =
  some [[bytes "a", [], bytes "b"]]
#guard decode (bytes "a\\b\tc") .tsv = some [[bytes "a\\b", bytes "c"]]

private meta def lfCsv : Dialect := { Dialect.csv with recordEnding := .lf }
private meta def lfTsv : Dialect := { Dialect.tsv with recordEnding := .lf }

-- LF is exact outside quotes. CR, LF and CRLF survive inside them.
#guard decode (bytes "a\nb") lfCsv = some [[bytes "a"], [bytes "b"]]
#guard decode (bytes "a\nb\n") lfCsv = decode (bytes "a\nb") lfCsv
#guard decode [] lfCsv = some []
#guard decode (bytes "\n") lfCsv = some [[[]]]
#guard decode (bytes "a,\n\n") lfCsv = some [[bytes "a", []], [[]]]
#guard decode (bytes "\"é\r\nβ\"\"\"\t\"a\rb\nc\"\t\n") lfTsv =
  some [[bytes "é\r\nβ\"", bytes "a\rb\nc", []]]
#guard encode [[bytes "é\r\nβ\"", bytes "a\rb\nc", []]] lfTsv =
  some (bytes "\"é\r\nβ\"\"\"\t\"a\rb\nc\"\t\"\"\n")
#guard decode (bytes "a\r\nb") lfCsv = none
#guard decode (bytes "a\nb\r\n") lfCsv = none
#guard decode (bytes "a\r\nb\n") lfCsv = none
#guard decode (bytes "\"a\"\r\n") lfCsv = none
#guard decode (bytes "a\r") lfCsv = none
#guard decode (bytes "\"a\nb") lfCsv = none
#guard decode (bytes "\"a\"x\n") lfCsv = none
#guard decode [0xC3, 0x0A, 0xA9] lfCsv = none

-- The CRLF presets still require CRLF and still preserve quoted LF.
#guard decode (bytes "a\r\nb\n") = none
#guard decode (bytes "\"a\nb\"\r\n") = some [[bytes "a\nb"]]
#guard decode (bytes "a\r\nb\r\n") = some [[bytes "a"], [bytes "b"]]
#guard encode [[bytes "a"], [bytes "b"]] = some (bytes "\"a\"\r\n\"b\"\r\n")

private meta def apostropheCsv : Dialect :=
  { Dialect.csv with quotePolicy := ⟨0x27, by decide⟩ }

#guard (Dialect.csv.withQuote 0x27).map (·.quotePolicy.byte) = some 0x27
#guard ([0x00, 0x09, 0x0A, 0x0D, 0x1F, 0x2C, 0x7F, 0x80] : List UInt8).all
  (fun quoteByte => (Dialect.csv.withQuote quoteByte).isNone)
#guard ((Dialect.ofSeparator 0x27).bind (·.withQuote 0x27)).isNone

-- Double the selected byte and preserve the ordinary double quote.
#guard decode (bytes "a\"b,'c,d','it''s','a\rb\nc\r\nd',\r\n") apostropheCsv =
  some [[bytes "a\"b", bytes "c,d", bytes "it's", bytes "a\rb\nc\r\nd", []]]
#guard encode [[bytes "a\"b", bytes "c,d", bytes "it's", bytes "a\rb\nc\r\nd", []]] apostropheCsv =
  some (bytes "'a\"b','c,d','it''s','a\rb\nc\r\nd',''\r\n")
#guard decode (bytes "''''") apostropheCsv = some [[bytes "'"]]
#guard decode (bytes "a'b,c") apostropheCsv = none
#guard decode (bytes "'a' x") apostropheCsv = none
#guard decode (bytes "'''") apostropheCsv = none
#guard decode (bytes "'a\\'b'") apostropheCsv = none
#guard decode (bytes "'a'\n") apostropheCsv = none
#guard decode [0x27, 0xC3, 0x27] apostropheCsv = none

#guard (lfTsv.withQuote 0x7C).bind (decode (bytes "|a||b\tc\r\nd|\t\n") ·) =
  some [[bytes "a|b\tc\r\nd", []]]
#guard (lfTsv.withQuote 0x7C).bind (decode (bytes "|a|\t\r\n") ·) = none
