module

import Silmaril.Formats.Charsets.ShiftJis.Thms
import Silmaril.Formats.Css.Decode.Labels.Defs
meta import Silmaril.Formats.Charsets.ShiftJis.Defs
meta import Silmaril.Formats.Css.Decode.Labels.Defs

/-! Executable checks for the Shift_JIS profiles: whole-table cross-checks against
`scripts/charsets/generate.py`, the variant differences, and strict failure on undefined,
invalid and truncated input. -/

open Silmaril.Formats.Charsets Silmaril.Formats.Charsets.ShiftJis

/-! ## Whole tables

`(number of codewords, digest)` of every one- and two-byte codeword each profile decodes. The
generator computes the same pairs from the source files: 7070 = 128 + 63 + 6879 (JIS X 0208),
7915 = 128 + 63 + 7724 (CP932.TXT), 9796 = 129 + 63 + 7724 + 1880 (WHATWG, with `80` and the
user-defined area). -/

private meta def summary (p : Profile) : Nat × Nat :=
  let ps := (decoder p).mappingPairs candidates
  (ps.length, digest ps)

#guard summary .jisX0208 = (7070, 1448810608293938255)
#guard summary .windows31j = (7915, 2216432879944218820)
#guard summary .whatwg = (9796, 2213926053491760713)

/-! ## Text -/

#guard decode .jisX0208 [0x93, 0xFA, 0x96, 0x7B, 0x8C, 0xEA] = some "日本語"
#guard decode .windows31j [0x93, 0xFA, 0x96, 0x7B, 0x8C, 0xEA] = some "日本語"
#guard decode .whatwg [0x93, 0xFA, 0x96, 0x7B, 0x8C, 0xEA, 0x41, 0xB1] = some "日本語Aｱ"
#guard decode .whatwg [] = some ""
#guard decode .jisX0208 [0x00, 0x09, 0x0A, 0x7F] = some "\x00\t\n\x7F"
#guard decode .whatwg [0x00] = some "\x00"

/-! ## Variant differences -/

private meta def all3 (w : List UInt8) : List (Option Char) :=
  [codeword .jisX0208 w, codeword .windows31j w, codeword .whatwg w]

#guard all3 [0x5C] = [some '¥', some '\\', some '\\']
#guard all3 [0x7E] = [some '‾', some '~', some '~']
#guard all3 [0x80] = [none, none, some '\x80']
#guard all3 [0xA0] = [none, none, none]
#guard all3 [0xFD] = [none, none, none]
#guard all3 [0x81, 0x5F] = [some '\\', some '＼', some '＼']
-- WAVE DASH against FULLWIDTH TILDE, DOUBLE VERTICAL LINE against PARALLEL TO, …
#guard all3 [0x81, 0x60] = [some '〜', some '～', some '～']
#guard all3 [0x81, 0x61] = [some '‖', some '∥', some '∥']
#guard all3 [0x81, 0x7C] = [some '−', some '－', some '－']
#guard all3 [0x81, 0x91] = [some '¢', some '￠', some '￠']
#guard all3 [0x81, 0xCA] = [some '¬', some '￢', some '￢']
-- NEC row 13, NEC-selected IBM extensions, IBM extensions: not in JIS X 0208.
#guard all3 [0x87, 0x40] = [none, some '①', some '①']
#guard all3 [0x87, 0x54] = [none, some 'Ⅰ', some 'Ⅰ']
#guard all3 [0xED, 0x40] = [none, some '纊', some '纊']
#guard all3 [0xFA, 0x40] = [none, some 'ⅰ', some 'ⅰ']
-- The user-defined area: Private Use characters in the WHATWG decoder only.
#guard all3 [0xF0, 0x40] = [none, none, some (Char.ofNat 0xE000)]
#guard all3 [0xF9, 0xFC] = [none, none, some (Char.ofNat 0xE757)]
-- The last JIS X 0208 kanji, and the cell after it.
#guard all3 [0xEA, 0xA4] = [some '熙', some '熙', some '熙']
#guard all3 [0xEA, 0xA5] = [none, none, none]

/-! ## Strictness -/

-- An unassigned cell (row 9 is empty in JIS X 0208 and in CP932).
#guard all3 [0x85, 0x40] = [none, none, none]
-- Truncated: a lead byte at the end.
#guard [decode .jisX0208 [0x82], decode .windows31j [0x41, 0x82], decode .whatwg [0x82]] =
  [none, none, none]
-- Trail bytes out of range: `7F`, below `40`, above `FC`.
#guard all3 [0x82, 0x7F] = [none, none, none]
#guard all3 [0x82, 0x20] = [none, none, none]
#guard all3 [0x82, 0xFD] = [none, none, none]
-- A codeword is exactly one character: a lead with two trail bytes is not.
#guard all3 [0x82, 0xA0, 0x40] = [none, none, none]
-- One bad byte fails the whole text.
#guard decode .whatwg [0x82, 0xA0, 0xA0, 0x82, 0xA0] = none

/-! ## WHATWG labels: which names select which decoder

`Silmaril.Formats.Css.Decode.encodingLabels` is the Encoding Standard's label table (same pinned
commit). Every Shift_JIS label, including `windows-31j` and `ms_kanji`, selects the WHATWG
decoder. -/

#guard ["shift_jis", "sjis", "windows-31j", "ms_kanji", "x-sjis", "csshiftjis"].map
  (Silmaril.Formats.Css.Decode.encodingLabels.lookup ·) =
  List.replicate 6 (some "Shift_JIS")
