module

import Silmaril.Formats.Charsets.TextDecoder.Thms
meta import Silmaril.Formats.Charsets.TextDecoder.Defs

/-! Executable checks of the bridge: the catalog by name, through `ByteTextDecoder`. -/

open Silmaril.Formats.Charsets Silmaril.Formats.TextDecoder

#guard byteTextDecoders.length = 15 + 2 + 21 + 1 + 3

private meta def run (name : String) (bs : List UInt8) : Option (Option String) :=
  (byteTextDecoders.lookup name).map (· bs)

#guard run "ISO-8859-7" [0xC1, 0xA4] = some (some "Α€")
#guard run "IBM1047" [0xAD, 0xBD] = some (some "[]")
#guard run "UTF-EBCDIC" [0x8B, 0x4A] = some (some "é")
#guard run "Windows-31J" [0x87, 0x40] = some (some "①")
#guard run "Shift_JIS (JIS X 0208:1997 Annex 1)" [0x87, 0x40] = some none
#guard run "ISO-8859-12" [0x41] = none
#guard onBytes (Iso8859.table .p1).toByteTextDecoder (Silmaril.Formats.Bytes.ofList [0xE9]) =
  latin1Dec [0xE9]
