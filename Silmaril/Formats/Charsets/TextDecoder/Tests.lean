module

import Silmaril.Formats.Charsets.TextDecoder.Thms
meta import Silmaril.Formats.Charsets.TextDecoder.Thms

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

/-! The category maps, run: renamings into code points (the exact guard `0x110000` marks a
rejection), and the EBCDIC byte permutation into Latin-1 and between core pages. -/

#guard id (α := Nat) (UtfEbcdic.toNatChar.ren (id (α := List UInt8) [0x8B, 0x4A])) = 0xE9
#guard id (α := Nat) (UtfEbcdic.toNatChar.ren (id (α := List UInt8) [0x8B])) = 0x110000
#guard id (α := Nat)
  ((ShiftJis.toNatChar .windows31j).ren (id (α := List UInt8) [0x87, 0x40])) = 0x2460
#guard id (α := Nat)
  ((ShiftJis.toNatChar .jisX0208).ren (id (α := List UInt8) [0x87, 0x40])) = 0x110000
#guard id (α := Nat) ((ShiftJis.toNatChar .jisX0208).ren (id (α := List UInt8) [0x5C])) = 0xA5
#guard id (α := Nat) ((ShiftJis.toNatChar .whatwg).ren (id (α := List UInt8) [0x5C])) = 0x5C
#guard id (α := UInt8)
  ((Ebcdic.latin1CharIso .ibm037 (by decide)).hom.ren (id (α := UInt8) 0xC1)) = 0x41
#guard id (α := UInt8)
  ((Ebcdic.latin1CharIso .ibm037 (by decide)).inv.ren (id (α := UInt8) 0x41)) = 0xC1
#guard id (α := UInt8)
  ((Ebcdic.coreIso .ibm037 .ibm1047 (by decide) (by decide)).hom.ren (id (α := UInt8) 0xBA)) =
    0xAD
#guard id (α := UInt8) ((Ebcdic.toLatin1Lax .ibm500 (by decide)).ren (id (α := UInt8) 0x4A)) = 0x5B
#guard (Iso8859.table .p1).toByteTextOrder.run [0xE9] = some "é"
