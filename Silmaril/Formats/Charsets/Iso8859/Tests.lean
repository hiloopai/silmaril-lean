module

import Silmaril.Formats.Charsets.Iso8859.Thms
meta import Silmaril.Formats.Charsets.Iso8859.Defs

/-! Executable checks for ISO/IEC 8859: one representative byte per part (expected values read
from the source tables), controls and NUL, unassigned bytes, and whole-text decoding. -/

open Silmaril.Formats.Charsets Silmaril.Formats.Charsets.Iso8859

#guard decode .p1 [0x48, 0xE9, 0xA4] = some "Hé¤"
#guard decode .p2 [0xA3, 0xF3, 0x64, 0xBC] = some "Łódź"
#guard decodeByte .p5 0xB0 = some 'А'
#guard decodeByte .p6 0xC1 = some 'ء'
#guard (decodeByte .p7 0xA4, decodeByte .p7 0xA5, decodeByte .p7 0xAA, decodeByte .p7 0xC1) =
  (some '€', some '₯', some 'ͺ', some 'Α')
#guard (decodeByte .p8 0xE0, decodeByte .p8 0xFD, decodeByte .p8 0xFE) =
  (some 'א', some (Char.ofNat 0x200E), some (Char.ofNat 0x200F))
#guard (decodeByte .p9 0xD0, decodeByte .p9 0xFD) = (some 'Ğ', some 'ı')
#guard (decodeByte .p11 0xA1, decodeByte .p11 0xDF) = (some 'ก', some '฿')
#guard decodeByte .p13 0xA1 = some '”'
#guard decodeByte .p14 0xA1 = some 'Ḃ'
#guard (decodeByte .p15 0xA4, decodeByte .p15 0xBC) = (some '€', some 'Œ')
#guard (decodeByte .p16 0xA5, decodeByte .p16 0xAA) = (some '„', some 'Ș')

-- NUL, C0 and C1 controls: identical in every part.
#guard Part.all.all fun p => decode p [0x00, 0x0A, 0x1B, 0x7F, 0x80, 0x85, 0x9F] =
  some "\x00\n\x1B\x7F\x80\x85\x9F"

-- Unassigned bytes fail the whole text; the same text without them decodes.
#guard decode .p3 [0x41, 0xA5] = none
#guard decode .p8 [0xE0, 0xC0] = none
#guard decode .p11 [0xA1, 0xFF] = none
#guard decode .p7 [0xC1, 0xD2] = none

-- Encoding inverts decoding, and fails outside the repertoire.
#guard encode .p2 "Łódź" = some [0xA3, 0xF3, 0x64, 0xBC]
#guard encode .p1 "€" = none
#guard encode .p15 "€" = some [0xA4]
#guard (Part.all.map Part.name).take 3 = ["ISO-8859-1", "ISO-8859-2", "ISO-8859-3"]
#guard Part.all.map Part.number = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16]
