module

import Silmaril.Formats.Charsets.Ebcdic.Thms
meta import Silmaril.Formats.Charsets.Ebcdic.Defs

/-! Executable checks for the IBM EBCDIC code pages: text, the variant positions of the 13
variant characters (expected bytes read from the ICU tables), euro updates and byte renaming. -/

open Silmaril.Formats.Charsets Silmaril.Formats.Charsets.Ebcdic

#guard decode .ibm037 [0xC8, 0x85, 0x93, 0x93, 0x96, 0x40, 0xF1, 0xF2] = some "Hello 12"
#guard CodePage.all.all fun cp => decode cp [0xC8, 0x85, 0x93, 0x93, 0x96] = some "Hello"
#guard decode .ibm037 [0x00, 0x15, 0x25, 0x05] = some "\x00\x85\n\t"

-- `[`, `]`, `!`, `|`, `¬`, `Ä`, `@` move between pages.
private meta def bytesOf (cp : CodePage) : Option (List UInt8) := encode cp "[]!|¬Ä@"

#guard bytesOf .ibm037 = some [0xBA, 0xBB, 0x5A, 0x4F, 0x5F, 0x63, 0x7C]
#guard bytesOf .ibm273 = some [0x63, 0xFC, 0x4F, 0xBB, 0xBA, 0x4A, 0xB5]
#guard bytesOf .ibm500 = some [0x4A, 0x5A, 0x4F, 0xBB, 0xBA, 0x63, 0x7C]
#guard bytesOf .ibm1047 = some [0xAD, 0xBD, 0x5A, 0x4F, 0xB0, 0x63, 0x7C]
#guard bytesOf .ibm1141 = bytesOf .ibm273

-- The same bytes, different text.
#guard [CodePage.ibm037, .ibm273, .ibm500, .ibm1047].map (decode · [0x4A, 0x5A, 0xBA, 0xBB]) =
  [some "¢![]", some "ÄÜ¬|", some "[]¬|", some "¢!Ý¨"]

-- Euro updates.
#guard (decode .ibm037 [0x9F], decode .ibm1140 [0x9F]) = (some "¤", some "€")
#guard (encode .ibm037 "€", encode .ibm1148 "€") = (none, some [0x9F])

-- Byte renaming: IBM037 ↔ ISO/IEC 8859-1 ↔ IBM1047, and between pages directly.
#guard toLatin1 .ibm037 0xC1 = some 0x41
#guard ofLatin1 .ibm1047 0x5B = some 0xAD
#guard transcodeByte .ibm037 .ibm1047 0xBA = some 0xAD
#guard transcodeByte .ibm1140 .ibm037 0x9F = none
#guard (List.range 256).all fun i =>
  (toLatin1 .ibm500 i.toUInt8).bind (ofLatin1 .ibm500) == some i.toUInt8
