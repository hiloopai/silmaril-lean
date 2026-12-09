module

public import Silmaril.Formats.Charsets.Ebcdic.Mapping.Defs
public import Silmaril.Formats.Charsets.Iso8859.Defs

/-!
# EBCDIC: IBM single-byte code pages

There is no single "EBCDIC" character set: EBCDIC is a family of IBM code pages that share the
control positions and 82 invariant graphic characters (letters, digits, space, most
punctuation) and place the remaining 13 ASCII graphics and the Latin-1 letters differently. Each
page here is identified by its IBM CCSID and IANA name:

* the Country Extended Code Pages (`CorePage`): 037 (USA, Canada, Netherlands, Portugal, Brazil,
  Australia, New Zealand), 273 (Austria, Germany), 277 (Denmark, Norway), 278 (Finland, Sweden),
  280 (Italy), 284 (Spain, Latin America), 285 (United Kingdom), 297 (France), 500
  (International), 871 (Iceland), and 1047 (Latin-1 Open Systems, the z/OS UNIX page);
* the euro updates 1140..1149 of 037..871 (`CorePage.euro?`), each of which replaces the currency
  sign `¤` by `€` at one byte (`9F`, or `5A` for 277 and 278).

The tables are IBM's CDRA mappings as ICU distributes them (`ibm-<ccsid>_P100-<year>.ucm`, ICU
tag `release-79.1`); `scripts/charsets/generate.py` checks that every table maps all 256 bytes
and that Microsoft's unicode.org tables `CP037.TXT` and `CP500.TXT` agree with IBM's. In every
page `15` is NEL `U+0085` and `25` is LF `U+000A` (the CDRA pairing; UTF-EBCDIC swaps them).

The eleven core pages assign exactly the 256 characters `U+0000..U+00FF`, so each is a
permutation of the bytes of ISO/IEC 8859-1: `toLatin1` and `ofLatin1` are the byte renamings
(transcoding through the shared character), total on these pages, and `Ebcdic.Thms.latin1Perm`
is the resulting permutation of `UInt8`. `transcodeByte` renames between any two pages.

Lemmas: `Silmaril.Formats.Charsets.Ebcdic.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.Ebcdic

open Silmaril.Formats.Charsets

/-- An IBM EBCDIC single-byte code page. -/
inductive CodePage where
  | ibm037 | ibm273 | ibm277 | ibm278 | ibm280 | ibm284 | ibm285 | ibm297 | ibm500 | ibm871
  | ibm1047
  | ibm1140 | ibm1141 | ibm1142 | ibm1143 | ibm1144 | ibm1145 | ibm1146 | ibm1147 | ibm1148
  | ibm1149
  deriving DecidableEq, Repr

/-- A code page whose repertoire is exactly `U+0000..U+00FF`. -/
inductive CorePage where
  | ibm037 | ibm273 | ibm277 | ibm278 | ibm280 | ibm284 | ibm285 | ibm297 | ibm500 | ibm871
  | ibm1047
  deriving DecidableEq, Repr

namespace CodePage

/-- Every code page. -/
def all : List CodePage :=
  [ibm037, ibm273, ibm277, ibm278, ibm280, ibm284, ibm285, ibm297, ibm500, ibm871, ibm1047,
   ibm1140, ibm1141, ibm1142, ibm1143, ibm1144, ibm1145, ibm1146, ibm1147, ibm1148, ibm1149]

/-- The IBM coded character set identifier. -/
def ccsid : CodePage → Nat
  | ibm037 => 37 | ibm273 => 273 | ibm277 => 277 | ibm278 => 278 | ibm280 => 280
  | ibm284 => 284 | ibm285 => 285 | ibm297 => 297 | ibm500 => 500 | ibm871 => 871
  | ibm1047 => 1047 | ibm1140 => 1140 | ibm1141 => 1141 | ibm1142 => 1142 | ibm1143 => 1143
  | ibm1144 => 1144 | ibm1145 => 1145 | ibm1146 => 1146 | ibm1147 => 1147 | ibm1148 => 1148
  | ibm1149 => 1149

/-- The IANA charset name. -/
def name : CodePage → String
  | ibm037 => "IBM037" | ibm273 => "IBM273" | ibm277 => "IBM277" | ibm278 => "IBM278"
  | ibm280 => "IBM280" | ibm284 => "IBM284" | ibm285 => "IBM285" | ibm297 => "IBM297"
  | ibm500 => "IBM500" | ibm871 => "IBM871" | ibm1047 => "IBM1047" | ibm1140 => "IBM01140"
  | ibm1141 => "IBM01141" | ibm1142 => "IBM01142" | ibm1143 => "IBM01143"
  | ibm1144 => "IBM01144" | ibm1145 => "IBM01145" | ibm1146 => "IBM01146"
  | ibm1147 => "IBM01147" | ibm1148 => "IBM01148" | ibm1149 => "IBM01149"

/-- The source table. -/
def source : CodePage → Source
  | ibm037 => Mapping.source037 | ibm273 => Mapping.source273 | ibm277 => Mapping.source277
  | ibm278 => Mapping.source278 | ibm280 => Mapping.source280 | ibm284 => Mapping.source284
  | ibm285 => Mapping.source285 | ibm297 => Mapping.source297 | ibm500 => Mapping.source500
  | ibm871 => Mapping.source871 | ibm1047 => Mapping.source1047
  | ibm1140 => Mapping.source1140 | ibm1141 => Mapping.source1141
  | ibm1142 => Mapping.source1142 | ibm1143 => Mapping.source1143
  | ibm1144 => Mapping.source1144 | ibm1145 => Mapping.source1145
  | ibm1146 => Mapping.source1146 | ibm1147 => Mapping.source1147
  | ibm1148 => Mapping.source1148 | ibm1149 => Mapping.source1149

/-- The code points of bytes `00..FF`. -/
def codes : CodePage → Array Nat
  | ibm037 => Mapping.ibm037 | ibm273 => Mapping.ibm273 | ibm277 => Mapping.ibm277
  | ibm278 => Mapping.ibm278 | ibm280 => Mapping.ibm280 | ibm284 => Mapping.ibm284
  | ibm285 => Mapping.ibm285 | ibm297 => Mapping.ibm297 | ibm500 => Mapping.ibm500
  | ibm871 => Mapping.ibm871 | ibm1047 => Mapping.ibm1047
  | ibm1140 => Mapping.ibm1140 | ibm1141 => Mapping.ibm1141 | ibm1142 => Mapping.ibm1142
  | ibm1143 => Mapping.ibm1143 | ibm1144 => Mapping.ibm1144 | ibm1145 => Mapping.ibm1145
  | ibm1146 => Mapping.ibm1146 | ibm1147 => Mapping.ibm1147 | ibm1148 => Mapping.ibm1148
  | ibm1149 => Mapping.ibm1149

end CodePage

/-- The decoding table of a code page. -/
def table (cp : CodePage) : SingleByte := ⟨cp.name, cp.source, cp.codes⟩

/-- The `UInt8` decoder of a code page. -/
def decodeByte (cp : CodePage) (b : UInt8) : Option Char := (table cp).decodeByte b

/-- The whole-text decoder of a code page. -/
def decode (cp : CodePage) (bs : List UInt8) : Option String := (table cp).decode bs

/-- The encoder of a code page: every character must be in its repertoire. -/
def encode (cp : CodePage) (s : String) : Option (List UInt8) := (table cp).encode s

namespace CorePage

/-- Every core page. -/
def all : List CorePage :=
  [ibm037, ibm273, ibm277, ibm278, ibm280, ibm284, ibm285, ibm297, ibm500, ibm871, ibm1047]

/-- The code page. -/
def toCodePage : CorePage → CodePage
  | ibm037 => .ibm037 | ibm273 => .ibm273 | ibm277 => .ibm277 | ibm278 => .ibm278
  | ibm280 => .ibm280 | ibm284 => .ibm284 | ibm285 => .ibm285 | ibm297 => .ibm297
  | ibm500 => .ibm500 | ibm871 => .ibm871 | ibm1047 => .ibm1047

/-- The euro update (CCSID 1140..1149) of a Country Extended Code Page. -/
def euro? : CorePage → Option CodePage
  | ibm037 => some .ibm1140 | ibm273 => some .ibm1141 | ibm277 => some .ibm1142
  | ibm278 => some .ibm1143 | ibm280 => some .ibm1144 | ibm284 => some .ibm1145
  | ibm285 => some .ibm1146 | ibm297 => some .ibm1147 | ibm500 => some .ibm1148
  | ibm871 => some .ibm1149 | ibm1047 => none

end CorePage

/-- Byte renaming from a code page to ISO/IEC 8859-1: the Latin-1 byte with the same character
(`none` for a character outside Latin-1, such as `€` in the euro pages). -/
def toLatin1 (cp : CodePage) (b : UInt8) : Option UInt8 := (table cp).transcodeByte (Iso8859.table .p1) b

/-- Byte renaming from ISO/IEC 8859-1 to a code page. -/
def ofLatin1 (cp : CodePage) (b : UInt8) : Option UInt8 := (Iso8859.table .p1).transcodeByte (table cp) b

/-- Byte renaming between two code pages (`none` when the character is missing from `dst`). -/
def transcodeByte (src dst : CodePage) (b : UInt8) : Option UInt8 :=
  (table src).transcodeByte (table dst) b

end Silmaril.Formats.Charsets.Ebcdic

end
