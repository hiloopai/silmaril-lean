module

public import Silmaril.Formats.Charsets.Iso8859.Mapping.Defs

/-!
# ISO/IEC 8859: 8-bit single-byte coded graphic character sets

The fifteen published parts of ISO/IEC 8859: parts 1 to 11 and 13 to 16. Part 12 does not
exist (a Latin/Devanagari part was planned and abandoned), so `Part` has no constructor for it and
`Part.ofNumber? 12 = none`.

Each part defines the graphic characters of bytes `A0..FF` (G1) on top of the ASCII graphics
`20..7E` (G0). The Unicode Consortium's mapping tables, the source here, also map the control
positions `00..1F`, `7F` and `80..9F` to the C0 and C1 controls `U+0000..U+009F` (ISO/IEC 6429, as
ISO/IEC 4873 combines them with an 8859 part); `scripts/charsets/generate.py` checks that every
table does, and stores only `A0..FF`. So NUL (`00`) decodes to `U+0000`, and `85` to NEL `U+0085`.

Some parts leave bytes of `A0..FF` unassigned; those bytes do not decode:

* 8859-3 (Latin-3): 7 bytes; 8859-6 (Arabic): 45; 8859-7 (Greek, the 2003 edition with `€`, `₯`
  and `ͺ` at `A4`, `A5`, `AA`): 3; 8859-8 (Hebrew): 36; 8859-11 (Thai): 8 (`DB..DE`, `FC..FF`).
* The other ten parts assign every byte.

The tables are the Unicode Consortium's `MAPPINGS/ISO8859/8859-N.TXT`; each `Part` carries its
`Source` (version and SHA-256). Note the WHATWG Encoding Standard, which browsers follow, maps the
label `iso-8859-1` to windows-1252, a different table (`Silmaril.Formats.Charsets.Windows1252`).

Lemmas: `Silmaril.Formats.Charsets.Iso8859.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.Iso8859

open Silmaril.Formats.Charsets

/-- A published part of ISO/IEC 8859 (there is no part 12). -/
inductive Part where
  | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p13 | p14 | p15 | p16
  deriving DecidableEq, Repr

namespace Part

/-- Every part, in order of part number. -/
def all : List Part := [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p13, p14, p15, p16]

/-- The part number. -/
def number : Part → Nat
  | p1 => 1 | p2 => 2 | p3 => 3 | p4 => 4 | p5 => 5 | p6 => 6 | p7 => 7 | p8 => 8 | p9 => 9
  | p10 => 10 | p11 => 11 | p13 => 13 | p14 => 14 | p15 => 15 | p16 => 16

/-- The part with this number (`none` for 12 and for numbers past 16). -/
def ofNumber? (n : Nat) : Option Part := all.find? (·.number == n)

/-- The charset name, `ISO-8859-N`: the IANA name of every part but 11, which IANA does not
register (its `TIS-620` is the Thai set without the no-break space at `A0`). -/
def name (p : Part) : String := s!"ISO-8859-{p.number}"

/-- The part's title. -/
def title : Part → String
  | p1 => "Latin alphabet No. 1" | p2 => "Latin alphabet No. 2"
  | p3 => "Latin alphabet No. 3" | p4 => "Latin alphabet No. 4"
  | p5 => "Latin/Cyrillic alphabet" | p6 => "Latin/Arabic alphabet"
  | p7 => "Latin/Greek alphabet" | p8 => "Latin/Hebrew alphabet"
  | p9 => "Latin alphabet No. 5" | p10 => "Latin alphabet No. 6"
  | p11 => "Latin/Thai alphabet" | p13 => "Latin alphabet No. 7"
  | p14 => "Latin alphabet No. 8 (Celtic)" | p15 => "Latin alphabet No. 9"
  | p16 => "Latin alphabet No. 10"

/-- The Unicode mapping table of the part. -/
def source : Part → Source
  | p1 => Mapping.source1 | p2 => Mapping.source2 | p3 => Mapping.source3
  | p4 => Mapping.source4 | p5 => Mapping.source5 | p6 => Mapping.source6
  | p7 => Mapping.source7 | p8 => Mapping.source8 | p9 => Mapping.source9
  | p10 => Mapping.source10 | p11 => Mapping.source11 | p13 => Mapping.source13
  | p14 => Mapping.source14 | p15 => Mapping.source15 | p16 => Mapping.source16

/-- The code points of bytes `A0..FF`. -/
def upper : Part → Array Nat
  | p1 => Mapping.upper1 | p2 => Mapping.upper2 | p3 => Mapping.upper3
  | p4 => Mapping.upper4 | p5 => Mapping.upper5 | p6 => Mapping.upper6
  | p7 => Mapping.upper7 | p8 => Mapping.upper8 | p9 => Mapping.upper9
  | p10 => Mapping.upper10 | p11 => Mapping.upper11 | p13 => Mapping.upper13
  | p14 => Mapping.upper14 | p15 => Mapping.upper15 | p16 => Mapping.upper16

end Part

/-- The decoding table of a part: `00..9F` are `U+0000..U+009F`, `A0..FF` are `Part.upper`. -/
def table (p : Part) : SingleByte where
  name := p.name
  source := p.source
  codes := (List.range 0xA0 ++ p.upper.toList).toArray

/-- The `UInt8` decoder of a part. -/
def decodeByte (p : Part) (b : UInt8) : Option Char := (table p).decodeByte b

/-- The whole-text decoder of a part: every byte must be assigned. -/
def decode (p : Part) (bs : List UInt8) : Option String := (table p).decode bs

/-- The encoder of a part: every character must be in its repertoire. -/
def encode (p : Part) (s : String) : Option (List UInt8) := (table p).encode s

end Silmaril.Formats.Charsets.Iso8859

end
