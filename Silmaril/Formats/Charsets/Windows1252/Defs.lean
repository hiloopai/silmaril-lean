module

public import Silmaril.Formats.Charsets.Windows1252.Mapping.Defs

/-!
# windows-1252: two published profiles

Windows code page 1252 ("Western European", `windows-1252` in the IANA registry) extends
ISO/IEC 8859-1 by putting graphic characters (`€`, curly quotes, `…`, `Œ`, `Š`, …) at 27 of
the C1 control positions `80..9F`. Two tables are published, and they differ:

* `microsoft`: Microsoft's table on unicode.org (`VENDORS/MICSFT/WINDOWS/CP1252.TXT`, version
  2.01, 1998). It leaves the five bytes `81`, `8D`, `8F`, `90`, `9D` `#UNDEFINED`, so they do not
  decode.
* `whatwg`: the WHATWG Encoding Standard's `index-windows-1252.txt` (pinned commit). It is
  total: the same five bytes decode to the C1 controls `U+0081`, `U+008D`, `U+008F`, `U+0090` and
  `U+009D`. Bytes `00..7F` are ASCII, as the Standard's single-byte decoder specifies. This is
  the decoder browsers use for the labels `iso-8859-1`, `latin1`, `ascii` and `windows-1252`
  (see `Silmaril.Formats.Css.Decode.encodingLabels`).

Everywhere else the two agree, and on `00..7F` and `A0..FF` both agree with ISO/IEC 8859-1.

Lemmas: `Silmaril.Formats.Charsets.Windows1252.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.Windows1252

open Silmaril.Formats.Charsets

/-- windows-1252 as Microsoft's unicode.org table: five bytes are unassigned. -/
def microsoft : SingleByte := ⟨"windows-1252", Mapping.microsoftSource, Mapping.microsoft⟩

/-- windows-1252 as the WHATWG Encoding Standard decodes it: every byte is assigned. -/
def whatwg : SingleByte where
  name := "windows-1252 (WHATWG)"
  source := Mapping.whatwgSource
  codes := (List.range 0x80 ++ Mapping.whatwgUpper.toList).toArray

end Silmaril.Formats.Charsets.Windows1252

end
