module

import Silmaril.Formats.Charsets.Windows1252.Thms
import Silmaril.Formats.Css.Decode.Labels.Defs
meta import Silmaril.Formats.Charsets.Windows1252.Defs
meta import Silmaril.Formats.Charsets.Iso8859.Defs
meta import Silmaril.Formats.Css.Decode.Labels.Defs

/-! Executable checks for windows-1252: the two profiles, and the WHATWG labels that select it. -/

open Silmaril.Formats.Charsets Silmaril.Formats.Charsets.Windows1252

#guard microsoft.decode [0x93, 0x80, 0x94] = some "“€”"
#guard whatwg.decode [0x93, 0x80, 0x94] = some "“€”"
#guard (microsoft.decodeByte 0x81, whatwg.decodeByte 0x81) = (none, some '\x81')
#guard microsoft.decode [0x41, 0x8D] = none
#guard whatwg.decode [0x41, 0x8D] = some "A\x8D"
#guard microsoft.decode [0x00] = some "\x00"
-- ISO/IEC 8859-1 decodes `80` as a C1 control, windows-1252 as the euro sign.
#guard (Iso8859.decodeByte .p1 0x80, whatwg.decodeByte 0x80) = (some '\x80', some '€')
#guard microsoft.encode "Œuvre…" = some [0x8C, 0x75, 0x76, 0x72, 0x65, 0x85]

/-! The WHATWG Encoding Standard decodes these labels, including `iso-8859-1` and `ascii`, as
windows-1252 (`Silmaril.Formats.Css.Decode.encodingLabels`, the same pinned commit). -/
#guard ["windows-1252", "iso-8859-1", "latin1", "ascii", "us-ascii", "cp1252"].map
  (Silmaril.Formats.Css.Decode.encodingLabels.lookup ·) =
  List.replicate 6 (some "windows-1252")
