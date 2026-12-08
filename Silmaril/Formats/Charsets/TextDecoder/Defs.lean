module

public import Silmaril.Formats.Charsets.Iso8859.Defs
public import Silmaril.Formats.Charsets.Windows1252.Defs
public import Silmaril.Formats.Charsets.Ebcdic.Defs
public import Silmaril.Formats.Charsets.UtfEbcdic.Defs
public import Silmaril.Formats.Charsets.ShiftJis.Defs
public import Silmaril.Formats.TextDecoder.Bytes.Defs
public import Silmaril.Formats.TextDecoder.Char.Defs
public import Silmaril.Formats.TextDecoder.Instances.Defs

/-!
# Legacy charsets as `Silmaril.Formats.TextDecoder` decoders

The bridge from the charset catalog to the decoder foundation
(`docs/formats/text-decoders.md`):

* `SingleByte.toPCharDecoder`: a single-byte table as a partial character decoder on the
  alphabet `UInt8` (`PCharDecoder`); `CodewordDecoder.toPCharDecoder`: a variable-length
  decoder on the alphabet of byte lists, decoding exactly one codeword.
* `SingleByte.toByteTextDecoder`, `CodewordDecoder.toByteTextDecoder`: the whole-text decoders
  as `ByteTextDecoder`s, so they live in the extension order `ByteTextOrder`.
* `SingleByte.toFixed`, `CodewordDecoder.toFixed`: the same decoding functions as objects of
  the fixed-alphabet categories `FixedDecoder UInt8 (Option Char)` and
  `FixedDecoder (List UInt8) (Option Char)`.
* `SingleByte.toByteTextOrder`, `CodewordDecoder.toByteTextOrder`: the whole-text decoders as
  elements of `ByteTextOrder`.
* `charCode`: the exact guard for the renaming into code points. A decoded character goes to its
  code point, a rejection to `0x110000`, the first number past the code space, which
  `natChar` rejects. `toNatChar` in `Thms` uses it to rename any partial character decoder into
  `natCharDec` (UTF-EBCDIC and every Shift_JIS profile included).
* `byteTextDecoders`: every charset and profile of the catalog by name.

The laws (ISO/IEC 8859-1 is `latin1Dec`, which charsets extend ASCII, unique decoding,
coverage and byte renamings as `PCharDecoder` morphisms) are in
`Silmaril.Formats.Charsets.TextDecoder.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets

open Silmaril.Formats.TextDecoder

/-- A single-byte table as a partial character decoder on `UInt8`. -/
def SingleByte.toPCharDecoder (t : SingleByte) : PCharDecoder := ⟨UInt8, t.decodeByte⟩

/-- A single-byte table's whole-text decoder. -/
def SingleByte.toByteTextDecoder (t : SingleByte) : ByteTextDecoder := t.decode

/-- A codeword decoder as a partial character decoder on byte lists (one codeword each). -/
def CodewordDecoder.toPCharDecoder (d : CodewordDecoder) : PCharDecoder := ⟨List UInt8, d.codeword⟩

/-- A codeword decoder's whole-text decoder. -/
def CodewordDecoder.toByteTextDecoder (d : CodewordDecoder) : ByteTextDecoder := d.decode

/-- A single-byte table in the fixed-alphabet category on `UInt8`. -/
def SingleByte.toFixed (t : SingleByte) : FixedDecoder UInt8 (Option Char) := t.decodeByte

/-- A codeword decoder in the fixed-alphabet category on byte lists. -/
def CodewordDecoder.toFixed (d : CodewordDecoder) : FixedDecoder (List UInt8) (Option Char) :=
  d.codeword

/-- A single-byte table's whole-text decoder in the extension order. -/
def SingleByte.toByteTextOrder (t : SingleByte) : ByteTextOrder := PDec.of t.decode

/-- A codeword decoder's whole-text decoder in the extension order. -/
def CodewordDecoder.toByteTextOrder (d : CodewordDecoder) : ByteTextOrder := PDec.of d.decode

/-- The exact guard of the renaming into code points: the code point of a decoded character,
`0x110000` (rejected by `natChar`) for a rejection. -/
def charCode : Option Char → Nat
  | some c => c.toNat
  | none => 0x110000

/-- Every charset and profile of the catalog, by name. -/
def byteTextDecoders : List (String × ByteTextDecoder) :=
  Iso8859.Part.all.map (fun p => (p.name, (Iso8859.table p).toByteTextDecoder)) ++
  [("windows-1252", Windows1252.microsoft.toByteTextDecoder),
   ("windows-1252 (WHATWG)", Windows1252.whatwg.toByteTextDecoder)] ++
  Ebcdic.CodePage.all.map (fun cp => (cp.name, (Ebcdic.table cp).toByteTextDecoder)) ++
  [("UTF-EBCDIC", UtfEbcdic.decoder.toByteTextDecoder)] ++
  [ShiftJis.Profile.jisX0208, .windows31j, .whatwg].map
    (fun p => (p.name, (ShiftJis.decoder p).toByteTextDecoder))

end Silmaril.Formats.Charsets

end
