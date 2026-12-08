module

public import Silmaril.Formats.Charsets.Iso8859.Defs
public import Silmaril.Formats.Charsets.Windows1252.Defs
public import Silmaril.Formats.Charsets.Ebcdic.Defs
public import Silmaril.Formats.Charsets.UtfEbcdic.Defs
public import Silmaril.Formats.Charsets.ShiftJis.Defs
public import Silmaril.Formats.TextDecoder.Bytes.Defs
public import Silmaril.Formats.TextDecoder.Char.Defs

/-!
# Legacy charsets as `Silmaril.Formats.TextDecoder` decoders

The bridge from the charset catalog to the decoder foundation
(`docs/formats/text-decoders.md`):

* `SingleByte.toPCharDecoder`: a single-byte table as a partial character decoder on the
  alphabet `UInt8` (`PCharDecoder`); `CodewordDecoder.toPCharDecoder`: a variable-length
  decoder on the alphabet of byte lists, decoding exactly one codeword.
* `SingleByte.toByteTextDecoder`, `CodewordDecoder.toByteTextDecoder`: the whole-text decoders
  as `ByteTextDecoder`s, so they live in the extension order `ByteTextOrder`.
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
