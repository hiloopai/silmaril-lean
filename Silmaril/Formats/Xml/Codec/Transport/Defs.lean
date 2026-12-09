module

public import Silmaril.Formats.Xml.Codec.Defs
public import Silmaril.Formats.Transport.Defs

/-! # XML on the shared transport layer

`Silmaril.Formats.Xml.Codec` reads XML documents from bytes and from decoded
text. Here those readings are the decode-only operations of
`Silmaril.Formats.Transport`: XML has a decoder and no serializer, so every
XML stage is a `Transport.Decoder`, never a `Transport.Codec`.

* `textDecoder : Decoder Bytes String` is XML decoding (`decodeText?`: byte
  order mark, encoding declaration, UTF-8 / ISO-8859-1 / US-ASCII).
* `documentDecoder : Decoder String Document` reads decoded text.
* `bytesDecoder` is their composite; it is `Xml.parse?` (`Thms`).
* `fragmentDecoder` reads element content from text. `Thms` composes it after
  the strict UTF-8 codec `Transport.utf8List` (`fragmentUtf8Decoder`). That codec
  has an encoder at the text layer only: the XML stage after it is decode-only.
* `textFormat`, `textNormFormat` and `textFragmentFormat` are the XML formats
  over text as objects of `EncCat String`; `normHom` is normalization as a
  morphism between them. Reindexing them along `textDecoder` with
  `Decoder.pullFormat` gives the byte formats.

Here `Bytes` is `Xml.Bytes` (`List UInt8`), the carrier of `Transport.utf8List`.
-/

@[expose] public section

namespace Silmaril.Formats.Xml.Codec

open Silmaril.Formats.Transport
open Silmaril.Formats.Xml.Adapter (Plain)

/-- XML decoding of bytes to text, as a transport decoder. -/
def textDecoder : Decoder Xml.Bytes String := ⟨decodeText?⟩

/-- Documents from decoded text. -/
def documentDecoder : Decoder String Document := ⟨parseText?⟩

/-- Documents from bytes: XML decoding, then the text reader. -/
def bytesDecoder : Decoder Xml.Bytes Document := textDecoder.comp documentDecoder

/-- Element content from text. -/
def fragmentDecoder : Decoder String (List Node) := ⟨parseFragmentText?⟩

/-- XML documents over text, as a format. -/
def textFormat : Silmaril.EncCat String := ⟨Document, Silmaril.EncRel.ofDecoder parseText?⟩

/-- Normalized XML documents over text, as a format. -/
def textNormFormat : Silmaril.EncCat String :=
  ⟨Plain, Silmaril.EncRel.ofDecoder fun s => (parseText? s).map normalize⟩

/-- XML element content over text, as a format. -/
def textFragmentFormat : Silmaril.EncCat String :=
  ⟨List Node, Silmaril.EncRel.ofDecoder parseFragmentText?⟩

/-- XML documents over baseline text only (text whose UTF-8 encoding is in
    `Utf8Baseline`): the format that XML decoding covers. -/
def textBaselineFormat : Silmaril.EncCat String :=
  ⟨Document, (Silmaril.EncRel.ofDecoder parseText?).restrictCarrier TextBaseline⟩

/-- The document PER of text, restricted to baseline text. -/
def documentTextBaselinePER : PER String := documentTextPER.restrict TextBaseline

/-- Normalization preserves spellings. -/
def normHom : textFormat ⟶ textNormFormat :=
  ⟨normalize, fun s d (h : parseText? s = some d) => show (parseText? s).map normalize = _ by
    rw [h]; rfl⟩

end Silmaril.Formats.Xml.Codec
