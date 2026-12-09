module

public import Silmaril.Formats.Xml.Codec.Transport.Defs
public import Silmaril.Formats.Xhtml.Defs

/-! # Formats with the XML document as carrier

`DocumentFormat` is the category of formats whose carrier is the XML AST
`Xml.Document`: an AST type `α` with a relation `EncRel Xml.Document α`
(`Silmaril.EncCat Xml.Document`). This is the category of XML-based formats of
`Silmaril.Formats.Xhtml` (`XmlFormatRel`): the XHTML profile and SVG are
objects of it (`xhtmlFormat`, `svgFormat`), as are the identity format
(`identityFormat`, every document spells itself) and the normalized values of
`Codec` (`normalizedFormat`). `normalizeHom` is normalization as a morphism.

A Document-carrier format is read from text or bytes by reindexing along the
decode-only XML decoders of `Codec.Transport`:

* `toText : DocumentFormat ⥤ EncCat String` along `documentDecoder`;
* `toBytes : DocumentFormat ⥤ EncCat Xml.Bytes` along `bytesDecoder`
  (XML decoding, then the text reader);
* `toFragmentText` and `toFragmentBytes` for element-content formats, whose
  carrier is `List Xml.Node` (`FragmentFormat`).

No XML encoder is involved: these are `Transport.Decoder.pullFormat`s.
-/

@[expose] public section

namespace Silmaril.Formats.Xml.Codec

open CategoryTheory
open Silmaril.Formats.Transport
open Silmaril.Formats.Xml.Adapter (Plain)

/-- Formats over the XML document carrier. -/
abbrev DocumentFormat := Silmaril.EncCat Xml.Document

/-- Formats over the element-content carrier. -/
abbrev FragmentFormat := Silmaril.EncCat (List Xml.Node)

/-- Each document spells itself. -/
def identityFormat : DocumentFormat := ⟨Xml.Document, Silmaril.EncRel.ofFun id⟩

/-- Each document spells its normalized value. -/
def normalizedFormat : DocumentFormat := ⟨Plain, fun d p => normalize d = p⟩

/-- The XHTML profile, as a Document-carrier format. -/
def xhtmlFormat : DocumentFormat := ⟨Xml.Document, Xhtml.relation⟩

/-- SVG read as XML, as a Document-carrier format. -/
def svgFormat : DocumentFormat := ⟨Svg.Document, Xhtml.svgFormat⟩

/-- Element content spells its normalized value. -/
def normalizedFragmentFormat : FragmentFormat := ⟨List Plain, fun ns p => normalizeFragment ns = p⟩

/-- Normalization, from the identity format to the normalized format. -/
def normalizeHom : identityFormat ⟶ normalizedFormat :=
  ⟨normalize, fun d a (h : a = d) => show normalize d = normalize a by rw [h]⟩

/-- Document-carrier formats read from text. -/
abbrev toText : DocumentFormat ⥤ Silmaril.EncCat String := documentDecoder.pullFormat

/-- Document-carrier formats read from bytes. -/
abbrev toBytes : DocumentFormat ⥤ Silmaril.EncCat Xml.Bytes := bytesDecoder.pullFormat

/-- Element-content formats read from text. -/
abbrev toFragmentText : FragmentFormat ⥤ Silmaril.EncCat String := fragmentDecoder.pullFormat

/-- `toText` followed by XML decoding: Document-carrier formats read from bytes
    in two steps. `Thms` proves it isomorphic to `toBytes`. -/
abbrev toTextThenBytes : DocumentFormat ⥤ Silmaril.EncCat Xml.Bytes :=
  toText ⋙ textDecoder.pullFormat

end Silmaril.Formats.Xml.Codec
