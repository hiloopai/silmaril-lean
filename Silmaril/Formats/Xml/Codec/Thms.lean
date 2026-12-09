module

public import Silmaril.Formats.Xml.Codec.Defs
public import Silmaril.Formats.Parser.Per.Thms
public import Silmaril.Formats.Parser.Encoding.Thms
public import Silmaril.Formats.PER.Thms
import Silmaril.Proofs.Formats.Xml.Codec

/-! # Laws of the XML carriers, codecs and PERs

* **Bytes factor through text.** `documentBytes` is XML decoding followed by the
  text parser (`documentBytes_eq_comp`), so every byte-parsed document is a
  text-parsed document and the byte PER is the text PER on decoded texts
  (`documentBytesPER_iff`).
* **UTF-8 baseline.** On `Utf8Baseline` bytes XML decoding is strict UTF-8
  (`decodeText?_of_baseline`), so `documentBytes` agrees there with the UTF-8
  pull `Parser.Encoding.utf8Pull documentText` (`documentBytes_iff_utf8Pull`); a
  leading UTF-8 byte order mark is dropped (`documentBytes_bom_iff`). The
  document PERs of UTF-8 encodings of baseline text are the text PERs
  (`documentBytesPER_utf8_iff`, `documentBytesNormPER_utf8_iff`), and UTF-8
  encoding and XML decoding are mutually inverse `PerObj` morphisms on that
  domain (`utf8Hom`, `decodeHom`, `decodeHom_utf8Hom`).
* **Fragments** carry no declaration: their UTF-8 bytes and their text agree
  without side condition (`fragmentBytes_utf8_iff`), and on well-formed UTF-8
  the byte fragment relation is the UTF-8 pull of the text one
  (`fragmentBytes_iff_utf8Pull`).
* **PERs.** Each generated PER of `Silmaril.Formats.Parser.Per` is the
  corresponding decoder PER of `Silmaril.Formats.PER` (`per_documentBytes`,
  `per_documentText`, `per_map_normalize`); invalid inputs are outside every
  domain (`documentBytesPER_dom_iff`); the syntax PERs refine the normalized
  ones with the same domain (`documentBytesPER_le_norm`, `…_dom_iff`).
* **UTF-16** is a different byte format: the UTF-16 (byte order mark) pull of the
  text relation accepts the UTF-16BE spelling of every text document, which
  `documentBytes` rejects (`utf16_gap`).

Kernel-checked instances are in `Silmaril.Formats.Xml.Codec.Examples`.
-/

public section

namespace Silmaril.Formats.Xml.Codec

open Silmaril.Formats.Parser
open CategoryTheory

/-! ## Relations -/

/-- `documentBytes` is the parser object of `Xml.Adapter`. -/
theorem documentBytes_eq_xmlRel : documentBytes = Adapter.xmlRel := rfl

theorem documentBytes_functional : ParseAST.Functional documentBytes :=
  ParseAST.ofPartial_functional _

theorem documentText_functional : ParseAST.Functional documentText :=
  ParseAST.ofPartial_functional _

/-- A byte document is a decoded text read as a document. -/
theorem parse?_eq_some_iff (b : Bytes) (d : Document) :
    parse? b = some d ↔ ∃ s, decodeText? b = some s ∧ parseText? s = some d :=
  Proofs.Formats.Xml.Codec.parse?_eq_some_iff b d

/-- Bytes to documents is bytes to text, then text to documents. -/
theorem documentBytes_eq_comp : documentBytes = ParseAST.comp textBytes documentText :=
  Proofs.Formats.Xml.Codec.documentBytes_eq_comp

/-- Every document read from bytes is read from text. -/
theorem image_documentBytes_subset {b : Bytes} {d : Document} (h : documentBytes b d) :
    ∃ s, documentText s d := by
  obtain ⟨s, -, hs⟩ := (parse?_eq_some_iff b d).mp h; exact ⟨s, hs⟩

/-! ## The UTF-8 baseline -/

/-- Well-formed UTF-8 never starts with `FE` or `FF`. -/
theorem utf8?_FE (t : Bytes) : Silmaril.Unicode.utf8? (0xFE :: t) = none :=
  Proofs.Formats.Xml.Codec.utf8?_FE t

theorem utf8?_FF (t : Bytes) : Silmaril.Unicode.utf8? (0xFF :: t) = none :=
  Proofs.Formats.Xml.Codec.utf8?_FF t

/-- On the baseline, XML decoding is strict UTF-8. -/
theorem decodeText?_of_baseline {b : Bytes} (h : Utf8Baseline b = true) :
    decodeText? b = Silmaril.Unicode.utf8? b :=
  Proofs.Formats.Xml.Codec.decodeText?_of_baseline h

/-- A UTF-8 byte order mark is dropped before strict UTF-8 decoding. -/
theorem decodeText?_bom {b : Bytes} (h : DeclaresUtf8 b = true) :
    decodeText? (utf8Bom ++ b) = Silmaril.Unicode.utf8? b :=
  Proofs.Formats.Xml.Codec.decodeText?_bom h

/-- On the baseline, the byte relation is the UTF-8 pull of the text relation. -/
theorem documentBytes_iff_utf8Pull {b : Bytes} (h : Utf8Baseline b = true) (d : Document) :
    documentBytes b d ↔ Encoding.utf8Pull documentText b d :=
  Proofs.Formats.Xml.Codec.documentBytes_iff_utf8Pull h d

/-- After a UTF-8 byte order mark, the byte relation is the UTF-8 pull of the text relation. -/
theorem documentBytes_bom_iff {b : Bytes} (h : DeclaresUtf8 b = true) (d : Document) :
    documentBytes (utf8Bom ++ b) d ↔ Encoding.utf8Pull documentText b d :=
  Proofs.Formats.Xml.Codec.documentBytes_bom_iff h d

/-- The UTF-8 encoding of baseline text parses to the text's document. -/
theorem parse?_utf8_of_baseline {s : String} (h : TextBaseline s) :
    parse? (Silmaril.Unicode.utf8 s) = parseText? s :=
  Proofs.Formats.Xml.Codec.parse?_utf8_of_baseline h

theorem decodeText?_utf8 {s : String} (h : TextBaseline s) :
    decodeText? (Silmaril.Unicode.utf8 s) = some s :=
  Proofs.Formats.Xml.Codec.decodeText?_utf8 h

/-! ## PERs -/

/-- The generated PER of the byte parser (#9607) is the decoder PER. -/
theorem per_documentBytes : ParseAST.per documentBytes = documentBytesPER.rel :=
  Proofs.Formats.Xml.Codec.per_documentBytes

theorem per_documentText : ParseAST.per documentText = documentTextPER.rel :=
  Proofs.Formats.Xml.Codec.per_documentText

/-- The normalized PER is the generated PER of the normalized parser. -/
theorem per_map_normalize :
    ParseAST.per (ParseAST.map normalize documentBytes) = documentBytesNormPER.rel :=
  Proofs.Formats.Xml.Codec.per_map_normalize

/-- The byte PER as the PER of the `EncRel` relation. -/
theorem documentBytesPER_eq_ofRelation :
    documentBytesPER = PER.ofRelation (Silmaril.EncRel.ofDecoder parse?) :=
  PER.ofDecoder_eq_ofRelation parse?

/-- Invalid bytes are related to nothing. -/
theorem documentBytesPER_dom_iff (b : Bytes) : documentBytesPER.Dom b ↔ (parse? b).isSome := by
  rw [documentBytesPER, PER.ofDecoder_dom, Option.isSome_iff_exists]

theorem documentTextPER_dom_iff (s : String) : documentTextPER.Dom s ↔ (parseText? s).isSome := by
  rw [documentTextPER, PER.ofDecoder_dom, Option.isSome_iff_exists]

/-- Same document implies same normalized document. -/
theorem documentBytesPER_le_norm : documentBytesPER ≤ documentBytesNormPER :=
  Proofs.Formats.Xml.Codec.documentBytesPER_sub_norm

theorem documentTextPER_le_norm : documentTextPER ≤ documentTextNormPER :=
  Proofs.Formats.Xml.Codec.documentTextPER_sub_norm

/-- Normalization does not change the domain. -/
theorem documentBytesNormPER_dom_iff (b : Bytes) :
    documentBytesNormPER.Dom b ↔ (parse? b).isSome :=
  ⟨fun ⟨d, _, hd, _, _⟩ => by rw [hd]; rfl,
   fun h => (documentBytesPER_dom_iff b).mpr h |> fun h => documentBytesPER_le_norm h⟩

/-- Bytes are related exactly when their decoded texts are. -/
theorem documentBytesPER_iff (b b' : Bytes) :
    documentBytesPER.rel b b' ↔ ∃ s s', decodeText? b = some s ∧ decodeText? b' = some s' ∧
      documentTextPER.rel s s' :=
  Proofs.Formats.Xml.Codec.documentBytesPER_iff b b'

theorem documentBytesPER_utf8_iff {s t : String} (hs : TextBaseline s) (ht : TextBaseline t) :
    documentBytesPER.rel (Silmaril.Unicode.utf8 s) (Silmaril.Unicode.utf8 t) ↔
      documentTextPER.rel s t :=
  Proofs.Formats.Xml.Codec.documentBytesPER_utf8_iff hs ht

theorem documentBytesNormPER_utf8_iff {s t : String} (hs : TextBaseline s) (ht : TextBaseline t) :
    documentBytesNormPER.rel (Silmaril.Unicode.utf8 s) (Silmaril.Unicode.utf8 t) ↔
      documentTextNormPER.rel s t :=
  Proofs.Formats.Xml.Codec.documentBytesNormPER_utf8_iff hs ht

/-! ## `PerObj` morphisms -/

/-- Related baseline texts have related UTF-8 encodings. -/
theorem utf8_map_rel ⦃s t : String⦄ (h : baselineTextPER.rel s t) :
    (ParseAST.perOf documentBytes).rel (Silmaril.Unicode.utf8 s) (Silmaril.Unicode.utf8 t) :=
  Proofs.Formats.Xml.Codec.utf8_map_rel h

/-- Related bytes have related decoded texts. -/
theorem decode_map_rel ⦃b b' : Bytes⦄ (h : (ParseAST.perOf documentBytes).rel b b') :
    (ParseAST.perOf documentText).rel ((decodeText? b).getD "") ((decodeText? b').getD "") :=
  Proofs.Formats.Xml.Codec.decode_map_rel h

/-- UTF-8 encoding of baseline text as a PER morphism into bytes. -/
@[expose] def utf8Hom : baselineTextObj ⟶ bytesObj :=
  ⟨Silmaril.Unicode.utf8, utf8_map_rel⟩

/-- XML decoding as a PER morphism from bytes to text (off the domain, the empty text). -/
@[expose] def decodeHom : bytesObj ⟶ textObj :=
  ⟨fun b => (decodeText? b).getD "", decode_map_rel⟩

/-- Baseline text included in text. -/
@[expose] def baselineInclHom : baselineTextObj ⟶ textObj := ⟨id, fun _ _ h => h.2.2⟩

@[simp] theorem utf8Hom_toFun : utf8Hom.toFun = Silmaril.Unicode.utf8 := rfl

@[simp] theorem decodeHom_toFun : decodeHom.toFun = fun b => (decodeText? b).getD "" := rfl

@[simp] theorem baselineInclHom_toFun : baselineInclHom.toFun = id := rfl

/-- Decoding inverts UTF-8 encoding on baseline text. -/
theorem decodeHom_utf8Hom {s : String} (h : TextBaseline s) :
    (utf8Hom ≫ decodeHom).toFun s = baselineInclHom.toFun s := by
  change (decodeText? (Silmaril.Unicode.utf8 s)).getD "" = s
  rw [decodeText?_utf8 h]; rfl

/-! ## Fragments -/

theorem parseFragmentBytes?_utf8 (s : String) :
    parseFragmentBytes? (Silmaril.Unicode.utf8 s) = parseFragmentText? s :=
  Proofs.Formats.Xml.Codec.parseFragmentBytes?_utf8 s

/-- Fragment bytes and fragment text agree on UTF-8, with no side condition. -/
theorem fragmentBytes_utf8_iff (s : String) (ns : List Node) :
    fragmentBytes (Silmaril.Unicode.utf8 s) ns ↔ fragmentText s ns := by
  change parseFragmentBytes? _ = _ ↔ _; rw [parseFragmentBytes?_utf8]; rfl

theorem fragmentBytes_iff_utf8Pull {b : Bytes} (hb : (Silmaril.Unicode.utf8? b).isSome)
    (ns : List Node) : fragmentBytes b ns ↔ Encoding.utf8Pull fragmentText b ns :=
  Proofs.Formats.Xml.Codec.fragmentBytes_iff_utf8Pull hb ns

theorem utf8Pull_fragmentText_le : Encoding.utf8Pull fragmentText ≤ fragmentBytes :=
  Proofs.Formats.Xml.Codec.utf8Pull_fragmentText_le

theorem fragmentBytesPER_utf8_iff (s t : String) :
    fragmentBytesPER.rel (Silmaril.Unicode.utf8 s) (Silmaril.Unicode.utf8 t) ↔
      fragmentTextPER.rel s t := by
  change (∃ _, _ ∧ _) ↔ ∃ _, _ ∧ _; simp only [parseFragmentBytes?_utf8]

theorem fragmentTextPER_le_norm : fragmentTextPER ≤ fragmentTextNormPER :=
  fun _ _ ⟨ns, h, h'⟩ => ⟨ns, ns, h, h', rfl⟩

/-! ## UTF-16 -/

/-- A UTF-16 byte order mark is rejected. -/
theorem parse?_utf16be (rest : Bytes) : parse? (0xFE :: 0xFF :: rest) = none :=
  Proofs.Formats.Xml.Codec.parse?_utf16be rest

/-- The UTF-16BE spelling (with byte order mark) of a text document is in the
    UTF-16 pull of the text relation and not in the XML byte relation. -/
theorem utf16_gap {s : String} {d : Document} (h : documentText s d) :
    Encoding.utf16BomPull documentText (0xFE :: 0xFF :: Silmaril.Unicode.utf16 true s) d ∧
      ¬ documentBytes (0xFE :: 0xFF :: Silmaril.Unicode.utf16 true s) d :=
  Proofs.Formats.Xml.Codec.utf16_gap h

end Silmaril.Formats.Xml.Codec
