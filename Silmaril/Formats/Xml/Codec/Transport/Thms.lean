module

public import Silmaril.Formats.Xml.Codec.Transport.Defs
public import Silmaril.Formats.Xml.Codec.Thms
public import Silmaril.Formats.Transport.Thms
public import Silmaril.Formats.Transport.Utf8.Thms
public import Silmaril.Formats.Parser.Per.Category.Thms
import Silmaril.Proofs.Formats.Xml.Codec.Transport

/-! # Laws of XML on the shared transport layer

* **Decoders.** `bytesDecoder` (XML decoding, then the text reader) is
  `Xml.parse?` (`bytesDecoder_decode`). On `Utf8Baseline` bytes XML decoding is
  the decoder of the strict UTF-8 codec `Transport.utf8List`
  (`textDecoder_decode_of_baseline`), also after a UTF-8 byte order mark
  (`textDecoder_decode_bom`).
* **PERs.** The byte PERs of `Codec` are pullbacks along `textDecoder` of the
  text PERs (`documentBytesPER_eq_pullPER`, `documentBytesNormPER_eq_pullPER`)
  and along `bytesDecoder` of equality (`documentBytesPER_eq_bytesDecoder`). On
  baseline bytes pulling a text PER along XML decoding or along `utf8List` gives
  the same relation (`pullPER_baseline_iff`). Classes of byte documents embed
  into documents (`documentBytes_quotient_injective`). The parser-track PER of
  `documentBytes` is the same `Formats.PER` (`toPER_perOf_documentBytes`, via
  #9613's `ParseAST.toPER_perOf_ofPartial`).
* **Formats.** Reindexing the text format along `textDecoder`
  (`Decoder.pullFormat`) is the byte relation `EncRel.ofDecoder parse?`
  (`pullFormat_textFormat_rel`), and normalization reindexes to the same
  function (`pullFormat_normHom_fn`). All three text formats are functional, so
  the PER generated after reindexing is the direct pullback
  (`generated_eq_direct_textFormat`, …) and `Transport.pullComparison` is an
  isomorphism there (`pullComparison_isIso_textFormat`, …).
* **Coverage.** XML decoding reaches every baseline text
  (`textDecoder_covers_baseline`) but not injectively: a UTF-8 byte order mark
  is a second spelling (`textDecoder_not_injectiveOn_baseline`). So the byte
  PER pulled back from the baseline text PER presents the same set in `PerCat`
  (`baselinePullPERIso`), and the baseline text format is supported
  (`supportedBy_textBaselineFormat`, `generated_eq_direct_textBaselineFormat`).
  Coverage of all of `documentText` is not claimed: text declaring ISO-8859-1
  with characters above `U+00FF`, and every UTF-16 spelling, are outside what
  `Xml.decode` produces from bytes.
* **Fragments** from bytes through `utf8List` agree with `parseFragmentBytes?`
  on well-formed UTF-8 (`fragmentUtf8Decoder_decode_of_valid`), and every
  result of the composite is one of `parseFragmentBytes?`
  (`parseFragmentBytes?_of_fragmentUtf8Decoder`).

No XML encoder is supplied: the only `Codec` used is `utf8List`, at the text layer.
-/

public section

namespace Silmaril.Formats.Xml.Codec

open CategoryTheory
open Silmaril.Formats.Transport
open Silmaril.Formats.Parser

/-! ## Decoders -/

theorem bytesDecoder_decode : bytesDecoder.decode = parse? :=
  Proofs.Formats.Xml.Codec.Transport.bytesDecoder_decode

theorem textDecoder_decode_of_baseline {b : Xml.Bytes} (h : Utf8Baseline b = true) :
    textDecoder.decode b = utf8List.decode b :=
  decodeText?_of_baseline h

theorem textDecoder_decode_bom {b : Xml.Bytes} (h : DeclaresUtf8 b = true) :
    textDecoder.decode (utf8Bom ++ b) = utf8List.decode b :=
  decodeText?_bom h

/-- On the baseline, bytes to documents is `utf8List` followed by the text reader. -/
theorem bytesDecoder_decode_of_baseline {b : Xml.Bytes} (h : Utf8Baseline b = true) :
    bytesDecoder.decode b = (Decoder.comp utf8List.toDecoder documentDecoder).decode b := by
  change (textDecoder.decode b).bind _ = (utf8List.decode b).bind _
  rw [textDecoder_decode_of_baseline h]

/-! ## Coverage and spellings -/

/-- Every baseline text is reached: by its UTF-8 encoding. -/
theorem textDecoder_covers_baseline : textDecoder.Covers TextBaseline :=
  fun s h => ⟨Silmaril.Unicode.utf8 s, decodeText?_utf8 h⟩

/-- Spellings are not unique, even on baseline text: a UTF-8 byte order mark
    adds a second spelling. -/
theorem textDecoder_not_injectiveOn_baseline : ¬ textDecoder.InjectiveOn TextBaseline :=
  Proofs.Formats.Xml.Codec.Transport.textDecoder_not_injectiveOn_baseline

/-! ## PERs -/

theorem documentBytesPER_eq_bytesDecoder :
    documentBytesPER = bytesDecoder.pullPER (PER.equality Document) :=
  Proofs.Formats.Xml.Codec.Transport.documentBytesPER_eq_bytesDecoder

/-- The byte PER is the text PER pulled back along XML decoding. -/
theorem documentBytesPER_eq_pullPER : documentBytesPER = textDecoder.pullPER documentTextPER :=
  Proofs.Formats.Xml.Codec.Transport.documentBytesPER_eq_pullPER

theorem documentBytesNormPER_eq_pullPER :
    documentBytesNormPER = textDecoder.pullPER documentTextNormPER :=
  Proofs.Formats.Xml.Codec.Transport.documentBytesNormPER_eq_pullPER

/-- On baseline bytes, XML decoding and strict UTF-8 pull text PERs back alike. -/
theorem pullPER_baseline_iff (R : PER String) {b b' : Xml.Bytes} (hb : Utf8Baseline b = true)
    (hb' : Utf8Baseline b' = true) :
    (textDecoder.pullPER R).rel b b' ↔ (utf8List.pullPER R).rel b b' :=
  Proofs.Formats.Xml.Codec.Transport.pullPER_baseline_iff R hb hb'

/-- Byte spellings with different classes decode to different documents. -/
theorem documentBytes_quotient_injective :
    Function.Injective (bytesDecoder.decodeMap (PER.equality Document)).quotient :=
  Decoder.decodeMap_quotient_injective _ _

/-- The parser-track PER of `documentBytes` (#9607, #9613) is `documentBytesPER`. -/
theorem toPER_perOf_documentBytes : (ParseAST.perOf documentBytes).toPER = documentBytesPER :=
  ParseAST.toPER_perOf_ofPartial parse?

theorem toPER_perOf_documentText : (ParseAST.perOf documentText).toPER = documentTextPER :=
  ParseAST.toPER_perOf_ofPartial parseText?

/-- XML decoding identifies byte classes with baseline text classes. -/
noncomputable def baselinePullPERIso :
    Iso (C := PerCat) ⟨Xml.Bytes, textDecoder.pullPER documentTextBaselinePER⟩
      ⟨String, documentTextBaselinePER⟩ :=
  textDecoder.pullPERIso _ fun _ h => textDecoder_covers_baseline h.1

/-! ## Formats -/

/-- Reindexing the text format along XML decoding is the byte relation. -/
theorem pullFormat_textFormat_rel :
    (textDecoder.pullFormat.obj textFormat).rel = Silmaril.EncRel.ofDecoder parse? :=
  Proofs.Formats.Xml.Codec.Transport.pullFormat_textFormat_rel

theorem pullFormat_normHom_fn : (textDecoder.pullFormat.map normHom).fn = normalize := rfl

theorem generated_eq_direct_textFormat :
    PER.ofRelation (textFormat.rel.pullPartial decodeText?) =
      (PER.ofRelation textFormat.rel).decodePull decodeText? :=
  generated_eq_direct_of_functional _ (Silmaril.EncRel.ofDecoder_functional _)

theorem generated_eq_direct_textNormFormat :
    PER.ofRelation (textNormFormat.rel.pullPartial decodeText?) =
      (PER.ofRelation textNormFormat.rel).decodePull decodeText? :=
  generated_eq_direct_of_functional _ (Silmaril.EncRel.ofDecoder_functional _)

theorem generated_eq_direct_textFragmentFormat :
    PER.ofRelation (textFragmentFormat.rel.pullPartial decodeText?) =
      (PER.ofRelation textFragmentFormat.rel).decodePull decodeText? :=
  generated_eq_direct_of_functional _ (Silmaril.EncRel.ofDecoder_functional _)

theorem pullComparison_isIso_textFormat : IsIso ((pullComparison decodeText?).app textFormat) :=
  pullComparison_isIso _ _ generated_eq_direct_textFormat

theorem pullComparison_isIso_textNormFormat :
    IsIso ((pullComparison decodeText?).app textNormFormat) :=
  pullComparison_isIso _ _ generated_eq_direct_textNormFormat

theorem pullComparison_isIso_textFragmentFormat :
    IsIso ((pullComparison decodeText?).app textFragmentFormat) :=
  pullComparison_isIso _ _ generated_eq_direct_textFragmentFormat

/-- The baseline text format is covered, so it is supported by XML decoding. -/
theorem supportedBy_textBaselineFormat : supportedBy decodeText? textBaselineFormat :=
  textDecoder.supportedBy_of_covers fun _ ⟨_, h, _⟩ => textDecoder_covers_baseline h

/-- On the baseline format the generated PER is the direct pullback, by coverage
    (`Decoder.generated_eq_direct`) rather than by functionality. -/
theorem generated_eq_direct_textBaselineFormat :
    PER.ofRelation (textDecoder.pullRel textBaselineFormat.rel) =
      textDecoder.pullPER (PER.ofRelation textBaselineFormat.rel) :=
  textDecoder.generated_eq_direct _ fun _ ⟨_, h, _⟩ => textDecoder_covers_baseline h

/-! ## Fragments from bytes -/

/-- Element content from bytes: strict UTF-8, then the fragment reader. -/
@[expose] def fragmentUtf8Decoder : Decoder Xml.Bytes (List Node) :=
  Decoder.comp utf8List.toDecoder fragmentDecoder

theorem fragmentUtf8Decoder_decode_of_valid {b : Xml.Bytes}
    (hb : (Silmaril.Unicode.utf8? b).isSome) :
    fragmentUtf8Decoder.decode b = parseFragmentBytes? b :=
  Proofs.Formats.Xml.Codec.Transport.fragmentUtf8_decode_of_valid hb

theorem parseFragmentBytes?_of_fragmentUtf8Decoder {b : Xml.Bytes} {ns : List Node}
    (h : fragmentUtf8Decoder.decode b = some ns) : parseFragmentBytes? b = some ns :=
  Proofs.Formats.Xml.Codec.Transport.parseFragmentBytes?_of_utf8 h

end Silmaril.Formats.Xml.Codec
