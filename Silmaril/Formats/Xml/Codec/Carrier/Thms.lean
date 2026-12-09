module

public import Silmaril.Formats.Xml.Codec.Carrier.Defs
public import Silmaril.Formats.Xml.Codec.Transport.Thms
public import Silmaril.Formats.Xhtml.Thms
import Silmaril.Proofs.Formats.Xml.Codec.Carrier

/-! # Laws of Document-carrier formats

* **Reading from bytes is relational composition.** For every Document-carrier
  format `X`, `toBytes.obj X` is the XML byte parser followed by `X`
  (`toBytes_obj_rel`, the `Xhtml.sourceThen` seam), and `toText.obj X` is the
  text parser followed by `X` (`toText_obj_rel`). In particular `toBytes` sends
  `xhtmlFormat` and `svgFormat` to the existing `Xhtml.bytesRelation` and
  `Xhtml.svgBytesRelation`.
* **Two-step reading.** `toBytes` is isomorphic to `toText` followed by XML
  decoding (`toBytesIso`, from `Transport.Decoder.pullFormatComp`).
* **PER compatibility.** For every Document-carrier format the PER generated
  after reading from bytes is included in the direct pullback of the PER the
  format generates on documents (`ofRelation_toBytes_le`); for functional
  formats (identity, normalized, XHTML, SVG) they are equal
  (`ofRelation_toBytes_of_functional`) and `Transport.pullComparison` is an
  isomorphism (`pullComparison_isIso_of_functional`). The identity format gives
  the syntax byte PER and the normalized format the normalized byte PER of
  `Codec` (`ofRelation_toBytes_identity`, `ofRelation_toBytes_normalized`);
  `normalizeHom` reads from bytes as the same function.
-/

public section

namespace Silmaril.Formats.Xml.Codec

open CategoryTheory
open Silmaril.Formats.Transport

/-! ## Reading is relational composition -/

theorem toText_obj_rel (X : DocumentFormat) :
    (toText.obj X).rel = Xhtml.sourceThen (Silmaril.EncRel.ofDecoder parseText?) X.rel := rfl

theorem toBytes_obj_rel (X : DocumentFormat) :
    (toBytes.obj X).rel = Xhtml.sourceThen (Silmaril.EncRel.ofDecoder parse?) X.rel :=
  Proofs.Formats.Xml.Codec.Carrier.toBytes_obj_rel X

theorem toBytes_xhtml : (toBytes.obj xhtmlFormat).rel = Xhtml.bytesRelation :=
  toBytes_obj_rel xhtmlFormat

theorem toBytes_svg : (toBytes.obj svgFormat).rel = Xhtml.svgBytesRelation :=
  toBytes_obj_rel svgFormat

/-- Reading from bytes is reading from text, then XML decoding. -/
def toBytesIso : toBytes ≅ toTextThenBytes := Decoder.pullFormatComp textDecoder documentDecoder

theorem toBytes_map_normalizeHom_fn : (toBytes.map normalizeHom).fn = normalize := rfl

theorem toText_map_normalizeHom_fn : (toText.map normalizeHom).fn = normalize := rfl

/-! ## PER compatibility -/

theorem ofRelation_toBytes_le (X : DocumentFormat) :
    PER.ofRelation (toBytes.obj X).rel ≤ bytesDecoder.pullPER (PER.ofRelation X.rel) :=
  generated_le_direct _ _

theorem ofRelation_toBytes_of_functional {X : DocumentFormat} (hX : X.rel.Functional) :
    PER.ofRelation (toBytes.obj X).rel = bytesDecoder.pullPER (PER.ofRelation X.rel) :=
  generated_eq_direct_of_functional _ hX

theorem ofRelation_toText_of_functional {X : DocumentFormat} (hX : X.rel.Functional) :
    PER.ofRelation (toText.obj X).rel = documentDecoder.pullPER (PER.ofRelation X.rel) :=
  generated_eq_direct_of_functional _ hX

theorem pullComparison_isIso_of_functional {X : DocumentFormat} (hX : X.rel.Functional) :
    IsIso ((pullComparison bytesDecoder.decode).app X) :=
  pullComparison_isIso _ _ (ofRelation_toBytes_of_functional hX)

theorem identityFormat_functional : identityFormat.rel.Functional :=
  fun _ _ _ h h' => h.trans h'.symm

theorem normalizedFormat_functional : normalizedFormat.rel.Functional :=
  fun _ _ _ h h' => h.symm.trans h'

theorem xhtmlFormat_functional : xhtmlFormat.rel.Functional := Xhtml.relation_functional

theorem svgFormat_functional : svgFormat.rel.Functional := fun _ _ _ h h' =>
  Except.ok.inj (h.symm.trans h')

/-- The identity format read from bytes generates the syntax byte PER. -/
theorem ofRelation_toBytes_identity :
    PER.ofRelation (toBytes.obj identityFormat).rel = documentBytesPER :=
  Proofs.Formats.Xml.Codec.Carrier.ofRelation_toBytes_identity

/-- The normalized format read from bytes generates the normalized byte PER. -/
theorem ofRelation_toBytes_normalized :
    PER.ofRelation (toBytes.obj normalizedFormat).rel = documentBytesNormPER :=
  Proofs.Formats.Xml.Codec.Carrier.ofRelation_toBytes_normalized

/-- XHTML read from bytes: the generated PER is the XHTML-valid part of the byte PER. -/
theorem ofRelation_toBytes_xhtml :
    PER.ofRelation (toBytes.obj xhtmlFormat).rel =
      bytesDecoder.pullPER (PER.ofRelation Xhtml.relation) :=
  ofRelation_toBytes_of_functional xhtmlFormat_functional

end Silmaril.Formats.Xml.Codec
