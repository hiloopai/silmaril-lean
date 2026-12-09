module
public import Silmaril.Formats.Transport.Utf8.Defs
public import Silmaril.Formats.Transport.Thms
public import Silmaril.Formats.Utf8.Thms

/-!
# Domain, image and canonicity of the byte and text codecs
-/
@[expose] public section
namespace Silmaril.Formats.Transport

theorem bytesList_canonical : bytesList.Canonical := Codec.ofEquiv_canonical _

theorem bytesList_total : bytesList.Total := fun a _ => ⟨Bytes.ofList a, rfl⟩

theorem utf8_total : utf8.Total := fun text _ => ⟨⟨text.toUTF8⟩, rfl⟩

theorem utf8_decode_eq_some_iff (bytes : Bytes) (text : String) :
    utf8.decode bytes = some text ↔ bytes = ⟨text.toUTF8⟩ := by
  change String.fromUTF8? bytes.data = some text ↔ _
  unfold String.fromUTF8?
  split
  · rename_i h
    constructor
    · intro k; cases Option.some.inj k; rfl
    · intro k; subst k; rfl
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro k; subst k; exact h text.isValidUTF8

/-- Strict UTF-8 accepts only the spelling it produces. -/
theorem utf8_canonical : utf8.Canonical := fun bytes text h _ => by
  rw [(utf8_decode_eq_some_iff bytes text).mp h]; rfl

/-- **Domain witness**: the decoder accepts exactly well-formed UTF-8. -/
theorem utf8_dom_iff (bytes : Bytes) : utf8.Dom bytes ↔ bytes.IsUtf8 := by
  rw [Bytes.isUtf8_iff_isValidUTF8]
  constructor
  · rintro ⟨text, h⟩
    rw [(utf8_decode_eq_some_iff bytes text).mp h]; exact text.isValidUTF8
  · intro h
    exact ⟨String.ofByteArray bytes.data h, (utf8_decode_eq_some_iff _ _).mpr rfl⟩

/-- **Image witness**: the encoder produces exactly well-formed UTF-8. -/
theorem utf8_image_iff (bytes : Bytes) : utf8.Image bytes ↔ bytes.IsUtf8 :=
  ((Codec.canonical_iff_dom_iff_image utf8).mp utf8_canonical bytes).symm.trans (utf8_dom_iff bytes)

/-- **Reflection witness**: a PER on text, pulled back to bytes, relates two
well-formed byte strings exactly when their texts are related. -/
theorem utf8_pullPER_rel (R : PER String) (s t : String) :
    (utf8.pullPER R).rel ⟨s.toUTF8⟩ ⟨t.toUTF8⟩ ↔ R.rel s t :=
  Decoder.pullPER_rel_of_decode utf8.toDecoder R ((utf8_decode_eq_some_iff _ _).mpr rfl)
    ((utf8_decode_eq_some_iff _ _).mpr rfl)

/-- Ill-formed bytes are outside every PER pulled back from text. -/
theorem utf8_pullPER_not_dom (R : PER String) {bytes : Bytes} (h : ¬ bytes.IsUtf8) :
    ¬ (utf8.pullPER R).Dom bytes := by
  rw [Decoder.pullPER_dom_iff]
  rintro ⟨text, k, _⟩
  exact h ((utf8_dom_iff bytes).mp ⟨text, k⟩)

/-- Image and direct pullback agree for UTF-8. -/
theorem utf8_pullPER_eq_pushPER (R : PER String) : utf8.pullPER R = utf8.pushPER R :=
  Codec.pullPER_eq_pushPER_of_canonical utf8_canonical R

/-- Text formats reindexed to bytes generate the pullback of their PER. -/
theorem utf8_generated_eq_direct {α : Type} (E : EncRel String α) :
    PER.ofRelation (utf8.pullRel E) = utf8.pullPER (PER.ofRelation E) :=
  utf8.generated_eq_direct E (utf8.covers_of_encodesOn fun _ _ => utf8_total trivial)

/-- Byte PERs pulled back from text represent the same set as the text PER. -/
noncomputable def utf8PullIso (R : PER String) :
    CategoryTheory.Iso (C := PerCat) ⟨Bytes, utf8.pullPER R⟩ ⟨String, R⟩ :=
  utf8.pullPERIso R (utf8.covers_of_encodesOn fun _ _ => utf8_total trivial)

/-- Strict UTF-8 on the list view of bytes. -/
def utf8List : Codec (List UInt8) String :=
  (Codec.ofEquiv bytesListEquiv.symm).comp utf8

theorem utf8List_canonical : utf8List.Canonical :=
  Codec.comp_canonicalOn (Codec.ofEquiv_canonical _) utf8_canonical

theorem utf8List_dom_iff (bytes : List UInt8) : utf8List.Dom bytes ↔ Utf8.IsWellFormed bytes := by
  change (∃ text, utf8.decode (Bytes.ofList bytes) = some text) ↔ _
  rw [← Decoder.Dom, utf8_dom_iff, Bytes.IsUtf8, Bytes.toList_ofList]
end Silmaril.Formats.Transport
