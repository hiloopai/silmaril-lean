module
public import Silmaril.Formats.Transport.Defs
import Silmaril.Proofs.Formats.Transport.Thms

/-!
# Laws of transport along partial codecs

Proofs longer than a few lines are in `Silmaril.Proofs.Formats.Transport.Thms`.
-/
@[expose] public section
namespace Silmaril.Formats.Transport
open CategoryTheory

variable {Outer Mid Inner σ τ α : Type}

namespace Codec

@[ext] theorem ext {c d : Codec Outer Inner} (hd : c.decode = d.decode) (he : c.encode = d.encode) :
    c = d := by
  cases c; cases d; cases hd; cases he; rfl

theorem image_dom (c : Codec Outer Inner) {s : Outer} (h : c.Image s) : c.Dom s :=
  let ⟨a, ha⟩ := h; ⟨a, c.decode_encode ha⟩

theorem decode_encode_iff_of_canonical {c : Codec Outer Inner} (h : c.Canonical) (s : Outer)
    (a : Inner) : c.decode s = some a ↔ c.encode a = some s :=
  ⟨fun k => h k trivial, fun k => c.decode_encode k⟩

/-- Canonicity says exactly that the accepted and produced spellings agree. -/
theorem canonical_iff_dom_iff_image (c : Codec Outer Inner) :
    c.Canonical ↔ ∀ s, c.Dom s ↔ c.Image s :=
  Proofs.Formats.Transport.canonical_iff_dom_iff_image c

theorem encodeRel_le_decodeRel (c : Codec Outer Inner) (s : Outer) (a : Inner)
    (h : c.encodeRel s a) : c.decodeRel s a := c.decode_encode h

theorem decodeRel_functional (c : Codec Outer Inner) : c.decodeRel.Functional :=
  EncRel.ofDecoder_functional c.decode

@[simp] theorem id_comp (c : Codec Outer Inner) : (Codec.id Outer).comp c = c := by
  apply Codec.ext <;> funext x <;> simp [comp, Codec.id]

@[simp] theorem comp_id (c : Codec Outer Inner) : c.comp (Codec.id Inner) = c := by
  apply Codec.ext <;> funext x <;> simp [comp, Codec.id]

theorem comp_assoc {W : Type} (c₁ : Codec W Outer) (c₂ : Codec Outer Mid) (c₃ : Codec Mid Inner) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  apply Codec.ext <;> funext x <;> simp [comp, Option.bind_assoc]

theorem comp_canonicalOn {outer : Codec Outer Mid} {inner : Codec Mid Inner} {P : Inner → Prop}
    (ho : outer.Canonical) (hi : inner.CanonicalOn P) : (outer.comp inner).CanonicalOn P :=
  Proofs.Formats.Transport.comp_canonicalOn ho hi

theorem comp_encodesOn {outer : Codec Outer Mid} {inner : Codec Mid Inner} {P : Inner → Prop}
    (ho : outer.Total) (hi : inner.EncodesOn P) : (outer.comp inner).EncodesOn P :=
  Proofs.Formats.Transport.comp_encodesOn ho hi

theorem ofTotal_total (decode : Outer → Option Inner) (encode : Inner → Outer)
    (h : ∀ a, decode (encode a) = some a) : (ofTotal decode encode h).Total :=
  fun a _ => ⟨encode a, rfl⟩

theorem ofEquiv_canonical (e : Outer ≃ Inner) : (ofEquiv e).Canonical := by
  intro s a h _
  cases Option.some.inj h
  exact congrArg some (e.symm_apply_apply s)

/-! ## Direct pullback of PERs -/

/-- The direct pullback reflects and preserves the inner PER on decoded values. -/
theorem pullPER_rel_of_decode (c : Codec Outer Inner) (R : PER Inner) {s t : Outer} {a b : Inner}
    (hs : c.decode s = some a) (ht : c.decode t = some b) :
    (c.pullPER R).rel s t ↔ R.rel a b :=
  Proofs.Formats.Transport.pullPER_rel_of_decode c R hs ht

/-- Inputs the decoder rejects are outside the domain. -/
theorem pullPER_dom_iff (c : Codec Outer Inner) (R : PER Inner) (s : Outer) :
    (c.pullPER R).Dom s ↔ ∃ a, c.decode s = some a ∧ R.Dom a :=
  Proofs.Formats.Transport.pullPER_dom_iff c R s

theorem not_pullPER_dom_of_decode_none (c : Codec Outer Inner) (R : PER Inner) {s : Outer}
    (h : c.decode s = none) : ¬ (c.pullPER R).Dom s := by
  rw [pullPER_dom_iff]; rintro ⟨a, ha, _⟩; simp [h] at ha

theorem pullPER_id (R : PER α) : (Codec.id α).pullPER R = R :=
  Proofs.Formats.Transport.pullPER_id R

theorem pullPER_comp (outer : Codec Outer Mid) (inner : Codec Mid Inner) (R : PER Inner) :
    (outer.comp inner).pullPER R = outer.pullPER (inner.pullPER R) :=
  Proofs.Formats.Transport.pullPER_comp outer inner R

theorem pullPER_mono (c : Codec Outer Inner) {R S : PER Inner} (h : R ≤ S) :
    c.pullPER R ≤ c.pullPER S :=
  Proofs.Formats.Transport.pullPER_mono c h

theorem decodePull_encode_pullPER_le (c : Codec Outer Inner) (R : PER Inner) :
    (c.pullPER R).decodePull c.encode ≤ R :=
  Proofs.Formats.Transport.decodePull_encode_pullPER_le c R

/-- Pulling back along the decoder and then the encoder is the identity on PERs
whose supported values all encode. -/
theorem decodePull_encode_pullPER (c : Codec Outer Inner) (R : PER Inner)
    (h : c.EncodesOn R.Dom) : (c.pullPER R).decodePull c.encode = R :=
  Proofs.Formats.Transport.decodePull_encode_pullPER c R h

/-! ## Image of PERs -/

theorem pushPER_rel_of_encode (c : Codec Outer Inner) (R : PER Inner) {s t : Outer} {a b : Inner}
    (hs : c.encode a = some s) (ht : c.encode b = some t) :
    (c.pushPER R).rel s t ↔ R.rel a b :=
  Proofs.Formats.Transport.pushPER_rel_of_encode c R hs ht

theorem pushPER_le_pullPER (c : Codec Outer Inner) (R : PER Inner) :
    c.pushPER R ≤ c.pullPER R :=
  Proofs.Formats.Transport.pushPER_le_pullPER c R

/-- Image and direct pullback agree exactly when the codec is canonical on the
supported values. Non-canonical accepted spellings separate them. -/
theorem pullPER_eq_pushPER_iff (c : Codec Outer Inner) (R : PER Inner) :
    c.pullPER R = c.pushPER R ↔ c.CanonicalOn R.Dom :=
  Proofs.Formats.Transport.pullPER_eq_pushPER_iff c R

theorem pullPER_eq_pushPER_of_canonical {c : Codec Outer Inner} (h : c.Canonical) (R : PER Inner) :
    c.pullPER R = c.pushPER R :=
  (pullPER_eq_pushPER_iff c R).mpr fun _ _ k _ => h k trivial

theorem pushPER_id (R : PER α) : (Codec.id α).pushPER R = R :=
  Proofs.Formats.Transport.pushPER_id R

theorem pushPER_comp (outer : Codec Outer Mid) (inner : Codec Mid Inner) (R : PER Inner) :
    (outer.comp inner).pushPER R = outer.pushPER (inner.pushPER R) :=
  Proofs.Formats.Transport.pushPER_comp outer inner R

/-! ## Represented sets -/

/-- A supported outer value has a decoding. -/
theorem decode_isSome_of_dom (c : Codec Outer Inner) {R : PER Inner} {s : Outer}
    (h : (c.pullPER R).Dom s) : (c.decode s).isSome := by
  obtain ⟨a, ha, _⟩ := (pullPER_dom_iff c R s).mp h
  simp [ha]

/-- The decoder as a map of supported representations. -/
def decodeMap (c : Codec Outer Inner) (R : PER Inner) : PER.Map (c.pullPER R) R where
  fn x := ⟨(c.decode x.val).get (c.decode_isSome_of_dom x.property), by
    obtain ⟨a, ha, h⟩ := (pullPER_dom_iff c R x.val).mp x.property
    simpa [ha] using h⟩
  respects x y h := by
    rwa [← pullPER_rel_of_decode c R (Option.some_get _).symm (Option.some_get _).symm]

/-- Under `EncodesOn`, the encoder as a map of supported representations. -/
def encodeMap (c : Codec Outer Inner) (R : PER Inner) (h : c.EncodesOn R.Dom) :
    PER.Map R (c.pullPER R) where
  fn x := ⟨(c.encode x.val).get (by obtain ⟨s, hs⟩ := h x.property; simp [hs]), by
    rw [pullPER_dom_iff]
    exact ⟨x.val, c.decode_encode (Option.some_get _).symm, x.property⟩⟩
  respects x y k := by
    rwa [pullPER_rel_of_decode c R (c.decode_encode (Option.some_get _).symm)
      (c.decode_encode (Option.some_get _).symm)]

theorem decodeMap_quotient_injective (c : Codec Outer Inner) (R : PER Inner) :
    Function.Injective (c.decodeMap R).quotient := by
  intro p q
  induction p using Quotient.inductionOn with | _ x =>
  induction q using Quotient.inductionOn with | _ y =>
  intro h
  apply Quotient.sound
  change (c.pullPER R).rel x.val y.val
  rw [pullPER_rel_of_decode c R (Option.some_get _).symm (Option.some_get _).symm]
  exact Quotient.exact h

/-- When every supported value encodes, the direct pullback represents the same
set as the inner PER. Without that hypothesis the map is only injective
(`decodeMap_quotient_injective`). -/
def pullQuotientEquiv (c : Codec Outer Inner) (R : PER Inner) (h : c.EncodesOn R.Dom) :
    (c.pullPER R).Quotient ≃ R.Quotient where
  toFun := (c.decodeMap R).quotient
  invFun := (c.encodeMap R h).quotient
  left_inv q := by
    induction q using Quotient.inductionOn with | _ x =>
    apply Quotient.sound
    exact (pullPER_rel_of_decode c R (c.decode_encode (Option.some_get _).symm)
      (Option.some_get _).symm).mpr ((c.decodeMap R).fn x).property
  right_inv q := by
    induction q using Quotient.inductionOn with | _ x =>
    apply Quotient.sound
    have key : ((c.decodeMap R).fn ((c.encodeMap R h).fn x)).val = x.val :=
      Option.some.inj ((Option.some_get _).trans (c.decode_encode (Option.some_get _).symm))
    change R.rel _ x.val
    rw [key]; exact x.property

/-- The same statement in `PerCat`: the reindexed presentation is isomorphic to
the original one. -/
def pullPERIso (c : Codec Outer Inner) (R : PER Inner) (h : c.EncodesOn R.Dom) :
    Iso (C := PerCat) ⟨Outer, c.pullPER R⟩ ⟨Inner, R⟩ :=
  InducedCategory.isoMk (c.pullQuotientEquiv R h).toIso

/-! ## Reindexing relations -/

theorem pushRel_le_pullRel (c : Codec Outer Inner) (E : EncRel Inner α) (s : Outer) (a : α)
    (h : c.pushRel E s a) : c.pullRel E s a :=
  Proofs.Formats.Transport.pushRel_le_pullRel c E s a h

theorem pullRel_eq_pushRel_iff (c : Codec Outer Inner) (E : EncRel Inner α) :
    c.pullRel E = c.pushRel E ↔ c.CanonicalOn E.Encodable :=
  Proofs.Formats.Transport.pullRel_eq_pushRel_iff c E

theorem pullRel_comp (outer : Codec Outer Mid) (inner : Codec Mid Inner) (E : EncRel Inner α) :
    (outer.comp inner).pullRel E = outer.pullRel (inner.pullRel E) :=
  Proofs.Formats.Transport.pullRel_comp outer inner E

theorem pushRel_comp (outer : Codec Outer Mid) (inner : Codec Mid Inner) (E : EncRel Inner α) :
    (outer.comp inner).pushRel E = outer.pushRel (inner.pushRel E) :=
  Proofs.Formats.Transport.pushRel_comp outer inner E

theorem pullRel_functional (c : Codec Outer Inner) {E : EncRel Inner α} (h : E.Functional) :
    (c.pullRel E).Functional :=
  h.pullPartial c.decode

/-- Reindexing along the decoder is functorial in the codec. -/
def pullFormatComp (outer : Codec Outer Mid) (inner : Codec Mid Inner) :
    (outer.comp inner).pullFormat ≅ inner.pullFormat ⋙ outer.pullFormat :=
  NatIso.ofComponents (fun X =>
    { hom := ⟨_root_.id, fun s a k =>
        Eq.mp (congrArg (fun E : EncRel _ _ => E s a) (pullRel_comp outer inner X.rel)) k⟩
      inv := ⟨_root_.id, fun s a k =>
        Eq.mpr (congrArg (fun E : EncRel _ _ => E s a) (pullRel_comp outer inner X.rel)) k⟩ })
    (fun _ => rfl)

def pullFormatId (σ : Type) : (Codec.id σ).pullFormat ≅ 𝟭 (EncCat σ) :=
  NatIso.ofComponents (fun X =>
    { hom := ⟨_root_.id, by rintro s a ⟨t, ht, k⟩; cases ht; exact k⟩
      inv := ⟨_root_.id, fun s a k => ⟨s, rfl, k⟩⟩ })
    (fun _ => rfl)

/-- Encoder spellings are decoder spellings, naturally in the format. -/
def pushToPull (c : Codec Outer Inner) : c.pushFormat ⟶ c.pullFormat where
  app X := ⟨_root_.id, fun s a k => c.pushRel_le_pullRel X.rel s a k⟩

/-- For a canonical codec the two reindexings are isomorphic. -/
def pushPullIso (c : Codec Outer Inner) (h : c.Canonical) : c.pushFormat ≅ c.pullFormat :=
  NatIso.ofComponents (fun X =>
    { hom := (c.pushToPull).app X
      inv := ⟨_root_.id, fun s a k => Eq.mp (congrArg (fun E : EncRel _ _ => E s a)
        ((pullRel_eq_pushRel_iff c X.rel).mpr fun _ _ k _ => h k trivial)) k⟩ })
    (fun _ => rfl)

end Codec

/-! ## Generated versus direct PERs -/

/-- The PER generated after reindexing along `g` is the direct pullback of the
PER generated by `E` *restricted to the image of `g`*. -/
theorem generated_rel_iff (g : σ → Option τ) (E : EncRel τ α) (s s' : σ) :
    (PER.ofRelation (E.pullPartial g)).rel s s' ↔
      ((PER.ofRelation (E.restrictCarrier (InRange g))).decodePull g).rel s s' :=
  Proofs.Formats.Transport.generated_rel_iff g E s s'

theorem generated_le_direct (g : σ → Option τ) (E : EncRel τ α) :
    PER.ofRelation (E.pullPartial g) ≤ (PER.ofRelation E).decodePull g :=
  Proofs.Formats.Transport.generated_le_direct g E

theorem generated_eq_direct_of (g : σ → Option τ) (E : EncRel τ α)
    (h : ∀ t t', InRange g t → InRange g t' → E.per t t' →
      (E.restrictCarrier (InRange g)).per t t') :
    PER.ofRelation (E.pullPartial g) = (PER.ofRelation E).decodePull g :=
  Proofs.Formats.Transport.generated_eq_direct_of g E h

/-- Functional (unambiguous) formats need no closure, so the two agree. -/
theorem generated_eq_direct_of_functional (g : σ → Option τ) {E : EncRel τ α}
    (hE : E.Functional) :
    PER.ofRelation (E.pullPartial g) = (PER.ofRelation E).decodePull g :=
  Proofs.Formats.Transport.generated_eq_direct_of_functional g hE

/-- If every spelling of `E` is in the image of `g`, the two agree. -/
theorem generated_eq_direct_of_inRange (g : σ → Option τ) (E : EncRel τ α)
    (h : ∀ t, E.Encodable t → InRange g t) :
    PER.ofRelation (E.pullPartial g) = (PER.ofRelation E).decodePull g :=
  Proofs.Formats.Transport.generated_eq_direct_of_inRange g E h

/-- For a codec, encoding every spelling of `E` suffices. -/
theorem Codec.generated_eq_direct (c : Codec Outer Inner) (E : EncRel Inner α)
    (h : c.EncodesOn E.Encodable) :
    PER.ofRelation (c.pullRel E) = c.pullPER (PER.ofRelation E) :=
  generated_eq_direct_of_inRange c.decode E fun _ ht =>
    let ⟨s, hs⟩ := h ht; ⟨s, c.decode_encode hs⟩

/-- The natural comparison from the generated PER after reindexing to the direct
pullback of the generated PER. Its components are identity on carriers. -/
def pullComparison (g : σ → Option τ) : generatedPullPER g ⟶ directPullPER g where
  app X := InducedCategory.homMk (TypeCat.ofHom (PER.Map.quotient
    (PER.Map.ofSub (generated_le_direct g X.rel))))
  naturality _ _ _ := by
    apply InducedCategory.hom_ext
    ext q
    induction q using Quotient.inductionOn with
    | _ x => rfl

/-- The comparison is invertible at every format whose PERs agree. -/
theorem pullComparison_isIso (g : σ → Option τ) (X : EncCat τ)
    (h : PER.ofRelation (X.rel.pullPartial g) = (PER.ofRelation X.rel).decodePull g) :
    IsIso ((pullComparison g).app X) := by
  refine ⟨InducedCategory.homMk (TypeCat.ofHom (PER.Map.quotient
    (PER.Map.ofSub (S := PER.ofRelation (X.rel.pullPartial g))
    (by rw [h]; exact fun _ _ k => k)))), ?_, ?_⟩ <;>
  · apply InducedCategory.hom_ext
    ext q
    induction q using Quotient.inductionOn with
    | _ x => rfl

end Silmaril.Formats.Transport

/-! ## Faithfulness, and fullness on supported formats -/
namespace Silmaril.Formats.Transport
open CategoryTheory
variable {σ τ Outer Inner : Type}

/-- Reindexing keeps the map on abstract syntax, so it is faithful. -/
instance (g : σ → Option τ) : (pullPartialFunctor g).Faithful where
  map_injective {X Y} _ _ h := EncCat.hom_ext
    (congrArg (fun f : (pullPartialFunctor g).obj X ⟶ (pullPartialFunctor g).obj Y => f.fn) h)

instance (g : τ → Option σ) : (pushPartialFunctor g).Faithful where
  map_injective {X Y} _ _ h := EncCat.hom_ext
    (congrArg (fun f : (pushPartialFunctor g).obj X ⟶ (pushPartialFunctor g).obj Y => f.fn) h)

/-- Formats all of whose spellings lie in the image of `g`. -/
def supportedBy (g : σ → Option τ) : ObjectProperty (EncCat τ) :=
  fun X => ∀ t a, X.rel t a → InRange g t

/-- A map of reindexed formats out of a supported format is already a map of
the original formats: no spelling is lost by reindexing. -/
def preimageOfSupported (g : σ → Option τ) {X Y : EncCat τ} (hX : supportedBy g X)
    (f : (pullPartialFunctor g).obj X ⟶ (pullPartialFunctor g).obj Y) : X ⟶ Y :=
  ⟨f.fn, fun t a k => by
    obtain ⟨s, hs⟩ := hX t a k
    obtain ⟨t', ht', k'⟩ := f.preserves s a ⟨t, hs, k⟩
    rw [hs] at ht'; cases ht'; exact k'⟩

/-- On supported formats, reindexing is fully faithful. -/
def supportedFullyFaithful (g : σ → Option τ) :
    ((supportedBy g).ι ⋙ pullPartialFunctor g).FullyFaithful where
  preimage {X _} f := ObjectProperty.homMk (preimageOfSupported g X.property f)
  map_preimage _ := rfl
  preimage_map _ := rfl

instance (g : σ → Option τ) : ((supportedBy g).ι ⋙ pullPartialFunctor g).Full :=
  (supportedFullyFaithful g).full

/-- For a codec, encoding every spelling of a format makes it supported. -/
theorem Codec.supportedBy_of_encodesOn (c : Codec Outer Inner) {X : EncCat Inner}
    (h : c.EncodesOn X.rel.Encodable) : supportedBy c.decode X := fun _ a k =>
  let ⟨s, hs⟩ := h ⟨a, k⟩; ⟨s, c.decode_encode hs⟩

/-- A total codec supports every format, so `pullFormat` is fully faithful. -/
def Codec.pullFormatFullyFaithful (c : Codec Outer Inner) (h : c.Total) :
    c.pullFormat.FullyFaithful where
  preimage f := preimageOfSupported c.decode
    (c.supportedBy_of_encodesOn fun _ _ => h trivial) f
  map_preimage _ := rfl
  preimage_map _ := rfl

end Silmaril.Formats.Transport
