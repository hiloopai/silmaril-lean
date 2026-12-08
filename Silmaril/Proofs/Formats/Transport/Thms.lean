module

public import Silmaril.Formats.Transport.Defs
import Silmaril.Formats.PER.Thms

public section

namespace Silmaril.Proofs.Formats.Transport

open Silmaril.Formats
open Silmaril.Formats.Transport

variable {Outer Mid Inner σ τ α : Type}

/-! ## Codecs -/

theorem canonical_iff_dom_iff_image (c : Codec Outer Inner) :
    c.Canonical ↔ ∀ s, c.Dom s ↔ c.Image s := by
  constructor
  · intro h s
    refine ⟨fun ⟨a, ha⟩ => ⟨a, h ha trivial⟩, fun ⟨a, ha⟩ => ⟨a, c.decode_encode ha⟩⟩
  · intro h s a ha _
    obtain ⟨b, hb⟩ := (h s).mp ⟨a, ha⟩
    have hab : b = a := Option.some.inj ((c.decode_encode hb).symm.trans ha)
    exact hab ▸ hb

theorem comp_canonicalOn {outer : Codec Outer Mid} {inner : Codec Mid Inner} {P : Inner → Prop}
    (ho : outer.Canonical) (hi : inner.CanonicalOn P) : (outer.comp inner).CanonicalOn P := by
  intro s a h hp
  obtain ⟨m, hm, ha⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨m, hi ha hp, ho hm trivial⟩

theorem comp_encodesOn {outer : Codec Outer Mid} {inner : Codec Mid Inner} {P : Inner → Prop}
    (ho : outer.Total) (hi : inner.EncodesOn P) : (outer.comp inner).EncodesOn P := by
  intro a hp
  obtain ⟨m, hm⟩ := hi hp
  obtain ⟨s, hs⟩ := ho (a := m) trivial
  exact ⟨s, Option.bind_eq_some_iff.mpr ⟨m, hm, hs⟩⟩

/-! ## Direct pullback of PERs -/

theorem pullPER_rel_of_decode (c : Decoder Outer Inner) (R : PER Inner) {s t : Outer} {a b : Inner}
    (hs : c.decode s = some a) (ht : c.decode t = some b) :
    (c.pullPER R).rel s t ↔ R.rel a b := by
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    rw [hs] at ha; rw [ht] at hb
    cases ha; cases hb; exact h
  · exact fun h => ⟨a, b, hs, ht, h⟩

theorem pullPER_dom_iff (c : Decoder Outer Inner) (R : PER Inner) (s : Outer) :
    (c.pullPER R).Dom s ↔ ∃ a, c.decode s = some a ∧ R.Dom a := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rw [ha] at hb; cases hb; exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, a, ha, ha, h⟩

theorem pullPER_comp (outer : Decoder Outer Mid) (inner : Decoder Mid Inner) (R : PER Inner) :
    (outer.comp inner).pullPER R = outer.pullPER (inner.pullPER R) := by
  apply PER.ext
  intro s t
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    obtain ⟨m, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨n, hn, hb⟩ := Option.bind_eq_some_iff.mp hb
    exact ⟨m, n, hm, hn, a, b, ha, hb, h⟩
  · rintro ⟨m, n, hm, hn, a, b, ha, hb, h⟩
    exact ⟨a, b, Option.bind_eq_some_iff.mpr ⟨m, hm, ha⟩,
      Option.bind_eq_some_iff.mpr ⟨n, hn, hb⟩, h⟩

theorem pullPER_id (R : PER α) : (Decoder.id α).pullPER R = R := by
  apply PER.ext
  intro s t
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    cases ha; cases hb; exact h
  · exact fun h => ⟨s, t, rfl, rfl, h⟩

theorem pullPER_mono (c : Decoder Outer Inner) {R S : PER Inner} (h : R ≤ S) :
    c.pullPER R ≤ c.pullPER S := by
  rintro s t ⟨a, b, ha, hb, k⟩
  exact ⟨a, b, ha, hb, h k⟩

/-! ## Image of PERs -/

theorem pushPER_rel_of_encode (c : Codec Outer Inner) (R : PER Inner) {s t : Outer} {a b : Inner}
    (hs : c.encode a = some s) (ht : c.encode b = some t) :
    (c.pushPER R).rel s t ↔ R.rel a b := by
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    have ha' : a' = a := Option.some.inj
      ((c.decode_encode ha).symm.trans (c.decode_encode hs))
    have hb' : b' = b := Option.some.inj
      ((c.decode_encode hb).symm.trans (c.decode_encode ht))
    subst ha' hb'; exact h
  · exact fun h => ⟨a, b, hs, ht, h⟩

theorem pushPER_le_pullPER (c : Codec Outer Inner) (R : PER Inner) :
    c.pushPER R ≤ c.pullPER R := by
  rintro s t ⟨a, b, ha, hb, h⟩
  exact ⟨a, b, c.decode_encode ha, c.decode_encode hb, h⟩

theorem pullPER_eq_pushPER_iff (c : Codec Outer Inner) (R : PER Inner) :
    c.pullPER R = c.pushPER R ↔ c.CanonicalOn R.Dom := by
  constructor
  · intro h s a hs ha
    have hp : (c.pushPER R).rel s s := h ▸ (⟨a, a, hs, hs, ha⟩ : (c.pullPER R).rel s s)
    obtain ⟨b, _, hb, _, _⟩ := hp
    have hab : b = a := Option.some.inj ((c.decode_encode hb).symm.trans hs)
    exact hab ▸ hb
  · intro h
    apply le_antisymm _ (pushPER_le_pullPER c R)
    rintro s t ⟨a, b, ha, hb, k⟩
    exact ⟨a, b, h ha (R.dom_left k), h hb (R.dom_right k), k⟩

theorem pushPER_id (R : PER α) : (Codec.id α).pushPER R = R := by
  apply PER.ext
  intro s t
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    cases ha; cases hb; exact h
  · exact fun h => ⟨s, t, rfl, rfl, h⟩

theorem pushPER_comp (outer : Codec Outer Mid) (inner : Codec Mid Inner) (R : PER Inner) :
    (outer.comp inner).pushPER R = outer.pushPER (inner.pushPER R) := by
  apply PER.ext
  intro s t
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    obtain ⟨m, hm, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨n, hn, hb⟩ := Option.bind_eq_some_iff.mp hb
    exact ⟨m, n, ha, hb, a, b, hm, hn, h⟩
  · rintro ⟨m, n, hm, hn, a, b, ha, hb, h⟩
    exact ⟨a, b, Option.bind_eq_some_iff.mpr ⟨m, ha, hm⟩,
      Option.bind_eq_some_iff.mpr ⟨n, hb, hn⟩, h⟩

/-- Pulling the direct pullback back along the encoder recovers `R` exactly
when every supported value has an encoding. -/
theorem decodePull_encode_pullPER (c : Codec Outer Inner) (R : PER Inner)
    (h : c.EncodesOn R.Dom) : (c.pullPER R).decodePull c.encode = R := by
  apply PER.ext
  intro a b
  constructor
  · rintro ⟨s, t, hs, ht, k⟩
    exact (pullPER_rel_of_decode c.toDecoder R (c.decode_encode hs) (c.decode_encode ht)).mp k
  · intro k
    obtain ⟨s, hs⟩ := h (R.dom_left k)
    obtain ⟨t, ht⟩ := h (R.dom_right k)
    exact ⟨s, t, hs, ht, a, b, c.decode_encode hs, c.decode_encode ht, k⟩

theorem decodePull_encode_pullPER_le (c : Codec Outer Inner) (R : PER Inner) :
    (c.pullPER R).decodePull c.encode ≤ R := by
  rintro a b ⟨s, t, hs, ht, k⟩
  exact (pullPER_rel_of_decode c.toDecoder R (c.decode_encode hs) (c.decode_encode ht)).mp k

/-! ## Reindexing relations -/

theorem pushRel_le_pullRel (c : Codec Outer Inner) (E : EncRel Inner α) (s : Outer) (a : α)
    (h : c.pushRel E s a) : c.pullRel E s a := by
  obtain ⟨t, ht, k⟩ := h
  exact ⟨t, c.decode_encode ht, k⟩

theorem pullRel_eq_pushRel_iff (c : Codec Outer Inner) (E : EncRel Inner α) :
    c.pullRel E = c.pushRel E ↔ c.CanonicalOn E.Encodable := by
  constructor
  · intro h s t hs ⟨a, ha⟩
    have hp : c.pushRel E s a := h ▸ (⟨t, hs, ha⟩ : c.pullRel E s a)
    obtain ⟨t', ht', _⟩ := hp
    have : t' = t := Option.some.inj ((c.decode_encode ht').symm.trans hs)
    exact this ▸ ht'
  · intro h
    ext s a
    constructor
    · rintro ⟨t, ht, k⟩; exact ⟨t, h ht ⟨a, k⟩, k⟩
    · exact pushRel_le_pullRel c E s a

theorem pullRel_comp (outer : Decoder Outer Mid) (inner : Decoder Mid Inner) (E : EncRel Inner α) :
    (outer.comp inner).pullRel E = outer.pullRel (inner.pullRel E) := by
  ext s a
  constructor
  · rintro ⟨t, ht, k⟩
    obtain ⟨m, hm, ht⟩ := Option.bind_eq_some_iff.mp ht
    exact ⟨m, hm, t, ht, k⟩
  · rintro ⟨m, hm, t, ht, k⟩
    exact ⟨t, Option.bind_eq_some_iff.mpr ⟨m, hm, ht⟩, k⟩

theorem pushRel_comp (outer : Codec Outer Mid) (inner : Codec Mid Inner) (E : EncRel Inner α) :
    (outer.comp inner).pushRel E = outer.pushRel (inner.pushRel E) := by
  ext s a
  constructor
  · rintro ⟨t, ht, k⟩
    obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.mp ht
    exact ⟨m, hs, t, hm, k⟩
  · rintro ⟨m, hs, t, hm, k⟩
    exact ⟨t, Option.bind_eq_some_iff.mpr ⟨m, hm, hs⟩, k⟩

/-! ## Generated versus direct PERs -/

theorem generated_rel_iff (g : σ → Option τ) (E : EncRel τ α) (s s' : σ) :
    (PER.ofRelation (E.pullPartial g)).rel s s' ↔
      ((PER.ofRelation (E.restrictCarrier (InRange g))).decodePull g).rel s s' := by
  constructor
  · intro h
    induction h with
    | single k =>
      obtain ⟨a, ⟨t, ht, ha⟩, ⟨t', ht', ha'⟩⟩ := k
      exact ⟨t, t', ht, ht', .single ⟨a, ⟨⟨_, ht⟩, ha⟩, ⟨⟨_, ht'⟩, ha'⟩⟩⟩
    | tail _ k ih =>
      obtain ⟨t, t₁, ht, hu, hp⟩ := ih
      obtain ⟨a, ⟨t₂, hu', ha⟩, ⟨t', ht', ha'⟩⟩ := k
      rw [hu] at hu'; cases hu'
      exact ⟨t, t', ht, ht', .tail hp ⟨a, ⟨⟨_, hu⟩, ha⟩, ⟨⟨_, ht'⟩, ha'⟩⟩⟩
  · rintro ⟨t, t', ht, ht', hp⟩
    change Relation.TransGen _ t t' at hp
    induction hp generalizing s' with
    | single k =>
      obtain ⟨a, ⟨_, ha⟩, ⟨_, ha'⟩⟩ := k
      exact .single ⟨a, ⟨_, ht, ha⟩, ⟨_, ht', ha'⟩⟩
    | tail _ k ih =>
      obtain ⟨a, ⟨⟨s₁, hs₁⟩, ha⟩, ⟨_, ha'⟩⟩ := k
      exact .tail (ih s₁ hs₁) ⟨a, ⟨_, hs₁, ha⟩, ⟨_, ht', ha'⟩⟩

theorem generated_le_direct (g : σ → Option τ) (E : EncRel τ α) :
    PER.ofRelation (E.pullPartial g) ≤ (PER.ofRelation E).decodePull g := by
  intro s s' h
  obtain ⟨t, t', ht, ht', hp⟩ := (generated_rel_iff g E s s').mp h
  exact ⟨t, t', ht, ht', EncRel.per_mono (fun _ _ k => k.2) hp⟩

/-- Equality holds as soon as the direct pullback's chains can be routed
through the image of `g`. -/
theorem generated_eq_direct_of (g : σ → Option τ) (E : EncRel τ α)
    (h : ∀ t t', InRange g t → InRange g t' → E.per t t' →
      (E.restrictCarrier (InRange g)).per t t') :
    PER.ofRelation (E.pullPartial g) = (PER.ofRelation E).decodePull g := by
  apply le_antisymm (generated_le_direct g E)
  rintro s s' ⟨t, t', ht, ht', hp⟩
  exact (generated_rel_iff g E s s').mpr ⟨t, t', ht, ht', h t t' ⟨s, ht⟩ ⟨s', ht'⟩ hp⟩

theorem generated_eq_direct_of_functional (g : σ → Option τ) {E : EncRel τ α}
    (hE : E.Functional) :
    PER.ofRelation (E.pullPartial g) = (PER.ofRelation E).decodePull g := by
  apply generated_eq_direct_of
  intro t t' ht ht' hp
  rw [hE.per_eq_same] at hp
  obtain ⟨a, ha, ha'⟩ := hp
  exact .single ⟨a, ⟨ht, ha⟩, ⟨ht', ha'⟩⟩

theorem generated_eq_direct_of_inRange (g : σ → Option τ) (E : EncRel τ α)
    (h : ∀ t, E.Encodable t → InRange g t) :
    PER.ofRelation (E.pullPartial g) = (PER.ofRelation E).decodePull g := by
  apply generated_eq_direct_of
  intro t t' _ _ hp
  have hE : E.restrictCarrier (InRange g) = E := by
    ext u a
    exact ⟨fun k => k.2, fun k => ⟨h u ⟨a, k⟩, k⟩⟩
  rw [hE]; exact hp

end Silmaril.Proofs.Formats.Transport
