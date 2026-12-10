module

public import Silmaril.Formats.ValueChain.Defs
import Silmaril.Formats.JsonWire.Ast.Thms
import Silmaril.Formats.Cbor.Drisl.Number.Thms
import Silmaril.Formats.Cbor.Drisl.Convert.Thms
import Silmaril.Formats.Cbor.Drisl.Model.Thms
import Silmaril.Formats.Cbor.Drisl.Cid.Thms

public section

namespace Silmaril.Proofs.Formats.ValueChain

open Silmaril.Formats Silmaril.Formats.Cbor.Drisl Silmaril.Formats.ValueChain

section Traverse

variable {Key Key' In Out : Type}

theorem traverse_inverse {k₁ : Key → Option Key'} {s₁ : In → Option Out}
    {k₂ : Key' → Option Key} {s₂ : Out → Option In}
    (hk : ∀ a b, k₁ a = some b → k₂ b = some a) (hs : ∀ a b, s₁ a = some b → s₂ b = some a)
    {index : JsonIx} (x : RawSyn Key In index) :
    ∀ y, JsonWithBytes.traverse? k₁ s₁ x = some y → JsonWithBytes.traverse? k₂ s₂ y = some x := by
  induction x with
  | scalar v =>
    intro y h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [JsonWithBytes.traverse?, hs _ _ hw]
  | list _ ih | map _ ih =>
    intro y h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [JsonWithBytes.traverse?, ih _ hw]
  | nil | objNil =>
    intro y h
    cases Option.some.inj h
    rfl
  | cons _ _ ih tail =>
    intro y h
    simp only [JsonWithBytes.traverse?, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, hy⟩ := h
    cases Option.some.inj hy
    simp [JsonWithBytes.traverse?, ih _ ha, tail _ hb]
  | objCons key _ _ ih tail =>
    intro y h
    simp only [JsonWithBytes.traverse?, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff] at h
    obtain ⟨k, hk', a, ha, b, hb, hy⟩ := h
    cases Option.some.inj hy
    simp [JsonWithBytes.traverse?, hk _ _ hk', ih _ ha, tail _ hb]

theorem traverse_isSome_of_some {k₁ : Key → Option Key'} {s₁ : In → Option Out}
    {k₂ : Key' → Option Key} {s₂ : Out → Option In}
    (hk : ∀ a b, k₁ a = some b → (k₂ b).isSome) (hs : ∀ a b, s₁ a = some b → (s₂ b).isSome)
    {index : JsonIx} (x : RawSyn Key In index) :
    ∀ y, JsonWithBytes.traverse? k₁ s₁ x = some y → (JsonWithBytes.traverse? k₂ s₂ y).isSome := by
  induction x with
  | scalar v =>
    intro y h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hs _ _ hw)
    simp [JsonWithBytes.traverse?, hz]
  | list _ ih | map _ ih =>
    intro y h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (ih _ hw)
    simp [JsonWithBytes.traverse?, hz]
  | nil | objNil =>
    intro y h
    cases Option.some.inj h
    rfl
  | cons _ _ ih tail =>
    intro y h
    simp only [JsonWithBytes.traverse?, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, hy⟩ := h
    cases Option.some.inj hy
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (ih _ ha)
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp (tail _ hb)
    simp [JsonWithBytes.traverse?, hz, hz']
  | objCons key _ _ ih tail =>
    intro y h
    simp only [JsonWithBytes.traverse?, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff] at h
    obtain ⟨k, hk', a, ha, b, hb, hy⟩ := h
    cases Option.some.inj hy
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hk _ _ hk')
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (ih _ ha)
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp (tail _ hb)
    simp [JsonWithBytes.traverse?, hw, hz, hz']

end Traverse

theorem readScalar_showScalar {Link : Type} (x : Scalar Number Link) (y : JsonWire.Scalar JsonWire.Decimal)
    (h : showScalar? x = some y) : readScalar? y = some x := by
  cases x with
  | link => cases h
  | data d =>
    cases d with
    | bytes => cases h
    | null => cases h; rfl
    | bool => cases h; rfl
    | string s =>
      cases h
      simp [readScalar?, JsonWire.unitsString_stringUnits]
    | number n =>
      cases h
      simp [readScalar?, Number.readDecimal_toDecimal]

theorem showScalar_isSome {Link : Type} (y : JsonWire.Scalar JsonWire.Decimal) (x : Scalar Number Link)
    (h : readScalar? y = some x) : (showScalar? x).isSome := by
  rcases y with _ | (_ | _ | _)
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem jsonToDasl_daslToJson {Link : Type} {index : JsonIx}
    (value : RawSyn String (Scalar Number Link) index) (json : JsonWire.Syn JsonWire.Decimal index)
    (h : daslToJson? value = some json) : jsonToDasl? json = some value :=
  traverse_inverse (fun a b hab => by cases hab; exact JsonWire.unitsString_stringUnits a)
    readScalar_showScalar value json h

theorem daslToJson_isSome {Link : Type} {index : JsonIx}
    (json : JsonWire.Syn JsonWire.Decimal index) (value : RawSyn String (Scalar Number Link) index)
    (h : jsonToDasl? json = some value) : (daslToJson? value).isSome :=
  traverse_isSome_of_some (fun _ _ _ => rfl) showScalar_isSome json value h

theorem traverse_isSome_mono {Key Key' Key'' In Out Out' : Type}
    {k₁ : Key → Option Key'} {s₁ : In → Option Out} {k₂ : Key → Option Key''} {s₂ : In → Option Out'}
    (hk : ∀ a, (k₁ a).isSome → (k₂ a).isSome) (hs : ∀ a, (s₁ a).isSome → (s₂ a).isSome)
    {index : JsonIx} (x : RawSyn Key In index) :
    (JsonWithBytes.traverse? k₁ s₁ x).isSome → (JsonWithBytes.traverse? k₂ s₂ x).isSome := by
  induction x with
  | scalar v =>
    intro h
    simp only [JsonWithBytes.traverse?, Option.map_eq_map, Option.isSome_map] at h ⊢
    exact hs _ h
  | list _ ih | map _ ih =>
    intro h
    simp only [JsonWithBytes.traverse?, Option.map_eq_map, Option.isSome_map] at h ⊢
    exact ih h
  | nil | objNil => intro; rfl
  | cons _ _ ih tail =>
    intro h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    simp only [JsonWithBytes.traverse?, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff] at ha
    obtain ⟨a, ha, b, hb, _⟩ := ha
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (ih (by simp [ha]))
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp (tail (by simp [hb]))
    simp [JsonWithBytes.traverse?, hz, hz']
  | objCons key _ _ ih tail =>
    intro h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    simp only [JsonWithBytes.traverse?, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff] at ha
    obtain ⟨k, hk', a, ha, b, hb, _⟩ := ha
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hk key (by simp [hk']))
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (ih (by simp [ha]))
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp (tail (by simp [hb]))
    simp [JsonWithBytes.traverse?, hw, hz, hz']

theorem links_nil_of_jsonToDasl {Link : Type} {index : JsonIx}
    (json : JsonWire.Syn JsonWire.Decimal index) (value : RawSyn String (Scalar Number Link) index)
    (h : jsonToDasl? json = some value) : links value = [] := by
  rw [← removeLinks_isSome_iff]
  refine traverse_isSome_mono (fun _ _ => rfl) (fun a ha => ?_) value (daslToJson_isSome json value h)
  rcases a with _ | _
  · rfl
  · cases ha

theorem cborToDasl_daslToCbor {Link : Type} (cid : CidCodec Link) (value : Dasl Link)
    (readCid : ∀ link ∈ links value, cid.parse? (cid.bytes link) = some link)
    (unique : JsonWithBytes.uniqueKeys value = true) :
    cborToDasl? cid (daslToCbor cid value) = some value := by
  simp [cborToDasl?, interpretCbor?, daslToCbor, drisl_readModel_emit cid value readCid, unique]

theorem cborToDasl_spec {Link : Type} (cid : CidCodec Link) {item : CborItem} {value : Dasl Link}
    (h : cborToDasl? cid item = some value) :
    readModel? drislCbor cid item = some value ∧ JsonWithBytes.uniqueKeys value = true := by
  simp only [cborToDasl?, interpretCbor?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨tree, read, accepted⟩ := h
  split at accepted
  · cases Option.some.inj accepted
    exact ⟨read, by assumption⟩
  · cases accepted

theorem daslToCbor_cborToDasl {Link : Type} (cid : CidCodec Link)
    (reencodes : ∀ bytes link, cid.parse? bytes = some link → cid.bytes link = bytes)
    {item : CborItem} {value : Dasl Link} (h : cborToDasl? cid item = some value) :
    daslToCbor cid value = item :=
  drisl_emit_readModel cid reencodes (cborToDasl_spec cid h).1


end Silmaril.Proofs.Formats.ValueChain
