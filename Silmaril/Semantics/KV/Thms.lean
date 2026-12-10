module

public import Silmaril.Semantics.KV.Defs

/-! # Typed key–value store abstraction: theorems

Properties of codecs, KV lookup correctness composition, codec-mediated
correspondence lifting, and mutation simulation.
-/

@[expose] public section

namespace Silmaril.Semantics.KV

universe u v w

/-! ## Codec round-trip consequences -/

section CodecThms

variable {α : Type u} {β : Type v}

/-- A round-tripping codec is injective: if two values encode to the same
representation, the common decode witnesses equality. -/
theorem Codec.RoundTrip.injective {c : Codec α β} (hrt : c.RoundTrip) :
    c.Injective := by
  intro a₁ a₂ h
  have h₁ := hrt a₁
  have h₂ := hrt a₂
  rw [h] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)

/-- The identity codec round-trips. -/
theorem Codec.id_roundTrip : (Codec.id : Codec α α).RoundTrip :=
  fun _ => rfl

/-- The identity codec is injective. -/
theorem Codec.id_injective : (Codec.id : Codec α α).Injective :=
  fun _ _ h => h

/-- Composition of round-tripping codecs round-trips. -/
theorem Codec.comp_roundTrip {γ : Type w} {c₁ : Codec α β} {c₂ : Codec β γ}
    (h₁ : c₁.RoundTrip) (h₂ : c₂.RoundTrip) :
    (c₁.comp c₂).RoundTrip := by
  intro a
  simp [Codec.comp, h₂ (c₁.encode a), h₁ a]

/-- Composition of injective codecs is injective. -/
theorem Codec.comp_injective {γ : Type w} {c₁ : Codec α β} {c₂ : Codec β γ}
    (h₁ : c₁.Injective) (h₂ : c₂.Injective) :
    (c₁.comp c₂).Injective :=
  fun _ _ h => h₁ (h₂ h)

end CodecThms

/-! ## OrdCodec consequences -/

section OrdCodecThms

variable {K : Type u} {B : Type v} [LinearOrder K]

/-- A lawful ordered codec preserves strict ordering through encoding. -/
theorem OrdCodec.Lawful.encode_lt_iff {c : OrdCodec K B} (hc : c.Lawful)
    {k₁ k₂ : K} : c.cmp (c.encode k₁) (c.encode k₂) = .lt ↔ k₁ < k₂ := by
  rw [hc.agrees]
  exact compare_lt_iff_lt

/-- A lawful ordered codec preserves equality through encoding. -/
theorem OrdCodec.Lawful.encode_eq_iff {c : OrdCodec K B} (hc : c.Lawful)
    {k₁ k₂ : K} : c.cmp (c.encode k₁) (c.encode k₂) = .eq ↔ k₁ = k₂ := by
  rw [hc.agrees]
  exact compare_eq_iff_eq

end OrdCodecThms

/-! ## KVLookup correctness consequences -/

section KVLookupThms

variable {Rep : Type w} {K : Type u} {V : Type v}

/-- Two well-formed representations with the same contents give the same
lookup results. -/
theorem KVLookup.lookup_equiv (kv : KVLookup Rep K V)
    {r₁ r₂ : Rep} (hw₁ : kv.wf r₁) (hw₂ : kv.wf r₂)
    (heq : ∀ k, kv.contents r₁ k = kv.contents r₂ k) (k : K) :
    kv.lookup r₁ k = kv.lookup r₂ k := by
  rw [kv.lookup_correct r₁ hw₁, kv.lookup_correct r₂ hw₂, heq]

end KVLookupThms

/-! ## Mutation simulation -/

section MutationThms

variable {Rep : Type w} {K : Type u} {V : Type v} [DecidableEq K]

/-- After insert, the inserted key looks up to the inserted value. -/
theorem KVMutable.lookup_insert_eq (kv : KVMutable Rep K V)
    {r : Rep} (hw : kv.wf r) {k : K} {v : V} :
    kv.lookup (kv.insert r k v) k = some v := by
  rw [kv.lookup_correct _ (kv.insert_wf r hw k v), kv.insert_hit r hw]

/-- After insert, unaffected keys look up unchanged. -/
theorem KVMutable.lookup_insert_ne (kv : KVMutable Rep K V)
    {r : Rep} (hw : kv.wf r) {k k' : K} {v : V} (hne : k' ≠ k) :
    kv.lookup (kv.insert r k v) k' = kv.lookup r k' := by
  rw [kv.lookup_correct _ (kv.insert_wf r hw k v), kv.insert_frame r hw k v k' hne,
      ← kv.lookup_correct r hw]

/-- After delete, the deleted key looks up to `none`. -/
theorem KVMutable.lookup_delete_eq (kv : KVMutable Rep K V)
    {r : Rep} (hw : kv.wf r) {k : K} :
    kv.lookup (kv.delete r k) k = none := by
  rw [kv.lookup_correct _ (kv.delete_wf r hw k), kv.delete_hit r hw]

/-- After delete, unaffected keys look up unchanged. -/
theorem KVMutable.lookup_delete_ne (kv : KVMutable Rep K V)
    {r : Rep} (hw : kv.wf r) {k k' : K} (hne : k' ≠ k) :
    kv.lookup (kv.delete r k) k' = kv.lookup r k' := by
  rw [kv.lookup_correct _ (kv.delete_wf r hw k), kv.delete_frame r hw k k' hne,
      ← kv.lookup_correct r hw]

end MutationThms

/-! ## CodecKV: lifting codec-mediated lookup -/

section CodecKVThms

variable {Rep : Type w} {K : Type u} {V : Type v} {B : Type u} {C : Type v}

/-- A codec-mediated store with round-tripping codecs: decoding a successful
raw lookup recovers the logical value. -/
theorem CodecKV.decode_rawLookup {ckv : CodecKV Rep K V B C}
    (_hk : ckv.keyCodec.RoundTrip) (hv : ckv.valCodec.RoundTrip)
    {r : Rep} (hw : ckv.spec.wf r) {k : K} {v : V}
    (hcontents : ckv.spec.contents r k = some v) :
    (ckv.rawLookup r (ckv.keyCodec.encode k)).bind ckv.valCodec.decode = some v := by
  rw [ckv.rawLookup_correct r hw, hcontents, Option.map_some, Option.bind_some, hv v]

/-- A codec-mediated store: absence in the logical contents implies absence in
the raw lookup. -/
theorem CodecKV.rawLookup_none {ckv : CodecKV Rep K V B C}
    {r : Rep} (hw : ckv.spec.wf r) {k : K}
    (hcontents : ckv.spec.contents r k = none) :
    ckv.rawLookup r (ckv.keyCodec.encode k) = none := by
  rw [ckv.rawLookup_correct r hw, hcontents, Option.map_none]

/-- Construct a `KVLookup` from a `CodecKV` by composing raw lookup with
value decoding. Requires both codecs to round-trip. -/
def CodecKV.toKVLookup (ckv : CodecKV Rep K V B C)
    (_hk : ckv.keyCodec.RoundTrip) (hv : ckv.valCodec.RoundTrip) :
    KVLookup Rep K V where
  contents := ckv.spec.contents
  wf := ckv.spec.wf
  lookup r k := (ckv.rawLookup r (ckv.keyCodec.encode k)).bind ckv.valCodec.decode
  lookup_correct r hw k := by
    rw [ckv.rawLookup_correct r hw]
    cases ckv.spec.contents r k with
    | none => simp [Option.map_none]
    | some v => simp [Option.map_some, hv v]

end CodecKVThms

/-! ## Decoded lookup: invalid key vs absent key -/

section DecodedLookupThms

variable {Rep : Type w} {K : Type u} {V : Type v} {B : Type u} {C : Type v}

/-- `decodedLookup` on a valid encoding of a present key returns `.found`. -/
theorem CodecKV.decodedLookup_found {ckv : CodecKV Rep K V B C}
    (hrt : ckv.keyCodec.RoundTrip)
    {r : Rep} {k : K} {v : V}
    (hcontents : ckv.spec.contents r k = some v) :
    ckv.decodedLookup r (ckv.keyCodec.encode k) = .found k v := by
  simp [CodecKV.decodedLookup, hrt k, hcontents]

/-- `decodedLookup` on a valid encoding of an absent key returns `.absent`. -/
theorem CodecKV.decodedLookup_absent {ckv : CodecKV Rep K V B C}
    (hrt : ckv.keyCodec.RoundTrip)
    {r : Rep} {k : K}
    (hcontents : ckv.spec.contents r k = none) :
    ckv.decodedLookup r (ckv.keyCodec.encode k) = .absent k := by
  simp [CodecKV.decodedLookup, hrt k, hcontents]

/-- `decodedLookup` on bytes that don't decode returns `.invalidKey`. -/
theorem CodecKV.decodedLookup_invalidKey {ckv : CodecKV Rep K V B C}
    {r : Rep} {b : B}
    (hdec : ckv.keyCodec.decode b = none) :
    ckv.decodedLookup r b = .invalidKey := by
  simp [CodecKV.decodedLookup, hdec]

/-- `FullSpec` implies the basic `rawLookup_correct` when the codec
round-trips. This confirms `FullSpec` is strictly stronger. -/
theorem CodecKV.FullSpec.implies_rawLookup_correct {ckv : CodecKV Rep K V B C}
    (hfs : ckv.FullSpec) (hrt : ckv.keyCodec.RoundTrip) :
    ∀ r, ckv.spec.wf r → ∀ k,
      ckv.rawLookup r (ckv.keyCodec.encode k) =
        (ckv.spec.contents r k).map ckv.valCodec.encode :=
  fun r hw k => hfs.rawLookup_decode r hw _ k (hrt k)

/-- Under `FullSpec`, `rawLookup` returning `none` on a decodable key
means the logical key is absent — not that the bytes were invalid. -/
theorem CodecKV.FullSpec.rawLookup_none_means_absent {ckv : CodecKV Rep K V B C}
    (hfs : ckv.FullSpec) {r : Rep} (hw : ckv.spec.wf r)
    {b : B} {k : K} (hdec : ckv.keyCodec.decode b = some k)
    (hraw : ckv.rawLookup r b = none) :
    ckv.spec.contents r k = none := by
  have := hfs.rawLookup_decode r hw b k hdec
  rw [hraw] at this
  cases h : ckv.spec.contents r k with
  | none => rfl
  | some v => rw [h, Option.map_some] at this; exact absurd this (by simp)

/-- Under `FullSpec`, `rawLookup` returning `some` on a decodable key
means the logical key is present. -/
theorem CodecKV.FullSpec.rawLookup_some_means_found {ckv : CodecKV Rep K V B C}
    (hfs : ckv.FullSpec) (_hv : ckv.valCodec.RoundTrip)
    {r : Rep} (hw : ckv.spec.wf r)
    {b : B} {k : K} (hdec : ckv.keyCodec.decode b = some k)
    {c : C} (hraw : ckv.rawLookup r b = some c) :
    ∃ v, ckv.spec.contents r k = some v ∧ ckv.valCodec.encode v = c := by
  have := hfs.rawLookup_decode r hw b k hdec
  rw [hraw] at this
  cases h : ckv.spec.contents r k with
  | none => rw [h, Option.map_none] at this; exact absurd this (by simp)
  | some v => exact ⟨v, rfl, by rw [h, Option.map_some] at this; exact Option.some.inj this.symm⟩

end DecodedLookupThms

/-! ## Multimap flattening -/

section MultimapThms

variable {K : Type u} {Locator : Type v} {V : Type w} [DecidableEq Locator]

/-- Multimap flatten agrees with direct lookup. -/
theorem Multimap.flatten_eq (m : Multimap K Locator V) (k : K) (loc : Locator) :
    m.flatten (k, loc) = m.lookup? k loc := rfl

end MultimapThms

/-! ## KVRange soundness consequences -/

section KVRangeThms

variable {Rep : Type w} {K : Type u} {V : Type v} [LinearOrder K]

/-- An unbounded scan on a well-formed representation returns every entry
in the contents. -/
theorem KVRange.scan_unbounded_complete (kvr : KVRange Rep K V)
    {r : Rep} (hw : kvr.wf r) {k : K} {v : V}
    (hcontents : kvr.contents r k = some v) :
    (k, v) ∈ kvr.scan r none none :=
  kvr.scan_complete r hw none none k v hcontents (fun _ h => nomatch h) (fun _ h => nomatch h)

end KVRangeThms

/-! ## SparseState as a KVLookup -/

section SparseStateLookup

open Silmaril.Semantics.KV

/-- `SparseState K V` (the type `K → Option V`) is trivially a `KVLookup`:
contents and lookup are the same function, and every state is well-formed. -/
def sparseStateKVLookup (K : Type u) (V : Type u) : KVLookup (K → Option V) K V where
  contents s k := s k
  wf _ := True
  lookup s k := s k
  lookup_correct _ _ _ := rfl

end SparseStateLookup

/-! ## OrderedContents: lifting to KVLookup and KVRange -/

section OrderedContentsThms

variable {Rep : Type w} {K : Type u} {V : Type v} [LinearOrder K]

/-- An ordered-contents store immediately gives a `KVLookup`: lookup
walks the entry list via `contents_mem`. -/
def OrderedContents.toKVLookup (oc : OrderedContents Rep K V) :
    KVLookup Rep K V where
  contents := oc.contents
  wf := oc.wf
  lookup := oc.contents
  lookup_correct _ _ _ := rfl

/-- An ordered-contents store gives a `KVRange`: scan by filtering the
entry list, inheriting ordering, soundness and completeness from the
membership↔contents equivalence. -/
def OrderedContents.toKVRange (oc : OrderedContents Rep K V) :
    KVRange Rep K V where
  contents := oc.contents
  wf := oc.wf
  scan r lo hi :=
    (oc.orderedEntries r).filter fun entry =>
      (match lo with | none => true | some bound => decide (bound < entry.1)) &&
      (match hi with | none => true | some bound => decide (entry.1 ≤ bound))
  scan_ordered r hw _lo _hi := List.Pairwise.filter _ (oc.entries_ordered r hw)
  scan_sound r hw _lo _hi entry hmem := by
    have hf := List.mem_filter.mp hmem
    simp only [Bool.and_eq_true] at hf
    exact ⟨(oc.contents_mem r hw entry.1 entry.2).mpr hf.1,
           fun bound hb => by rw [hb] at hf; exact of_decide_eq_true hf.2.1,
           fun bound hb => by rw [hb] at hf; exact of_decide_eq_true hf.2.2⟩
  scan_complete r hw _lo _hi k v hcontents hlo hhi := by
    apply List.mem_filter.mpr
    refine ⟨(oc.contents_mem r hw k v).mp hcontents, ?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · cases _lo with
      | none => rfl
      | some bound => exact decide_eq_true (hlo bound rfl)
    · cases _hi with
      | none => rfl
      | some bound => exact decide_eq_true (hhi bound rfl)

end OrderedContentsThms

/-! ## HasKVLookup: canonical instance access -/

section HasKVLookupThms

variable {Rep : Type w} {K : Type u} {V : Type v}

/-- Convenience: look up via the canonical instance. -/
def HasKVLookup.lookup [inst : HasKVLookup Rep K V] (r : Rep) (k : K) :
    Option V :=
  inst.kvLookup.lookup r k

/-- Convenience: contents via the canonical instance. -/
def HasKVLookup.contents [inst : HasKVLookup Rep K V] (r : Rep) (k : K) :
    Option V :=
  inst.kvLookup.contents r k

end HasKVLookupThms

end Silmaril.Semantics.KV
