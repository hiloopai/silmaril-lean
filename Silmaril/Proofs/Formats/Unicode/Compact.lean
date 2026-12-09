module

public import Silmaril.Formats.Unicode.Compact.Defs
public import Silmaril.Proofs.Formats.Unicode.UTF16

/-! Proofs for `Silmaril.Formats.Unicode.Compact.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Unicode.Compact

open Silmaril.Formats.Unicode Silmaril.Formats.Unicode.CompactString
open Silmaril.Proofs.Formats.Unicode.CodePoint

/-! ## Bits -/

theorem and_two_pow_of_lt {n k : Nat} (h : n < 2 ^ k) : n &&& 2 ^ k = 0 :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : k = i
    · subst hi; simp [Nat.testBit_lt_two_pow h]
    · simp [hi]

theorem or_two_pow_and (n k : Nat) : (n ||| 2 ^ k) &&& 2 ^ k = 2 ^ k :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : k = i
    · subst hi; simp
    · simp [hi]

theorem or_two_pow_xor {n k : Nat} (h : n < 2 ^ k) : (n ||| 2 ^ k) ^^^ 2 ^ k = n :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : k = i
    · subst hi; simp [Nat.testBit_lt_two_pow h]
    · simp [hi]

theorem isTagged_or (k n : Nat) : isTagged k (n ||| tag k) = true := by
  simp [isTagged, tag, or_two_pow_and]

theorem untag_or {k n : Nat} (h : n < tag k) : untag k (n ||| tag k) = n := by
  simp only [untag, tag] at h ⊢; exact or_two_pow_xor h

theorem isTagged_of_lt {k n : Nat} (h : n < tag k) : isTagged k n = false := by
  simp only [isTagged, tag] at h ⊢; simp [and_two_pow_of_lt h]

theorem isTagged_taggedLength_latin1 {k : Nat} {bs : List UInt8} (h : bs.length < tag k) :
    isTagged k (taggedLength k (.latin1 bs)) = false := isTagged_of_lt h

theorem isTagged_taggedLength_utf16 (k : Nat) (us : List UInt16) :
    isTagged k (taggedLength k (.utf16 us)) = true := isTagged_or k us.length

theorem untag_taggedLength_utf16 {k : Nat} {us : List UInt16} (h : us.length < tag k) :
    untag k (taggedLength k (.utf16 us)) = us.length := untag_or h

theorem length_serialize_little (us : List UInt16) :
    (Silmaril.Formats.Utf16.serialize .little us).length = 2 * us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [Silmaril.Formats.Utf16.serialize, List.flatMap_cons, List.length_append,
      List.length_cons] at ih ⊢
    simp only [Silmaril.Formats.Utf16.unitBytes, List.length_cons, List.length_nil] at ⊢
    omega

theorem payloadLength_taggedLength {k : Nat} {x : CompactString} (h : Fits k x) :
    payloadLength k (taggedLength k x) = (payload x).length := by
  cases x with
  | latin1 bs => simp [payloadLength, taggedLength, payload, isTagged_of_lt (k := k) h]
  | utf16 us =>
    simp only [payloadLength, taggedLength, isTagged_or, ite_true, untag_or (k := k) h, payload,
      length_serialize_little]

theorem ofPayload?_payload {k : Nat} {x : CompactString} (h : Fits k x) :
    ofPayload? k (taggedLength k x) (payload x) = some x := by
  unfold ofPayload?
  rw [payloadLength_taggedLength h]
  cases x with
  | latin1 bs => simp [taggedLength, payload, isTagged_of_lt (k := k) h]
  | utf16 us =>
    simp only [ne_eq, not_true_eq_false, ite_false, taggedLength, isTagged_or, ite_true, payload]
    rw [(Silmaril.Formats.Utf16.units_eq_some_iff (us := us)).mpr rfl]; rfl

theorem payload_of_ofPayload? {k n : Nat} {bytes : List UInt8} {x : CompactString}
    (h : ofPayload? k n bytes = some x) : payload x = bytes := by
  unfold ofPayload? at h
  split at h
  · cases h
  · split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨us, hu, rfl⟩ := h
      exact (Silmaril.Formats.Utf16.units_eq_some_iff.mp hu).symm
    · simp only [Option.some.injEq] at h; subst h; rfl

/-! ## Decoding and the canonical choice -/

theorem toNat_ofNat8 {k : Nat} (h : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem charOfNat_byte_toNat (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat :=
  toNat_charOfNat (by have := b.toNat_lt; unfold IsScalar; omega)

theorem isLatin1_latin1Chars (bs : List UInt8) : IsLatin1 (latin1Chars bs) := by
  intro c hc
  simp only [latin1Chars, List.mem_map] at hc
  obtain ⟨b, -, rfl⟩ := hc
  rw [charOfNat_byte_toNat]; exact b.toNat_lt

theorem latin1Chars_map {cs : List Char} (h : IsLatin1 cs) :
    latin1Chars (cs.map fun c => UInt8.ofNat c.toNat) = cs := by
  simp only [latin1Chars, List.map_map]
  conv => rhs; rw [← List.map_id cs]
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp_apply, id_eq, toNat_ofNat8 (h c hc), Char.ofNat_toNat]

theorem map_latin1Chars (bs : List UInt8) :
    (latin1Chars bs).map (fun c => UInt8.ofNat c.toNat) = bs := by
  simp only [latin1Chars, List.map_map]
  conv => rhs; rw [← List.map_id bs]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, id_eq, charOfNat_byte_toNat]
  apply UInt8.toNat_inj.mp; rw [toNat_ofNat8 b.toNat_lt]

theorem decode?_encode (cs : List Char) : decode? (encode cs) = some cs := by
  unfold encode
  split
  · rename_i h; simp [decode?, latin1Chars_map h]
  · simp [decode?, Silmaril.Proofs.Formats.Unicode.UTF16.decode?_eq_some_iff]

theorem exists_unit_ge {cs : List Char} (h : ¬ IsLatin1 cs) :
    ∃ u ∈ UTF16.encodeChars cs, 0x100 ≤ u.toNat := by
  simp only [IsLatin1, Classical.not_forall, Nat.not_lt] at h
  obtain ⟨c, hc, hge⟩ := h
  have hv := charToNat_valid c
  unfold UTF16.encodeChars UTF16.encodeChar UTF16.encodeNat
  by_cases hb : c.toNat < 0x10000
  · refine ⟨UInt16.ofNat c.toNat, List.mem_flatMap.mpr ⟨c, hc, by simp [hb]⟩, ?_⟩
    rw [Silmaril.Proofs.Formats.Unicode.UTF16.toNat_ofNat16 hb]; omega
  · refine ⟨UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 0x400),
      List.mem_flatMap.mpr ⟨c, hc, by simp [hb]⟩, ?_⟩
    rw [Silmaril.Proofs.Formats.Unicode.UTF16.toNat_ofNat16 (by omega)]; omega

theorem encode_canonical (cs : List Char) : Canonical (encode cs) := by
  unfold encode
  split
  · trivial
  · rename_i h; exact exists_unit_ge h

theorem units_lt_of_isLatin1 {cs : List Char} (h : IsLatin1 cs) :
    ∀ u ∈ UTF16.encodeChars cs, u.toNat < 0x100 := by
  intro u hu
  simp only [UTF16.encodeChars, List.mem_flatMap] at hu
  obtain ⟨c, hc, hu⟩ := hu
  have := h c hc
  simp only [UTF16.encodeChar, UTF16.encodeNat, show c.toNat < 0x10000 by omega, ite_true,
    List.mem_singleton] at hu
  subst hu
  rw [Silmaril.Proofs.Formats.Unicode.UTF16.toNat_ofNat16 (by omega)]; exact this

/-- A canonical representation is determined by its text. -/
theorem eq_encode {x : CompactString} {cs : List Char} (hd : decode? x = some cs)
    (hc : Canonical x) : x = encode cs := by
  cases x with
  | latin1 bs =>
    simp only [decode?, Option.some.injEq] at hd; subst hd
    simp [encode, isLatin1_latin1Chars, map_latin1Chars]
  | utf16 us =>
    simp only [decode?] at hd
    have hu := Silmaril.Proofs.Formats.Unicode.UTF16.decode?_eq_some_iff.mp hd
    subst hu
    have hn : ¬ IsLatin1 cs := fun hl => by
      obtain ⟨u, hu, hge⟩ := hc
      have := units_lt_of_isLatin1 hl u hu; omega
    simp [encode, hn]

theorem canonical_iff {x : CompactString} {cs : List Char} (hd : decode? x = some cs) :
    Canonical x ↔ x = encode cs :=
  ⟨eq_encode hd, fun h => h ▸ encode_canonical cs⟩

end Silmaril.Proofs.Formats.Unicode.Compact

end
