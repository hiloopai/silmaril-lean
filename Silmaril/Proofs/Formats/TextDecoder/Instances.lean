module

public import Silmaril.Formats.TextDecoder.Instances.Defs
public import Silmaril.Formats.TextDecoder.Coverage.Thms
public import Silmaril.Formats.TextDecoder.Char.Thms

/-! Proofs for `Silmaril.Formats.TextDecoder.Instances.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.TextDecoder

open CategoryTheory Silmaril.Formats.TextDecoder

/-! ## `natChar` -/

theorem natChar_eq_some_iff {n : ℕ} {c : Char} : natChar n = some c ↔ c.toNat = n := by
  unfold natChar
  by_cases h : n.isValidChar
  · rw [ite_eq_left h]
    constructor
    · intro e
      cases e
      exact toNat_ofNat_of_mem h
    · intro e
      subst e
      rw [Char.ofNat_toNat]
  · rw [ite_eq_right h]
    constructor
    · intro e
      cases e
    · intro e
      subst e
      exact absurd (toNat_mem_scalarValues c) h

theorem natChar_toNat (c : Char) : natChar c.toNat = some c := natChar_eq_some_iff.mpr rfl

theorem natChar_of_lt {n : ℕ} (h : n < 0xD800) : natChar n = some (Char.ofNat n) :=
  natChar_eq_some_iff.mpr (toNat_ofNat_of_mem (Or.inl h))

theorem coversAllChars_natChar : CoversAllChars natChar := fun c => ⟨_, natChar_toNat c⟩

theorem codes_natChar : codes natChar = scalarValues :=
  coversAllChars_iff_codes.mp coversAllChars_natChar

theorem injOnDom_natChar : InjOnDom natChar := by
  intro s s' c h h'
  rw [← natChar_eq_some_iff.mp h, ← natChar_eq_some_iff.mp h']

theorem denseBelow_codes_natChar : DenseBelow (codes natChar) 0xD800 := by
  rw [codes_natChar]
  intro n hn
  exact Or.inl hn

theorem not_denseBelow_codes_natChar : ¬ DenseBelow (codes natChar) 0xD801 := by
  rw [codes_natChar]
  exact not_denseBelow (n := 0xD800) (by show ¬ Nat.isValidChar 0xD800; decide) (by decide)

theorem denseOnIcc_codes_natChar : DenseOnIcc (codes natChar) 0xE000 0x10FFFF := by
  rw [codes_natChar]
  intro n hn
  exact Or.inr ⟨by have := hn.1; omega, by have := hn.2; omega⟩

/-! ## Byte-sized decoders -/

theorem toNat_uint8Latin1 (b : UInt8) : (uint8Latin1 b).toNat = b.toNat :=
  toNat_ofNat_of_mem (Or.inl (by have := b.toNat_lt; omega))

theorem uint8Latin1_injective : Function.Injective uint8Latin1 := by
  intro a b h
  have := congrArg Char.toNat h
  rw [toNat_uint8Latin1, toNat_uint8Latin1] at this
  exact UInt8.toNat_inj.mp this

theorem codes_uint8Latin1 : codes (some ∘ uint8Latin1) = Set.Iio 256 := by
  ext n
  constructor
  · rintro ⟨c, ⟨b, hb⟩, rfl⟩
    cases hb
    show (uint8Latin1 b).toNat < 256
    rw [toNat_uint8Latin1]
    exact b.toNat_lt
  · intro hn
    have hn : n < 256 := hn
    refine ⟨uint8Latin1 (UInt8.ofNat n), ⟨UInt8.ofNat n, rfl⟩, ?_⟩
    rw [toNat_uint8Latin1, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt hn

theorem coversNul_uint8Latin1 : CoversNul (some ∘ uint8Latin1) := ⟨0, rfl⟩

theorem asciiByte_extends_latin1 : Extends asciiByte (some ∘ uint8Latin1) := by
  intro b c h
  unfold asciiByte at h
  by_cases hb : b.toNat < 0x80
  · rw [ite_eq_left hb] at h
    exact h
  · rw [ite_eq_right hb] at h
    cases h

theorem asciiByte_reject : asciiByte 0x80 = none := by decide

theorem codes_asciiByte : codes asciiByte = Set.Iio 128 := by
  ext n
  constructor
  · rintro ⟨c, ⟨b, hb⟩, rfl⟩
    unfold asciiByte at hb
    by_cases h : b.toNat < 0x80
    · rw [ite_eq_left h] at hb
      cases hb
      show (Char.ofNat b.toNat).toNat < 128
      rw [toNat_ofNat_of_mem (Or.inl (by omega))]
      exact h
    · rw [ite_eq_right h] at hb
      cases hb
  · intro hn
    have hn : n < 128 := hn
    refine ⟨Char.ofNat n, ⟨UInt8.ofNat n, ?_⟩, toNat_ofNat_of_mem (Or.inl (by omega))⟩
    have hb : (UInt8.ofNat n).toNat = n := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    unfold asciiByte
    rw [hb, ite_eq_left (by omega : n < 0x80)]

theorem codes_uint16Char : codes uint16Char = Set.Iio 0x10000 ∩ scalarValues := by
  ext n
  constructor
  · rintro ⟨c, ⟨u, hu⟩, rfl⟩
    have := natChar_eq_some_iff.mp hu
    refine ⟨?_, toNat_mem_scalarValues c⟩
    show c.toNat < 0x10000
    rw [this]
    exact u.toNat_lt_size
  · rintro ⟨hn, hv⟩
    have hn : n < 0x10000 := hn
    refine ⟨Char.ofNat n, ⟨UInt16.ofNat n, ?_⟩, toNat_ofNat_of_mem hv⟩
    apply natChar_eq_some_iff.mpr
    rw [toNat_ofNat_of_mem hv, UInt16.toNat_ofNat']
    exact (Nat.mod_eq_of_lt hn).symm

theorem uint16Char_misses_astral : Char.ofNat 0x1F600 ∉ covered uint16Char := by
  intro h
  have := (char_mem_covered_iff.mp h)
  rw [codes_uint16Char, toNat_ofNat_of_mem (Or.inr ⟨by decide, by decide⟩)] at this
  exact absurd this.1 (by decide)

theorem coversAllChars_uint32Char : CoversAllChars uint32Char :=
  fun c => ⟨c.val, natChar_toNat c⟩

theorem coversAllChars_bitVecChar21 : CoversAllChars (bitVecChar 21) := by
  intro c
  refine ⟨BitVec.ofNat 21 c.toNat, ?_⟩
  unfold bitVecChar
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · exact natChar_toNat c
  · have := toNat_mem_scalarValues c
    rcases this with h | h <;> omega

theorem toNat_ascii7 (v : BitVec 7) : (ascii7 v).toNat = v.toNat :=
  toNat_ofNat_of_mem (Or.inl (by have := v.isLt; omega))

theorem ascii7_injective : Function.Injective ascii7 := by
  intro a b h
  have := congrArg Char.toNat h
  rw [toNat_ascii7, toNat_ascii7] at this
  exact BitVec.toNat_inj.mp this

/-! ## Token decoders -/

theorem utf8Codeword_encode (c : Char) : utf8Codeword (String.utf8EncodeChar c) = some c := by
  have h : Unicode.utf8? (String.utf8EncodeChar c) = some (String.ofList [c]) := by
    apply Unicode.utf8?_eq_some_iff.mpr
    rw [Unicode.utf8_eq_flatMap, String.toList_ofList]
    simp
  unfold utf8Codeword
  rw [h]
  simp only [String.toList_ofList]

theorem utf8Codeword_eq_some_iff {b : List UInt8} {c : Char} :
    utf8Codeword b = some c ↔ b = String.utf8EncodeChar c := by
  constructor
  · intro hb
    unfold utf8Codeword at hb
    split at hb
    · next s hs =>
      split at hb
      · next c' hc =>
        cases hb
        rw [← Unicode.utf8?_eq_some_iff.mp hs, Unicode.utf8_eq_flatMap, hc]
        simp
      · cases hb
    · cases hb
  · rintro rfl
    exact utf8Codeword_encode c

theorem coversAllChars_utf8Codeword : CoversAllChars utf8Codeword :=
  fun c => ⟨_, utf8Codeword_encode c⟩

theorem injOnDom_utf8Codeword : InjOnDom utf8Codeword := by
  intro b b' c h h'
  rw [utf8Codeword_eq_some_iff.mp h, utf8Codeword_eq_some_iff.mp h']

theorem singletonToken_eq_some_iff {s : String} {c : Char} :
    singletonToken s = some c ↔ s.toList = [c] := by
  unfold singletonToken
  split
  · next c' h => rw [h]; simp
  · next h => exact ⟨fun e => (by cases e), fun e => absurd e (h c)⟩

theorem coversAllChars_singletonToken : CoversAllChars singletonToken :=
  fun c => ⟨String.ofList [c], singletonToken_eq_some_iff.mpr String.toList_ofList⟩

theorem injOnDom_singletonToken : InjOnDom singletonToken := by
  intro s s' c h h'
  apply String.toList_inj.mp
  rw [singletonToken_eq_some_iff.mp h, singletonToken_eq_some_iff.mp h']

/-! ## A non-injective decoder -/

theorem coversNul_nulAlias : CoversNul nulAlias := ⟨0, rfl⟩

theorem nulAlias_one : nulAlias 1 = some (Char.ofNat 0) := natChar_of_lt (by decide)

theorem not_uniqueRep_nul : ¬ UniqueRep nulAlias (Char.ofNat 0) := by
  rintro ⟨s, -, hs⟩
  have h0 := hs 0 rfl
  have h1 := hs 1 nulAlias_one
  rw [← h0] at h1
  cases h1

theorem not_injOnDom_nulAlias : ¬ InjOnDom nulAlias := fun h =>
  absurd (h (s := 0) (s' := 1) rfl nulAlias_one) (by decide)

theorem uniqueRep_nulAlias {c : Char} (hc : c ≠ Char.ofNat 0) : UniqueRep nulAlias c := by
  refine ⟨c.toNat + 1, natChar_toNat c, ?_⟩
  intro s hs
  cases s with
  | zero => exact absurd (Option.some.inj hs).symm hc
  | succ n =>
    have := natChar_eq_some_iff.mp hs
    omega

end Silmaril.Proofs.Formats.TextDecoder
