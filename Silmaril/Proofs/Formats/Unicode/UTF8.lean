module

public import Silmaril.Formats.Unicode.UTF8.Defs
public import Silmaril.Formats.Utf8.Thms
public import Silmaril.Proofs.Formats.Unicode.CodePoint

/-! Proofs for `Silmaril.Formats.Unicode.UTF8.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Unicode.UTF8

open Silmaril.Formats.Unicode Silmaril.Formats.Unicode.UTF8
open Silmaril.Proofs.Formats.Unicode.CodePoint


theorem toNat_ofNat_lt {k : Nat} (h : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : ite c a b = a := by simp [h]
theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : ite c a b = b := by simp [h]

theorem decodeNat_encodeNat {n : Nat} (h : n < 0x110000) (r : List UInt8) :
    decodeNat (encodeNat n ++ r) = some (n, r) := by
  unfold encodeNat
  by_cases h1 : n ≤ 0x7F
  · rw [ite_pos' h1]
    simp (disch := omega) only [List.cons_append, List.nil_append, decodeNat, toNat_ofNat_lt,
      ite_pos' h1]
  · rw [ite_neg' h1]
    by_cases h2 : n ≤ 0x7FF
    · rw [ite_pos' h2]
      simp (disch := omega) only [List.cons_append, List.nil_append, decodeNat, toNat_ofNat_lt,
        isCont, ite_pos', ite_neg', decide_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq, and_true]
      omega
    · rw [ite_neg' h2]
      by_cases h3 : n ≤ 0xFFFF
      · rw [ite_pos' h3]
        simp (disch := omega) only [List.cons_append, List.nil_append, decodeNat, toNat_ofNat_lt,
          isCont, second3, ite_pos', ite_neg', decide_eq_true, Bool.and_self, ite_self, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq, and_true]
        omega
      · rw [ite_neg' h3]
        simp (disch := omega) only [List.cons_append, List.nil_append, decodeNat, toNat_ofNat_lt,
          isCont, second4, ite_pos', ite_neg', decide_eq_true, Bool.and_self, ite_self, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq, and_true]
        omega

theorem decodeNat_eq_some {bs r : List UInt8} {n : Nat} (h : decodeNat bs = some (n, r)) :
    n < 0x110000 ∧ bs = encodeNat n ++ r := by
  match bs with
  | [] => simp [decodeNat] at h
  | b0 :: rest =>
    have l0 := UInt8.toNat_lt b0
    unfold decodeNat at h
    simp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      unfold encodeNat; rw [ite_pos' (by omega)]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      apply UInt8.toNat_inj.mp; rw [toNat_ofNat_lt (by omega)]
    · split at h
      · split at h
        · rename_i b1 r' 
          have l1 := UInt8.toNat_lt b1
          split at h
          · rename_i hc
            simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by omega, ?_⟩
            unfold encodeNat; rw [ite_neg' (by omega), ite_pos' (by omega)]
            simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, ← UInt8.toNat_inj]
            rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; omega
          · cases h
        · cases h
      · split at h
        · split at h
          · rename_i b1 b2 r'
            have l1 := UInt8.toNat_lt b1; have l2 := UInt8.toNat_lt b2
            split at h
            · rename_i hc
              simp only [isCont, second3, Bool.and_eq_true, decide_eq_true_eq] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨h2, h3⟩ := hc
              split at h2 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
              all_goals
                refine ⟨by omega, ?_⟩
                unfold encodeNat; rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' (by omega)]
                simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, ← UInt8.toNat_inj]
                rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
                omega
            · cases h
          · cases h
        · split at h
          · split at h
            · rename_i b1 b2 b3 r'
              have l1 := UInt8.toNat_lt b1; have l2 := UInt8.toNat_lt b2; have l3 := UInt8.toNat_lt b3
              split at h
              · rename_i hc
                simp only [isCont, second4, Bool.and_eq_true, decide_eq_true_eq] at hc
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨⟨h2, h3⟩, h4⟩ := hc
                split at h2 <;> try split at h2
                all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                all_goals
                  refine ⟨by omega, ?_⟩
                  unfold encodeNat; rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]
                  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, ← UInt8.toNat_inj]
                  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
                    toNat_ofNat_lt (by omega)]
                  omega
              · cases h
            · cases h
          · cases h

/-! ## Code points -/

theorem decodeOne_encodeCP (cp : CodePoint) (r : List UInt8) :
    decodeOne (encodeCP cp ++ r) = some (cp, r) := by
  simp [decodeOne, encodeCP, decodeNat_encodeNat cp.lt, CodePoint.ofNat?, cp.lt]

theorem decodeOne_eq_some {bs r : List UInt8} {cp : CodePoint}
    (h : decodeOne bs = some (cp, r)) : bs = encodeCP cp ++ r := by
  unfold decodeOne at h
  split at h
  · rename_i n r' hn
    obtain ⟨hlt, rfl⟩ := decodeNat_eq_some hn
    simp only [CodePoint.ofNat?, hlt, dite_true, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · cases h

theorem decodeOne_eq_some_iff {bs r : List UInt8} {cp : CodePoint} :
    decodeOne bs = some (cp, r) ↔ bs = encodeCP cp ++ r :=
  ⟨decodeOne_eq_some, fun h => h ▸ decodeOne_encodeCP cp r⟩

theorem encodeCP_ne_nil (cp : CodePoint) : encodeCP cp ≠ [] := by
  unfold encodeCP encodeNat; split <;> (try split) <;> (try split) <;> simp

theorem encodeCP_append_inj {a b : CodePoint} {r s : List UInt8}
    (h : encodeCP a ++ r = encodeCP b ++ s) : a = b ∧ r = s := by
  have := decodeOne_encodeCP a r
  rw [h, decodeOne_encodeCP] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem encodeCP_injective : Function.Injective encodeCP := fun a b h =>
  (encodeCP_append_inj (r := []) (s := []) (by simpa using h)).1

theorem length_encodeNat (n : Nat) : (encodeNat n).length = width n := by
  unfold encodeNat width
  split <;> (try split) <;> (try split) <;> simp_all

theorem width_pos (n : Nat) : 0 < width n := by
  unfold width; split <;> (try split) <;> (try split) <;> omega

theorem width_le_four (n : Nat) : width n ≤ 4 := by
  unfold width; split <;> (try split) <;> (try split) <;> omega

/-! ## Streams -/

theorem decodeFuel_encode (cps : List CodePoint) :
    ∀ fuel, (encode cps).length ≤ fuel → decodeFuel fuel (encode cps) = some cps := by
  induction cps with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons cp cps ih =>
    intro fuel hf
    have hne := encodeCP_ne_nil cp
    simp only [encode, List.flatMap_cons, List.length_append] at hf ⊢
    obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil hne
    have hl : (encodeCP cp).length ≥ 1 := by rw [hb]; simp
    match fuel, hf with
    | 0, hf => omega
    | fuel + 1, hf =>
      rw [hb, List.cons_append, decodeFuel, ← List.cons_append, ← hb, decodeOne_encodeCP]
      simp only [Option.map_eq_some_iff, List.cons.injEq, true_and, exists_eq_right]
      exact ih fuel (by simp only [encode]; omega)

theorem decodeFuel_eq_some {fuel : Nat} {bs : List UInt8} {cps : List CodePoint}
    (h : decodeFuel fuel bs = some cps) : bs = encode cps := by
  induction fuel generalizing bs cps with
  | zero =>
    cases bs with
    | nil => simp only [decodeFuel, Option.some.injEq] at h; subst h; rfl
    | cons => simp [decodeFuel] at h
  | succ fuel ih =>
    cases bs with
    | nil => simp only [decodeFuel, Option.some.injEq] at h; subst h; rfl
    | cons b bs =>
      simp only [decodeFuel] at h
      split at h
      · rename_i cp r hd
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨cps', h', rfl⟩ := h
        rw [decodeOne_eq_some hd, ih h']
        rfl
      · cases h

theorem decode_eq_some_iff {bs : List UInt8} {cps : List CodePoint} :
    decode bs = some cps ↔ bs = encode cps := by
  constructor
  · exact decodeFuel_eq_some
  · rintro rfl; exact decodeFuel_encode cps _ (Nat.le_refl _)

theorem decode_encode (cps : List CodePoint) : decode (encode cps) = some cps :=
  decode_eq_some_iff.mpr rfl

theorem encode_append (a b : List CodePoint) : encode (a ++ b) = encode a ++ encode b := by
  simp [encode]

theorem encode_injective : Function.Injective encode := fun a b h => by
  have := decode_encode a
  rwa [h, decode_encode, Option.some.injEq, eq_comm] at this

/-! ## Strict UTF-8 -/

/-- The factorization `encodeChar = encodeNat ∘ Char.toNat` is Lean core's encoder. -/
theorem encodeChar_eq_utf8EncodeChar (c : Char) : encodeChar c = String.utf8EncodeChar c := rfl

theorem encodeChar_eq_encodeCP (c : Char) : encodeChar c = encodeCP (CodePoint.ofChar c) := rfl

theorem encode_map_ofChar (cs : List Char) :
    encode (cs.map CodePoint.ofChar) = encodeChars cs := by
  simp only [encode, encodeChars, List.flatMap_map]; rfl

theorem encodeChars_eq_utf8Encode (cs : List Char) :
    encodeChars cs = Silmaril.Formats.Utf8.encode cs := rfl

theorem decodeStrict_eq_some_iff {bs : List UInt8} {cs : List Char} :
    decodeStrict bs = some cs ↔ bs = encodeChars cs := by
  unfold decodeStrict
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨cps, h1, h2⟩ := h
    rw [decode_eq_some_iff.mp h1, toScalars?_eq_some_iff.mp h2, encode_map_ofChar]
  · rintro rfl
    rw [← encode_map_ofChar, decode_encode, Option.bind_some, toScalars?_map_ofChar]

theorem decodeOneStrict_eq_some_iff {bs r : List UInt8} {c : Char} :
    decodeOneStrict bs = some (c, r) ↔ bs = encodeChar c ++ r := by
  unfold decodeOneStrict
  constructor
  · intro h
    split at h
    · rename_i cp r' hd
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨c', hc, rfl, rfl⟩ := h
      rw [decodeOne_eq_some hd, toChar?_eq_some_iff.mp hc]; rfl
    · cases h
  · rintro rfl
    rw [encodeChar_eq_encodeCP, decodeOne_encodeCP]
    simp [toChar?_ofChar]

theorem decodeOneStrict_surrogate {cp : CodePoint} (h : cp.IsSurrogate) (r : List UInt8) :
    decodeOneStrict (encodeCP cp ++ r) = none := by
  simp [decodeOneStrict, decodeOne_encodeCP, toChar?_eq_none_iff.mpr h]

theorem decodeStrict_isSome_iff {bs : List UInt8} :
    (decodeStrict bs).isSome ↔ Silmaril.Formats.Utf8.IsWellFormed bs := by
  rw [Silmaril.Formats.Utf8.isWellFormed_iff_exists_chars, Option.isSome_iff_exists]
  simp only [decodeStrict_eq_some_iff]
  rfl

theorem decodeStrict_eq_fromUTF8? (bs : List UInt8) :
    decodeStrict bs = (String.fromUTF8? bs.toByteArray).map String.toList := by
  cases h : String.fromUTF8? bs.toByteArray with
  | some s =>
    have := Silmaril.Formats.Utf8.fromUTF8?_eq_some h
    rw [List.data_toByteArray] at this
    simp only [Option.map_some]
    exact decodeStrict_eq_some_iff.mpr this
  | none =>
    simp only [Option.map_none]
    cases hd : decodeStrict bs with
    | none => rfl
    | some cs =>
      obtain ⟨s, hs, -⟩ := Silmaril.Formats.Utf8.fromUTF8?_encode cs
      rw [← encodeChars_eq_utf8Encode, ← decodeStrict_eq_some_iff.mp hd, h] at hs
      cases hs

end Silmaril.Proofs.Formats.Unicode.UTF8

end
