module

public import Silmaril.Formats.Unicode.UTF16.Defs
public import Silmaril.Formats.Utf16.Thms
public import Silmaril.Proofs.Formats.Unicode.CodePoint

/-! Proofs for `Silmaril.Formats.Unicode.UTF16.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Unicode.UTF16

open Silmaril.Formats.Unicode Silmaril.Formats.Unicode.UTF16
open Silmaril.Formats.Utf16 (Endian serialize units)
open Silmaril.Proofs.Formats.Unicode.CodePoint

theorem toNat_ofNat16 {k : Nat} (h : k < 0x10000) : (UInt16.ofNat k).toNat = k := by
  simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem dite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬ c → α) :
    dite c a b = a h := by simp [h]

theorem dite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a : c → α) (b : ¬ c → α) :
    dite c a b = b h := by simp [h]

theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : ite c a b = b := by
  simp [h]

theorem ofNat_toNat16 (u : UInt16) : UInt16.ofNat u.toNat = u := by
  apply UInt16.toNat_inj.mp; rw [toNat_ofNat16 u.toNat_lt]

/-! ## Code points and code units -/

theorem encodeNat_lt {v : Nat} (h : v < 0x10000) : encodeNat v = [UInt16.ofNat v] := by
  simp [encodeNat, h]

theorem encodeNat_ge {v : Nat} (h : ¬ v < 0x10000) :
    encodeNat v = [UInt16.ofNat (0xD800 + (v - 0x10000) / 0x400),
      UInt16.ofNat (0xDC00 + (v - 0x10000) % 0x400)] := by
  simp [encodeNat, h]

theorem encodeCP_unitCP (u : UInt16) : encodeCP (unitCP u) = [u] := by
  simp [encodeCP, unitCP, encodeNat_lt u.toNat_lt]

theorem encodeNat_supplementary {hi lo : UInt16} (hh : IsHighSurrogate hi.toNat)
    (hl : IsLowSurrogate lo.toNat) : encodeNat (supplementary hi.toNat lo.toNat) = [hi, lo] := by
  unfold IsHighSurrogate at hh; unfold IsLowSurrogate at hl
  rw [encodeNat_ge (by unfold supplementary; omega)]
  simp only [List.cons.injEq, and_true, ← UInt16.toNat_inj]
  unfold supplementary
  rw [toNat_ofNat16 (by omega), toNat_ofNat16 (by omega)]
  omega

/-- WTF-16 fidelity: reading any code-unit list as code points loses nothing. -/
theorem encode_toCodePoints (us : List UInt16) : encode (toCodePoints us) = us := by
  induction us using toCodePoints.induct with
  | case1 => rfl
  | case2 u => simp [toCodePoints, encode, encodeCP_unitCP]
  | case3 u v us h ih =>
    rw [toCodePoints, dite_pos' h]
    simp only [encode, List.flatMap_cons] at ih ⊢
    rw [ih, encodeCP, encodeNat_supplementary h.1 h.2]; rfl
  | case4 u v us h ih =>
    rw [toCodePoints, dite_neg' h]
    simp only [encode, List.flatMap_cons] at ih ⊢
    rw [ih, encodeCP_unitCP]; rfl

theorem toCodePoints_injective : Function.Injective toCodePoints := fun a b h => by
  rw [← encode_toCodePoints a, h, encode_toCodePoints]

/-- The head of `toCodePoints (v :: us)` is a low surrogate only if `v` is. -/
theorem head_toCodePoints_low {v : UInt16} {us : List UInt16} {cp : CodePoint}
    (h : (toCodePoints (v :: us)).head? = some cp) (hl : IsLowSurrogate cp.val) :
    IsLowSurrogate v.toNat := by
  cases us with
  | nil => simp only [toCodePoints, List.head?_cons, Option.some.injEq] at h; subst h; exact hl
  | cons w us =>
    rw [toCodePoints] at h
    split at h
    · rename_i hp
      simp only [List.head?_cons, Option.some.injEq] at h; subst h
      have := supplementary_bounds hp.1 hp.2
      unfold IsLowSurrogate at hl; simp only at hl; omega
    · simp only [List.head?_cons, Option.some.injEq] at h; subst h; exact hl

/-- The code points of any code-unit list never contain an adjacent high/low surrogate pair. -/
theorem pairFree_toCodePoints (us : List UInt16) : PairFree (toCodePoints us) := by
  induction us using toCodePoints.induct with
  | case1 => rfl
  | case2 u => rfl
  | case3 u v us h ih =>
    rw [toCodePoints, dite_pos' h, pairFree_cons_iff]
    refine ⟨fun b _ hb => ?_, ih⟩
    have := supplementary_bounds h.1 h.2
    unfold IsHighSurrogate at hb; simp only at hb; omega
  | case4 u v us h ih =>
    rw [toCodePoints, dite_neg' h, pairFree_cons_iff]
    refine ⟨fun b hb hhl => h ⟨hhl.1, head_toCodePoints_low hb hhl.2⟩, ih⟩

theorem encode_eq_nil {cps : List CodePoint} (h : encode cps = []) : cps = [] := by
  cases cps with
  | nil => rfl
  | cons cp cps =>
    simp only [encode, encodeCP, List.flatMap_cons, List.append_eq_nil_iff] at h
    have h1 := h.1
    unfold encodeNat at h1; split at h1 <;> simp at h1

/-- The first code unit of a code point is a low surrogate exactly for low-surrogate code
points. -/
theorem head_encodeCP_low {cp : CodePoint} {u : UInt16} {rest : List UInt16}
    (h : encodeCP cp = u :: rest) (hl : IsLowSurrogate u.toNat) : IsLowSurrogate cp.val := by
  have := cp.lt
  unfold encodeCP encodeNat at h
  unfold IsLowSurrogate at hl ⊢
  split at h
  · simp only [List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h
    rw [toNat_ofNat16 (by assumption)] at hl; exact hl
  · simp only [List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h
    rw [toNat_ofNat16 (by omega)] at hl; omega

/-- On pair-free code points, `toCodePoints` inverts `encode`. -/
theorem toCodePoints_encode {cps : List CodePoint} (hp : PairFree cps) :
    toCodePoints (encode cps) = cps := by
  induction cps with
  | nil => rfl
  | cons cp cps ih =>
    have ih := ih (pairFree_tail hp)
    have hlt := cp.lt
    simp only [encode, List.flatMap_cons] at ih ⊢
    by_cases hb : cp.val < 0x10000
    · rw [encodeCP, encodeNat_lt hb, List.singleton_append]
      cases hr : cps.flatMap encodeCP with
      | nil =>
        have : cps = [] := encode_eq_nil hr
        subst this
        simp only [toCodePoints, List.cons.injEq, and_true]
        apply ext; simp [unitCP, toNat_ofNat16 hb]
      | cons v us =>
        rw [toCodePoints, dite_neg', ← hr, ih]
        · simp only [List.cons.injEq, and_true]; apply ext; simp [unitCP, toNat_ofNat16 hb]
        · rintro ⟨hh, hl⟩
          cases cps with
          | nil => simp [List.flatMap] at hr
          | cons d ds =>
            simp only [List.flatMap_cons] at hr
            obtain ⟨u1, r1, hu⟩ : ∃ u1 r1, encodeCP d = u1 :: r1 := by
              unfold encodeCP encodeNat; split <;> exact ⟨_, _, rfl⟩
            rw [hu, List.cons_append, List.cons.injEq] at hr
            obtain ⟨rfl, -⟩ := hr
            have hdl := head_encodeCP_low hu hl
            rw [toNat_ofNat16 hb] at hh
            exact (pairFree_cons_cons.mp hp).1 ⟨hh, hdl⟩
    · rw [encodeCP, encodeNat_ge hb, List.cons_append, List.cons_append, List.nil_append,
        toCodePoints, dite_pos', ih]
      · simp only [List.cons.injEq, and_true]
        apply ext; simp only
        unfold supplementary; rw [toNat_ofNat16 (by omega), toNat_ofNat16 (by omega)]; omega
      · unfold IsHighSurrogate IsLowSurrogate
        rw [toNat_ofNat16 (by omega), toNat_ofNat16 (by omega)]; omega

theorem toCodePoints_encode_iff {cps : List CodePoint} :
    toCodePoints (encode cps) = cps ↔ PairFree cps :=
  ⟨fun h => h ▸ pairFree_toCodePoints _, toCodePoints_encode⟩

theorem toCodePoints_eq_iff {us : List UInt16} {cps : List CodePoint} :
    toCodePoints us = cps ↔ PairFree cps ∧ us = encode cps := by
  constructor
  · rintro rfl; exact ⟨pairFree_toCodePoints us, (encode_toCodePoints us).symm⟩
  · rintro ⟨hp, rfl⟩; exact toCodePoints_encode hp

/-! ## Strict UTF-16 -/

theorem encodeChar_eq_utf16EncodeChar (c : Char) :
    encodeChar c = Silmaril.Formats.Utf16.encodeChar c := rfl

theorem encodeChar_eq_encodeCP (c : Char) : encodeChar c = encodeCP (CodePoint.ofChar c) := rfl

theorem encode_map_ofChar (cs : List Char) :
    encode (cs.map CodePoint.ofChar) = encodeChars cs := by
  simp only [encode, encodeChars, List.flatMap_map]; rfl

theorem encodeChars_eq_encodeUnits (cs : List Char) :
    encodeChars cs = Silmaril.Formats.Utf16.encodeUnits cs := rfl

theorem decode?_eq_some_iff {us : List UInt16} {cs : List Char} :
    decode? us = some cs ↔ us = encodeChars cs := by
  unfold decode?
  rw [toScalars?_eq_some_iff, toCodePoints_eq_iff, encode_map_ofChar]
  exact and_iff_right (pairFree_map_ofChar cs)

theorem decode?_isSome_iff {us : List UInt16} :
    (decode? us).isSome ↔ Silmaril.Formats.Utf16.WellFormedUnits us := by
  rw [Silmaril.Formats.Utf16.wellFormedUnits_iff_exists_chars, Option.isSome_iff_exists]
  simp only [decode?_eq_some_iff]; rfl

theorem decodeOne_eq_some_iff {us r : List UInt16} {c : Char} :
    decodeOne us = some (c, r) ↔ us = encodeChar c ++ r := by
  have hc := charToNat_valid c
  constructor
  · intro h
    match us, h with
    | u :: r', h =>
      have := u.toNat_lt
      by_cases hh : IsHighSurrogate u.toNat
      · match r', h with
        | v :: r'', h =>
          by_cases hl : IsLowSurrogate v.toNat
          · simp only [decodeOne, hh, hl, ite_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hb := supplementary_bounds hh hl
            have hs : IsScalar (supplementary u.toNat v.toNat) := by unfold IsScalar; omega
            rw [encodeChar, toNat_charOfNat hs, encodeNat_supplementary hh hl]; rfl
          · simp [decodeOne, hh, hl] at h
        | [], h => simp [decodeOne, hh] at h
      · by_cases hl : IsLowSurrogate u.toNat
        · simp [decodeOne, hh, hl] at h
        · simp only [decodeOne, hh, hl, ite_false, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hs : IsScalar u.toNat := by
            unfold IsScalar; unfold IsHighSurrogate at hh; unfold IsLowSurrogate at hl; omega
          rw [encodeChar, toNat_charOfNat hs, encodeNat_lt (by omega), ofNat_toNat16]; rfl
  · rintro rfl
    unfold encodeChar
    by_cases hb : c.toNat < 0x10000
    · rw [encodeNat_lt hb, List.singleton_append]
      simp only [decodeOne, toNat_ofNat16 hb, Char.ofNat_toNat]
      have hn : ¬ IsHighSurrogate c.toNat := by unfold IsHighSurrogate; omega
      have hl : ¬ IsLowSurrogate c.toNat := by unfold IsLowSurrogate; omega
      simp [hn, hl]
    · rw [encodeNat_ge hb, List.cons_append, List.cons_append, List.nil_append]
      have e1 := toNat_ofNat16 (k := 0xD800 + (c.toNat - 0x10000) / 0x400) (by omega)
      have e2 := toNat_ofNat16 (k := 0xDC00 + (c.toNat - 0x10000) % 0x400) (by omega)
      have hh : IsHighSurrogate (UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 0x400)).toNat := by
        rw [e1]; unfold IsHighSurrogate; omega
      have hl : IsLowSurrogate (UInt16.ofNat (0xDC00 + (c.toNat - 0x10000) % 0x400)).toNat := by
        rw [e2]; unfold IsLowSurrogate; omega
      have hs : supplementary (UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 0x400)).toNat
          (UInt16.ofNat (0xDC00 + (c.toNat - 0x10000) % 0x400)).toNat = c.toNat := by
        rw [e1, e2]; unfold supplementary; omega
      simp only [decodeOne, hh, hl, ite_true, hs, Char.ofNat_toNat]

/-! ## Bytes -/

theorem decodeBytes_eq_some_iff {e : Endian} {bs : List UInt8} {cs : List Char} :
    decodeBytes e bs = some cs ↔ bs = encodeBytes e cs := by
  unfold decodeBytes encodeBytes
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨us, h1, h2⟩ := h
    rw [Silmaril.Formats.Utf16.units_eq_some_iff.mp h1, decode?_eq_some_iff.mp h2]
  · rintro rfl
    rw [(Silmaril.Formats.Utf16.units_eq_some_iff (us := encodeChars cs)).mpr rfl,
      Option.bind_some, decode?_eq_some_iff]

theorem decodeBytes_isSome_iff {e : Endian} {bs : List UInt8} :
    (decodeBytes e bs).isSome ↔ bs ∈ Silmaril.Formats.Utf16.language e := by
  rw [Silmaril.Formats.Utf16.mem_language_iff_exists_chars, Option.isSome_iff_exists]
  simp only [decodeBytes_eq_some_iff]; rfl

theorem decodeScheme_encodeSchemeBOM (e : Endian) (cs : List Char) :
    decodeScheme (encodeSchemeBOM e cs) = some cs := by
  cases e <;>
    simp [decodeScheme, encodeSchemeBOM, bom, decodeBytes_eq_some_iff]

theorem take_two_serialize_big (u : UInt16) (l : List UInt16) :
    (serialize .big (u :: l)).take 2 = Silmaril.Formats.Utf16.unitBytes .big u := by
  simp [serialize, Silmaril.Formats.Utf16.unitBytes]

/-- Without a byte-order mark, big-endian text reads back under the UTF-16 scheme exactly when
it does not start with `U+FEFF` (read as a mark) or `U+FFFE` (read as a little-endian mark). -/
theorem decodeScheme_encodeBytes_big {cs : List Char}
    (h : cs.head? ≠ some '\uFEFF' ∧ cs.head? ≠ some '\uFFFE') :
    decodeScheme (encodeBytes .big cs) = some cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    have hv := charToNat_valid c
    have h1 : c.toNat ≠ 0xFEFF := fun e => h.1 (Char.toNat_inj.mp (by rw [e]; rfl))
    have h2 : c.toNat ≠ 0xFFFE := fun e => h.2 (Char.toNat_inj.mp (by rw [e]; rfl))
    have hne : ∀ m : List UInt8, m = bom .big ∨ m = bom .little →
        (encodeBytes .big (c :: cs)).take 2 ≠ m := by
      intro m hm heq
      unfold encodeBytes encodeChars at heq
      rw [List.flatMap_cons] at heq
      unfold encodeChar at heq
      by_cases hb : c.toNat < 0x10000
      · rw [encodeNat_lt hb, List.singleton_append, take_two_serialize_big] at heq
        simp only [Silmaril.Formats.Utf16.unitBytes, toNat_ofNat16 hb] at heq
        rcases hm with rfl | rfl <;>
          simp only [bom, List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat',
            UInt8.reduceToNat, and_true] at heq <;> omega
      · rw [encodeNat_ge hb, List.cons_append, take_two_serialize_big] at heq
        simp only [Silmaril.Formats.Utf16.unitBytes,
          toNat_ofNat16 (k := 0xD800 + (c.toNat - 0x10000) / 0x400) (by omega)] at heq
        rcases hm with rfl | rfl <;>
          simp only [bom, List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat',
            UInt8.reduceToNat, and_true] at heq <;> omega
    unfold decodeScheme
    rw [ite_neg' (hne _ (.inl rfl)), ite_neg' (hne _ (.inr rfl)), decodeBytes_eq_some_iff]

end Silmaril.Proofs.Formats.Unicode.UTF16

end
