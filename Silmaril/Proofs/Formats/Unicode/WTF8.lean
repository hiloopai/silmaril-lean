module

public import Silmaril.Formats.Unicode.WTF8.Defs
public import Silmaril.Proofs.Formats.Unicode.UTF8
public import Silmaril.Proofs.Formats.Unicode.UTF16

/-! Proofs for `Silmaril.Formats.Unicode.WTF8.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Unicode.WTF8

open Silmaril.Formats.Unicode Silmaril.Formats.Unicode.WTF8
open Silmaril.Proofs.Formats.Unicode.CodePoint

theorem decode?_eq_some_iff {bs : List UInt8} {cps : List CodePoint} :
    decode? bs = some cps ↔ PairFree cps ∧ bs = encode cps := by
  unfold decode?
  cases h : UTF8.decode bs with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ he
    rw [he, encode, Silmaril.Proofs.Formats.Unicode.UTF8.decode_encode] at h
    cases h
  | some cps' =>
    have he := Silmaril.Proofs.Formats.Unicode.UTF8.decode_eq_some_iff.mp h
    by_cases hp : pairFree cps' = true
    · simp only [hp, ite_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hp, he⟩
      · rintro ⟨-, he'⟩
        exact Silmaril.Proofs.Formats.Unicode.UTF8.encode_injective (he.symm.trans he')
    · simp only [hp, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff, not_and]
      intro hp' he'
      have := Silmaril.Proofs.Formats.Unicode.UTF8.encode_injective (he.symm.trans he')
      subst this; exact hp hp'

theorem isWellFormed_iff {bs : List UInt8} : isWellFormed bs = true ↔ IsWellFormed bs := by
  unfold isWellFormed IsWellFormed
  rw [Option.isSome_iff_exists]
  simp only [decode?_eq_some_iff]

theorem decode?_encode {cps : List CodePoint} (h : PairFree cps) :
    decode? (encode cps) = some cps :=
  decode?_eq_some_iff.mpr ⟨h, rfl⟩

theorem decode?_ofWTF16 (us : List UInt16) :
    decode? (ofWTF16 us) = some (UTF16.toCodePoints us) :=
  decode?_encode (Silmaril.Proofs.Formats.Unicode.UTF16.pairFree_toCodePoints us)

theorem ofWTF16_isWellFormed (us : List UInt16) : IsWellFormed (ofWTF16 us) :=
  ⟨_, Silmaril.Proofs.Formats.Unicode.UTF16.pairFree_toCodePoints us, rfl⟩

theorem toWTF16?_ofWTF16 (us : List UInt16) : toWTF16? (ofWTF16 us) = some us := by
  simp [toWTF16?, decode?_ofWTF16, Silmaril.Proofs.Formats.Unicode.UTF16.encode_toCodePoints]

theorem ofWTF16_of_toWTF16? {bs : List UInt8} {us : List UInt16} (h : toWTF16? bs = some us) :
    ofWTF16 us = bs := by
  simp only [toWTF16?, Option.map_eq_some_iff] at h
  obtain ⟨cps, hd, rfl⟩ := h
  obtain ⟨hp, rfl⟩ := decode?_eq_some_iff.mp hd
  rw [ofWTF16, Silmaril.Proofs.Formats.Unicode.UTF16.toCodePoints_encode hp]

theorem toWTF16?_eq_some_iff {bs : List UInt8} {us : List UInt16} :
    toWTF16? bs = some us ↔ bs = ofWTF16 us :=
  ⟨fun h => (ofWTF16_of_toWTF16? h).symm, fun h => h ▸ toWTF16?_ofWTF16 us⟩

theorem ofWTF16_injective : Function.Injective ofWTF16 := fun a b h => by
  have := toWTF16?_ofWTF16 a
  rwa [h, toWTF16?_ofWTF16, Option.some.injEq, eq_comm] at this

/-! ## UTF-8 inside WTF-8, and the scalar projections -/

theorem encode_map_ofChar (cs : List Char) :
    encode (cs.map CodePoint.ofChar) = UTF8.encodeChars cs :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encode_map_ofChar cs

theorem decode?_encodeChars (cs : List Char) :
    decode? (UTF8.encodeChars cs) = some (cs.map CodePoint.ofChar) := by
  rw [← encode_map_ofChar]; exact decode?_encode (pairFree_map_ofChar cs)

theorem toScalars?_eq_decodeStrict (bs : List UInt8) :
    WTF8.toScalars? bs = UTF8.decodeStrict bs := by
  unfold WTF8.toScalars? UTF8.decodeStrict decode?
  cases h : UTF8.decode bs with
  | none => rfl
  | some cps =>
    by_cases hp : pairFree cps = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ite_false, Option.bind_none, Option.bind_some]
      cases hs : Formats.Unicode.toScalars? cps with
      | none => rfl
      | some cs => exact absurd (toScalars?_eq_some_iff.mp hs ▸ pairFree_map_ofChar cs) hp

theorem toScalarsLossy_encodeChars (cs : List Char) :
    WTF8.toScalarsLossy (UTF8.encodeChars cs) = some cs := by
  simp [WTF8.toScalarsLossy, decode?_encodeChars, toScalarsLossy_map_ofChar]

/-! ## Concatenation -/

theorem concat_eq_some {a b : List UInt8} {x y : List UInt16} (ha : toWTF16? a = some x)
    (hb : toWTF16? b = some y) : concat a b = some (ofWTF16 (x ++ y)) := by
  simp [concat, ha, hb]

theorem concat_isWellFormed {a b c : List UInt8} (h : concat a b = some c) : IsWellFormed c := by
  unfold concat at h
  cases ha : toWTF16? a <;> cases hb : toWTF16? b <;> simp [ha, hb] at h
  subst h; exact ofWTF16_isWellFormed _

/-- Concatenation of WTF-8 strings is concatenation of their WTF-16 strings. -/
theorem toWTF16?_concat {a b : List UInt8} {x y : List UInt16} (ha : toWTF16? a = some x)
    (hb : toWTF16? b = some y) : (concat a b).bind toWTF16? = some (x ++ y) := by
  rw [concat_eq_some ha hb, Option.bind_some, toWTF16?_ofWTF16]

/-- When the junction is not a high surrogate followed by a low one, WTF-8 concatenation is byte
concatenation. -/
theorem concat_eq_append {a b : List UInt8} {p q : List CodePoint} (ha : decode? a = some p)
    (hb : decode? b = some q)
    (hj : ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, ¬ (IsHighSurrogate x.val ∧ IsLowSurrogate y.val)) :
    concat a b = some (a ++ b) := by
  obtain ⟨hp, rfl⟩ := decode?_eq_some_iff.mp ha
  obtain ⟨hq, rfl⟩ := decode?_eq_some_iff.mp hb
  have hx : toWTF16? (encode p) = some (UTF16.encode p) := by simp [toWTF16?, ha]
  have hy : toWTF16? (encode q) = some (UTF16.encode q) := by simp [toWTF16?, hb]
  have he : UTF16.encode p ++ UTF16.encode q = UTF16.encode (p ++ q) := by
    simp [UTF16.encode]
  rw [concat_eq_some hx hy, ofWTF16, he,
    Silmaril.Proofs.Formats.Unicode.UTF16.toCodePoints_encode (pairFree_append hp hq hj)]
  simp [encode, UTF8.encode]
