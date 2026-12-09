module

public import Silmaril.Languages.Starlark.FloatText.Operational.Defs
import Silmaril.Languages.Starlark.IntegerText.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.FloatText

open Silmaril.Languages.Starlark.FloatText
open Silmaril.Languages.Starlark.IntegerText (digitCode scanDigits scanDigits_iff splitSign)

private theorem normalizes_of_clean (base : Nat) (previous : Bool) (raw digits : List Char)
    (h : cleanDigits base previous raw = some digits) : NormalizesDigits base previous raw digits := by
  cases raw with
  | nil =>
    rw [cleanDigits] at h
    cases h
    exact .nil previous
  | cons c rest =>
    rw [cleanDigits.eq_def] at h
    by_cases sep : c = '_'
    · subst c
      cases rest with
      | nil => simp at h
      | cons d tail =>
        simp only [↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
        split at h
        · rename_i good
          obtain ⟨out, read, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨⟨rfl, ne⟩, range⟩ := good
          exact .separator ne range (normalizes_of_clean base true tail out read)
        · contradiction
    · simp only [sep, ite_false] at h
      split at h
      · rename_i range
        obtain ⟨out, read, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .digit sep range (normalizes_of_clean base true rest out read)
      · contradiction
termination_by raw.length

private theorem clean_of_normalizes {base : Nat} {previous : Bool} {raw digits : List Char}
    (h : NormalizesDigits base previous raw digits) : cleanDigits base previous raw = some digits := by
  induction h with
  | nil => rw [cleanDigits]
  | digit ne range _ ih =>
    rw [cleanDigits.eq_def]
    simp [ne, range, ih]
  | separator ne range _ ih =>
    rw [cleanDigits.eq_def]
    simp [ne, range, ih]

private theorem cleanDigits_iff (base : Nat) (previous : Bool) (raw digits : List Char) :
    NormalizesDigits base previous raw digits ↔ cleanDigits base previous raw = some digits :=
  ⟨clean_of_normalizes, normalizes_of_clean base previous raw digits⟩

private theorem readsMantissa_iff (radix : Radix) (chars : List Char) (n places : Nat) :
    ReadsMantissa radix chars n places ↔ mantissa radix chars = some (n, places) := by
  constructor
  · intro h
    cases h with
    | digits left right nonempty value =>
      have scan := (scanDigits_iff _ _ 0 n).mpr ⟨n, value, by simp⟩
      simp [mantissa, clean_of_normalizes left, clean_of_normalizes right, scan]
      intro emptyWhole emptyFraction
      apply nonempty
      simp [emptyWhole, emptyFraction]
  · intro h
    simp only [mantissa, bind, Option.bind_eq_some_iff] at h
    obtain ⟨whole, left, fraction, right, finish⟩ := h
    split at finish
    · contradiction
    · rename_i nonempty
      obtain ⟨result, scan, equal⟩ := Option.bind_eq_some_iff.mp finish
      obtain ⟨value, rule, rfl⟩ := (scanDigits_iff ..).mp scan
      simp at equal
      obtain ⟨rfl, rfl⟩ := equal
      exact .digits (normalizes_of_clean _ _ _ _ left) (normalizes_of_clean _ _ _ _ right)
        (by simpa using nonempty) rule

private theorem readsExponent_iff (radix : Radix) (power : Option (List Char)) (exponent : Int) :
    ReadsExponent radix power exponent ↔ readExponent radix power = some exponent := by
  constructor
  · intro h
    cases h with
    | omitted => rfl
    | @written _ _ _ n normalized nonempty value =>
      have scan := (scanDigits_iff _ _ 0 n).mpr ⟨n, value, by simp⟩
      simp [readExponent, clean_of_normalizes normalized, nonempty, scan]
  · intro h
    cases power with
    | none => cases radix <;> simp [readExponent] at h
              subst exponent; exact .omitted
    | some chars =>
      simp only [readExponent, bind, Option.bind_eq_some_iff] at h
      obtain ⟨digits, clean, finish⟩ := h
      split at finish
      · contradiction
      · rename_i nonempty
        obtain ⟨n, scan, equal⟩ := Option.bind_eq_some_iff.mp finish
        obtain ⟨value, rule, rfl⟩ := (scanDigits_iff ..).mp scan
        simp at equal
        subst exponent
        exact .written (normalizes_of_clean _ _ _ _ clean) (by simpa using nonempty) rule

private theorem readsNumeral_iff (negative : Bool) (radix : Radix) (chars : List Char) (value : Finite) :
    ReadsNumeral negative radix chars value ↔ numeral negative radix chars = some value := by
  constructor
  · intro h
    cases h with
    | parts n e => simp [numeral, (readsMantissa_iff ..).mp n, (readsExponent_iff ..).mp e]
  · intro h
    simp only [numeral, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨coefficient, places⟩, n, exponent, e, equal⟩ := h
    cases equal
    exact .parts ((readsMantissa_iff ..).mpr n) ((readsExponent_iff ..).mpr e)

theorem readsToken_iff (chars : List Char) (token : Token) :
    ReadsToken chars token ↔ parse chars = some token := by
  constructor
  · intro h
    cases h with
    | special found => simp [parse, found]
    | numeral notSpecial reads => simp [parse, notSpecial, (readsNumeral_iff ..).mp reads]
  · intro h
    simp only [parse] at h
    split at h
    · rename_i found
      cases h
      exact .special found
    · rename_i notSpecial
      obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .numeral notSpecial ((readsNumeral_iff ..).mpr read)

end Silmaril.Proofs.Languages.Starlark.FloatText
