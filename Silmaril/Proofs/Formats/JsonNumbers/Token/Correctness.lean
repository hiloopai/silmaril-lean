module

public import Silmaril.Formats.JsonNumbers.Token.Defs
public import Silmaril.Formats.JsonWire.Lexer.Defs
import Silmaril.Formats.JsonWire.Grammar.Thms
import Silmaril.Formats.Utf8.Thms
import Silmaril.Proofs.Formats.JsonNumbers.Tokens

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonNumbers.Token

open RegularExpression Silmaril.Formats.Utf8
open Silmaril.Formats.JsonNumbers
open Silmaril.Formats.JsonNumbers.Token
open Silmaril.Formats.JsonNumbers.Token.Internal
open Silmaril.Formats.JsonBytes (digit digit19 digits int frac exp number)
open Silmaril.Proofs.Formats.JsonNumbers.Tokens (mem_digit mem_star_digit int_digits)

private theorem checked_some {p : List UInt8 → Bool} (field : {w // p w = true}) :
    checked p field.val = some field := by
  simp [checked, field.property]

private theorem checked_val {p : List UInt8 → Bool} {bs : List UInt8}
    {field : {w // p w = true}} (h : checked p bs = some field) : field.val = bs := by
  unfold checked at h
  split at h
  · cases h
    rfl
  · contradiction

private theorem star_digit_of_all {bs : List UInt8} (h : ∀ b ∈ bs, isDigit b = true) :
    bs ∈ (star digit).matches' := by
  rw [matches'_star, Language.mem_kstar]
  refine ⟨bs.map ([·]), by rw [← List.flatMap_def, List.flatMap_singleton'], ?_⟩
  intro w hw
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
  exact mem_digit.mpr ⟨b, rfl, h b hb⟩

theorem digitsB_iff {bs : List UInt8} : digitsB bs = true ↔ bs ∈ digits.matches' := by
  cases bs with
  | nil =>
    simp only [digitsB, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      false_iff, digits, matches'_mul, Language.mem_mul, mem_digit]
    rintro ⟨_, ⟨b, rfl, _⟩, _, _, h⟩
    cases h
  | cons b bs =>
    simp only [digitsB, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_cons,
      Bool.and_eq_true, List.all_eq_true, digits, matches'_mul, Language.mem_mul, mem_digit]
    constructor
    · rintro ⟨hb, hbs⟩
      exact ⟨[b], ⟨b, rfl, hb⟩, bs, star_digit_of_all hbs, rfl⟩
    · rintro ⟨_, ⟨d, rfl, hd⟩, tail, ht, h⟩
      cases h
      exact ⟨hd, mem_star_digit ht⟩

theorem integerB_iff {bs : List UInt8} : integerB bs = true ↔ bs ∈ int.matches' := by
  constructor
  · intro h
    cases bs with
    | nil => contradiction
    | cons b bs =>
      by_cases hb : b = 0x30
      · subst b
        have : bs = [] := List.isEmpty_iff.mp h
        subst bs
        exact Or.inl rfl
      · have hd : isDigit b = true ∧ ∀ x ∈ bs, isDigit x = true := by
          simpa [integerB.eq_def, hb, digitsB] using h
        have hr := (show 0x30 ≤ b ∧ b ≤ 0x39 by simpa [isDigit] using hd.1)
        have hlo : (0x31 : UInt8) ≤ b := by
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at hr ⊢
          have hne : b.toNat ≠ 0x30 := fun h => hb (UInt8.toNat_inj.mp h)
          omega
        exact Or.inr ⟨[b], mem_byteRange.mpr ⟨b, rfl, hlo, hr.2⟩,
          bs, star_digit_of_all hd.2, rfl⟩
  · change bs ∈ (char 0x30 + digit19 * star digit).matches' → _
    simp only [matches'_add, Language.mem_add, matches'_char,
      matches'_mul, Language.mem_mul, digit19, mem_byteRange]
    rintro (rfl | ⟨_, ⟨b, rfl, hlo, hhi⟩, tail, ht, rfl⟩)
    · rfl
    · have hn : b ≠ 0x30 := fun h => by subst b; contradiction
      have hd : isDigit b = true := by
        simpa [isDigit] using And.intro (UInt8.le_trans (by decide : (0x30 : UInt8) ≤ 0x31) hlo) hhi
      simpa [integerB.eq_def, hn, digitsB, hd] using mem_star_digit ht

private theorem digits_all (d : Digits) : ∀ b ∈ d.val, isDigit b = true :=
  List.all_eq_true.mp ((Bool.and_eq_true_iff.mp d.property).2)

private theorem integer_all (t : Token) : ∀ b ∈ t.integer.val, isDigit b = true := by
  obtain ⟨d, ds, he, hd, hs⟩ := int_digits (integerB_iff.mp t.integer.property)
  rw [he]
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hd
  · exact hs b hb

private theorem exponent_stop (e : Option Exponent) :
    (renderExponent e).takeWhile isDigit = [] ∧
      (renderExponent e).dropWhile isDigit = renderExponent e := by
  cases e with
  | none => exact ⟨rfl, rfl⟩
  | some e => cases e with | mk marker sign ds => cases marker <;> exact ⟨rfl, rfl⟩

private theorem suffix_stop (f : Option Digits) (e : Option Exponent) :
    (renderFraction f ++ renderExponent e).takeWhile isDigit = [] ∧
      (renderFraction f ++ renderExponent e).dropWhile isDigit =
        renderFraction f ++ renderExponent e := by
  cases f with
  | none => exact exponent_stop e
  | some f => exact ⟨rfl, rfl⟩

private theorem split_integer (t : Token) :
    t.renderUnsigned.takeWhile isDigit = t.integer.val ∧
      t.renderUnsigned.dropWhile isDigit = renderFraction t.fraction ++ renderExponent t.exponent := by
  simp [renderUnsigned, List.takeWhile_append_of_pos (integer_all t),
    List.dropWhile_append_of_pos (integer_all t), (suffix_stop t.fraction t.exponent).1,
    (suffix_stop t.fraction t.exponent).2]

private theorem split_fraction (f : Digits) (e : Option Exponent) :
    (f.val ++ renderExponent e).takeWhile isDigit = f.val ∧
      (f.val ++ renderExponent e).dropWhile isDigit = renderExponent e := by
  simp [List.takeWhile_append_of_pos (digits_all f), List.dropWhile_append_of_pos (digits_all f),
    (exponent_stop e).1, (exponent_stop e).2]

private theorem unsigned_head_ne_minus (t : Token) : ∃ b bs, t.renderUnsigned = b :: bs ∧
    b ≠ 0x2D := by
  obtain ⟨d, ds, he, hd, _⟩ := int_digits (integerB_iff.mp t.integer.property)
  exact ⟨d, ds ++ (renderFraction t.fraction ++ renderExponent t.exponent),
    by simp [renderUnsigned, he], fun h => by subst d; contradiction⟩

private theorem splitSign_render (t : Token) : splitSign t.render = (t.negative, t.renderUnsigned) := by
  cases h : t.negative
  · obtain ⟨b, bs, hu, hb⟩ := unsigned_head_ne_minus t
    simp [render, h, hu, splitSign.eq_def, hb]
  · simp [render, h, splitSign]

private theorem parseExponent_render (e : Option Exponent) :
    parseExponent? (renderExponent e) = some e := by
  cases e with
  | none => rfl
  | some e =>
    obtain ⟨marker, sign, ds⟩ := e
    have hsign : splitExponentSign (sign.render ++ ds.val) = (sign, ds.val) := by
      cases sign with
      | plus => rfl
      | minus => rfl
      | implicit =>
        cases h : ds.val with
        | nil => rfl
        | cons b bs =>
          have hd := digits_all ds b (by simp [h])
          have h₁ : b ≠ 0x2B := fun he => by subst b; contradiction
          have h₂ : b ≠ 0x2D := fun he => by subst b; contradiction
          simp [ExponentSign.render, splitExponentSign.eq_def, h₁, h₂]
    cases marker <;> simp [renderExponent, Exponent.render, ExponentMarker.byte, parseExponent?,
      parseExponentBody?, hsign, checked_some]

private theorem parseFraction_render (f : Option Digits) (e : Option Exponent) :
    parseFraction? (renderFraction f ++ renderExponent e) = some (f, renderExponent e) := by
  cases f with
  | none => cases e with
    | none => rfl
    | some e => cases e with | mk marker sign ds => cases marker <;> rfl
  | some f => simp [renderFraction, parseFraction?, (split_fraction f e).1,
      (split_fraction f e).2, checked_some]

theorem parse_render (t : Token) : parse? t.render = some t := by
  simp [parse?, splitSign_render, (split_integer t).1, (split_integer t).2, checked_some,
    parseFraction_render, parseExponent_render]

private theorem render_splitSign {bs : List UInt8} :
    (if (splitSign bs).1 then 0x2D :: (splitSign bs).2 else (splitSign bs).2) = bs := by
  unfold splitSign
  split <;> rfl

private theorem render_splitExponentSign (bs : List UInt8) :
    (splitExponentSign bs).1.render ++ (splitExponentSign bs).2 = bs := by
  unfold splitExponentSign
  split <;> rfl

private theorem render_parseExponentBody {marker : ExponentMarker} {bs : List UInt8} {e : Exponent}
    (h : parseExponentBody? marker bs = some e) : e.render = marker.byte :: bs := by
  simp only [parseExponentBody?, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ds, hd, rfl⟩ := h
  rw [Exponent.render, checked_val hd, render_splitExponentSign]

private theorem render_parseExponent {bs : List UInt8} {e : Option Exponent}
    (h : parseExponent? bs = some e) : renderExponent e = bs := by
  unfold parseExponent? at h
  split at h
  · cases h
    rfl
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact render_parseExponentBody he
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact render_parseExponentBody he
  · contradiction

private theorem render_parseFraction {bs rest : List UInt8} {f : Option Digits}
    (h : parseFraction? bs = some (f, rest)) : renderFraction f ++ rest = bs := by
  unfold parseFraction? at h
  split at h
  · simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨d, hd, rfl, rfl⟩ := h
    simp [renderFraction, checked_val hd]
  · cases h
    rfl

theorem render_parse {bs : List UInt8} {t : Token} (h : parse? bs = some t) : t.render = bs := by
  simp only [parse?, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨i, hi, ⟨f, rest⟩, hf, e, he, rfl⟩ := h
  simpa [render, renderUnsigned, checked_val hi, render_parseExponent he, render_parseFraction hf]
    using (render_splitSign (bs := bs))

private theorem mem_renderFraction (f : Option Digits) : renderFraction f ∈ (1 + frac).matches' := by
  cases f with
  | none => exact Or.inl rfl
  | some f =>
    simp only [frac, matches'_add, Language.mem_add, matches'_mul, Language.mem_mul,
      matches'_char]
    exact Or.inr ⟨[0x2E], rfl, f.val, digitsB_iff.mp f.property, rfl⟩

private theorem mem_renderExponent (e : Option Exponent) : renderExponent e ∈ (1 + exp).matches' := by
  cases e with
  | none => exact Or.inl rfl
  | some e =>
    simp only [exp, matches'_mul, matches'_add, Language.mem_mul, Language.mem_add, mem_anyOf]
    refine Or.inr ⟨[e.marker.byte] ++ e.sign.render, ⟨[e.marker.byte], ?_, e.sign.render, ?_, rfl⟩,
      e.digits.val, digitsB_iff.mp e.digits.property, by simp [renderExponent, Exponent.render]⟩
    · exact ⟨_, by cases e.marker <;> decide, rfl⟩
    · cases e.sign with
      | implicit => exact Or.inl rfl
      | plus => exact Or.inr ⟨0x2B, by decide, rfl⟩
      | minus => exact Or.inr ⟨0x2D, by decide, rfl⟩

private def minusBytes (negative : Bool) : List UInt8 := if negative then [0x2D] else []

theorem render_mem_rfc (t : Token) : t.render ∈ rfc := by
  simp only [rfc, number, matches'_mul, matches'_add, Language.mem_mul, Language.mem_add,
    matches'_char]
  refine ⟨minusBytes t.negative ++ t.integer.val ++ renderFraction t.fraction,
    ⟨minusBytes t.negative ++ t.integer.val,
      ⟨minusBytes t.negative, ?_, t.integer.val, integerB_iff.mp t.integer.property, rfl⟩,
      renderFraction t.fraction, mem_renderFraction t.fraction, rfl⟩,
    renderExponent t.exponent, mem_renderExponent t.exponent, ?_⟩
  · cases t.negative
    · exact Or.inl rfl
    · exact Or.inr rfl
  · cases h : t.negative <;> simp [minusBytes, h, render, renderUnsigned, List.append_assoc]

private theorem exists_render {bs : List UInt8} (h : bs ∈ rfc) : ∃ t : Token, t.render = bs := by
  simp only [rfc, number, frac, exp, matches'_mul, matches'_add, Language.mem_mul,
    Language.mem_add, matches'_char, mem_anyOf] at h
  obtain ⟨_, ⟨_, ⟨s, hs, i, hi, rfl⟩, f, hf, rfl⟩, e, he, rfl⟩ := h
  obtain ⟨negative, rfl⟩ : ∃ neg, minusBytes neg = s := by
    rcases hs with hs | hs
    · exact ⟨false, hs.symm⟩
    · exact ⟨true, hs.symm⟩
  obtain ⟨fraction, rfl⟩ : ∃ f', renderFraction f' = f := by
    rcases hf with hf | ⟨dot, hd, ds, hds, rfl⟩
    · exact ⟨none, hf.symm⟩
    · obtain rfl : dot = [0x2E] := hd
      exact ⟨some ⟨ds, digitsB_iff.mpr hds⟩, rfl⟩
  obtain ⟨exponent, rfl⟩ : ∃ e', renderExponent e' = e := by
    rcases he with he | ⟨_, ⟨_, ⟨marker, hm, rfl⟩, sg, hsg, rfl⟩, ds, hds, rfl⟩
    · exact ⟨none, he.symm⟩
    · obtain ⟨m, rfl⟩ : ∃ m : ExponentMarker, m.byte = marker := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ⟨.lower, rfl⟩
        · exact ⟨.upper, rfl⟩
      obtain ⟨sign, rfl⟩ : ∃ sign : ExponentSign, sign.render = sg := by
        rcases hsg with hsg | ⟨b, hb, rfl⟩
        · exact ⟨.implicit, hsg.symm⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact ⟨.minus, rfl⟩
          · exact ⟨.plus, rfl⟩
      exact ⟨some ⟨m, sign, ⟨ds, digitsB_iff.mpr hds⟩⟩, rfl⟩
  refine ⟨⟨negative, ⟨i, integerB_iff.mpr hi⟩, fraction, exponent⟩, ?_⟩
  cases negative <;> simp [minusBytes, render, renderUnsigned, List.append_assoc]

theorem parse_isSome_iff {bs : List UInt8} : (parse? bs).isSome ↔ bs ∈ rfc := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    exact render_parse ht ▸ render_mem_rfc t
  · intro h
    obtain ⟨t, rfl⟩ := exists_render h
    simp [parse_render]

private theorem unsigned_parts_render (t : Token) :
    unsignedParts t.renderUnsigned = (t.integer.val, (t.fraction.map Subtype.val).getD [],
      (t.exponent.map fun e => expValue (e.sign.render ++ e.digits.val)).getD 0) := by
  rw [unsignedParts, (split_integer t).1, (split_integer t).2]
  cases hf : t.fraction with
  | none =>
    cases he : t.exponent with
    | none => rfl
    | some e => cases e with | mk marker sign ds => cases marker <;> rfl
  | some f =>
    simp only [renderFraction, List.cons_append]
    rw [(split_fraction f t.exponent).1, (split_fraction f t.exponent).2]
    cases he : t.exponent <;> rfl

theorem denote_render (t : Token) : t.denote = value t.render := by
  have hu : unsignedValue t.renderUnsigned =
      (t.toDecimal.coefficient : ℚ) * (10 : ℚ) ^ t.toDecimal.exponent := by
    simp [unsignedValue, unsigned_parts_render, toDecimal]
  cases h : t.negative
  · obtain ⟨b, bs, hb, hn⟩ := unsigned_head_ne_minus t
    simpa [denote, render, toDecimal, h, hb, value.eq_def, hn] using hu.symm
  · simp [denote, render, h, value, hu, toDecimal]

open Silmaril.Formats.JsonWire.Internal in
theorem parse_isSome_iff_decimal {cs : List Char} :
    (parse? (encode cs)).isSome ↔ (decimal? .rfc8259 cs).isSome := by
  rw [parse_isSome_iff, rfc, mem_number]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := decimal?_complete h
    simp [hd]
  · intro h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
    exact (decimal?_sound hd).1

end Silmaril.Proofs.Formats.JsonNumbers.Token

end
