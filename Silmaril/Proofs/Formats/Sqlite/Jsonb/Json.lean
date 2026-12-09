module

public import Silmaril.Formats.Sqlite.Jsonb.Json.Defs
import Silmaril.Proofs.Formats.Sqlite.Jsonb.Header
import Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec

/-! # Proofs for faithful JSON tree correspondence (`Silmaril.Formats.Sqlite.Jsonb.Json.Thms`) -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Sqlite.Jsonb.Json

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Formats.Sqlite.Jsonb.Json
open Silmaril.Formats.Json (Decimal Units Tree)
open Silmaril.Proofs.Formats.Sqlite.Jsonb.Header
open Silmaril.Proofs.Formats.Sqlite.Jsonb.Codec

/-! ## Base-10 ASCII digit codec proofs -/

private theorem digit_ne {b c : UInt8} (hb : isAsciiDigit b = true) (hc : isAsciiDigit c = false) :
    b ≠ c := by
  intro heq; subst heq; rw [hb] at hc; cases hc

private theorem digit_byte_toNat {d : Nat} (hd : d < 10) :
    (UInt8.ofNat (0x30 + d)).toNat = 0x30 + d := by
  simp only [UInt8.toNat_ofNat']
  omega

private theorem digit_byte_isAsciiDigit {d : Nat} (hd : d < 10) :
    isAsciiDigit (UInt8.ofNat (0x30 + d)) = true := by
  unfold isAsciiDigit
  rw [digit_byte_toNat hd]
  simp; omega

private theorem digit_byte_val {d : Nat} (hd : d < 10) :
    (UInt8.ofNat (0x30 + d)).toNat - 0x30 = d := by
  rw [digit_byte_toNat hd]; omega

private theorem natDigitsPosAux_nonempty {fuel n : Nat} (hf : n < fuel) :
    natDigitsPosAux fuel n ≠ [] := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    unfold natDigitsPosAux
    split
    · simp
    · simp

private theorem natDigitsPosAux_all_digit {fuel n : Nat} (hf : n < fuel) :
    (natDigitsPosAux fuel n).all isAsciiDigit = true := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    unfold natDigitsPosAux
    split
    · rename_i hlt
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact digit_byte_isAsciiDigit hlt
    · rename_i hge
      have hdiv : n / 10 < f := by omega
      have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      rw [ih hdiv, digit_byte_isAsciiDigit hmod]
      rfl

private theorem parseNatDigitsAux_append_digit (acc : Nat) (bs : List UInt8) (b : UInt8)
    (hb : isAsciiDigit b = true) (v : Nat)
    (hp : parseNatDigitsAux acc bs = some v) :
    parseNatDigitsAux acc (bs ++ [b]) = some (v * 10 + (b.toNat - 0x30)) := by
  induction bs generalizing acc with
  | nil =>
    simp only [parseNatDigitsAux, Option.some.injEq] at hp
    subst hp
    simp only [List.nil_append, parseNatDigitsAux, hb, ↓reduceIte]
  | cons c cs ih =>
    simp only [List.cons_append, parseNatDigitsAux] at hp ⊢
    split at hp
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ih _ hp
    · cases hp

private theorem parseNatDigitsAux_natDigitsPosAux {fuel n : Nat} (hf : n < fuel) :
    parseNatDigitsAux 0 (natDigitsPosAux fuel n) = some n := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    unfold natDigitsPosAux
    split
    · rename_i hlt
      dsimp only [parseNatDigitsAux]
      rw [digit_byte_isAsciiDigit hlt]
      simp only [↓reduceIte, digit_byte_val hlt, Nat.zero_mul, Nat.zero_add]
    · rename_i hge
      have hdiv : n / 10 < f := by omega
      have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hsub := ih hdiv
      have happ := parseNatDigitsAux_append_digit 0 (natDigitsPosAux f (n / 10))
        (UInt8.ofNat (0x30 + n % 10)) (digit_byte_isAsciiDigit hmod) (n / 10) hsub
      rw [happ, digit_byte_val hmod]
      congr 1; omega

private theorem parseNatDigitsAux_eq_parseNatDigits {bs : List UInt8} (hne : bs ≠ []) :
    parseNatDigits? bs = parseNatDigitsAux 0 bs := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest =>
    simp [parseNatDigits?, parseNatDigitsAux]

theorem natDigits_nonempty (n : Nat) : natDigits n ≠ [] := by
  unfold natDigits
  split
  · simp
  · exact natDigitsPosAux_nonempty (by omega)

theorem natDigits_all_digit (n : Nat) : (natDigits n).all isAsciiDigit = true := by
  unfold natDigits
  split
  · decide
  · exact natDigitsPosAux_all_digit (by omega)

theorem parseNatDigits?_natDigits (n : Nat) : parseNatDigits? (natDigits n) = some n := by
  unfold natDigits
  split
  · rename_i h0
    have : n = 0 := beq_iff_eq.mp h0
    subst this; decide
  · rw [parseNatDigitsAux_eq_parseNatDigits (natDigitsPosAux_nonempty (by omega))]
    exact parseNatDigitsAux_natDigitsPosAux (by omega)

private theorem natDigits_head_ne_zero {n : Nat} (hn : n ≠ 0) :
    ∃ b rest, natDigits n = b :: rest ∧ isAsciiDigit b = true ∧ b ≠ 0x30 := by
  have haux : ∀ (fuel k : Nat), 0 < k → k < fuel →
      ∃ b rest, natDigitsPosAux fuel k = b :: rest ∧ isAsciiDigit b = true ∧ b ≠ 0x30 := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hf; omega
    | succ f ih =>
      intro k hk hf
      unfold natDigitsPosAux
      split
      · rename_i hlt
        refine ⟨UInt8.ofNat (0x30 + k), [], rfl, digit_byte_isAsciiDigit hlt, ?_⟩
        intro heq
        have hnat := congrArg UInt8.toNat heq
        rw [digit_byte_toNat hlt] at hnat
        have h30 : (0x30 : UInt8).toNat = 48 := rfl
        omega
      · rename_i hge
        obtain ⟨b, rest, heq, hdig, hne0⟩ := ih (k / 10) (by omega) (by omega)
        rw [heq]
        exact ⟨b, rest ++ [UInt8.ofNat (0x30 + k % 10)], rfl, hdig, hne0⟩
  unfold natDigits
  have hne : (n == 0) = false := by simp [hn]
  rw [hne]
  exact haux (n + 1) n (by omega) (by omega)

/-! ## Hex / UTF-16 `Json.Units` ↔ `JSONB_TEXTJ` proofs -/

private theorem hexNibble_isHex {n : Nat} (hn : n < 16) :
    isAsciiHexDigit (hexNibble n) = true := by
  unfold hexNibble isAsciiHexDigit isAsciiDigit
  split
  · rename_i h10
    have : (UInt8.ofNat (0x30 + n)).toNat = 0x30 + n := by simp; omega
    rw [this]; simp; omega
  · rename_i h10
    have : (UInt8.ofNat (0x57 + n)).toNat = 0x57 + n := by simp; omega
    rw [this]; simp; omega

private theorem hexDigitVal?_hexNibble {n : Nat} (hn : n < 16) :
    hexDigitVal? (hexNibble n) = some n := by
  unfold hexNibble hexDigitVal?
  split
  · rename_i h10
    have hnat : (UInt8.ofNat (0x30 + n)).toNat = 0x30 + n := by simp; omega
    rw [hnat]
    have hc : (0x30 ≤ 0x30 + n && 0x30 + n ≤ 0x39) = true := by simp; omega
    rw [hc]; simp
  · rename_i h10
    have hnat : (UInt8.ofNat (0x57 + n)).toNat = 0x57 + n := by simp; omega
    rw [hnat]
    have hc1 : (0x30 ≤ 0x57 + n && 0x57 + n ≤ 0x39) = false := by simp; omega
    have hc2 : (0x41 ≤ 0x57 + n && 0x57 + n ≤ 0x46) = false := by simp; omega
    have hc3 : (0x61 ≤ 0x57 + n && 0x57 + n ≤ 0x66) = true := by simp; omega
    rw [hc1, hc2, hc3]; simp; omega

private theorem decodeHex4?_encodeUnit (u : UInt16) :
    decodeHex4?
      (hexNibble (u.toNat / 4096 % 16))
      (hexNibble (u.toNat / 256 % 16))
      (hexNibble (u.toNat / 16 % 16))
      (hexNibble (u.toNat % 16)) = some u := by
  unfold decodeHex4?
  rw [hexDigitVal?_hexNibble (Nat.mod_lt _ (by decide)),
      hexDigitVal?_hexNibble (Nat.mod_lt _ (by decide)),
      hexDigitVal?_hexNibble (Nat.mod_lt _ (by decide)),
      hexDigitVal?_hexNibble (Nat.mod_lt _ (by decide))]
  simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq]
  apply UInt16.toNat_inj.mp
  have hu : u.toNat < 65536 := u.toNat_lt
  simp only [UInt16.toNat_ofNat']
  omega

theorem validTextJPayload_unitsToTextJBytes (units : Units) :
    validTextJPayload (unitsToTextJBytes units).toList = true := by
  simp only [unitsToTextJBytes, Bytes.toList_ofList]
  induction units with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons, encodeUnitEscape, List.cons_append, List.nil_append,
               validTextJPayload, isTextOkByte, isJsonSimpleEscape]
    simp only [hexNibble_isHex (Nat.mod_lt _ (by decide)), Bool.true_and, ih]
    rfl

theorem textToUnits?_unitsToTextJBytes (units : Units) :
    textToUnits? .textJ (unitsToTextJBytes units) = some units := by
  simp only [textToUnits?, unitsToTextJBytes, Bytes.toList_ofList]
  induction units with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons, encodeUnitEscape, List.cons_append, List.nil_append,
               decodeTextJUnitsAux, List.isEmpty_nil, ↓reduceIte,
               Bind.bind, Option.bind, Pure.pure]
    rw [decodeHex4?_encodeUnit u]
    dsimp only
    rw [ih]

/-! ## Exact `Json.Decimal` ↔ `JSONB_INT` / `JSONB_FLOAT` proofs -/

theorem validIntPayload_intDecimalBytes (d : Decimal) :
    validIntPayload (intDecimalBytes d).toList = true := by
  simp only [intDecimalBytes, Bytes.toList_ofList, validIntPayload]
  have hne := natDigits_nonempty d.coefficient
  have hall := natDigits_all_digit d.coefficient
  cases hneg : d.negative with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    cases hd : natDigits d.coefficient with
    | nil => exact absurd hd hne
    | cons b bs =>
      rw [hd] at hall
      exact ⟨⟨b, by simp⟩, hall⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : natDigits d.coefficient with
    | nil => exact absurd hd hne
    | cons b bs =>
      rw [hd] at hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hne2d : b ≠ 0x2d := digit_ne hall.1 (by decide)
      split
      · rename_i h; cases h; exact absurd rfl hne2d
      · simp [hall.1, hall.2]

private theorem validFloatLoop_all_digits (bs : List UInt8) (hdig : bs.all isAsciiDigit = true) :
    validFloatLoop true 2 bs = true := by
  induction bs with
  | nil => unfold validFloatLoop; decide
  | cons b rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdig
    unfold validFloatLoop
    simp only [hdig.1, ↓reduceIte]
    exact ih hdig.2

private theorem validFloatLoop_digits_then_signed_exp (bs expDigits : List UInt8) (negExp : Bool)
    (hdig : bs.all isAsciiDigit = true)
    (hedig : expDigits.all isAsciiDigit = true)
    (hene : expDigits ≠ []) :
    validFloatLoop true 0 (bs ++ 0x65 :: (if negExp then 0x2d :: expDigits else expDigits)) = true := by
  induction bs with
  | nil =>
    simp only [List.nil_append]
    unfold validFloatLoop
    have hnd : isAsciiDigit 0x65 = false := by decide
    rw [hnd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases negExp with
    | true =>
      have hne_bool : (!expDigits.isEmpty) = true := by
        cases expDigits with
        | nil => exact absurd rfl hene
        | cons _ _ => rfl
      simp only [show ((0x65 : UInt8) == 0x2e) = false by decide,
                 show ((0x65 : UInt8) == 0x65 || (0x65 : UInt8) == 0x45) = true by decide,
                 show (0 == 2) = false by decide,
                 show ((0x2d : UInt8) == 0x2b || (0x2d : UInt8) == 0x2d) = true by decide,
                 Bool.false_eq_true, ↓reduceIte, hne_bool, Bool.true_and]
      exact validFloatLoop_all_digits expDigits hedig
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases expDigits with
      | nil => exact absurd rfl hene
      | cons c cs =>
        simp only [List.all_cons, Bool.and_eq_true] at hedig
        have hns1 : c ≠ 0x2b := digit_ne hedig.1 (by decide)
        have hns2 : c ≠ 0x2d := digit_ne hedig.1 (by decide)
        have hns : (c == 0x2b || c == 0x2d) = false := by
          simp [hns1, hns2]
        simp only [hns, Bool.false_eq_true, ↓reduceIte, hedig.1, Bool.true_and]
        exact validFloatLoop_all_digits cs hedig.2
  | cons b rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdig
    simp only [List.cons_append]
    unfold validFloatLoop
    simp only [hdig.1, ↓reduceIte]
    exact ih hdig.2

theorem validFloatPayload_floatDecimalBytes (d : Decimal) :
    validFloatPayload true (floatDecimalBytes d).toList = true := by
  simp only [floatDecimalBytes, Bytes.toList_ofList]
  let expDigits := if d.exponent < 0 then natDigits d.exponent.natAbs else natDigits d.exponent.toNat
  let negExp : Bool := decide (d.exponent < 0)
  have hedig : expDigits.all isAsciiDigit = true := by
    dsimp only [expDigits]; split <;> exact natDigits_all_digit _
  have hene : expDigits ≠ [] := by
    dsimp only [expDigits]; split <;> exact natDigits_nonempty _
  have hexp_eq : (if d.exponent < 0 then 0x2d :: natDigits d.exponent.natAbs else natDigits d.exponent.toNat) =
      (if negExp then 0x2d :: expDigits else expDigits) := by
    dsimp only [expDigits, negExp]; split <;> simp_all
  rw [hexp_eq]
  have hclen : 1 ≤ (natDigits d.coefficient).length := by
    cases hd : natDigits d.coefficient with
    | nil => exact absurd hd (natDigits_nonempty d.coefficient)
    | cons _ _ => simp
  have helen : 1 ≤ (if negExp then 0x2d :: expDigits else expDigits).length := by
    cases negExp
    · cases he : expDigits with
      | nil => exact absurd he hene
      | cons _ _ => simp
    · simp
  have hloop_body :
      validFloatLoop true 0 (natDigits d.coefficient ++ 0x65 :: (if negExp then 0x2d :: expDigits else expDigits)) = true :=
    validFloatLoop_digits_then_signed_exp (natDigits d.coefficient) expDigits negExp
      (natDigits_all_digit d.coefficient) hedig hene
  have hbody_ok : ∀ (body : List UInt8),
      body = natDigits d.coefficient ++ 0x65 :: (if negExp then 0x2d :: expDigits else expDigits) →
      (match body with
       | 0x2e :: _ => false
       | 0x30 :: rest =>
         match rest with
         | c :: _ :: _ => (c == 0x2e || c == 0x65 || c == 0x45) && validFloatLoop true 0 rest
         | _ => false
       | _ => validFloatLoop true 0 body) = true := by
    intro body hbeq
    rw [hbeq]
    by_cases hc0 : d.coefficient = 0
    · have hnd0 : natDigits d.coefficient = [0x30] := by simp [hc0, natDigits]
      rw [hnd0]
      simp only [List.singleton_append]
      cases hrem : (if negExp then 0x2d :: expDigits else expDigits) with
      | nil => rw [hrem] at helen; simp at helen
      | cons r rs =>
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.true_and]
        have hloop0 := validFloatLoop_digits_then_signed_exp [] expDigits negExp rfl hedig hene
        simpa [hrem] using hloop0
    · obtain ⟨b, rest, hnd, hbdig, hbne0⟩ := natDigits_head_ne_zero hc0
      have hbne2e : b ≠ 0x2e := digit_ne hbdig (by decide)
      rw [hnd, List.cons_append]
      split
      · rename_i h; cases h; exact absurd rfl hbne2e
      · rename_i h; cases h; exact absurd rfl hbne0
      · rw [← List.cons_append, ← hnd]; exact hloop_body
  cases hneg : d.negative with
  | true =>
    simp only [↓reduceIte, List.singleton_append, validFloatPayload]
    have hlen3 : 3 ≤ (0x2d :: natDigits d.coefficient ++ 0x65 :: (if negExp then 0x2d :: expDigits else expDigits)).length := by
      simp only [List.length_cons, List.length_append]; omega
    simp only [List.cons_append]
    simp only [ge_iff_le, List.length_cons, List.length_append] at hlen3 ⊢
    have hdec3 : decide (3 ≤ (natDigits d.coefficient).length + ((if negExp = true then 45 :: expDigits else expDigits).length + 1) + 1) = true := by
      rw [decide_eq_true_eq]; omega
    have hlt2 : ¬ (natDigits d.coefficient).length + ((if negExp = true then 45 :: expDigits else expDigits).length + 1) + 1 < 2 := by omega
    simp only [hlt2, ↓reduceIte, hdec3]
    exact hbody_ok _ rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, validFloatPayload]
    have hlen_ge : ¬ (natDigits d.coefficient ++ 0x65 :: (if negExp then 0x2d :: expDigits else expDigits)).length < 2 := by
      simp only [List.length_append, List.length_cons]; omega
    simp only [hlen_ge, ↓reduceIte]
    cases hd : natDigits d.coefficient with
    | nil => exact absurd hd (natDigits_nonempty d.coefficient)
    | cons b bs =>
      have hall := natDigits_all_digit d.coefficient
      rw [hd] at hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hne2d : b ≠ 0x2d := digit_ne hall.1 (by decide)
      rw [List.cons_append]
      cases hne_tail : (if negExp then 0x2d :: expDigits else expDigits) with
      | nil => rw [hne_tail] at helen; simp at helen
      | cons e0 es =>
        split
        · rename_i h; exact absurd (List.cons.inj h).1 hne2d
        · exact hbody_ok _ (by rw [hd, hne_tail, List.cons_append])

theorem parseIntDecimal?_intDecimalBytes {d : Decimal} (hexp : d.exponent = 0) :
    parseIntDecimal? (intDecimalBytes d) = some d := by
  simp only [parseIntDecimal?, intDecimalBytes, Bytes.toList_ofList]
  cases hneg : d.negative with
  | true =>
    simp only [↓reduceIte, parseNatDigits?_natDigits, Option.map_some, Option.some.injEq]
    cases d; simp_all
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : natDigits d.coefficient with
    | nil => exact absurd hd (natDigits_nonempty d.coefficient)
    | cons b bs =>
      have hall := natDigits_all_digit d.coefficient
      rw [hd] at hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hne : b ≠ 0x2d := digit_ne hall.1 (by decide)
      have hne : b ≠ 0x2d := digit_ne hall.1 (by decide)
      split
      · rename_i h; exact absurd (List.cons.inj h).1 hne
      · rw [← hd, parseNatDigits?_natDigits]
        simp only [Option.map_some, Option.some.injEq]
        cases d; simp_all

private theorem takeWhile_digits_append_e (bs rest : List UInt8)
    (hdig : bs.all isAsciiDigit = true) :
    (bs ++ 0x65 :: rest).takeWhile isAsciiDigit = bs ∧
    (bs ++ 0x65 :: rest).dropWhile isAsciiDigit = 0x65 :: rest := by
  induction bs with
  | nil =>
    have hnd : isAsciiDigit 0x65 = false := by decide
    simp [hnd]
  | cons b cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdig
    obtain ⟨ht, hd⟩ := ih hdig.2
    simp [hdig.1, ht, hd]

theorem parseFloatDecimal?_floatDecimalBytes {d : Decimal} :
    parseFloatDecimal? (floatDecimalBytes d) = some d := by
  simp only [parseFloatDecimal?, floatDecimalBytes, Bytes.toList_ofList]
  let expBytes := if d.exponent < 0 then 0x2d :: natDigits d.exponent.natAbs else natDigits d.exponent.toNat
  have htw := takeWhile_digits_append_e (natDigits d.coefficient) expBytes
    (natDigits_all_digit d.coefficient)
  have hexp_parse : parseExpPart? expBytes = some d.exponent := by
    dsimp only [expBytes]
    split
    · rename_i hlt
      simp only [parseExpPart?, parseNatDigits?_natDigits, Option.map_some, Option.some.injEq]
      cases hex : d.exponent with
      | ofNat n =>
        rw [hex] at hlt
        exact absurd hlt (Int.not_lt.mpr (Int.natCast_nonneg n))
      | negSucc n => rfl
    · rename_i hge
      unfold parseExpPart?
      cases hd : natDigits d.exponent.toNat with
      | nil => exact absurd hd (natDigits_nonempty _)
      | cons b bs =>
        have hall := natDigits_all_digit d.exponent.toNat
        rw [hd] at hall
        simp only [List.all_cons, Bool.and_eq_true] at hall
        have hne1 : b ≠ 0x2b := digit_ne hall.1 (by decide)
        have hne2 : b ≠ 0x2d := digit_ne hall.1 (by decide)
        split
        · rename_i h; cases h; exact absurd rfl hne1
        · rename_i h; cases h; exact absurd rfl hne2
        · rw [← hd, parseNatDigits?_natDigits]
          simp only [Option.map_some, Option.some.injEq]
          cases hex : d.exponent with
          | ofNat n => rfl
          | negSucc n => rw [hex] at hge; simp at hge
  have hcore : ∀ (neg : Bool), neg = d.negative →
      (let body := natDigits d.coefficient ++ 0x65 :: expBytes
       let intPart := body.takeWhile isAsciiDigit
       let afterInt := body.dropWhile isAsciiDigit
       match parseNatDigits? intPart with
       | none => none
       | some intVal =>
         match afterInt with
         | 0x2e :: afterDot =>
           let fracPart := afterDot.takeWhile isAsciiDigit
           let afterFrac := afterDot.dropWhile isAsciiDigit
           match parseNatDigits? fracPart with
           | none => none
           | some fracVal =>
             let coeff := intVal * 10 ^ fracPart.length + fracVal
             let baseExp : Int := -(Int.ofNat fracPart.length)
             match afterFrac with
             | [] => some ⟨neg, coeff, baseExp⟩
             | 0x65 :: expRest | 0x45 :: expRest =>
               (parseExpPart? expRest).map fun e => ⟨neg, coeff, baseExp + e⟩
             | _ => none
         | 0x65 :: expRest | 0x45 :: expRest =>
           (parseExpPart? expRest).map fun e => ⟨neg, intVal, e⟩
         | _ => none) = some d := by
    intro neg hnegeq
    dsimp only
    rw [htw.1, htw.2, parseNatDigits?_natDigits]
    simp only [hexp_parse, Option.map_some, Option.some.injEq]
    cases d; simp_all
  cases hneg : d.negative with
  | true =>
    simp only [↓reduceIte, List.singleton_append]
    exact hcore true hneg.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    cases hd : natDigits d.coefficient with
    | nil => exact absurd hd (natDigits_nonempty _)
    | cons b bs =>
      have hall := natDigits_all_digit d.coefficient
      rw [hd] at hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hne : b ≠ 0x2d := digit_ne hall.1 (by decide)
      have hpair :
          (match b :: (bs ++ 0x65 :: expBytes) with
           | 0x2d :: tail => (true, tail)
           | x => (false, x)) = (false, natDigits d.coefficient ++ 0x65 :: expBytes) := by
        split
        · rename_i h; exact absurd (List.cons.inj h).1 hne
        · rw [hd, List.cons_append]
      rw [List.cons_append]
      change (match (match b :: (bs ++ 0x65 :: expBytes) with
                     | 0x2d :: tail => (true, tail)
                     | x => (false, x)) with
              | (neg, body) =>
                let intPart := body.takeWhile isAsciiDigit
                let afterInt := body.dropWhile isAsciiDigit
                match parseNatDigits? intPart with
                | none => none
                | some intVal =>
                  match afterInt with
                  | 0x2e :: afterDot =>
                    let fracPart := afterDot.takeWhile isAsciiDigit
                    let afterFrac := afterDot.dropWhile isAsciiDigit
                    match parseNatDigits? fracPart with
                    | none => none
                    | some fracVal =>
                      let coeff := intVal * 10 ^ fracPart.length + fracVal
                      let baseExp : Int := -(Int.ofNat fracPart.length)
                      match afterFrac with
                      | [] => some ⟨neg, coeff, baseExp⟩
                      | 0x65 :: expRest | 0x45 :: expRest =>
                        (parseExpPart? expRest).map fun e => ⟨neg, coeff, baseExp + e⟩
                      | _ => none
                  | 0x65 :: expRest | 0x45 :: expRest =>
                    (parseExpPart? expRest).map fun e => ⟨neg, intVal, e⟩
                  | _ => none) = some d
      rw [hpair]
      exact hcore false hneg.symm

/-! ## Faithful `Json.Tree.Rfc` ↔ `Jsonb.Node` round-trip -/

mutual
  theorem toJsonTree?_ofJsonTree : ∀ (t : Tree.Rfc), toJsonTree? (ofJsonTree t) = some t
    | .scalar none => rfl
    | .scalar (some (.bool b)) => rfl
    | .scalar (some (.string u)) => by
      simp [ofJsonTree, toJsonTree?, textToUnits?_unitsToTextJBytes, Tree.string]
    | .scalar (some (.number d)) => by
      unfold ofJsonTree ofDecimal
      split
      · rename_i h0
        have hexp : d.exponent = 0 := beq_iff_eq.mp h0
        simp [toJsonTree?, parseIntDecimal?_intDecimalBytes hexp, Tree.number]
      · simp [toJsonTree?, parseFloatDecimal?_floatDecimalBytes, Tree.number]
    | .array items => by
      simp [ofJsonTree, toJsonTree?, toJsonTreeList?_ofJsonTreeList items]
    | .object members => by
      simp [ofJsonTree, toJsonTree?, toJsonTreeMembers?_ofJsonTreeMembers members]

  theorem toJsonTreeList?_ofJsonTreeList :
      ∀ (xs : List Tree.Rfc), toJsonTreeList? (ofJsonTreeList xs) = some xs
    | [] => rfl
    | x :: xs => by
      simp [ofJsonTreeList, toJsonTreeList?, toJsonTree?_ofJsonTree x,
            toJsonTreeList?_ofJsonTreeList xs]

  theorem toJsonTreeMembers?_ofJsonTreeMembers :
      ∀ (ms : List (Units × Tree.Rfc)), toJsonTreeMembers? (ofJsonTreeMembers ms) = some ms
    | [] => rfl
    | (k, v) :: ms => by
      simp [ofJsonTreeMembers, toJsonTreeMembers?, textToUnits?_unitsToTextJBytes k,
            toJsonTree?_ofJsonTree v, toJsonTreeMembers?_ofJsonTreeMembers ms]
end

theorem ofJsonTree_injective {t₁ t₂ : Tree.Rfc} (h : ofJsonTree t₁ = ofJsonTree t₂) :
    t₁ = t₂ := by
  have h1 := toJsonTree?_ofJsonTree t₁
  have h2 := toJsonTree?_ofJsonTree t₂
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-! ## Well-formedness and end-to-end binary round-trip for `ofJsonTree` -/

mutual
  theorem ofJsonTree_wellFormedAt :
      ∀ (t : Tree.Rfc) (depth depthLimit : Nat),
        depth + (ofJsonTree t).depth - 1 ≤ depthLimit →
        (ofJsonTree t).encodeList.length < 2 ^ 32 →
        (ofJsonTree t).WellFormedAt depth depthLimit
    | .scalar none, depth, depthLimit, hd, _ => by
      simp [ofJsonTree, Node.depth] at hd; simp [ofJsonTree, Node.WellFormedAt]; omega
    | .scalar (some (.bool b)), depth, depthLimit, hd, _ => by
      simp [ofJsonTree, Node.depth] at hd; simp [ofJsonTree, Node.WellFormedAt]; omega
    | .scalar (some (.string u)), depth, depthLimit, hd, hsz => by
      simp only [ofJsonTree, Node.depth] at hd
      simp only [ofJsonTree, Node.encodeList, List.length_append, Bytes.length_toList] at hsz
      refine ⟨by omega, ?_, by omega⟩
      simpa [validScalarPayload, TextKind.toTag] using validTextJPayload_unitsToTextJBytes u
    | .scalar (some (.number d)), depth, depthLimit, hd, hsz => by
      unfold ofJsonTree ofDecimal at hd hsz ⊢
      by_cases h0 : d.exponent = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte] at hd hsz ⊢
        simp only [Node.depth] at hd
        simp only [Node.encodeList, List.length_append, Bytes.length_toList] at hsz
        exact ⟨by omega, validIntPayload_intDecimalBytes d, by omega⟩
      · have hne : (d.exponent == 0) = false := beq_eq_false_iff_ne.mpr h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hd hsz ⊢
        simp only [Node.depth] at hd
        simp only [Node.encodeList, List.length_append, Bytes.length_toList] at hsz
        exact ⟨by omega, validFloatPayload_floatDecimalBytes d, by omega⟩
    | .array items, depth, depthLimit, hd, hsz => by
      simp only [ofJsonTree, Node.depth] at hd
      simp only [ofJsonTree, Node.encodeList, List.length_append] at hsz
      have hsub_len : (Node.encodeArrayItems (ofJsonTreeList items)).length < 2 ^ 32 := by omega
      exact ⟨by omega, hsub_len,
             ofJsonTreeList_wellFormedAt items (depth + 1) depthLimit (by omega) hsub_len⟩
    | .object members, depth, depthLimit, hd, hsz => by
      simp only [ofJsonTree, Node.depth] at hd
      simp only [ofJsonTree, Node.encodeList, List.length_append] at hsz
      have hsub_len : (Node.encodeObjectMembers (ofJsonTreeMembers members)).length < 2 ^ 32 := by omega
      exact ⟨by omega, hsub_len,
             ofJsonTreeMembers_wellFormedAt members (depth + 1) depthLimit (by omega) hsub_len⟩

  theorem ofJsonTreeList_wellFormedAt :
      ∀ (items : List Tree.Rfc) (depth depthLimit : Nat),
        depth + Node.listDepth (ofJsonTreeList items) - 1 ≤ depthLimit →
        (Node.encodeArrayItems (ofJsonTreeList items)).length < 2 ^ 32 →
        Node.WellFormedListAt depth depthLimit (ofJsonTreeList items)
    | [], _, _, _, _ => trivial
    | x :: xs, depth, depthLimit, hd, hsz => by
      simp only [ofJsonTreeList, Node.listDepth] at hd
      simp only [ofJsonTreeList, Node.encodeArrayItems, List.length_append] at hsz
      refine ⟨ofJsonTree_wellFormedAt x depth depthLimit (by omega) (by omega),
              ofJsonTreeList_wellFormedAt xs depth depthLimit (by omega) (by omega)⟩

  theorem ofJsonTreeMembers_wellFormedAt :
      ∀ (members : List (Units × Tree.Rfc)) (depth depthLimit : Nat),
        depth + Node.membersDepth (ofJsonTreeMembers members) - 1 ≤ depthLimit →
        (Node.encodeObjectMembers (ofJsonTreeMembers members)).length < 2 ^ 32 →
        Node.WellFormedMembersAt depth depthLimit (ofJsonTreeMembers members)
    | [], _, _, _, _ => trivial
    | (k, v) :: ms, depth, depthLimit, hd, hsz => by
      simp only [ofJsonTreeMembers, Node.membersDepth] at hd
      simp only [ofJsonTreeMembers, Node.encodeObjectMembers, List.length_append,
                 Bytes.length_toList] at hsz
      have hkd : depth ≤ depthLimit := by omega
      have hkval : validScalarPayload TextKind.textJ.toTag (unitsToTextJBytes k).toList = true := by
        simpa [validScalarPayload, TextKind.toTag] using validTextJPayload_unitsToTextJBytes k
      have hklen : (unitsToTextJBytes k).length < 2 ^ 32 := by omega
      have hvwf := ofJsonTree_wellFormedAt v depth depthLimit (by omega) (by omega)
      have hmswf := ofJsonTreeMembers_wellFormedAt ms depth depthLimit (by omega) (by omega)
      exact ⟨hkd, hkval, hklen, hvwf, hmswf⟩
end

theorem ofJsonTree_wellFormed {t : Tree.Rfc} {depthLimit : Nat}
    (hd : (ofJsonTree t).depth ≤ depthLimit)
    (hsz : (ofJsonTree t).encodeList.length < 2 ^ 32) :
    (ofJsonTree t).WellFormed depthLimit :=
  ofJsonTree_wellFormedAt t 1 depthLimit (by omega) hsz

theorem decode_encode_ofJsonTree {t : Tree.Rfc}
    (hd : (ofJsonTree t).depth ≤ maxDepth)
    (hsz : (ofJsonTree t).encodeList.length < 2 ^ 32) :
    decode (encode (ofJsonTree t)) = .ok (ofJsonTree t) ∧
    (decode? (encode (ofJsonTree t))).bind toJsonTree? = some t := by
  have hwf := ofJsonTree_wellFormed hd hsz
  have hdec := decodeWith_encode false maxDepth hwf
  refine ⟨hdec, ?_⟩
  simp [decode?, decode, hdec, Except.toOption, toJsonTree?_ofJsonTree]

end Silmaril.Proofs.Formats.Sqlite.Jsonb.Json
