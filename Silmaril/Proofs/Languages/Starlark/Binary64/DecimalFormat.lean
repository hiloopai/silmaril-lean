module

public import Silmaril.Languages.Starlark.Binary64.DecimalFormat.Operational.Defs
import Silmaril.Languages.Starlark.Binary64.Thms
import Init.Data.Nat.Div.Lemmas

public section

namespace Silmaril.Proofs.Languages.Starlark.Binary64

open Silmaril.Languages.Starlark.Binary64

set_option exponentiation.threshold 1100 in
private theorem denominator_pos : 0 < decimalDenominator := Nat.two_pow_pos 1074

private theorem round_parts {magnitude quotient remainder : Nat}
    (decomposition : magnitude * decimalScale = quotient * decimalDenominator + remainder)
    (fits : remainder < decimalDenominator) :
    decimalRound magnitude =
      if decimalDenominator < remainder * 2 then quotient + 1
      else if decimalDenominator = remainder * 2 ∧ quotient % 2 = 1 then quotient + 1 else quotient := by
  have quotientEq : (magnitude * decimalScale) / decimalDenominator = quotient := by
    rw [decomposition, Nat.mul_comm quotient, Nat.mul_add_div denominator_pos,
      Nat.div_eq_of_lt fits, Nat.add_zero]
  have remainderEq : (magnitude * decimalScale) % decimalDenominator = remainder := by
    rw [decomposition, Nat.mul_add_mod', Nat.mod_eq_of_lt fits]
  simp only [decimalRound, roundNearestEven, quotientEq, remainderEq]

private theorem round_eq {magnitude rounded : Nat} (ran : DecimalRounds magnitude rounded) :
    decimalRound magnitude = rounded := by
  cases ran with
  | @down quotient remainder split low =>
    have high : ¬ decimalDenominator < remainder * 2 := by omega
    have tie : decimalDenominator ≠ remainder * 2 := by omega
    rw [round_parts split (by omega)]
    simp [high, tie]
  | up split fits high => simp [round_parts split fits, high]
  | @tieEven quotient remainder split tie even =>
    have pos := denominator_pos
    rw [round_parts split (by omega)]
    simp [tie.symm, even]
  | @tieOdd quotient remainder split tie odd =>
    have pos := denominator_pos
    rw [round_parts split (by omega)]
    simp [tie.symm, odd]

private theorem rounds_total (magnitude : Nat) : ∃ rounded, DecimalRounds magnitude rounded := by
  let quotient := magnitude * decimalScale / decimalDenominator
  let remainder := magnitude * decimalScale % decimalDenominator
  have split : magnitude * decimalScale = quotient * decimalDenominator + remainder :=
    (Nat.div_add_mod' ..).symm
  have fits : remainder < decimalDenominator := Nat.mod_lt _ denominator_pos
  by_cases low : remainder * 2 < decimalDenominator
  · exact ⟨_, .down split low⟩
  by_cases high : decimalDenominator < remainder * 2
  · exact ⟨_, .up split fits high⟩
  have tie : remainder * 2 = decimalDenominator := by omega
  by_cases even : quotient % 2 = 0
  · exact ⟨_, .tieEven split tie even⟩
  · exact ⟨_, .tieOdd split tie (by omega)⟩

theorem decimalRounds_iff (magnitude rounded : Nat) :
    DecimalRounds magnitude rounded ↔ decimalRound magnitude = rounded := by
  constructor
  · exact round_eq
  · intro computed
    obtain ⟨other, ran⟩ := rounds_total magnitude
    exact ((round_eq ran).symm.trans computed) ▸ ran

private theorem text_eq {bits : UInt64} {upper : Bool} {text : String} (ran : DecimalFloatText bits upper text) :
    decimalFloatText upper bits = text := by
  cases ran with
  | negativeInfinity read | positiveInfinity read | nan read | upper read =>
    simp [decimalFloatText, (decodes_iff_decode ..).mp read]
  | fixed read rounded =>
    simp [decimalFloatText, (decodes_iff_decode ..).mp read, round_eq rounded]

private theorem text_total (bits : UInt64) (upper : Bool) : ∃ text, DecimalFloatText bits upper text := by
  cases read : decode bits with
  | negativeInfinity => exact ⟨_, .negativeInfinity ((decodes_iff_decode ..).mpr read)⟩
  | positiveInfinity => exact ⟨_, .positiveInfinity ((decodes_iff_decode ..).mpr read)⟩
  | nan => exact ⟨_, .nan ((decodes_iff_decode ..).mpr read)⟩
  | finite units =>
    have decoded := (decodes_iff_decode ..).mpr read
    cases upper
    · obtain ⟨_, ran⟩ := rounds_total units.natAbs
      exact ⟨_, .fixed decoded ran⟩
    · exact ⟨_, .upper decoded⟩

theorem decimalFloatText_iff (bits : UInt64) (upper : Bool) (text : String) :
    DecimalFloatText bits upper text ↔ decimalFloatText upper bits = text := by
  constructor
  · exact text_eq
  · intro computed
    obtain ⟨_, ran⟩ := text_total bits upper
    exact ((text_eq ran).symm.trans computed) ▸ ran

end Silmaril.Proofs.Languages.Starlark.Binary64
