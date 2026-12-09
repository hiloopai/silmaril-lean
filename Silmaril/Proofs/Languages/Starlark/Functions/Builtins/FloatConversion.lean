module

public import Silmaril.Languages.Starlark.Functions.Builtins.FloatConversion.Operational.Defs
import all Silmaril.Languages.Starlark.Functions.Builtins.FloatConversion.Defs
import Silmaril.Languages.Starlark.FloatText.Thms
import Silmaril.Languages.Starlark.Binary64.Arithmetic.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Mathlib.Tactic.Positivity

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins
open Lists
open Lists.Iteration (finishState)
open Numeric.Ieee754.RationalRounding

private theorem magnitude_nonnegative (n : FloatText.Finite) : 0 ≤ floatMagnitude n := by
  cases n.radix <;> unfold floatMagnitude <;> simp only [FloatText.Radix.powerBase] <;> positivity

theorem roundsFloat_iff (token : FloatText.Token) (out : Except Error UInt64) :
    RoundsFloat token out ↔ floatToken token = out := by
  have over (n : FloatText.Finite) := roundPositive_overflow_iff (floatMagnitude n) (magnitude_nonnegative n)
  constructor
  · intro ran
    cases ran with
    | nan => rfl
    | infinity => rfl
    | zero zero => simp [floatToken, zero, floatRounded]
    | cutoff nz large => simp [floatToken, nz, large]
    | range nz small high => simp [floatToken, nz, Nat.not_lt.mpr small, (over _).mpr high]
    | finite nz small low =>
      simp [floatToken, nz, Nat.not_lt.mpr small, mt (over _).mp low, floatRounded, roundSigned]
  · rintro rfl
    cases token with
    | nan => exact .nan
    | infinity => exact .infinity _
    | finite n =>
      by_cases zero : n.coefficient = 0
      · simpa [floatToken, zero, floatRounded] using (RoundsFloat.zero zero : RoundsFloat (.finite n) _)
      by_cases large : floatExponentLimit < n.exponent.natAbs
      · simpa [floatToken, zero, large] using (RoundsFloat.cutoff zero large)
      have small := Nat.le_of_not_gt large
      by_cases high : overflowThreshold ≤ floatMagnitude n
      · simpa [floatToken, zero, large, (over _).mpr high] using (RoundsFloat.range zero small high)
      · simpa [floatToken, zero, large, mt (over _).mp high, floatRounded, roundSigned] using
          (RoundsFloat.finite zero small high)

private theorem readsFloatText_iff (value : Lists.Value) (bytes : Array UInt8) (out : Except Error UInt64) :
    ReadsFloatText value bytes out ↔ floatText value bytes = out := by
  constructor
  · intro ran
    cases ran with
    | empty e => simp [floatText, e]
    | cutoff e large => simp [floatText, e, large]
    | invalid e small absent =>
      have failed : FloatText.parse (bytes.toList.map Char.ofUInt8) = none := by
        cases found : FloatText.parse (bytes.toList.map Char.ofUInt8) with
        | none => rfl
        | some token => exact (absent token ((FloatText.readsToken_iff ..).mpr found)).elim
      simp [floatText, e, Nat.not_lt.mpr small, failed]
    | token e small reads rounds =>
      simp [floatText, e, Nat.not_lt.mpr small, (FloatText.readsToken_iff ..).mp reads,
        (roundsFloat_iff ..).mp rounds]
  · rintro rfl
    cases e : bytes.isEmpty
    · by_cases large : floatTextLimit < bytes.size
      · simpa [floatText, e, large] using (ReadsFloatText.cutoff e large : ReadsFloatText value bytes _)
      have small := Nat.le_of_not_gt large
      cases result : FloatText.parse (bytes.toList.map Char.ofUInt8) with
      | none =>
        have absent (token : FloatText.Token) : ¬FloatText.ReadsToken (bytes.toList.map Char.ofUInt8) token := by
          intro reads
          have h := (FloatText.readsToken_iff ..).mp reads
          rw [result] at h
          contradiction
        simpa [floatText, e, large, result] using
          (ReadsFloatText.invalid e small absent : ReadsFloatText value bytes _)
      | some token =>
        simpa [floatText, e, large, result] using
          (ReadsFloatText.token e small ((FloatText.readsToken_iff ..).mpr result)
            ((roundsFloat_iff token _).mpr rfl) : ReadsFloatText value bytes _)
    · simpa [floatText, e] using (ReadsFloatText.empty e : ReadsFloatText value bytes _)

theorem convertsFloat_iff (carrier : FloatCarrier) (out : Except Error UInt64) :
    ConvertsFloat carrier out ↔ convertFloat carrier = out := by
  constructor
  · intro ran
    cases ran with
    | boolean => rfl
    | binary64 => rfl
    | other => rfl
    | integer below =>
      simp [convertFloat, floatRounded, (Binary64.intToFinite?_some_iff ..).mpr ⟨lt_of_not_ge below, rfl⟩]
    | integerRange high => simp [convertFloat, (Binary64.intToFinite?_none_iff _).mpr high]
    | text reads => exact (readsFloatText_iff ..).mp reads
  · rintro rfl
    cases carrier with
    | boolean => exact .boolean _
    | binary64 => exact .binary64 _
    | other => exact .other _
    | text => exact .text ((readsFloatText_iff ..).mpr rfl)
    | integer value =>
      by_cases high : overflowThreshold ≤ (value.natAbs : Rat)
      · simpa [convertFloat, (Binary64.intToFinite?_none_iff _).mpr high] using ConvertsFloat.integerRange high
      · have result := (Binary64.intToFinite?_some_iff value _).mpr ⟨lt_of_not_ge high, rfl⟩
        simpa [convertFloat, result, floatRounded] using ConvertsFloat.integer high

private theorem floatResult_single (value : Lists.Value) (state : State) :
    floatCall ⟨[value], []⟩ state =
      match convertFloat (FloatCarrier.ofValue value) with
      | .ok bits => .ok (.scalar (.float bits)) state
      | .error err => .error err state := by
  cases h : convertFloat (FloatCarrier.ofValue value) <;>
    simp [floatCall, floatCallResult, h, bind, Except.bind, pure, Except.pure, fromExcept] <;> rfl

theorem floatCalls_iff (actual : Actual) (state : State) (out : Outcome Lists.Value) :
    FloatCalls actual state out ↔ floatCall actual state = out := by
  cases actual with
  | mk positional keywords =>
    cases keywords with
    | cons head tail =>
      constructor
      · intro ran; cases ran <;> (first | rfl | contradiction)
      · rintro rfl; exact .keyword (by simp)
    | nil =>
      cases positional with
      | nil =>
        constructor
        · intro ran; cases ran <;> (first | rfl | simp_all)
        · rintro rfl; exact .zero rfl rfl
      | cons value tail =>
        cases tail with
        | nil =>
          rw [floatResult_single]
          constructor
          · intro ran
            cases ran with
            | keyword nonempty => exact (nonempty rfl).elim
            | zero _ empty => contradiction
            | arity _ large => simp at large
            | converts _ single h =>
              cases single
              rw [(convertsFloat_iff ..).mp h]
              rfl
          · rintro rfl
            exact .converts rfl rfl ((convertsFloat_iff ..).mpr rfl)
        | cons second tail =>
          constructor
          · intro ran; cases ran <;> (first | rfl | simp_all)
          · rintro rfl; exact .arity rfl (by simp)

theorem floatCall_state (actual : Actual) (state : State) : finishState (floatCall actual state) = state := by
  have ran := (floatCalls_iff actual state _).mpr rfl
  generalize floatCall actual state = out at ran ⊢
  cases ran with
  | @converts _ result _ _ _ => cases result <;> rfl
  | _ => rfl

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
