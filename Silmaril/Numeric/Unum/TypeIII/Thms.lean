module

public import Silmaril.Numeric.Unum.TypeIII.Defs
public import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Proofs.Numeric.Unum.TypeIII.Posit
import Silmaril.Proofs.Numeric.Unum.TypeIII.Value
import Silmaril.Proofs.Numeric.Unum.TypeIII.Range
import Silmaril.Proofs.Numeric.Unum.TypeIII.Widen
import Silmaril.Proofs.Numeric.Unum.TypeIII.Observations
import Silmaril.Proofs.Numeric.Unum.TypeIII.Branch
import Silmaril.Proofs.Numeric.Unum.TypeIII.Rounding
import Silmaril.Proofs.Numeric.Unum.TypeIII.Negation

/-! Posit decoding, comparison, exact widening and rational rounding for every width at least two. -/

public section

namespace Silmaril.Numeric.Unum.TypeIII

namespace Fields

theorem fraction_bounds (f : Fields) : 0 ≤ f.fraction ∧ f.fraction < 1 :=
  Proofs.Numeric.Unum.TypeIII.fraction_bounds f

/-- The integer implementation satisfies the signed formula of §3.3. -/
theorem value_eq (f : Fields) (s : Bool) :
    (f.value s).toRat =
      ((if s then -2 else 1) + f.fraction) * (2 : ℚ) ^ f.scale s :=
  Proofs.Numeric.Unum.TypeIII.value_eq f s

theorem value_pos (f : Fields) : 0 < (f.value false).toRat :=
  Proofs.Numeric.Unum.TypeIII.value_pos f

theorem value_neg (f : Fields) : (f.value true).toRat < 0 :=
  Proofs.Numeric.Unum.TypeIII.value_neg f

/-- The nonexceptional endpoints have no explicit exponent or fraction bits. -/
theorem read_first (b : Nat) : read b 1 = ⟨-(b : Int), 0, 0⟩ :=
  Proofs.Numeric.Unum.TypeIII.read_first b

theorem read_last (b : Nat) : read b (2 ^ (b + 1) - 1) = ⟨b, 0, 0⟩ :=
  Proofs.Numeric.Unum.TypeIII.read_last b

theorem value_empty (r : Int) (s : Bool) :
    ((Fields.mk r 0 0).value s).toRat =
      if s then -(2 : ℚ) ^ (-(4 * r)) else (2 : ℚ) ^ (4 * r) :=
  Proofs.Numeric.Unum.TypeIII.value_empty r s

end Fields

namespace Posit

variable {n : Nat}

theorem ofNat?_eq_some (u : Nat) (p : Posit n) :
    ofNat? n u = some p ↔ p.bits.toNat = u :=
  Proofs.Numeric.Unum.TypeIII.ofNat?_eq_some u p

theorem ofNat?_eq_none (n u : Nat) : ofNat? n u = none ↔ n < 2 ∨ 2 ^ n ≤ u := by
  unfold ofNat?
  split <;> simp_all
  omega

theorem payload_lt (p : Posit n) : p.payload < 2 ^ (n - 1) :=
  Proofs.Numeric.Unum.TypeIII.payload_lt p

/-- Natural subtraction saturates when the regime consumes the available bits. -/
theorem fields_bounds (p : Posit n) :
    1 ≤ p.fields.runLength ∧ p.fields.runLength ≤ n - 1 ∧
      p.fields.fractionBits = n - (p.fields.runLength + 4) ∧ p.fields.exponent < 4 :=
  Proofs.Numeric.Unum.TypeIII.fields_bounds p

theorem fractionBits_le (p : Posit n) : p.fields.fractionBits ≤ n - 5 := by
  have := fields_bounds p
  omega

theorem nar_bits (h : 2 ≤ n) : (nar h).bits.toNat = 2 ^ (n - 1) :=
  Proofs.Numeric.Unum.TypeIII.nar_bits h

theorem decode_none (p : Posit n) : p.decode = none ↔ p = nar p.valid :=
  Proofs.Numeric.Unum.TypeIII.decode_none p

@[simp] theorem decode_nar (h : 2 ≤ n) : (nar h).decode = none :=
  (decode_none _).2 rfl

@[simp] theorem decode_zero (h : 2 ≤ n) : (zero h).decode = some 0 := by
  simp [decode, payload, signBit, zero]

theorem decode_of_payload_ne_zero (p : Posit n) (h : p.payload ≠ 0) :
    p.decode = some (p.fields.value p.signBit) := by simp [decode, h]

theorem decode_injective : Function.Injective (decode (n := n)) :=
  Proofs.Numeric.Unum.TypeIII.decode_injective

theorem decode_eq_zero (p : Posit n) : p.decode = some 0 ↔ p = zero p.valid := by
  rw [← decode_zero p.valid, decode_injective.eq_iff]

theorem signBit_iff {p : Posit n} {x : Dyadic} (h : p.decode = some x) :
    p.signBit = true ↔ x.toRat < 0 :=
  Proofs.Numeric.Unum.TypeIII.signBit_iff h

theorem magnitude_bounds (p : Posit n) (x : Dyadic) (hx : p.decode = some x)
    (h : x ≠ 0) :
    (2 : ℚ) ^ (-(4 * ((n : Int) - 2))) ≤ |x.toRat| ∧ |x.toRat| ≤ (2 : ℚ) ^ (4 * ((n : Int) - 2)) :=
  Proofs.Numeric.Unum.TypeIII.magnitude_bounds p x hx h

theorem nativeCompare_eq (p q : Posit n) : p.nativeCompare q = .eq ↔ p = q :=
  Proofs.Numeric.Unum.TypeIII.nativeCompare_eq p q

theorem nativeCompare_nar (p : Posit n) (h : p ≠ nar p.valid) :
    (nar p.valid).nativeCompare p = .lt :=
  Proofs.Numeric.Unum.TypeIII.nativeCompare_nar p h

theorem nativeCompare_finite {p q : Posit n} {x y : Dyadic}
    (hp : p.decode = some x) (hq : q.decode = some y) :
    p.nativeCompare q = compare x.toRat y.toRat :=
  Proofs.Numeric.Unum.TypeIII.nativeCompare_finite hp hq

theorem bits_widen (p : Posit n) (k : Nat) : (p.widen k).bits.toNat = p.bits.toNat * 2 ^ k :=
  Proofs.Numeric.Unum.TypeIII.bits_widen p k

@[simp] theorem decode_widen (p : Posit n) (k : Nat) : (p.widen k).decode = p.decode :=
  Proofs.Numeric.Unum.TypeIII.decode_widen p k

theorem toValue_eq (p : Posit n) :
    Approx.toValue p = p.decode.elim .nan (fun d => Approx.Value.finite d.toReal) :=
  Proofs.Numeric.Unum.TypeIII.toValue_eq p

theorem toGeneralExact_eq {κ : Type*} [Approx.RealView κ] [Approx.ExactView Dyadic κ]
    (p : Posit n) :
    Approx.toGeneralExact (κ := κ) p =
      p.decode.elim .nan (fun d => .num (Approx.Extended.finite (Approx.toExact d))) := by
  change Approx.toGeneralExact (κ := κ) p.asGeneral = _
  unfold asGeneral
  cases p.decode <;> rfl

theorem isNaN_iff (p : Posit n) : Approx.IsNaN p ↔ p = nar p.valid := by
  rw [Approx.IsNaN, toValue_eq, ← decode_none]
  cases p.decode <;> simp [Approx.Value.finite]

theorem finite_iff (p : Posit n) : Approx.IsFinite p ↔ p ≠ nar p.valid :=
  Proofs.Numeric.Unum.TypeIII.finite_iff p

theorem orderedLT_iff (p q : Posit n) :
    Approx.OrderedLT p q ↔ p ≠ nar p.valid ∧ q ≠ nar q.valid ∧ p.nativeCompare q = .lt :=
  Proofs.Numeric.Unum.TypeIII.orderedLT_iff p q

theorem orderedEq_iff (p q : Posit n) :
    Approx.OrderedEq p q ↔ p ≠ nar p.valid ∧ p = q :=
  Proofs.Numeric.Unum.TypeIII.orderedEq_iff p q

theorem enclose_eq (p : Posit n) :
    Approx.enclose p = {p.decode.elim .nan (fun d => Approx.Value.finite d.toReal)} := by
  rw [Approx.enclose_of_general, toValue_eq]

@[simp] theorem enclose_widen (p : Posit n) (k : Nat) : Approx.enclose (p.widen k) = Approx.enclose p := by
  rw [enclose_eq, enclose_eq, decode_widen]

/-! ## Rational image and negation -/

@[simp] theorem toRat?_zero (h : 2 ≤ n) : (zero h).toRat? = some 0 :=
  Proofs.Numeric.Unum.TypeIII.toRat?_zero h

@[simp] theorem toRat?_nar (h : 2 ≤ n) : (nar h).toRat? = none := by simp [toRat?]

theorem toRat?_eq_none (p : Posit n) : p.toRat? = none ↔ p = nar p.valid := by
  rw [← decode_none]
  simp [toRat?]

theorem toRat?_eq_some (p : Posit n) (x : ℚ) :
    p.toRat? = some x ↔ Approx.toValue p = Approx.Value.finite (x : ℝ) := by
  rw [toValue_eq, toRat?]
  cases p.decode <;> simp [Approx.Value.finite, Dyadic.toReal]

@[simp] theorem neg_zero (h : 2 ≤ n) : -zero h = zero h :=
  Proofs.Numeric.Unum.TypeIII.neg_zero h

@[simp] theorem neg_nar (h : 2 ≤ n) : -nar h = nar h :=
  Proofs.Numeric.Unum.TypeIII.neg_nar h

@[simp] theorem neg_neg (p : Posit n) : - -p = p := by
  apply Proofs.Numeric.Unum.TypeIII.bits_inj
  change - -p.bits = p.bits
  simp

@[simp] theorem toRat?_neg (p : Posit n) : (-p).toRat? = p.toRat?.map Neg.neg :=
  Proofs.Numeric.Unum.TypeIII.toRat?_neg p

theorem roundRat_toRat? (h : 2 ≤ n) {p : Posit n} {x : ℚ} (hp : p.toRat? = some x) :
    roundRat h x = p :=
  Proofs.Numeric.Unum.TypeIII.roundRat_toRat? h hp

theorem ofRat?_eq_some_iff (h : 2 ≤ n) (x : ℚ) (p : Posit n) :
    ofRat? h x = some p ↔ p.toRat? = some x :=
  Proofs.Numeric.Unum.TypeIII.ofRat?_eq_some_iff h x p

theorem ofRat?_eq_none_iff (h : 2 ≤ n) (x : ℚ) :
    ofRat? h x = none ↔ ∀ p : Posit n, p.toRat? ≠ some x := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, ofRat?_eq_some_iff]

theorem representable_iff (h : 2 ≤ n) (x : ℚ) :
    Approx.Representable (Posit n) (Approx.Value.finite (x : ℝ)) ↔ (ofRat? h x).isSome := by
  simp [Approx.Representable, Option.isSome_iff_exists, ofRat?_eq_some_iff, toRat?_eq_some]

/-! ## Rounding and error under §4.1 -/

variable {i : Nat} {s : Bool} {x : ℚ}

theorem toRat?_word (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i ≤ lastPayload n) :
    (word h s i).toRat? = some (valueAt n s i) :=
  Proofs.Numeric.Unum.TypeIII.toRat?_word h s hi hj

theorem valueAt_first (h : 2 ≤ n) (s : Bool) :
    valueAt n s 1 =
      if s then -(2 : ℚ) ^ (4 * ((n : Int) - 2)) else (2 : ℚ) ^ (-(4 * ((n : Int) - 2))) :=
  Proofs.Numeric.Unum.TypeIII.valueAt_first h s

theorem valueAt_last (h : 2 ≤ n) (s : Bool) :
    valueAt n s (lastPayload n) =
      if s then -(2 : ℚ) ^ (-(4 * ((n : Int) - 2))) else (2 : ℚ) ^ (4 * ((n : Int) - 2)) :=
  Proofs.Numeric.Unum.TypeIII.valueAt_last h s

theorem threshold_bits (h : 2 ≤ n) (s : Bool) (hi : i < lastPayload n) :
    (word (show 2 ≤ n + 1 by omega) s (2 * i + 1)).bits.toNat =
      2 * (word h s i).bits.toNat + 1 ∧ (word h s i).bits.toNat % 2 = i % 2 :=
  Proofs.Numeric.Unum.TypeIII.threshold_bits h s hi

theorem threshold_between (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i < lastPayload n) :
    valueAt n s i < threshold n s i ∧ threshold n s i < valueAt n s (i + 1) :=
  Proofs.Numeric.Unum.TypeIII.threshold_between h s hi hj

theorem ofRat?_between (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i < x) (hr : x < valueAt n s (i + 1)) : ofRat? h x = none :=
  Proofs.Numeric.Unum.TypeIII.ofRat?_between h hi hj hl hr

@[simp] theorem roundRat_zero (h : 2 ≤ n) : roundRat h 0 = zero h := by simp [roundRat]

theorem roundRat_first (h : 2 ≤ n) (hx : x ≠ 0) (hl : x ≤ valueAt n (decide (x < 0)) 1) :
    roundRat h x = word h (decide (x < 0)) 1 := by
  simp only [roundRat, hx, ↓reduceIte, Proofs.Numeric.Unum.TypeIII.roundIndex_first h hl]

theorem roundRat_last (h : 2 ≤ n) (hx : x ≠ 0)
    (hr : valueAt n (decide (x < 0)) (lastPayload n) ≤ x) :
    roundRat h x = word h (decide (x < 0)) (lastPayload n) := by
  simp only [roundRat, hx, ↓reduceIte, Proofs.Numeric.Unum.TypeIII.roundIndex_last h hr]

/-- Every nonzero input at or below minPos in magnitude rounds to signed minPos. -/
theorem roundRat_underflow (h : 2 ≤ n) (hx : x ≠ 0) (hl : |x| ≤ valueAt n false 1) :
    (roundRat h x).toRat? = some (if x < 0 then -valueAt n false 1 else valueAt n false 1) :=
  Proofs.Numeric.Unum.TypeIII.roundRat_underflow h hx hl

/-- Large inputs saturate at signed maxPos. -/
theorem roundRat_overflow (h : 2 ≤ n) (hr : valueAt n false (lastPayload n) ≤ |x|) :
    let v := valueAt n false (lastPayload n)
    (roundRat h x).toRat? = some (if x < 0 then -v else v) :=
  Proofs.Numeric.Unum.TypeIII.roundRat_overflow h hr

theorem roundRat_between (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i ≤ x) (hr : x < valueAt n s (i + 1)) :
    roundRat h x = word h s (select n s x i) :=
  Proofs.Numeric.Unum.TypeIII.roundRat_between h hi hj hl hr

theorem roundRat_threshold (h : 2 ≤ n) (s : Bool) (hi : 1 ≤ i) (hj : i < lastPayload n) :
    roundRat h (threshold n s i) = word h s (if i % 2 = 0 then i else i + 1) :=
  Proofs.Numeric.Unum.TypeIII.roundRat_threshold h s hi hj

theorem roundRat_neg (h : 2 ≤ n) (x : ℚ) : roundRat h (-x) = -roundRat h x :=
  Proofs.Numeric.Unum.TypeIII.roundRat_neg h x

theorem roundRat_nonzero (h : 2 ≤ n) (hx : x ≠ 0) :
    ∃ y, (roundRat h x).toRat? = some y ∧ y ≠ 0 ∧ (y < 0 ↔ x < 0) :=
  Proofs.Numeric.Unum.TypeIII.roundRat_nonzero h hx

theorem roundRat_error (h : 2 ≤ n) (x : ℚ) :
    ∃ y, (roundRat h x).toRat? = some y ∧ |y - x| ≤ errorBound n x :=
  Proofs.Numeric.Unum.TypeIII.roundRat_error h x

theorem roundRat_ne_nar (h : 2 ≤ n) (x : ℚ) : roundRat h x ≠ nar h := by
  obtain ⟨y, hy, _⟩ := roundRat_error h x
  intro he
  simp [he] at hy

theorem errorBound_between (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i < x) (hr : x < valueAt n s (i + 1)) :
    errorBound n x = max (threshold n s i - valueAt n s i) (valueAt n s (i + 1) - threshold n s i) :=
  Proofs.Numeric.Unum.TypeIII.errorBound_between h hi hj hl hr

/-- The familiar half-distance bound requires an arithmetic midpoint. -/
theorem errorBound_midpoint (h : 2 ≤ n) (hi : 1 ≤ i) (hj : i < lastPayload n)
    (hl : valueAt n s i < x) (hr : x < valueAt n s (i + 1))
    (ht : threshold n s i = (valueAt n s i + valueAt n s (i + 1)) / 2) :
    errorBound n x = (valueAt n s (i + 1) - valueAt n s i) / 2 := by
  rw [errorBound_between h hi hj hl hr, ht]
  grind

theorem errorBound_eq_zero (h : 2 ≤ n) (x : ℚ) :
    errorBound n x = 0 ↔ ∃ p : Posit n, p.toRat? = some x :=
  Proofs.Numeric.Unum.TypeIII.errorBound_eq_zero h x

/-! ## Scientific literals -/

variable [NeZero (n - 1)]

theorem ofScientific_eq (h : 2 ≤ n) (m : Nat) (s : Bool) (e : Nat) :
    (OfScientific.ofScientific m s e : Posit n) =
      roundRat h ((m : ℚ) * 10 ^ (if s then -(e : Int) else e)) := by
  change roundRat h (OfScientific.ofScientific m s e : ℚ) = _
  rw [Rat.ofScientific_def']

theorem neg_ofScientific_eq (h : 2 ≤ n) (m : Nat) (s : Bool) (e : Nat) :
    -(OfScientific.ofScientific m s e : Posit n) =
      roundRat h (-((m : ℚ) * 10 ^ (if s then -(e : Int) else e))) := by
  rw [ofScientific_eq h, roundRat_neg]

end Posit
end Silmaril.Numeric.Unum.TypeIII
