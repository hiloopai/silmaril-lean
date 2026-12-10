module

public import Silmaril.Numeric.Unum.TypeIII.Defs
public import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Proofs.Numeric.Unum.TypeIII.Posit
import Silmaril.Proofs.Numeric.Unum.TypeIII.Value
import Silmaril.Proofs.Numeric.Unum.TypeIII.Range
import Silmaril.Proofs.Numeric.Unum.TypeIII.Widen
import Silmaril.Proofs.Numeric.Unum.TypeIII.Observations

/-! Posit field decoding, range, comparison and exact widening for every width at least two. -/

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

end Posit
end Silmaril.Numeric.Unum.TypeIII
