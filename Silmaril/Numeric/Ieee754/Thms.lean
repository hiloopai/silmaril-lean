module

public import Silmaril.Numeric.Ieee754.Defs
import Silmaril.Proofs.Numeric.Ieee754.Binary

/-! # Correct rounding and default operations on concrete interchange encodings -/

public section

namespace Silmaril.Numeric.Ieee754.Binary

variable {F : Std.Interchange}

/-- Splitting a packed word recovers all three fields when they fit. -/
theorem fields_pack (b : Std.Fields) (he : b.exp < 2 ^ F.w) (hf : b.frac < 2 ^ F.t) :
    (⟨BitVec.ofNat _ (b.toNat F.encoding)⟩ : Binary F).fields = b :=
  Proofs.Numeric.Ieee754.Binary.fields_pack F b he hf

/-- Includes the exact NaN encoding, which the datum alone does not distinguish. -/
theorem fields_deliver (mode : RoundingMode) (e : Std.Exact ℚ) :
    (deliver F mode e).value.fields = F.encode (Std.deliverQ F.fmt .afterRounding mode e).1 :=
  Proofs.Numeric.Ieee754.Binary.fields_deliver F mode e

/-- The packed result decodes to the specified datum, with the specified flags. -/
theorem deliver_spec (mode : RoundingMode) (e : Std.Exact ℚ) :
    Std.Deliver F.fmt .afterRounding mode e (deliver F mode e).value.datum
      (deliver F mode e).flags :=
  Proofs.Numeric.Ieee754.Binary.deliver_spec F mode e

theorem ofRatWith_spec (mode : RoundingMode) (q : ℚ) :
    Std.RoundSpec F.fmt .afterRounding mode (decide (q < 0)) |q|
      (ofRatWith (F := F) mode q).value.datum (ofRatWith (F := F) mode q).flags := by
  simpa only [ofRatWith, Std.Deliver, abs_abs] using
    deliver_spec (F := F) mode (.num (decide (q < 0)) |q|)

/-- Within the finite range, rounding toward either infinity brackets the signed rational.
The witnesses are magnitudes. The datum retains the input sign even for a rounded zero. -/
theorem ofRatWith_bounds (q : ℚ) (hq : |q| ≤ F.fmt.maxFinite) :
    ∃ l u : ℚ,
      (ofRatWith (F := F) .towardNegative q).value.datum = .fin (decide (q < 0)) l ∧
      (ofRatWith (F := F) .towardPositive q).value.datum = .fin (decide (q < 0)) u ∧
      Std.signed (decide (q < 0)) l ≤ q ∧ q ≤ Std.signed (decide (q < 0)) u :=
  Proofs.Numeric.Ieee754.Binary.directed_bounds F hq (ofRatWith_spec _ q) (ofRatWith_spec _ q)

/-- The mantissa and signed power of ten are evaluated in the rationals before rounding. -/
theorem ofScientific_eq (m : Nat) (s : Bool) (e : Nat) :
    (OfScientific.ofScientific m s e : Binary F) =
      (ofRatWith .nearestTiesToEven ((m : ℚ) * 10 ^ (if s then -(e : ℤ) else e))).value := by
  change (ofRatWith _ (OfScientific.ofScientific m s e : ℚ)).value = _
  rw [Rat.ofScientific_def']

@[simp] theorem neg_neg (x : Binary F) : - -x = x := by
  change Binary.mk (x.bits ^^^ _ ^^^ _) = x
  simp [BitVec.xor_assoc]

@[simp] theorem addWith_rne (x y : Binary F) : (addWith .nearestTiesToEven x y).value = x + y := rfl
@[simp] theorem subWith_rne (x y : Binary F) : (subWith .nearestTiesToEven x y).value = x - y := rfl
@[simp] theorem mulWith_rne (x y : Binary F) : (mulWith .nearestTiesToEven x y).value = x * y := rfl
@[simp] theorem divWith_rne (x y : Binary F) : (divWith .nearestTiesToEven x y).value = x / y := rfl

end Silmaril.Numeric.Ieee754.Binary
