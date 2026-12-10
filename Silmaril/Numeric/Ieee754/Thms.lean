module

public import Silmaril.Numeric.Ieee754.Defs
public import Silmaril.Numeric.Ieee754.Std.Isa
import Silmaril.Proofs.Numeric.Ieee754.Binary

/-! # Correct rounding and default operations on concrete interchange encodings -/

public section

namespace Silmaril.Numeric.Ieee754.Binary

variable {F : Std.Interchange}

/-- Splitting a packed word recovers all three fields when they fit. -/
theorem fields_pack (b : Std.Fields) (he : b.exp < 2 ^ F.w) (hf : b.frac < 2 ^ F.t) :
    (⟨BitVec.ofNat _ (b.toNat F.encoding)⟩ : Binary F).fields = b :=
  Proofs.Numeric.Ieee754.Binary.fields_pack F b he hf

@[simp] theorem fields_ofFields (b : Std.Fields) (he : b.exp < 2 ^ F.w) (hf : b.frac < 2 ^ F.t) :
    (ofFields F b).fields = b := fields_pack b he hf

/-- Repacking also recovers signaling NaNs, payloads and signed zeros. -/
@[simp] theorem ofFields_fields (x : Binary F) : ofFields F x.fields = x :=
  Proofs.Numeric.Ieee754.Binary.ofFields_fields F x

@[simp] theorem fields_inj (x y : Binary F) : x.fields = y.fields ↔ x = y :=
  ⟨fun h => by simpa using congrArg (ofFields F) h, congrArg fields⟩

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

@[simp] theorem fmaWith_rne (x y z : Binary F) :
    (fmaWith .nearestTiesToEven x y z).value = fma x y z := rfl

@[simp] theorem sqrtWith_rne (x : Binary F) :
    (sqrtWith .nearestTiesToEven x).value = sqrt x := rfl

@[simp] theorem convertWith_rne {G : Std.Interchange} (x : Binary F) :
    (convertWith (G := G) .nearestTiesToEven x).value = convert x := rfl

/-- One delivery of the exact fused outcome, with no intermediate product rounding or flags. -/
theorem fmaWith_spec (mode : RoundingMode) (x y z : Binary F) :
    Std.Deliver F.fmt .afterRounding mode (Std.exactFma true mode x.datum y.datum z.datum)
      (fmaWith mode x y z).value.datum (fmaWith mode x y z).flags :=
  deliver_spec mode _

/-- Delivery of the exact real square root, including the exceptional cases. -/
theorem sqrtWith_spec (mode : RoundingMode) (x : Binary F) :
    Std.Deliver F.fmt .afterRounding mode (Std.exactSqrt x.datum)
      (sqrtWith mode x).value.datum (sqrtWith mode x).flags :=
  Proofs.Numeric.Ieee754.Binary.sqrtWith_spec F mode x

theorem convertWith_spec {G : Std.Interchange} (mode : RoundingMode) (x : Binary F) :
    Std.Deliver G.fmt .afterRounding mode (Std.exactConvert x.datum)
      (convertWith (G := G) mode x).value.datum (convertWith (G := G) mode x).flags :=
  deliver_spec mode _

/-- With a fixed canonical NaN, the relation determines the fields and all five flags. -/
theorem deliver_opSpec_iff (mode : RoundingMode) (ins : List Std.Fields) (e : Std.Exact ℚ)
    (out : Std.Fields) (fl : Flags) :
    Std.OpSpec F.encoding (Std.NaNSpec.ofFun (fun _ => F.encoding.defaultNaN false))
      .afterRounding mode ins e out fl ↔
      ((deliver F mode e).value.fields, (deliver F mode e).flags) = (out, fl) :=
  Proofs.Numeric.Ieee754.Binary.deliver_opSpec_iff F mode ins e out fl

/-- Reduce the real-valued square root relation to executable fields and flags. -/
theorem sqrtWith_opSpec_iff (mode : RoundingMode) (x : Binary F) (out : Std.Fields) (fl : Flags) :
    Std.OpSpec F.encoding (Std.NaNSpec.ofFun (fun _ => F.encoding.defaultNaN false))
      .afterRounding mode [x.fields] (Std.exactSqrt x.datum) out fl ↔
      ((sqrtWith mode x).value.fields, (sqrtWith mode x).flags) = (out, fl) :=
  Proofs.Numeric.Ieee754.Binary.sqrtWith_opSpec_iff F mode x out fl

/-- Agreement with the Std profile on fields and flags, independent of register or CSR state. -/
theorem fmaWith_riscv (mode : RoundingMode) (x y z : Binary F) :
    ((fmaWith mode x y z).value.fields, (fmaWith mode x y z).flags) =
      Std.Isa.riscv.fma F.encoding mode x.fields y.fields z.fields :=
  (deliver_opSpec_iff mode _ _ _ _).mp
    (Std.Isa.riscv.fma_spec F.encoding mode x.fields y.fields z.fields)

theorem sqrtWith_riscv (mode : RoundingMode) (x : Binary F) :
    ((sqrtWith mode x).value.fields, (sqrtWith mode x).flags) =
      Std.Isa.riscv.sqrt F.encoding mode x.fields :=
  (sqrtWith_opSpec_iff mode x _ _).mp (Std.Isa.riscv.sqrt_spec F.encoding mode x.fields)

theorem convertWith_riscv {G : Std.Interchange} (mode : RoundingMode) (x : Binary F) :
    ((convertWith (G := G) mode x).value.fields, (convertWith (G := G) mode x).flags) =
      Std.Isa.riscv.convert F.encoding G.encoding mode x.fields :=
  (deliver_opSpec_iff mode _ _ _ _).mp
    (Std.Isa.riscv.convert_spec F.encoding G.encoding mode x.fields)

/-- Check a closed canonical, after-rounding `Std.OpSpec` by reducing its executable side. -/
scoped macro "binary_verify" : tactic =>
  `(tactic| (first | rw [sqrtWith_opSpec_iff] | rw [deliver_opSpec_iff]) <;> decide +kernel)

end Silmaril.Numeric.Ieee754.Binary
