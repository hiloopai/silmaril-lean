module

public import Silmaril.Numeric.Ieee754.Defs
public import Silmaril.Numeric.Ieee754.Std.Isa
public import Silmaril.Numeric.Ieee754.Precision.Defs
import Silmaril.Numeric.Ieee754.Precision.Thms
import Silmaril.Proofs.Numeric.Ieee754.Binary
import Silmaril.Proofs.Numeric.Ieee754.BinaryOrder
import Silmaril.Proofs.Numeric.Ieee754.Scientific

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

/-! ## Exact scientific values and signed rounding error -/

theorem scientificMagnitude_eq (m : Nat) (s : Bool) (e : Nat) :
    scientificMagnitude m s e = (m : ℚ) * 10 ^ (if s then -(e : ℤ) else e) :=
  Rat.ofScientific_def'

theorem scientificMagnitude_nonneg (m : Nat) (s : Bool) (e : Nat) :
    0 ≤ scientificMagnitude m s e := by rw [scientificMagnitude_eq]; positivity

/-- A sign and a nonnegative magnitude retain the distinction between the two zeros. -/
theorem deliver_num_spec (mode : RoundingMode) (neg : Bool) {x : ℚ} (hx : 0 ≤ x) :
    Std.RoundSpec F.fmt .afterRounding mode neg x
      (deliver F mode (.num neg x)).value.datum (deliver F mode (.num neg x)).flags := by
  simpa only [Std.Deliver, abs_of_nonneg hx] using deliver_spec (F := F) mode (.num neg x)

/-- Absolute error of the signed nearest-even result, including the subnormal range. -/
theorem deliver_num_error (neg : Bool) {x : ℚ} (hx : 0 ≤ x) (hm : x ≤ F.fmt.maxFinite) :
    let r := Precision.nearest F.fmt neg x
    (deliver F .nearestTiesToEven (.num neg x)).value.datum = .fin neg r ∧
      |Std.signed neg r - Std.signed neg x| ≤ Precision.errorBound F.fmt x := by
  have h := Precision.finite_error hx hm (deliver_num_spec .nearestTiesToEven neg hx)
  exact ⟨h.1, (Precision.signed_error neg _ _).le.trans h.2⟩

/-- In every direction the error is at most one grid quantum at the exact magnitude. -/
theorem deliver_num_quantum (mode : RoundingMode) (neg : Bool) {x : ℚ}
    (hx : 0 ≤ x) (hm : x ≤ F.fmt.maxFinite) :
    ∃ r, (deliver F mode (.num neg x)).value.datum = .fin neg r ∧
      |Std.signed neg r - Std.signed neg x| ≤ (2 : ℚ) ^ F.fmt.grid.qexpQ x :=
  Proofs.Numeric.Ieee754.Binary.signed_quantum_error F hx hm (deliver_num_spec mode neg hx)

/-- Both directed deliveries bracket the signed input, even when one rounds to zero. -/
theorem deliver_num_bounds (neg : Bool) {x : ℚ} (hx : 0 ≤ x) (hm : x ≤ F.fmt.maxFinite) :
    ∃ l u : ℚ,
      (deliver F .towardNegative (.num neg x)).value.datum = .fin neg l ∧
      (deliver F .towardPositive (.num neg x)).value.datum = .fin neg u ∧
      Std.signed neg l ≤ Std.signed neg x ∧ Std.signed neg x ≤ Std.signed neg u :=
  Proofs.Numeric.Ieee754.Binary.signed_bounds F hm
    (deliver_num_spec _ neg hx) (deliver_num_spec _ neg hx)

/-- The mantissa and signed power of ten are evaluated in the rationals before rounding. -/
theorem ofScientific_eq (m : Nat) (s : Bool) (e : Nat) :
    (OfScientific.ofScientific m s e : Binary F) =
      (ofRatWith .nearestTiesToEven ((m : ℚ) * 10 ^ (if s then -(e : ℤ) else e))).value := by
  rw [← scientificMagnitude_eq, ofRatWith, abs_of_nonneg (scientificMagnitude_nonneg m s e)]
  simp only [not_lt.mpr (scientificMagnitude_nonneg m s e), decide_false]
  rfl

/-- Lean's unary minus on a literal agrees bit for bit with one signed nearest-even
delivery, including a zero mantissa, rounded zeros and overflow. -/
theorem ofScientific_signed (neg : Bool) (m : Nat) (s : Bool) (e : Nat) :
    let a := (OfScientific.ofScientific m s e : Binary F)
    (if neg then -a else a) = (ofScientificWith .nearestTiesToEven neg m s e).value := by
  cases neg
  · rfl
  · exact Proofs.Numeric.Ieee754.Binary.neg_deliver_rne F _

/-- The exact magnitude and the explicit value sign determine the datum and all flags. -/
theorem ofScientificWith_spec (mode : RoundingMode) (neg : Bool) (m : Nat) (s : Bool) (e : Nat) :
    let a := ofScientificWith (F := F) mode neg m s e
    Std.RoundSpec F.fmt .afterRounding mode neg ((m : ℚ) * 10 ^ (if s then -(e : ℤ) else e))
      a.value.datum a.flags := by
  rw [← scientificMagnitude_eq]
  exact deliver_num_spec mode neg (scientificMagnitude_nonneg m s e)

theorem ofScientificWith_zero (mode : RoundingMode) (neg s : Bool) (e : Nat) :
    let a := ofScientificWith (F := F) mode neg 0 s e
    a.value.datum = .fin neg 0 ∧ a.flags = {} := by
  have h := ofScientificWith_spec (F := F) mode neg 0 s e
  simp only [Nat.cast_zero, zero_mul] at h
  exact h.unique (Std.roundSpec_zero _ _ _ _)

/-- Error of the literal itself, with or without unary minus. The guard is on the exact input. -/
theorem ofScientific_error (neg : Bool) (m : Nat) (s : Bool) (e : Nat)
    (hm : scientificMagnitude m s e ≤ F.fmt.maxFinite) :
    let a := (OfScientific.ofScientific m s e : Binary F)
    let x := scientificMagnitude m s e
    let r := Precision.nearest F.fmt neg x
    (if neg then -a else a).datum = .fin neg r ∧
      |Std.signed neg r - Std.signed neg x| ≤ Precision.errorBound F.fmt x := by
  simp only [ofScientific_signed]
  exact deliver_num_error neg (scientificMagnitude_nonneg m s e) hm

/-- In every direction the signed error is at most one quantum at the exact magnitude. -/
theorem ofScientificWith_error (mode : RoundingMode) (neg : Bool) (m : Nat) (s : Bool) (e : Nat)
    (hm : scientificMagnitude m s e ≤ F.fmt.maxFinite) :
    let x := scientificMagnitude m s e
    ∃ r, (ofScientificWith (F := F) mode neg m s e).value.datum = .fin neg r ∧
      |Std.signed neg r - Std.signed neg x| ≤ (2 : ℚ) ^ F.fmt.grid.qexpQ x :=
  deliver_num_quantum mode neg (scientificMagnitude_nonneg m s e) hm

theorem ofScientificWith_bounds (neg : Bool) (m : Nat) (s : Bool) (e : Nat)
    (hm : scientificMagnitude m s e ≤ F.fmt.maxFinite) :
    let q := Std.signed neg (scientificMagnitude m s e)
    ∃ l u : ℚ,
      (ofScientificWith (F := F) .towardNegative neg m s e).value.datum = .fin neg l ∧
      (ofScientificWith (F := F) .towardPositive neg m s e).value.datum = .fin neg u ∧
      Std.signed neg l ≤ q ∧ q ≤ Std.signed neg u :=
  deliver_num_bounds neg (scientificMagnitude_nonneg m s e) hm

/-! ## Sign and default arithmetic -/

@[simp] theorem fields_neg (x : Binary F) : (-x).fields = { x.fields with sign := !x.fields.sign } :=
  Proofs.Numeric.Ieee754.Binary.fields_neg F x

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
  Proofs.Numeric.Ieee754.Binary.sqrtTo_spec F mode x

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
  Proofs.Numeric.Ieee754.Binary.sqrtTo_opSpec_iff F mode x out fl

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

/-! ## Direct delivery to a designated destination -/

theorem addTo_spec {G : Std.Interchange} (D : Std.Interchange) (mode : RoundingMode)
    (x : Binary F) (y : Binary G) :
    let r := addTo D x y mode
    Std.Deliver D.fmt .afterRounding mode (Std.exactAdd mode x.datum y.datum) r.value.datum r.flags :=
  deliver_spec mode _

@[simp] theorem addTo_same (mode : RoundingMode) (x y : Binary F) :
    addTo F x y mode = addWith mode x y := rfl

theorem subTo_spec {G : Std.Interchange} (D : Std.Interchange) (mode : RoundingMode)
    (x : Binary F) (y : Binary G) :
    let r := subTo D x y mode
    Std.Deliver D.fmt .afterRounding mode (Std.exactSub mode x.datum y.datum) r.value.datum r.flags :=
  deliver_spec mode _

@[simp] theorem subTo_same (mode : RoundingMode) (x y : Binary F) :
    subTo F x y mode = subWith mode x y := rfl

theorem mulTo_spec {G : Std.Interchange} (D : Std.Interchange) (mode : RoundingMode)
    (x : Binary F) (y : Binary G) :
    let r := mulTo D x y mode
    Std.Deliver D.fmt .afterRounding mode (Std.exactMul x.datum y.datum) r.value.datum r.flags :=
  deliver_spec mode _

@[simp] theorem mulTo_same (mode : RoundingMode) (x y : Binary F) :
    mulTo F x y mode = mulWith mode x y := rfl

theorem divTo_spec {G : Std.Interchange} (D : Std.Interchange) (mode : RoundingMode)
    (x : Binary F) (y : Binary G) :
    let r := divTo D x y mode
    Std.Deliver D.fmt .afterRounding mode (Std.exactDiv x.datum y.datum) r.value.datum r.flags :=
  deliver_spec mode _

@[simp] theorem divTo_same (mode : RoundingMode) (x y : Binary F) :
    divTo F x y mode = divWith mode x y := rfl

theorem fmaTo_spec {G H : Std.Interchange} (D : Std.Interchange) (mode : RoundingMode)
    (x : Binary F) (y : Binary G) (z : Binary H) :
    let r := fmaTo D x y z mode
    Std.Deliver D.fmt .afterRounding mode (Std.exactFma true mode x.datum y.datum z.datum)
      r.value.datum r.flags :=
  deliver_spec mode _

@[simp] theorem fmaTo_same (mode : RoundingMode) (x y z : Binary F) :
    fmaTo F x y z mode = fmaWith mode x y z := rfl

theorem sqrtTo_spec (D : Std.Interchange) (mode : RoundingMode)
    (x : Binary F) :
    let r := sqrtTo D x mode
    Std.Deliver D.fmt .afterRounding mode (Std.exactSqrt x.datum) r.value.datum r.flags :=
  Proofs.Numeric.Ieee754.Binary.sqrtTo_spec D mode x

@[simp] theorem sqrtTo_same (mode : RoundingMode) (x : Binary F) :
    sqrtTo F x mode = sqrtWith mode x := rfl

/-- The source supplies nonnegativity of decoded magnitudes. Delivery and
the NaN encoding both use the destination. -/
theorem sqrtTo_opSpec_iff (D : Std.Interchange) (mode : RoundingMode)
    (x : Binary F) (out : Std.Fields) (fl : Flags) :
    Std.OpSpec D.encoding (Std.NaNSpec.ofFun (fun _ => D.encoding.defaultNaN false))
      .afterRounding mode [x.fields] (Std.exactSqrt x.datum) out fl ↔
      ((sqrtTo D x mode).value.fields, (sqrtTo D x mode).flags) = (out, fl) :=
  Proofs.Numeric.Ieee754.Binary.sqrtTo_opSpec_iff D mode x out fl

/-- Check a closed canonical, after-rounding `Std.OpSpec` by reducing its executable side. -/
scoped macro "binary_verify" : tactic =>
  `(tactic| (first | rw [sqrtTo_opSpec_iff] | rw [deliver_opSpec_iff]) <;> decide +kernel)

/-! ## Same-format operations and integers -/

/-- Agreement for every rational outcome, including all four infix operators. -/
theorem deliver_riscv (mode : RoundingMode) (ins : List Std.Fields) (e : Std.Exact ℚ) :
    ((deliver F mode e).value.fields, (deliver F mode e).flags) =
      Std.runOp F.encoding (Std.Isa.riscv.nan F.encoding) .afterRounding mode ins e :=
  (deliver_opSpec_iff mode ins e _ _).mp (Std.runOp_spec _ _ _ _ _ _)

/-- No flags or change in numerical value for representable in-range magnitudes. -/
theorem deliver_num_exact (mode : RoundingMode) (neg : Bool) {x : ℚ}
    (hr : F.fmt.grid.Rep x) (hm : x ≤ F.fmt.maxFinite) :
    let r := deliver F mode (.num neg x)
    r.value.datum = .fin neg x ∧ r.flags = {} := by
  have h := Std.roundQ_spec F.fmt .afterRounding mode neg (Std.Grid.rep_nonneg hr)
  rw [Precision.roundQ_exact hr hm] at h
  exact (deliver_num_spec mode neg (Std.Grid.rep_nonneg hr)).unique h

theorem remainder_spec (x y : Binary F) :
    Std.Deliver F.fmt .afterRounding .nearestTiesToEven (Std.exactRem x.datum y.datum)
      (remainder x y).datum (remainderResult x y).flags :=
  deliver_spec _ _

theorem remainder_riscv (x y : Binary F) :
    ((remainder x y).fields, (remainderResult x y).flags) =
      Std.Isa.riscv.rem F.encoding x.fields y.fields :=
  deliver_riscv .nearestTiesToEven [x.fields, y.fields] _

/-- The fixed-direction variant adds no inexact flag of its own. -/
theorem roundToIntegral_spec (mode : RoundingMode) (x : Binary F) :
    let r := roundToIntegralWith mode false x
    Std.Deliver F.fmt .afterRounding mode (Std.exactRoundToIntegral mode x.datum).1
      r.value.datum r.flags := by
  simpa only [roundToIntegralWith, Bool.false_and, Bool.or_false] using
    deliver_spec (F := F) mode (Std.exactRoundToIntegral mode x.datum).1

theorem roundToIntegralWith_riscv (mode : RoundingMode) (exact : Bool) (x : Binary F) :
    ((roundToIntegralWith mode exact x).value.fields, (roundToIntegralWith mode exact x).flags) =
      Std.Isa.riscv.roundToIntegral F.encoding mode exact x.fields :=
  congrArg (fun p : Std.Fields × Flags =>
    (p.1, ({ p.2 with inexact := p.2.inexact || (exact && (Std.exactRoundToIntegral mode x.datum).2) } : Flags)))
    (deliver_riscv (F := F) mode [x.fields] (Std.exactRoundToIntegral mode x.datum).1)

/-- The Exact variant has the same value as the fixed-direction variant.
Only the inexact flag can change. -/
theorem roundToIntegralWith_exact (mode : RoundingMode) (x : Binary F) :
    let r := roundToIntegralWith mode false x
    roundToIntegralWith mode true x =
      { r with flags.inexact := r.flags.inexact || (Std.exactRoundToIntegral mode x.datum).2 } := by
  simp only [roundToIntegralWith, Bool.true_and, Bool.false_and, Bool.or_false]

@[simp] theorem roundToIntegralWith_rne (exact : Bool) (x : Binary F) :
    (roundToIntegralWith .nearestTiesToEven exact x).value = roundToIntegral x := rfl

/-- Import the integer spacing and safe-radius results for `ofRatWith` by rewriting. -/
theorem ofIntWith_eq (mode : RoundingMode) (n : ℤ) :
    ofIntWith (F := F) mode n = ofRatWith mode n := by
  by_cases h : (n : ℚ) = 0 <;> simp [ofIntWith, Std.exactOfInt, Std.ofSigned, ofRatWith, h]

@[simp] theorem ofIntWith_rne (n : ℤ) : (ofIntWith (F := F) .nearestTiesToEven n).value = ofInt n := rfl

theorem ofIntWith_spec (mode : RoundingMode) (n : ℤ) :
    Std.Deliver F.fmt .afterRounding mode (Std.exactOfInt n)
      (ofIntWith (F := F) mode n).value.datum (ofIntWith (F := F) mode n).flags :=
  deliver_spec mode _

theorem toIntWith_spec (mode : RoundingMode) (policy : Std.IntOverflowPolicy) (t : Std.IntFormat)
    (exact : Bool) (x : Binary F) :
    let r := toIntWith mode policy t exact x
    (r.value, r.flags) = Std.toInt policy t mode exact x.datum := rfl

theorem toIntWith_chaos (mode : RoundingMode) (policy : Std.IntOverflowPolicy) (t : Std.IntFormat)
    (hp : ∀ r, t.lo ≤ policy t r ∧ policy t r ≤ t.hi) (exact : Bool) (x : Binary F) :
    let r := toIntWith mode policy t exact x
    Std.ToIntChaos t mode exact x.datum (r.value, r.flags) :=
  ⟨policy, hp, rfl⟩

@[simp] theorem toIntWith_rne (policy : Std.IntOverflowPolicy) (t : Std.IntFormat) (x : Binary F) :
    (toIntWith .nearestTiesToEven policy t false x).value = toInt policy t x := rfl

@[simp] theorem exactScaleB_fin (s : Bool) (m : ℚ) (n : ℤ) :
    exactScaleB (.fin s m) n = .num s (m * 2 ^ n) := by
  by_cases h : m = 0 <;> simp [exactScaleB, h]

theorem scaleBWith_spec (mode : RoundingMode) (x : Binary F) (n : ℤ) :
    Std.Deliver F.fmt .afterRounding mode (exactScaleB x.datum n)
      (scaleBWith mode x n).value.datum (scaleBWith mode x n).flags :=
  deliver_spec mode _

@[simp] theorem scaleBWith_rne (x : Binary F) (n : ℤ) :
    (scaleBWith .nearestTiesToEven x n).value = scaleB x n := rfl

theorem logB_spec (x : Binary F) :
    Std.Deliver F.fmt .afterRounding .nearestTiesToEven (exactLogB x.datum)
      (logB x).datum (logBResult x).flags :=
  deliver_spec _ _

/-- On positive magnitudes the executable exponent is the mathematical floor logarithm. -/
theorem logBResult_fin {x : Binary F} {s : Bool} {m : ℚ}
    (hd : x.datum = .fin s m) (hm : 0 < m) :
    logBResult x = ofIntWith .nearestTiesToEven (Int.log 2 m) := by
  simp only [logBResult, hd, exactLogB, ite_eq_right hm.ne', Std.Grid.floorLog2_eq hm, ofIntWith]

/-- A representable integer exponent is delivered exactly with no flags. -/
theorem logBInt_fin (policy : Std.IntOverflowPolicy) (t : Std.IntFormat) {x : Binary F}
    {s : Bool} {m : ℚ} (hd : x.datum = .fin s m) (hm : 0 < m)
    (hl : t.lo ≤ Int.log 2 m) (hu : Int.log 2 m ≤ t.hi) :
    logBInt policy t x = Result.pure (Int.log 2 m) := by
  simp [logBInt, hd, hm.ne', Std.Grid.floorLog2_eq hm, not_lt.mpr hl, not_lt.mpr hu]

/-- The invalid flag is independent of the policy's returned integer. -/
theorem logBInt_valid (policy : Std.IntOverflowPolicy) (t : Std.IntFormat) (x : Binary F) :
    (logBInt policy t x).flags.invalidOperation = false ↔
      ∃ s m, x.datum = .fin s m ∧ 0 < m ∧ t.lo ≤ Int.log 2 m ∧ Int.log 2 m ≤ t.hi :=
  Proofs.Numeric.Ieee754.Binary.logBInt_valid F policy t x

theorem compareOp_spec (signaling : Bool) (x y : Binary F) :
    ((compareOp signaling x y).value, (compareOp signaling x y).flags) =
      Std.compareOp signaling x.datum y.datum := rfl

theorem equal_eq (x y : Binary F) : equal x y = ((compareOp false x y).value == some .eq) := rfl

@[simp] theorem fields_copySign (x y : Binary F) :
    (copySign x y).fields = { x.fields with sign := y.fields.sign } := by
  unfold copySign
  cases hx : x.fields.sign <;> cases hy : y.fields.sign <;> simp [hx] <;> rw [← hx]

@[simp] theorem fields_abs (x : Binary F) : (abs x).fields = { x.fields with sign := false } := by
  unfold abs
  cases hx : x.fields.sign <;> simp [hx]
  rw [← hx]

/-! ## Adjacent values and ordering -/

@[simp] theorem ofMagnitudeIndex_index (x : Binary F) :
    ofMagnitudeIndex F x.fields.sign x.magnitudeIndex = x :=
  Proofs.Numeric.Ieee754.Binary.ofMagnitudeIndex_index x

theorem orderKey_injective : Function.Injective (orderKey (F := F)) :=
  Proofs.Numeric.Ieee754.Binary.orderKey_injective

@[simp] theorem totalOrder_refl (x : Binary F) : totalOrder x x = true := by
  simp [totalOrder]

theorem totalOrder_antisymm {x y : Binary F} (h : totalOrder x y) (h' : totalOrder y x) : x = y :=
  orderKey_injective (le_antisymm (of_decide_eq_true h) (of_decide_eq_true h'))

theorem totalOrder_trans {x y z : Binary F} (h : totalOrder x y) (h' : totalOrder y z) :
    totalOrder x z :=
  decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h'))

theorem totalOrder_total (x y : Binary F) : totalOrder x y ∨ totalOrder y x := by
  simpa only [totalOrder, decide_eq_true_eq] using le_total x.orderKey y.orderKey

theorem totalOrderMag_eq (x y : Binary F) : totalOrderMag x y = totalOrder (abs x) (abs y) := by
  rw [Bool.eq_iff_iff, totalOrderMag, totalOrder, decide_eq_true_eq, decide_eq_true_eq]
  simp only [orderKey, fields_abs, Bool.false_eq_true, ↓reduceIte, magnitudeIndex, Int.ofNat_le]

theorem isNaN_iff_index (x : Binary F) :
    F.isNaN x.fields = true ↔ infinityIndex F < x.magnitudeIndex :=
  Proofs.Numeric.Ieee754.Binary.isNaN_iff_index x

/-- The rank order identifies the zeros, and agrees with signed rational order on finite words. -/
theorem numericRank_lt_iff {x y : Binary F} {s t : Bool} {m n : ℚ}
    (hx : x.datum = .fin s m) (hy : y.datum = .fin t n) :
    x.numericRank < y.numericRank ↔ Std.signed s m < Std.signed t n :=
  Proofs.Numeric.Ieee754.Binary.numericRank_lt_iff hx hy

/-- One step, saturated only at the corresponding infinity. No intervening
numeric rank exists. From zero the direction determines the sign. -/
theorem nextResult_rank (negative : Bool) (x : Binary F) (hx : x.magnitudeIndex ≤ infinityIndex F) :
    let r := nextResult negative x
    r.flags = {} ∧ r.value.magnitudeIndex ≤ infinityIndex F ∧
      r.value.fields.sign = (if x.magnitudeIndex = 0 then negative else x.fields.sign) ∧
      r.value.numericRank = if negative then max (x.numericRank - 1) (-(infinityIndex F : ℤ))
        else min (x.numericRank + 1) (infinityIndex F : ℤ) :=
  Proofs.Numeric.Ieee754.Binary.nextResult_rank negative x hx

theorem nextResult_nan (negative : Bool) {x : Binary F} (h : F.isNaN x.fields) :
    nextResult negative x =
      ⟨ofFields F (F.encoding.defaultNaN false), { invalidOperation := !F.isQuiet x.fields }⟩ := by
  rw [nextResult, ite_eq_left ((isNaN_iff_index x).mp h)]
  rfl

theorem inf_iff_index (x : Binary F) :
    x.datum = .inf x.fields.sign ↔ x.magnitudeIndex = infinityIndex F :=
  Proofs.Numeric.Ieee754.Binary.inf_iff_index x

theorem finite_iff_index (x : Binary F) :
    (∃ m, x.datum = .fin x.fields.sign m) ↔ x.magnitudeIndex < infinityIndex F :=
  Proofs.Numeric.Ieee754.Binary.finite_iff_index x

theorem magnitudeIndex_lt_iff {x y : Binary F} {s t : Bool} {m n : ℚ}
    (hx : x.datum = .fin s m) (hy : y.datum = .fin t n) :
    x.magnitudeIndex < y.magnitudeIndex ↔ m < n :=
  Proofs.Numeric.Ieee754.Binary.magnitudeIndex_lt_iff hx hy

/-- No larger rank lies strictly below nextUp. -/
theorem nextUp_le_of_lt {x y : Binary F} (hx : x.magnitudeIndex ≤ infinityIndex F)
    (h : x.numericRank < y.numericRank) : x.nextUp.numericRank ≤ y.numericRank := by
  rw [nextUp, (nextResult_rank false x hx).2.2.2]
  exact (min_le_left _ _).trans (by omega)

/-- No smaller rank lies strictly above nextDown. -/
theorem le_nextDown_of_lt {x y : Binary F} (hy : y.magnitudeIndex ≤ infinityIndex F)
    (h : x.numericRank < y.numericRank) : x.numericRank ≤ y.nextDown.numericRank := by
  rw [nextDown, (nextResult_rank true y hy).2.2.2]
  exact le_trans (by omega) (le_max_left _ _)

/-- Signed extrema, all NaN cases and magnitude ties agree with the core
on fields and flags, including the sign of zero. -/
theorem extremumResult_std (op : Extremum) (x y : Binary F)
    (h : op.byMagnitude = false ∨ F.isNaN x.fields ∨ F.isNaN y.fields ∨
      x.magnitudeIndex = y.magnitudeIndex) :
    let r := extremumResult op x y
    (r.value.fields, r.flags) = Std.minMax F.encoding (fun _ => F.encoding.defaultNaN false)
      op.rule op.isMax x.fields y.fields :=
  Proofs.Numeric.Ieee754.Binary.extremumResult_std op x y h

/-- Unequal finite magnitudes select an original word and raise no flags. -/
theorem extremumResult_magnitude (op : Extremum) (hop : op.byMagnitude)
    {x y : Binary F} {s t : Bool} {m n : ℚ}
    (hx : x.datum = .fin s m) (hy : y.datum = .fin t n) (hne : m ≠ n) :
    extremumResult op x y =
      Result.pure (if decide (m < n) == op.isMax then y else x) :=
  Proofs.Numeric.Ieee754.Binary.extremumResult_magnitude op hop hx hy hne

end Silmaril.Numeric.Ieee754.Binary
