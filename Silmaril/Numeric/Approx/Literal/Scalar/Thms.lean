module

public import Silmaril.Numeric.Approx.Literal.Scalar.Defs
public import Silmaril.Numeric.Approx.Literal.Ball.Thms
public import Silmaril.Numeric.Approx.Formats.Thms
public import Silmaril.Numeric.Approx.Ball.Binary.Thms
public import Silmaril.Numeric.Ieee754.Decimal.Thms
public import Silmaril.Numeric.Ieee754.Precision.Extended80.Thms
import Silmaril.Proofs.Numeric.Approx.Literal.Scalar.Conversion

/-! # One rounding, exactness on the finite image, and certified literal error -/

public section

namespace Silmaril.Numeric.Approx.Literal

open Ieee754 Formats

variable {C : Type*} [GeneralView C] (l : Literal)

/-- A format-specific error theorem supplies an executable enclosure. -/
theorem ball?_of_contract [GeneralExactView C ℚ] {run : Literal → Option C}
    {permitted : Literal → Prop} {budget : Literal → ℚ}
    (h : ErrorContract run permitted value budget) (hl : permitted l) :
    ∃ b, (run l).bind l.ball? = some b ∧ l.Contains b ∧ b.radius ≤ budget l := by
  obtain ⟨c, q, hc, hv, he⟩ := h l hl
  rw [hc, Option.bind_some]
  exact ball?_of_error hv he

/-- Use this specialization when the converter takes the exact signed rational. -/
theorem rational_contract {run : ℚ → Option C} {permitted : ℚ → Prop} {budget : ℚ → ℚ}
    (h : ErrorContract run permitted id budget) :
    ErrorContract (run ∘ value) (permitted ∘ value) value (budget ∘ value) :=
  fun l hl => h l.value hl

/-- Lift a total scalar operation through an observation-preserving change of carrier. -/
theorem ball?_of_map {D : Type*} [GeneralView D] [GeneralExactView D ℚ] {run : Literal → C}
    {permitted : Literal → Prop} {budget : Literal → ℚ}
    (h : ErrorContract (fun l => some (run l)) permitted value budget)
    (f : C → D) (hf : ∀ x, toValue (f x) = toValue x) (hl : permitted l) :
    ∃ b, l.ball? (f (run l)) = some b ∧ l.Contains b ∧ b.radius ≤ budget l := by
  obtain ⟨c, q, hc, hv, he⟩ := h l hl
  cases Option.some.inj hc
  exact ball?_of_error ((hf _).trans hv) he

theorem binaryBall?_eq [GeneralExactView C ℚ]
    (F : Std.Interchange) (c : C) :
    l.binaryBall? F c = (l.ball? c).bind fun b =>
      if b.radius ≤ F.fmt.maxFinite then
        some ⟨c, (Binary.ofRatWith .towardPositive b.radius).value⟩ else none :=
  Proofs.Numeric.Approx.Literal.Scalar.binaryBall?_eq l F c

theorem binaryBall?_sound [GeneralExactView C ℚ] {F : Std.Interchange} {c : C}
    {b : Ball C (Binary F)} (h : l.binaryBall? F c = some b) : l.Contains b := by
  apply Ball.enclose_subset_withBinaryRadius? h
  exact (l.contains_ball_iff (q := l.value) (t := 0) rfl rfl).mpr (by simp)

theorem binaryBall?_of_tight [GeneralExactView C ℚ] {F : Std.Interchange} {c : C}
    {b : Ball C ℚ} (h : l.ball? c = some b) (hm : b.radius ≤ F.fmt.maxFinite) :
    ∃ dst, l.binaryBall? F c = some dst ∧ l.Contains dst := by
  have he := l.binaryBall?_eq F c
  simp only [h, Option.bind_some, ite_eq_left hm] at he
  exact ⟨_, he, l.binaryBall?_sound he⟩

/-- An error budget within the radius carrier's range is sufficient for storage. -/
theorem binaryBall?_of_contract [GeneralExactView C ℚ] {run : Literal → Option C}
    {permitted : Literal → Prop} {budget : Literal → ℚ} {F : Std.Interchange}
    (h : ErrorContract run permitted value budget) (hl : permitted l)
    (hm : budget l ≤ F.fmt.maxFinite) :
    ∃ c b, run l = some c ∧ l.binaryBall? F c = some b ∧ l.Contains b := by
  obtain ⟨b, hb, _, he⟩ := l.ball?_of_contract h hl
  obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
  exact ⟨c, (l.binaryBall?_of_tight hb (he.trans hm)).imp fun _ hd => ⟨hc, hd⟩⟩

variable (mode : RoundingMode)

/-! ## Radix two -/

/-- Applies to both packed interchange and full-precision x87, including zero. -/
theorem radixTwo_half_quantum {f : Std.BinFormat} {d : Std.Datum} {fl : Flags}
    (hm : l.magnitude ≤ f.maxFinite)
    (hs : Std.RoundSpec f .afterRounding .nearestTiesToEven l.neg l.magnitude d fl) :
    ∃ r, d = .fin l.neg r ∧ |Std.signed l.neg r - l.value| ≤ 2 ^ f.grid.qexpQ l.magnitude / 2 :=
  Proofs.Numeric.Approx.Literal.Scalar.radixTwo_half_quantum l hm hs

theorem binary_spec (F : Std.Interchange) :
    let out := l.binary F mode
    Std.RoundSpec F.fmt .afterRounding mode l.neg l.magnitude out.value.datum out.flags :=
  Binary.ofScientificWith_spec mode l.neg l.m l.negExp l.e

theorem binary_notation (F : Std.Interchange) :
    (l.notationValue : Binary F) = (l.binary F .nearestTiesToEven).value :=
  Binary.ofScientific_signed l.neg l.m l.negExp l.e

theorem binary_exact {F : Std.Interchange} (h : Representable (Binary F) (Value.finite l.value)) :
    let out := l.binary F mode
    out.value.datum = .fin l.neg l.magnitude ∧ out.flags = {} :=
  Proofs.Numeric.Approx.Literal.Scalar.radixTwo_exact (l.binary_spec mode F)
    ((rational_image (Binary F) _).mp h)

theorem binary_error (F : Std.Interchange) :
    ErrorContract (fun l : Literal => some (l.binary F .nearestTiesToEven).value)
      (fun l => l.magnitude ≤ F.fmt.maxFinite) value
      (fun l => Precision.errorBound F.fmt l.magnitude) := by
  intro l hm
  obtain ⟨hd, he⟩ := Precision.finite_error l.magnitude_nonneg hm (l.binary_spec _ F)
  exact ⟨_, Std.signed l.neg _, rfl, congrArg toValue hd, (Precision.signed_error l.neg _ _).le.trans he⟩

theorem binary_quantum (F : Std.Interchange) :
    ErrorContract (fun l : Literal => some (l.binary F mode).value)
      (fun l => l.magnitude ≤ F.fmt.maxFinite) value
      (fun l => 2 ^ F.fmt.grid.qexpQ l.magnitude) :=
  Proofs.Numeric.Approx.Literal.Scalar.binary_quantum mode F

/-- Both directed roundings bracket the signed input. -/
theorem binary_bounds {F : Std.Interchange} (hm : l.magnitude ≤ F.fmt.maxFinite) :
    ∃ d u : ℚ, (l.binary F .towardNegative).value.datum = .fin l.neg d ∧
      (l.binary F .towardPositive).value.datum = .fin l.neg u ∧
      Std.signed l.neg d ≤ l.value ∧ l.value ≤ Std.signed l.neg u := by
  have h := Binary.ofScientificWith_bounds (F := F) l.neg l.m l.negExp l.e
  rw [Binary.scientificMagnitude_eq] at h
  exact h hm

theorem extended_spec :
    let out := l.extended mode
    out.value.canonical? = some out.value ∧
      Std.RoundSpec .x87Extended .afterRounding mode l.neg l.magnitude out.value.datum out.flags := by
  have h := Std.roundQ_spec .x87Extended .afterRounding mode l.neg l.magnitude_nonneg
  obtain ⟨_, hc, hd⟩ := Precision.Extended80.encode_roundSpec h
  exact ⟨hc, hd.symm ▸ h⟩

theorem extended_exact (h : Representable Supported80 (Value.finite l.value)) :
    let out := l.extended mode
    out.value.datum = .fin l.neg l.magnitude ∧ out.flags = {} :=
  Proofs.Numeric.Approx.Literal.Scalar.radixTwo_exact (l.extended_spec mode).2
    ((rational_image Supported80 _).mp h)

theorem extended_error :
    ErrorContract (fun l : Literal => Supported80.ofRaw? (l.extended .nearestTiesToEven).value)
      (fun l => l.magnitude ≤ Std.BinFormat.x87Extended.maxFinite) value
      (fun l => Precision.errorBound .x87Extended l.magnitude) :=
  Proofs.Numeric.Approx.Literal.Scalar.extended_error

/-! ## Radix ten -/

theorem decimal_spec (F : DecimalFormat) :
    Decimal.RoundSpec F mode l.neg l.magnitude (l.decimal F mode) :=
  Decimal.ofScientificWith_spec mode l.neg l.m l.negExp l.e

/-- Structural equality includes the cohort and the sign of a rounded zero. -/
theorem decimal_notation (F : DecimalFormat) :
    (l.notationValue : Decimal F) = (l.decimal F .nearestTiesToEven).value :=
  Proofs.Numeric.Approx.Literal.Scalar.decimal_notation l F

theorem decimal_exact {F : DecimalFormat} (h : Representable (Decimal F) (Value.finite l.value)) :
    let out := l.decimal F mode
    out.value.datum = .fin l.neg l.magnitude ∧ out.flags = Flags.empty := by
  obtain ⟨n, hn, he⟩ := Floating.decimal_contains.mp ((rational_image (Decimal F) _).mp h)
  exact (l.decimal_spec mode F).exact_of_fits n hn (he.trans l.abs_value)

/-- Includes strict one-quantum error and the signed inequalities in directed modes. -/
theorem decimal_bounds {F : DecimalFormat} (hm : l.magnitude ≤ F.maxFinite.value) :
    ∃ r, (l.decimal F mode).value.datum = .fin l.neg r ∧
      0 ≤ r ∧ Decimal.ErrorBound F mode l.neg l.magnitude r :=
  (l.decimal_spec mode F).error hm

theorem decimal_error (F : DecimalFormat) :
    ErrorContract (fun l : Literal => some (l.decimal F mode).value)
      (fun l => l.magnitude ≤ F.maxFinite.value) value
      (fun l => radiusBound mode (Decimal.power (Decimal.qexp F l.magnitude))) :=
  Proofs.Numeric.Approx.Literal.Scalar.decimal_error mode F

/-! ## Checked fixed-point conversion -/

theorem fixed?_spec (F : FixedPoint.Format) :
    l.fixed? F mode = FixedPoint.Number.ofScientific? F mode
      (if l.neg then -(l.m : Int) else l.m) l.exponent := by
  rw [fixed?, ← l.exact_toRat]
  rfl

theorem fixed?_notation (F : FixedPoint.Format) (m : Nat) (s : Bool) (e : Nat) :
    (OfScientific.ofScientific m s e : Option (FixedPoint.Number F)) =
      (Literal.mk false m s e).fixed? F .nearestTiesToEven :=
  FixedPoint.Number.ofScientific_eq F m s e

theorem fixed?_overflow (F : FixedPoint.Format) :
    l.fixed? F mode = none ↔ F.roundedRaw mode l.value < F.storage.minValue ∨
      F.storage.maxValue < F.roundedRaw mode l.value :=
  FixedPoint.Number.round?_eq_none_iff F mode l.value

theorem fixed?_exact_iff (F : FixedPoint.Format) :
    (∃ y, l.fixed? F mode = some y ∧ l.Contains y) ↔
      Representable (FixedPoint.Number F) (Value.finite l.value) :=
  ⟨fun ⟨y, _, hy⟩ => ⟨y, (l.contains_iff y).mp hy⟩,
    Proofs.Numeric.Approx.Literal.Scalar.fixed?_exact⟩

theorem fixed?_error (F : FixedPoint.Format) :
    ErrorContract (fun l : Literal => l.fixed? F mode)
      (fun l => F.storage.minValue ≤ F.roundedRaw mode l.value ∧
        F.roundedRaw mode l.value ≤ F.storage.maxValue)
      value (fun _ => radiusBound mode F.step) :=
  Proofs.Numeric.Approx.Literal.Scalar.fixed?_error mode F

end Silmaril.Numeric.Approx.Literal
