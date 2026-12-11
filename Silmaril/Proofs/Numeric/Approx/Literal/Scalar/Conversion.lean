module

public import Silmaril.Numeric.Approx.Literal.Scalar.Defs
public import Silmaril.Numeric.Ieee754.Precision.Defs
import Silmaril.Numeric.Approx.Literal.Ball.Thms
import Silmaril.Numeric.Approx.Formats.Thms
import Silmaril.Numeric.Ieee754.Decimal.Thms
import Silmaril.Numeric.Ieee754.Precision.Extended80.Thms

/-! # Transport of scalar rounding laws to signed literal observations -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Literal.Scalar

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754

variable {l : Literal} {mode : RoundingMode}

theorem radixTwo_exact {f : Std.BinFormat} {d : Std.Datum} {fl : Flags}
    (hs : Std.RoundSpec f .afterRounding mode l.neg l.magnitude d fl)
    (h : (Floating.binary f).Contains l.value) :
    d = .fin l.neg l.magnitude ∧ fl = {} := by
  have hm := h.magnitude_le
  rw [l.abs_value, Floating.binary_maxFinite] at hm
  obtain ⟨n, e, hn, he, _, hv⟩ := h
  change f.qmin ≤ e at he
  have hr : f.grid.Rep l.magnitude :=
    ⟨n, e, hn, by simpa [Std.Grid.Admits, Std.BinFormat.grid] using he, l.abs_value.symm.trans hv⟩
  have other := Std.roundQ_spec f .afterRounding mode l.neg l.magnitude_nonneg
  rw [Precision.roundQ_exact hr hm] at other
  exact hs.unique other

theorem radixTwo_half_quantum (l : Literal) {f : Std.BinFormat} {d : Std.Datum} {fl : Flags}
    (hm : l.magnitude ≤ f.maxFinite)
    (hs : Std.RoundSpec f .afterRounding .nearestTiesToEven l.neg l.magnitude d fl) :
    ∃ r, d = .fin l.neg r ∧ |Std.signed l.neg r - l.value| ≤ 2 ^ f.grid.qexpQ l.magnitude / 2 := by
  by_cases hz : l.magnitude = 0
  · rw [hz] at hs
    refine ⟨0, (hs.unique (Std.roundSpec_zero _ _ _ _)).1, ?_⟩
    simp only [Literal.value, hz, sub_self, abs_zero]
    positivity
  have hp := lt_of_le_of_ne l.magnitude_nonneg (Ne.symm hz)
  obtain ⟨hd, _⟩ := Precision.finite_error l.magnitude_nonneg hm hs
  refine ⟨_, hd, ?_⟩
  have hr := f.grid.roundMagQ_spec f.one_le_prec .nearestTiesToEven l.neg hp.le
  have he := Precision.half_quantum (f := f) hp hr
  refine (Precision.signed_error l.neg l.magnitude _).le.trans ?_
  rw [f.grid.qexpQ_eq hp]
  simpa only [zpow_sub₀ (by decide : (2 : ℚ) ≠ 0), zpow_one] using he

theorem decimal_notation (l : Literal) (F : DecimalFormat) :
    (l.notationValue : Decimal F) = (l.decimal F .nearestTiesToEven).value := by
  rcases l with ⟨_ | _, m, s, e⟩
  · rfl
  let n : Decimal.Number := ⟨m, if s then -(e : Int) else e⟩
  change -(Decimal.ofNumberWith (F := F) .nearestTiesToEven false n).value =
    (Decimal.ofNumberWith .nearestTiesToEven true n).value
  unfold Decimal.ofNumberWith
  dsimp only
  split
  · rfl
  let d := Decimal.down F n.value
  let u := if d.value = n.value then d else Decimal.step F d
  let r := Decimal.choose .nearestTiesToEven false n.value d u
  let out (neg : Bool) : Result (Decimal F) :=
    if h : F.Fits r then ⟨.finite neg r h, Decimal.finiteFlags F n.value r.value⟩
    else Decimal.overflow F .nearestTiesToEven neg
  change -(out false).value = (out true).value
  unfold out
  split <;> rfl

theorem fixed?_exact {F : FixedPoint.Format} (h : Representable (FixedPoint.Number F)
    (Value.finite l.value)) : ∃ y, l.fixed? F mode = some y ∧ l.Contains y := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, (FixedPoint.Number.round?_eq_some_iff _ _ _).mpr ?_, (l.contains_iff y).mpr hy⟩
  have he : y.toRat = l.value := Rat.cast_injective (Value.finite_inj.mp hy)
  rw [← he]
  exact FlagSpec.roundAt_intMul mode _ _

theorem binary_quantum (mode : RoundingMode) (F : Std.Interchange) :
    ErrorContract (fun l : Literal => some (l.binary F mode).value)
      (fun l => l.magnitude ≤ F.fmt.maxFinite) Literal.value
      (fun l => 2 ^ F.fmt.grid.qexpQ l.magnitude) := by
  intro l hm
  have h := Binary.ofScientificWith_error (F := F) mode l.neg l.m l.negExp l.e
  rw [Binary.scientificMagnitude_eq] at h
  obtain ⟨r, hd, he⟩ := h hm
  exact ⟨_, Std.signed l.neg r, rfl, by rw [binary_value, Literal.binary, hd, datum_fin], he⟩

theorem extended_error :
    ErrorContract (fun l : Literal => Supported80.ofRaw? (l.extended .nearestTiesToEven).value)
      (fun l => l.magnitude ≤ Std.BinFormat.x87Extended.maxFinite) Literal.value
      (fun l => Precision.errorBound .x87Extended l.magnitude) := by
  intro l hm
  have hs := Std.roundQ_spec .x87Extended .afterRounding .nearestTiesToEven l.neg l.magnitude_nonneg
  have hc := (Precision.Extended80.encode_roundSpec hs).2.1
  let x := (l.extended .nearestTiesToEven).value
  change x.canonical? = some x at hc
  let y : Supported80 := ⟨x, by rw [hc]; exact Option.some_ne_none _⟩
  obtain ⟨hd, he⟩ := Precision.Extended80.nearest_error l.magnitude_nonneg hm hs
  refine ⟨y, Std.signed l.neg _, (Supported80.ofRaw?_eq_some_iff _ _).mpr rfl, ?_,
    (Precision.signed_error l.neg _ _).le.trans he⟩
  exact congrArg toValue hd

theorem decimal_error (mode : RoundingMode) (F : DecimalFormat) :
    ErrorContract (fun l : Literal => some (l.decimal F mode).value)
      (fun l => l.magnitude ≤ F.maxFinite.value) Literal.value
      (fun l => Literal.radiusBound mode (Decimal.power (Decimal.qexp F l.magnitude))) := by
  intro l hm
  obtain ⟨r, hd, _, he⟩ := Decimal.ofScientificWith_error mode l.neg l.m l.negExp l.e hm
  refine ⟨_, Std.signed l.neg r, rfl, congrArg toValue hd, ?_⟩
  cases mode <;> first | exact he | exact he.2.le

open FixedPoint.Number

private theorem fixed_error {F : FixedPoint.Format} {x : FixedPoint.Number F} {q : ℚ}
    (h : round? F mode q = some x) : |x.toRat - q| ≤ Literal.radiusBound mode F.step := by
  have down (hd : round? F .towardNegative q = some x) : |x.toRat - q| ≤ F.step := by
    obtain ⟨h₁, h₂⟩ := round?_down hd
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith
  have up (hu : round? F .towardPositive q = some x) : |x.toRat - q| ≤ F.step := by
    obtain ⟨h₁, h₂⟩ := round?_up hu
    rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
    linarith
  cases mode
  case nearestTiesToEven => exact round?_nearest_error (.inl rfl) h
  case nearestTiesToAway => exact round?_nearest_error (.inr rfl) h
  case towardNegative => exact down h
  case towardPositive => exact up h
  case towardZero =>
    rw [round?_towardZero] at h
    split at h
    · exact down h
    · exact up h

theorem fixed?_error (mode : RoundingMode) (F : FixedPoint.Format) :
    ErrorContract (fun l : Literal => l.fixed? F mode)
      (fun l => F.storage.minValue ≤ F.roundedRaw mode l.value ∧
        F.roundedRaw mode l.value ≤ F.storage.maxValue)
      Literal.value (fun _ => Literal.radiusBound mode F.step) := by
  intro l hm
  have hn : round? F mode l.value ≠ none := by
    rw [ne_eq, round?_eq_none_iff, not_or, not_lt, not_lt]
    exact hm
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨y, y.toRat, hy, rfl, fixed_error hy⟩

theorem binaryBall?_eq {C : Type*} [GeneralView C] [GeneralExactView C ℚ]
    (l : Literal) (F : Std.Interchange) (c : C) :
    l.binaryBall? F c = (l.ball? c).bind fun b =>
      if b.radius ≤ F.fmt.maxFinite then
        some ⟨c, (Binary.ofRatWith .towardPositive b.radius).value⟩ else none := by
  unfold Literal.binaryBall? Ball.withBinaryRadius? Literal.ball?
  generalize toGeneralExact (κ := ℚ) c = v
  rcases v with (_ | (_ | q)) | _
  · rfl
  · rfl
  · simp [abs_sub_comm]
  · rfl

end Silmaril.Proofs.Numeric.Approx.Literal.Scalar
