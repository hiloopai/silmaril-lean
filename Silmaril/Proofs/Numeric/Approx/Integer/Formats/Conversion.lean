module

public import Silmaril.Proofs.Numeric.Approx.Integer.Formats.Images
public import Silmaril.Numeric.Ieee754.Integers.Binary.Thms
import Silmaril.Numeric.Ieee754.Decimal.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Integer

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Ieee754 Ieee754.Std

private theorem abs_int (z : ℤ) : |(z : ℚ)| = z.natAbs := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem integer_value (z : ℤ) :
    toValue (Datum.fin (decide (z < 0)) z.natAbs) = Value.finite z := by
  by_cases h : z < 0
  · simp [Std.signed, h, Nat.cast_natAbs, abs_of_neg h]
  · simp [Std.signed, h, Nat.cast_natAbs, abs_of_nonneg (le_of_not_gt h)]

private theorem magnitude {s : Bool} {v : ℚ} {z : ℤ} (hv : 0 ≤ v)
    (h : toValue (Datum.fin s v) = Value.finite z) : v = z.natAbs := by
  rw [datum_fin, Value.finite_inj] at h
  have he : Std.signed s v = z := by exact_mod_cast h
  rw [← abs_int, ← he]
  cases s <;> simp [Std.signed, abs_of_nonneg hv]

theorem binary_exactInt_iff (F : Interchange) (z : ℤ) :
    ExactInt (Binary F) z ↔ F.fmt.IntegerExact z := by
  constructor
  · intro h
    have hc : (Floating.binary F.fmt).Contains z := by exact (exactInt_iff_contains z).mp h
    have he := (binary_exact (F := F) .nearestTiesToEven hc).1
    apply (Binary.integerExact_iff_datum .nearestTiesToEven z).mpr
    simpa only [Int.cast_lt_zero, abs_int] using he
  · intro h
    obtain ⟨x, hx⟩ := (Binary.integerExact_iff_exists z).mp h
    exact ⟨x, by rw [binary_value, hx, integer_value]⟩

theorem binary_roundTrips (F : Interchange) (m : RoundingMode) (z : ℤ) :
    RoundTrips (binaryInt F m) z ↔ ExactInt (Binary F) z := by
  refine ⟨RoundTrips.exactInt, fun h => ?_⟩
  have hd := (Binary.integerExact_iff_datum m z).mp ((binary_exactInt_iff F z).mp h)
  simp only [RoundTrips, observeInt, binaryInt, Option.map_some, binary_value, hd, integer_value]

private theorem decimal_grid {F : DecimalFormat} {z : ℤ} (h : ExactInt (Decimal F) z) :
    (Floating.decimal F).Contains z := by exact (exactInt_iff_contains z).mp h

theorem decimal_roundTrips (F : DecimalFormat) (m : RoundingMode) (z : ℤ) :
    RoundTrips (decimalInt F m) z ↔ ExactInt (Decimal F) z := by
  refine ⟨RoundTrips.exactInt, fun h => ?_⟩
  have hd := (decimal_exact m (decimal_grid h)).1
  simp only [RoundTrips, observeInt, decimalInt, Option.map_some, decimal_value, hd,
    Int.cast_lt_zero, abs_int, integer_value]

theorem decimal_checked (F : DecimalFormat) (z : ℤ) :
    checkedDecimalInt F z ≠ none ↔ ExactInt (Decimal F) z := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h
    have hd := Decimal.ofRat?_spec (F := F) z
    change Decimal.ofRat? (z : ℚ) = some x at hx
    simp only [hx, Int.cast_lt_zero, abs_int] at hd
    exact ⟨x, by rw [decimal_value, hd, integer_value]⟩
  · intro h
    have he := (decimal_exact .nearestTiesToEven (decimal_grid h)).2
    simp [checkedDecimalInt, Decimal.ofRat?, he]

theorem decimal_checked_roundTrips (F : DecimalFormat) {z : ℤ} (h : checkedDecimalInt F z ≠ none) :
    RoundTrips (checkedDecimalInt F) z := by
  have he := (decimal_checked F z).mp h
  have hf := (decimal_exact .nearestTiesToEven (decimal_grid he)).2
  simpa [RoundTrips, observeInt, checkedDecimalInt, Decimal.ofRat?, hf, decimalInt] using
    (decimal_roundTrips F .nearestTiesToEven z).mpr he

/-- Larger inputs cannot collide with the interior if their finite integer
outputs remain at least as large in magnitude as the exact endpoint. -/
private theorem interior_unique {α : Type*} [GeneralView α] {c : ℤ → Option α} {L : ℕ}
    (small : ∀ z, z.natAbs ≤ L → RoundTrips c z)
    (large : ∀ b z : ℤ, L ≤ b.natAbs → observeInt c b = some (Value.finite z) → L ≤ z.natAbs)
    {z : ℤ} (hz : z.natAbs < L) : CollisionFree c z := by
  have h := small z hz.le
  refine ⟨⟨z, h⟩, fun b he => ?_⟩
  rcases le_total b.natAbs L with hb | hb
  · exact (small b hb).inj h he
  · exact (hz.not_ge (large b z hb (he.trans h))).elim

private theorem fin_bound {s : Bool} {v : ℚ} {L : ℕ} {z : ℤ} (hv : (L : ℚ) ≤ v)
    (h : toValue (Datum.fin s v) = Value.finite z) : L ≤ z.natAbs := by
  rw [magnitude ((Nat.cast_nonneg _).trans hv) h] at hv
  exact_mod_cast hv

private theorem inf_ne (s : Bool) (z : ℤ) : toValue (Datum.inf s) ≠ Value.finite z := by
  intro h
  obtain ⟨_, _, he, _⟩ := (datum_finite_iff _ _).mp h
  cases he

theorem binary_collisionFree (F : Interchange) (he : F.fmt.prec ≤ F.fmt.emax)
    (m : RoundingMode) {z : ℤ} (hz : z.natAbs < 2 ^ F.fmt.prec) :
    CollisionFree (binaryInt F m) z := by
  let L : ℕ := 2 ^ F.fmt.prec
  have small (a : ℤ) (ha : a.natAbs ≤ L) := F.fmt.integerExact_of_le he ha
  refine interior_unique (fun a ha => (binary_roundTrips F m a).mpr
    ((binary_exactInt_iff F a).mpr (small a ha))) ?_ hz
  intro b a hb ha
  have hlim := small L le_rfl
  have hl : (L : ℚ) ≤ |(b : ℚ)| := by rw [abs_int]; exact_mod_cast hb
  obtain ⟨r, _, hr, _, hv, _⟩ := Binary.ofRatWith_spec (F := F) m (b : ℚ)
  simp only [Rat.cast_id] at hr
  have lower : (L : ℚ) ≤ r := by
    obtain ⟨d, u, hd, hu, rfl | rfl⟩ := hr.bounds
    · exact hd.2.2 _ hlim.1 hl
    · exact hl.trans hu.2.1
  simp only [observeInt, binaryInt, Option.map_some, Option.some.injEq, binary_value, hv] at ha
  split at ha
  · have ho (s : Bool) : overflowResult F.fmt m s = .inf s ∨
        overflowResult F.fmt m s = .fin s F.fmt.maxFinite := by
      cases m <;> cases s <;> simp [overflowResult]
    rcases ho (decide ((b : ℚ) < 0)) with ho | ho <;> rw [ho] at ha
    · exact (inf_ne _ _ ha).elim
    · exact fin_bound hlim.2 ha
  · exact fin_bound lower ha

theorem binary_unique_radius (F : Interchange) (he : F.fmt.prec ≤ F.fmt.emax) (r : ℕ) :
    (∀ a : ℤ, a.natAbs ≤ r → CollisionFree (binaryInt F .nearestTiesToEven) a) ↔
      r < 2 ^ F.fmt.prec := by
  constructor
  · intro h
    apply (Binary.unique_radius_iff he r).mp
    intro a b ha heq
    exact ((h a ha).2 b (by simp only [observeInt, binaryInt, heq])).symm
  · exact fun h a ha => binary_collisionFree F he _ (ha.trans_lt h)

theorem decimal_collisionFree (F : DecimalFormat) (m : RoundingMode) {z : ℤ}
    (hz : z.natAbs < F.limit) : CollisionFree (decimalInt F m) z := by
  have small (a : ℤ) (ha : a.natAbs ≤ F.limit) : ExactInt (Decimal F) a :=
    floating_small (f := .decimal F) rfl (by cases F <;> decide) (by cases F <;> decide) ha
  refine interior_unique (fun a ha => (decimal_roundTrips F m a).mpr (small a ha)) ?_ hz
  intro b a hb ha
  have hc : (Floating.decimal F).Contains (F.limit : ℚ) := by
    rw [← Int.cast_natCast]
    exact (exactInt_iff_contains _).mp (small F.limit le_rfl)
  obtain ⟨n, hn, hv⟩ := Floating.decimal_contains.mp hc
  rw [abs_of_nonneg (by positivity)] at hv
  have hl : (F.limit : ℚ) ≤ |(b : ℚ)| := by rw [abs_int]; exact_mod_cast hb
  obtain ⟨d, u, bracket, spec⟩ := Decimal.ofRatWith_spec (F := F) m (b : ℚ)
  have hd := bracket.2.2.2.2.1 n hn.1 (hv.le.trans hl)
  have hu := hl.trans bracket.2.2.2.1
  simp only [observeInt, decimalInt, Option.map_some, Option.some.injEq, decimal_value] at ha
  dsimp only at spec
  split at spec
  · rw [spec] at ha
    simp only [Decimal.overflow] at ha
    generalize Rounding.overflowToInfinity m _ = ov at ha
    split at ha
    · exact (inf_ne _ _ ha).elim
    · have hm : (F.limit : ℚ) ≤ F.maxFinite.value := by
        have eqMax : (Floating.decimal F).maxFinite = F.maxFinite.value := by cases F <;> rfl
        simpa [eqMax] using hc.magnitude_le
      exact fin_bound hm ha
  · rw [spec.1] at ha
    apply fin_bound _ ha
    let x := |(b : ℚ)|
    let s := decide ((b : ℚ) < 0)
    let r := pick m s (d.coefficient % 2 = 0) x d.value u.value
    have choice : r = d.value ∨ r = u.value := pickBy_cases _ _ _ _ _ _ _
    change (F.limit : ℚ) ≤ r
    rcases choice with h | h <;> rw [h]
    · exact hv.ge.trans hd
    · exact hu

end Silmaril.Proofs.Numeric.Approx.Integer
