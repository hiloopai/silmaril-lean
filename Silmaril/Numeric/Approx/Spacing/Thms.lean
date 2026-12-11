module

public import Silmaril.Numeric.Approx.Spacing.Defs
public import Silmaril.Numeric.Approx.Formats.Thms
import Silmaril.Proofs.Numeric.Approx.Spacing.Grid
import Silmaril.Proofs.Numeric.Approx.Spacing.Radix
import Silmaril.Proofs.Numeric.Approx.Spacing.Carriers
import Silmaril.Proofs.Numeric.Approx.Spacing.Bounds
import Silmaril.Proofs.Numeric.Approx.Spacing.Extended
import Silmaril.Proofs.Numeric.Approx.Spacing.Posit

/-! Strict neighbors of distinct observations, local spacing and rounding budgets. -/

public section

namespace Silmaril.Numeric.Approx.Spacing

open Ieee754

theorem rational_no_neighbors (x y : ℚ) : ¬ Adjacent (fun _ => True) x y :=
  Proofs.Numeric.Approx.Spacing.dense x y

theorem indexed_correct {lo hi i : ℤ} {v : ℤ → ℚ} (size : lo < hi)
    (mono : StrictMonoOn v (Set.Icc lo hi)) (h : i ∈ Set.Icc lo hi) :
    (indexed lo hi v i).Correct (· ∈ v '' Set.Icc lo hi) :=
  Proofs.Numeric.Approx.Spacing.indexed_correct size mono h

namespace Radix

variable (g : Radix)

theorem contains_iff (x : ℚ) : g.Contains x ↔ g.toFloating.Contains x :=
  Proofs.Numeric.Approx.Spacing.contains_iff g x

@[simp] theorem sample_value (x : ℚ) : (g.sample x).value = x :=
  Proofs.Numeric.Approx.Spacing.sample_value g x

theorem sample_step (x : ℚ) : (g.sample x).step = g.power (g.exponent |x|) := by
  by_cases h : x < 0
  · simp [sample, magnitude, Sample.reflect, h, abs_of_neg h]
  · simp [sample, magnitude, h, abs_of_nonneg (le_of_not_gt h)]

theorem sample_correct {x : ℚ} (hx : g.Contains x) : (g.sample x).Correct g.Contains :=
  Proofs.Numeric.Approx.Spacing.sample_correct g hx

theorem nextUp?_adjacent {a b : Extended ℚ} (ha : g.ExtendedContains a)
    (hb : g.nextUp? (.num a) = some b) : Adjacent g.ExtendedContains a b :=
  Proofs.Numeric.Approx.Spacing.nextUp g ha hb

theorem nextDown?_adjacent {a b : Extended ℚ} (ha : g.ExtendedContains a)
    (hb : g.nextDown? (.num a) = some b) : Adjacent g.ExtendedContains b a :=
  Proofs.Numeric.Approx.Spacing.nextDown g ha hb

theorem first : Adjacent g.Contains 0 g.minSubnormal :=
  Proofs.Numeric.Approx.Spacing.first g

theorem normal : g.Contains g.minNormal ∧ g.minSubnormal < g.minNormal :=
  Proofs.Numeric.Approx.Spacing.normal g

theorem tiny_step {x : ℚ} (h : |x| ≤ g.minNormal) : (g.sample x).step = g.minSubnormal := by
  rw [sample_step, Proofs.Numeric.Approx.Spacing.tiny_step g (abs_nonneg x) h]
  rfl

theorem maximum : g.Contains g.maxFinite :=
  Proofs.Numeric.Approx.Spacing.maximum g

theorem at_power {k : ℤ} (hl : g.emin ≤ k) (hu : k ≤ g.emax) :
    let x := g.power k
    let t := g.power (k - g.digits)
    g.Contains x ∧ g.sample x =
      ⟨x, t, some (x - if k = g.emin then t else t / g.base), some (x + t)⟩ :=
  Proofs.Numeric.Approx.Spacing.at_power g hl hu

theorem epsilon_adjacent : Adjacent g.Contains 1 (1 + g.epsilon) := by
  obtain ⟨h, hu⟩ := Proofs.Numeric.Approx.Spacing.one g
  simpa only [hu, sample_value] using (sample_correct g h).2.2.2

theorem relative_step {x : ℚ} (hx : g.minNormal ≤ x) :
    g.power (g.exponent x) / 2 ≤ x * g.unitRoundoff :=
  Proofs.Numeric.Approx.Spacing.relative_step g hx

theorem binary_exponent (f : Std.BinFormat) {x : ℚ} (h : 0 < x) :
    (binary f).exponent x = f.grid.qexpQ x :=
  Proofs.Numeric.Approx.Spacing.binary_exponent f h

theorem decimal_exponent (F : DecimalFormat) (x : ℚ) :
    (decimal F).exponent x = Decimal.qexp F x :=
  Proofs.Numeric.Approx.Spacing.decimal_exponent F x

/-- Identifies the budget of the binary precision theorems for either tininess policy. -/
theorem binary_bound (f : Std.BinFormat) (x : ℚ) :
    Precision.errorBound f x = (binary f).errorBound x :=
  Proofs.Numeric.Approx.Spacing.binary_bound f x

end Radix

variable {α : Type*} [GeneralView α] [GeneralExactView α ℚ]

theorem read?_iff (a : α) (q : ℚ) : read? a = some q ↔ toValue a = Value.finite q :=
  Proofs.Numeric.Approx.Spacing.read_iff a q

theorem floating_lawful [Formats.HasFormat α] [Formats.LawfulFormat α]
    (g : Radix) (hf : Formats.format α = .floating g.toFloating) :
    @Lawful α (floatingGrid g) read? :=
  Proofs.Numeric.Approx.Spacing.floating_lawful g hf

instance {F : Std.Interchange} : LawfulGrid (Binary F) := ⟨floating_lawful (.binary F.fmt) rfl⟩
instance {F : DecimalFormat} : LawfulGrid (Decimal F) := ⟨floating_lawful (.decimal F) rfl⟩
instance : LawfulGrid F32 := ⟨floating_lawful (.binary .binary32) rfl⟩
instance : LawfulGrid F64 := ⟨floating_lawful (.binary .binary64) rfl⟩
instance : LawfulGrid Formats.Supported80 := ⟨floating_lawful (.binary .x87Extended) rfl⟩

instance {F : FixedPoint.Format} : LawfulGrid (FixedPoint.Number F) :=
  ⟨Proofs.Numeric.Approx.Spacing.fixed_lawful F⟩

instance {n : ℕ} : LawfulGrid (Unum.TypeIII.Posit n) :=
  ⟨Proofs.Numeric.Approx.Spacing.posit_lawful n⟩

theorem fixed_ulp {F : FixedPoint.Format} (x : FixedPoint.Number F) :
    ulpAt x = some F.step := Proofs.Numeric.Approx.Spacing.fixed_ulp x

theorem floating_epsilon (g : Radix) (a : α) (h : read? a = some 1) :
    @epsilon? α (floatingGrid g) a = some g.epsilon := by
  change ((read? a).map g.sample).bind _ = _
  simp [h, (Proofs.Numeric.Approx.Spacing.one g).2]

theorem subnormal_iff [Formats.HasFormat α] {f : Formats.Floating}
    (hf : Formats.format α = .floating f) {a : α} {q : ℚ} (hq : read? a = some q) :
    isSubnormal? a = some true ↔ 0 < |q| ∧ |q| < f.minNormal := by
  simp [isSubnormal?, hf, hq]

/-- Nearest-even signed conversion of a finite-range rational. -/
theorem binary_error (F : Std.Interchange) :
    Formats.ErrorContract (fun x => some (Binary.ofRatWith (F := F) .nearestTiesToEven x).value)
      (fun x => |x| ≤ F.fmt.maxFinite) id (fun x => (Radix.binary F.fmt).errorBound |x|) := by
  simpa only [Radix.binary_bound] using Formats.binary_error F

theorem decimal_error (F : DecimalFormat) :
    Formats.ErrorContract (fun x => some (Decimal.ofRatWith (F := F) .nearestTiesToEven x).value)
      (fun x => |x| ≤ F.maxFinite.value) id (fun x => (Radix.decimal F).errorBound |x|) := by
  intro x hx
  obtain ⟨y, hy, he⟩ := Proofs.Numeric.Approx.Spacing.decimal_error F x hx
  exact ⟨_, y, rfl, (read?_iff _ y).mp hy, he⟩

variable [FiniteGrid α] [LawfulGrid α]

theorem gapUp_spec {a : α} {d : ℚ} (h : gapUp a = some d) :
    ∃ x, read? a = some x ∧ Adjacent (Image (read? (α := α))) x (x + d) :=
  Proofs.Numeric.Approx.Spacing.gapUp_spec h

theorem gapDown_spec {a : α} {d : ℚ} (h : gapDown a = some d) :
    ∃ x, read? a = some x ∧ Adjacent (Image (read? (α := α))) (x - d) x :=
  Proofs.Numeric.Approx.Spacing.gapDown_spec h

theorem epsilon?_eq (a : α) :
    epsilon? a = if read? a = some 1 then gapUp a else none :=
  Proofs.Numeric.Approx.Spacing.epsilon_eq a

end Silmaril.Numeric.Approx.Spacing
