module

public import Silmaril.Numeric.Approx.Witness.Defs
public import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Proofs.Numeric.Approx.Witness.Propagation
import Silmaril.Proofs.Numeric.Approx.Witness.Observations

/-! # Logical recovery, comparison and propagation of absolute error -/

public section

namespace Silmaril.Numeric.Approx

variable {A B C S T U : Type*}

namespace Witness

theorem eq_iff (x y : Witness A S) :
    x = y ↔ x.approx = y.approx ∧ x.actual = y.actual := by
  cases x; cases y; simp

@[simp] theorem toValue_eq [GeneralView A] (w : Witness A S) : toValue w = toValue w.approx := rfl

@[simp] theorem symbolicValue_eq [GeneralView S] (w : Witness A S) :
    symbolicValue w = toValue w.actual := rfl

@[simp] theorem reveal_erase (w : Witness A S) : w.erase.reveal = w := by
  simp [erase, ErasedWitness.reveal]

@[simp] theorem erase_inj {x y : Witness A S} : x.erase = y.erase ↔ x = y :=
  ⟨fun h => by simpa using congrArg ErasedWitness.reveal h, congrArg erase⟩

end Witness

namespace ErasedWitness

@[simp] theorem toValue_eq [GeneralView A] (w : ErasedWitness A S) : toValue w = toValue w.approx :=
  rfl

@[simp] theorem symbolicValue_eq [GeneralView S] (w : ErasedWitness A S) :
    symbolicValue w = toValue w.actual.out := rfl

@[simp] theorem erase_reveal (w : ErasedWitness A S) : w.reveal.erase = w := by
  simp [reveal, Witness.erase]

@[simp] theorem reveal_map (f : A → B) (g : Erased (S → T)) (w : ErasedWitness A S) :
    (map f g w).reveal = Witness.map f g.out w.reveal := by
  simp [reveal, map, Witness.map]

@[simp] theorem reveal_lift₂ (f : A → B → C) (g : Erased (S → T → U))
    (x : ErasedWitness A S) (y : ErasedWitness B T) :
    (lift₂ f g x y).reveal = Witness.lift₂ f g.out x.reveal y.reveal := by
  simp [reveal, lift₂, Witness.lift₂]

@[simp] theorem reveal_add [Add A] [Add S] (x y : ErasedWitness A S) :
    (x + y).reveal = x.reveal + y.reveal := by
  change (lift₂ _ _ x y).reveal = Witness.lift₂ _ _ x.reveal y.reveal
  rw [reveal_lift₂, Erased.out_mk]

@[simp] theorem reveal_mul [Mul A] [Mul S] (x y : ErasedWitness A S) :
    (x * y).reveal = x.reveal * y.reveal := by
  change (lift₂ _ _ x y).reveal = Witness.lift₂ _ _ x.reveal y.reveal
  rw [reveal_lift₂, Erased.out_mk]

end ErasedWitness

namespace Witness

variable {a b c x y z r p ex ey ez da dm : ℝ}

/-- Local addition error plus the two input errors. -/
theorem add_bound (hx : |a - x| ≤ ex) (hy : |b - y| ≤ ey)
    (ha : |r - (a + b)| ≤ da) :
    |r - (x + y)| ≤ da + (ex + ey) :=
  Proofs.Numeric.Approx.Witness.add_bound hx hy ha

/-- The mixed magnitudes account for the interaction of the input errors. -/
theorem mul_bound (hy : |b - y| ≤ ey) (hz : |c - z| ≤ ez)
    (hm : |p - b * c| ≤ dm) :
    |p - y * z| ≤ dm + (ey * |z| + |b| * ez) :=
  Proofs.Numeric.Approx.Witness.mul_bound hy hz hm

/-- Two separate operations. The second local error is measured at the delivered product. -/
theorem add_mul_bound (hx : |a - x| ≤ ex) (hy : |b - y| ≤ ey) (hz : |c - z| ≤ ez)
    (hm : |p - b * c| ≤ dm) (ha : |r - (a + p)| ≤ da) :
    |r - (x + y * z)| ≤ da + (ex + (dm + (ey * |z| + |b| * ez))) :=
  add_bound hx (mul_bound hy hz hm) ha

theorem lt_of_margin (hx : |a - x| ≤ ex) (hy : |b - y| ≤ ey)
    (h : ex + ey < b - a) : a < b ∧ x < y :=
  Proofs.Numeric.Approx.Witness.lt_of_margin hx hy h

@[simp] theorem valueError_finite (a x : ℝ) :
    valueError (Value.finite a) (Value.finite x) = ENNReal.ofReal |a - x| := rfl

theorem valueError_eq_zero (u v : Value) :
    valueError u v = 0 ↔ Value.ordered (· = ·) u v :=
  Proofs.Numeric.Approx.Witness.valueError_eq_zero u v

section Comparison

variable [GeneralView A] [GeneralView B] [GeneralExactView A ℚ] [GeneralExactView B ℚ]

theorem compare?_spec (u : A) (v : B) :
    compare? u v = compareNum (toValue u) (toValue v) :=
  Proofs.Numeric.Approx.Witness.compare?_spec u v

theorem compare?_cases (u : A) (v : B) :
    (compare? u v = some .lt ↔ OrderedLT u v) ∧
    (compare? u v = some .eq ↔ OrderedEq u v) ∧
    (compare? u v = some .gt ↔ OrderedLT v u) ∧
    (compare? u v = none ↔ IsNaN u ∨ IsNaN v) := by
  rw [compare?_spec]
  exact Proofs.Numeric.Approx.Witness.compare_cases _ _

theorem compare?_approx (u : Witness A S) (v : Witness B T) :
    compare? u v = compare? u.approx v.approx := rfl

theorem compare?_erased (u : ErasedWitness A S) (v : ErasedWitness B T) :
    compare? u v = compare? u.approx v.approx := rfl

theorem comparisonCorrect_iff [SymbolicView A] [SymbolicView B] (u : A) (v : B) :
    ComparisonCorrect u v ↔ compare? u v = compareNum (symbolicValue u) (symbolicValue v) := by
  rw [compare?_spec]; rfl

end Comparison

variable [GeneralView A] [GeneralView B] [GeneralView C]

@[simp] theorem error_erase [GeneralView S] (w : Witness A S) : error w.erase = error w := by
  simp [error, erase]

@[simp] theorem comparisonCorrect_erase [GeneralView S] [GeneralView T]
    (u : Witness A S) (v : Witness B T) :
    ComparisonCorrect u.erase v.erase ↔ ComparisonCorrect u v := by
  simp [ComparisonCorrect, erase]

theorem error_reveal [GeneralView S] (w : ErasedWitness A S) : error w = error w.reveal := rfl

theorem finite_reveal [GeneralView S] (w : ErasedWitness A S) :
    Finite w a x ex ↔ Finite w.reveal a x ex :=
  ⟨fun h => ⟨h.approx_eq, h.actual_eq, h.bound⟩, fun h => ⟨h.approx_eq, h.actual_eq, h.bound⟩⟩

section Finite

variable [SymbolicView A] [SymbolicView B] [SymbolicView C] {u : A} {v : B} {t : C}

theorem Finite.error_le (h : Finite u a x ex) : error u ≤ ENNReal.ofReal ex := by
  rw [error, h.approx_eq, h.actual_eq, valueError_finite]
  exact ENNReal.ofReal_le_ofReal h.bound

theorem Finite.of_error_le (hu : toValue u = Value.finite a) (hs : symbolicValue u = Value.finite x)
    (he : 0 ≤ ex) (h : error u ≤ ENNReal.ofReal ex) : Finite u a x ex := by
  rw [error, hu, hs, valueError_finite, ENNReal.ofReal_le_ofReal_iff he] at h
  exact ⟨hu, hs, h⟩

/-- The approximate gap must strictly exceed the sum of the error budgets. -/
theorem comparisonCorrect_of_margin (hx : Finite u a x ex) (hy : Finite v b y ey)
    (h : ex + ey < |a - b|) : ComparisonCorrect u v :=
  Proofs.Numeric.Approx.Witness.comparisonCorrect_of_margin hx hy h

/-- These two rules allow heterogeneous carriers and explicit symbolic casts. -/
theorem Finite.add (hx : Finite u a x ex) (hy : Finite v b y ey)
    (hr : toValue t = Value.finite r) (hs : symbolicValue t = Value.finite (x + y))
    (ha : |r - (a + b)| ≤ da) : Finite t r (x + y) (da + (ex + ey)) :=
  ⟨hr, hs, add_bound hx.bound hy.bound ha⟩

theorem Finite.mul (hy : Finite u b y ey) (hz : Finite v c z ez)
    (hp : toValue t = Value.finite p) (hs : symbolicValue t = Value.finite (y * z))
    (hm : |p - b * c| ≤ dm) : Finite t p (y * z) (dm + (ey * |z| + |b| * ez)) :=
  ⟨hp, hs, mul_bound hy.bound hz.bound hm⟩

end Finite

/-- Real-valued symbolic arithmetic discharges the symbolic premise of each rule. -/
theorem lift_add (f : A → B → C) {u : Witness A ℝ} {v : Witness B ℝ}
    (hx : Finite u a u.actual ex) (hy : Finite v b v.actual ey)
    (hr : toValue (f u.approx v.approx) = Value.finite r) (ha : |r - (a + b)| ≤ da) :
    Finite (lift₂ f (· + ·) u v) r (u.actual + v.actual) (da + (ex + ey)) :=
  hx.add hy hr rfl ha

theorem lift_mul (f : A → B → C) {u : Witness A ℝ} {v : Witness B ℝ}
    (hy : Finite u b u.actual ey) (hz : Finite v c v.actual ez)
    (hp : toValue (f u.approx v.approx) = Value.finite p) (hm : |p - b * c| ≤ dm) :
    Finite (lift₂ f (· * ·) u v) p (u.actual * v.actual) (dm + (ey * |v.actual| + |b| * ez)) :=
  hy.mul hz hp rfl hm

theorem lift_add_mul (f g : A → A → A) {u v w : Witness A ℝ}
    (hx : Finite u a u.actual ex) (hy : Finite v b v.actual ey) (hz : Finite w c w.actual ez)
    (hp : toValue (g v.approx w.approx) = Value.finite p) (hm : |p - b * c| ≤ dm)
    (hr : toValue (f u.approx (g v.approx w.approx)) = Value.finite r) (ha : |r - (a + p)| ≤ da) :
    error (lift₂ f (· + ·) u (lift₂ g (· * ·) v w)) ≤
      ENNReal.ofReal (da + (ex + (dm + (ey * |w.actual| + |b| * ez)))) :=
  (lift_add f hx (lift_mul g hy hz hp hm) hr ha).error_le

theorem erased_add_mul [Add A] [Mul A] {u v w : ErasedWitness A ℝ}
    (hx : Finite u a u.actual.out ex) (hy : Finite v b v.actual.out ey)
    (hz : Finite w c w.actual.out ez)
    (hp : toValue (v.approx * w.approx) = Value.finite p) (hm : |p - b * c| ≤ dm)
    (hr : toValue (u.approx + v.approx * w.approx) = Value.finite r) (ha : |r - (a + p)| ≤ da) :
    error (u + v * w) ≤ ENNReal.ofReal (da + (ex + (dm + (ey * |w.actual.out| + |b| * ez)))) := by
  rw [error_reveal, ErasedWitness.reveal_add, ErasedWitness.reveal_mul]
  exact lift_add_mul (· + ·) (· * ·) ((finite_reveal u).mp hx) ((finite_reveal v).mp hy)
    ((finite_reveal w).mp hz) hp hm hr ha

end Witness
end Silmaril.Numeric.Approx
