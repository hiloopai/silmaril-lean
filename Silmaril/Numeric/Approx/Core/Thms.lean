module

public import Silmaril.Numeric.Approx.Core.Defs
import Silmaril.Proofs.Numeric.Approx.Core.Values

/-! Laws of the automatic lifts, ordered comparisons and singleton extraction. -/

public section

namespace Silmaril.Numeric.Approx

variable {α β : Type*}

@[simp] theorem toValue_value (v : Value) : toValue v = v := by cases v <;> rfl

@[simp] theorem toExtended_ereal (e : EReal) : toExtended e = e := rfl
@[simp] theorem toReal_real (r : ℝ) : toReal r = r := rfl
@[simp] theorem toReal_rat (q : ℚ) : toReal q = (q : ℝ) := rfl
@[simp] theorem toReal_decimal (d : Exact.Decimal) : toReal d = d.toReal := rfl
@[simp] theorem toReal_dyadic (d : Dyadic) : toReal d = d.toReal := rfl

theorem toExtended_of_real [RealView α] (x : α) : toExtended x = (toReal x : EReal) := rfl

theorem toValue_of_extended [ExtendedView α] (x : α) : toValue x = .num (toExtended x) := rfl

theorem toValue_of_real [RealView α] (x : α) : toValue x = Value.finite (toReal x) := rfl

@[simp] theorem toExtended_finite [RealView α] (x : α) :
    toExtended (Extended.finite x) = (toReal x : EReal) := rfl

@[simp] theorem toExtended_bot [RealView α] : toExtended (⊥ : Extended α) = ⊥ := rfl
@[simp] theorem toExtended_top [RealView α] : toExtended (⊤ : Extended α) = ⊤ := rfl

@[simp] theorem toValue_num [ExtendedView α] (x : α) :
    toValue (WithNaN.num x) = .num (toExtended x) := rfl

@[simp] theorem toValue_nan [ExtendedView α] : toValue (.nan : WithNaN α) = .nan := rfl

@[simp] theorem Value.finite_inj {x y : ℝ} : Value.finite x = Value.finite y ↔ x = y := by
  simp [Value.finite]

@[simp] theorem not_isNaN [ExtendedView α] (x : α) : ¬ IsNaN x := by
  simp [IsNaN, toValue_of_extended]

@[simp] theorem isFinite [RealView α] (x : α) : IsFinite x := ⟨toReal x, rfl⟩

theorem isFinite_iff [GeneralView α] (x : α) :
    IsFinite x ↔ ¬ IsNaN x ∧ toValue x ≠ Value.negInf ∧ toValue x ≠ Value.posInf :=
  Proofs.Numeric.Approx.Core.finite_iff (toValue x)

theorem Value.ordered_iff (R : EReal → EReal → Prop) (v w : Value) :
    Value.ordered R v w ↔ ∃ a b, v = .num a ∧ w = .num b ∧ R a b :=
  Proofs.Numeric.Approx.Core.ordered_iff R v w

@[simp] theorem Value.ordered_nan_left (R : EReal → EReal → Prop) (v : Value) :
    ¬ Value.ordered R .nan v := by cases v <;> simp [Value.ordered]

@[simp] theorem Value.ordered_nan_right (R : EReal → EReal → Prop) (v : Value) :
    ¬ Value.ordered R v .nan := by cases v <;> simp [Value.ordered]

theorem orderedEq_iff [GeneralView α] [GeneralView β] (x : α) (y : β) :
    OrderedEq x y ↔ toValue x = toValue y ∧ ¬ IsNaN x := by
  unfold OrderedEq IsNaN
  cases toValue x <;> cases toValue y <;> simp [Value.ordered]

theorem orderedLE_iff_lt_or_eq [GeneralView α] [GeneralView β] (x : α) (y : β) :
    OrderedLE x y ↔ OrderedLT x y ∨ OrderedEq x y := by
  unfold OrderedLE OrderedLT OrderedEq
  cases toValue x <;> cases toValue y <;> simp [Value.ordered, le_iff_lt_or_eq]

theorem orderedEq_real [RealView α] [RealView β] (x : α) (y : β) :
    OrderedEq x y ↔ toReal x = toReal y := EReal.coe_eq_coe_iff

theorem orderedLT_real [RealView α] [RealView β] (x : α) (y : β) :
    OrderedLT x y ↔ toReal x < toReal y := EReal.coe_lt_coe_iff

theorem orderedLE_real [RealView α] [RealView β] (x : α) (y : β) :
    OrderedLE x y ↔ toReal x ≤ toReal y := EReal.coe_le_coe_iff

theorem representable_toValue [GeneralView α] (x : α) : Representable α (toValue x) :=
  ⟨x, rfl⟩

theorem representable_finite_iff [RealView α] (r : ℝ) :
    Representable α (Value.finite r) ↔ ∃ x : α, toReal x = r := by
  simp [Representable, toValue_of_real]

@[simp] theorem enclose_of_general [GeneralView α] (x : α) : enclose x = {toValue x} := rfl

@[simp] theorem isPoint [GeneralView α] (x : α) : IsPoint x := ⟨toValue x, rfl⟩

theorem enclose_eq_singleton [Enclosure α] (x : α) (h : IsPoint x) :
    enclose x = {point x h} := Classical.choose_spec h

theorem mem_enclose_iff [Enclosure α] (x : α) (h : IsPoint x) (v : Value) :
    v ∈ enclose x ↔ v = point x h := by rw [enclose_eq_singleton x h, Set.mem_singleton_iff]

@[simp] theorem point_eq_toValue [GeneralView α] (x : α) (h : IsPoint x) :
    point x h = toValue x :=
  ((mem_enclose_iff x h (toValue x)).mp rfl).symm

end Silmaril.Numeric.Approx
