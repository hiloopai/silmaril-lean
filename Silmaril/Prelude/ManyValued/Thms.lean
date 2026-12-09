module

public import Silmaril.Prelude.ManyValued.Defs

/-! # Laws of the shared strong Kleene truth core -/

@[expose] public section

namespace Silmaril.Logic.ManyValued

namespace K3

@[simp] theorem bot_eq : (⊥ : K3) = ff := rfl
@[simp] theorem top_eq : (⊤ : K3) = tt := rfl

theorem le_iff_truthRank_le (a b : K3) : a ≤ b ↔ a.truthRank ≤ b.truthRank := Iff.rfl

@[simp] theorem neg_neg (a : K3) : a.neg.neg = a := by cases a <;> rfl

theorem neg_le_neg_iff (a b : K3) : a.neg ≤ b.neg ↔ b ≤ a := by
  cases a <;> cases b <;> decide

@[simp] theorem neg_inf (a b : K3) : (a ⊓ b).neg = a.neg ⊔ b.neg := by
  cases a <;> cases b <;> rfl

@[simp] theorem neg_sup (a b : K3) : (a ⊔ b).neg = a.neg ⊓ b.neg := by
  cases a <;> cases b <;> rfl

@[simp] theorem ofBool_not (a : Bool) : ofBool (!a) = (ofBool a).neg := by cases a <;> rfl

@[simp] theorem ofBool_and (a b : Bool) : ofBool (a && b) = ofBool a ⊓ ofBool b := by
  cases a <;> cases b <;> rfl

@[simp] theorem ofBool_or (a b : Bool) : ofBool (a || b) = ofBool a ⊔ ofBool b := by
  cases a <;> cases b <;> rfl

@[simp] theorem ofBool_le_ofBool (a b : Bool) : ofBool a ≤ ofBool b ↔ a ≤ b := by
  cases a <;> cases b <;> decide

@[simp] theorem isDesignated_ofBool (a : Bool) : (ofBool a).isDesignated = a := by
  cases a <;> rfl

theorem isDesignated_iff (a : K3) : a.isDesignated = true ↔ a = tt := by
  cases a <;> decide

@[simp] theorem toOptionBool_ofOptionBool (a : Option Bool) : (ofOptionBool a).toOptionBool = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

@[simp] theorem ofOptionBool_toOptionBool (a : K3) : ofOptionBool a.toOptionBool = a := by
  cases a <;> rfl

@[simp] theorem toOptionBool_neg (a : K3) : a.neg.toOptionBool = a.toOptionBool.map Bool.not := by
  cases a <;> rfl

namespace Information

@[simp] theorem bot_eq : (⊥ : Information) = ⟨K3.unknown⟩ := rfl

theorem le_iff (a b : Information) : a ≤ b ↔ a.val = .unknown ∨ a.val = b.val := Iff.rfl

/-- In partial Boolean form, refinement preserves each known result. -/
theorem le_iff_toOptionBool (a b : Information) :
    a ≤ b ↔ ∀ x, a.val.toOptionBool = some x → b.val.toOptionBool = some x := by
  rcases a with ⟨⟨⟩⟩ <;> rcases b with ⟨⟨⟩⟩ <;> simp [le_iff, toOptionBool]

/-- The two known values have no common information upper bound. -/
theorem known_no_common_upper_bound (c : Information) : ¬ (⟨K3.ff⟩ ≤ c ∧ ⟨K3.tt⟩ ≤ c) := by
  obtain ⟨c⟩ := c
  cases c <;> decide

@[simp] theorem neg_le_neg_iff (a b : Information) : a.neg ≤ b.neg ↔ a ≤ b := by
  rcases a with ⟨⟨⟩⟩ <;> rcases b with ⟨⟨⟩⟩ <;> decide

@[simp] theorem neg_inf (a b : Information) : (a ⊓ b).neg = a.neg ⊓ b.neg := by
  rcases a with ⟨⟨⟩⟩ <;> rcases b with ⟨⟨⟩⟩ <;> rfl

end Information
end K3

end Silmaril.Logic.ManyValued
