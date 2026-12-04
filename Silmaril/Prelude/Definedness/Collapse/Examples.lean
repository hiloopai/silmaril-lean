module

public import Silmaril.Prelude.Definedness.Collapse.Thms
public import Mathlib.Order.WithBot

/-! # Split and collapse: local examples

* `Bool ⊕ ℕ` with the `inr` values defined has two undefined values: the split separates them,
  the collapse identifies them, `mk` is not injective, and a setoid by "defined or not" relates
  the undefined values without separating the defined ones, so `toQuotient` is not injective.
* `WithBot ℕ` with `⊥` the only undefined value has the shape `Option (DefinedValues _)` itself.
* With nothing undefined (`ℕ`), the collapse is the defined values.
-/

@[expose] public section

namespace Silmaril.CollapseExamples

open Silmaril

section TwoUndefined

local instance : HasDefinedness (Bool ⊕ ℕ) := ⟨fun x => x.isRight = true⟩
local instance : DecidablePred (IsDefined : Bool ⊕ ℕ → Prop) := fun x =>
  inferInstanceAs (Decidable (x.isRight = true))

theorem inlFalse_undefined : IsUndefined (.inl false : Bool ⊕ ℕ) :=
  by simp [IsUndefined, IsDefined]

theorem inlTrue_undefined : IsUndefined (.inl true : Bool ⊕ ℕ) :=
  by simp [IsUndefined, IsDefined]

example : definedSplit (Bool ⊕ ℕ) (.inr 3) = .inl ⟨.inr 3, rfl⟩ :=
  definedSplit_of_isDefined rfl

example : definedSplit (Bool ⊕ ℕ) (.inl true) = .inr ⟨.inl true, inlTrue_undefined⟩ :=
  definedSplit_of_isUndefined _

example : Collapse.mk (.inl false : Bool ⊕ ℕ) = Collapse.mk (.inl true) :=
  Collapse.mk_eq_mk_of_isUndefined inlFalse_undefined inlTrue_undefined

example : ¬ Function.Injective (Collapse.mk : Bool ⊕ ℕ → Collapse (Bool ⊕ ℕ)) := fun h =>
  absurd ((subsingleton_undefinedValues_iff.1 (Collapse.mk_injective_iff.1 h)) _ _
    inlFalse_undefined inlTrue_undefined) (by simp)

example : ¬ Function.Bijective (Subtype.val : DefinedValues (Bool ⊕ ℕ) → Bool ⊕ ℕ) :=
  fun h =>
  inlTrue_undefined (bijective_val_definedValues_iff.1 h _)

/-- A supplied undefined value. -/
def undefFalse : UndefinedValues (Bool ⊕ ℕ) := ⟨.inl false, inlFalse_undefined⟩

/-- The equivalence with `Option` computes on representatives. -/
example : Collapse.equivOption undefFalse (Collapse.mk (Sum.inr 3 : Bool ⊕ ℕ)) =
    some ⟨Sum.inr 3, rfl⟩ := rfl

example : Collapse.equivOption undefFalse (Collapse.mk (Sum.inl true : Bool ⊕ ℕ)) =
    none := rfl

/-- Relates values with the same definedness. -/
def sameStratum : Setoid (Bool ⊕ ℕ) :=
  ⟨fun x y => x.isRight = y.isRight, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

theorem sameStratum_undefinedRelated : UndefinedRelated sameStratum.r := by
  rintro (_ | _) (_ | _) hx hy <;> first | rfl | simp_all [IsUndefined, IsDefined]

/-- `sameStratum` relates all undefined values and crosses no strata, but identifies defined
values: its quotient is a proper quotient of the collapse. -/
example : ¬ Function.Injective (Collapse.toQuotient sameStratum sameStratum_undefinedRelated) :=
  fun h => absurd ((Collapse.toQuotient_injective_iff _ _).1 h).1 fun hS =>
    absurd (hS (.inr 0) (.inr 1) rfl rfl rfl) (by simp)

end TwoUndefined

section UniqueMarker

local instance : HasDefinedness (WithBot ℕ) := ⟨fun x => x ≠ ⊥⟩
local instance : HasUndef (WithBot ℕ) := ⟨⊥, fun h => h rfl⟩
local instance : DecidablePred (IsDefined : WithBot ℕ → Prop) := fun x =>
  inferInstanceAs (Decidable (x ≠ ⊥))

theorem withBot_unique : UniqueUndefined (WithBot ℕ) :=
  fun a b (ha : ¬ a ≠ ⊥) (hb : ¬ b ≠ ⊥) => by
  simp_all

example : equivOptionOfUnique withBot_unique (⊥ : WithBot ℕ) = none :=
  equivOptionOfUnique_undef withBot_unique

example : (equivOptionOfUnique withBot_unique).symm (some ⟨(2 : ℕ), WithBot.coe_ne_bot⟩) =
    ((2 : ℕ) : WithBot ℕ) := rfl

/-- With a unique undefined value, `mk` is injective. -/
example : Function.Injective (Collapse.mk : WithBot ℕ → Collapse (WithBot ℕ)) :=
  Collapse.mk_injective_iff.2 (subsingleton_undefinedValues_iff.2 withBot_unique)

end UniqueMarker

section NoneUndefined

local instance : HasDefinedness ℕ := ⟨fun _ => True⟩

example : Collapse ℕ ≃ DefinedValues ℕ := Collapse.equivOfAllDefined fun _ => trivial

example : Collapse.equivOfAllDefined (fun _ => trivial) (Collapse.mk 4) = ⟨4, trivial⟩ := rfl

end NoneUndefined

/-- The collapse setoid agrees with itself under the characterization. -/
example {α : Type} [HasDefinedness α] :
    UndefinedRelated (collapseSetoid α).r ∧ SeparatesDefined (collapseSetoid α).r ∧
      NoCrossStratum (collapseSetoid α).r :=
  (setoid_eq_collapseSetoid_iff _).1 rfl

end Silmaril.CollapseExamples
