module

public import Silmaril.Prelude.UndefSet.Collapse
public import Mathlib.Order.WithBot

/-! # The collapse as `Undef`: local examples

* `Bool ⊕ ℕ` with the `inr` values defined: both undefined values `inl false` and `inl true`
  collapse to `.undef`, whichever one is supplied, and the equivalence computes by `rfl`.
* `WithBot ℕ` with `⊥` the only undefined value: `WithBot ℕ ≃ Undef (DefinedValues _)` sends
  `⊥` to `.undef`, and agrees with the collapse.
-/

@[expose] public section

namespace Silmaril.UndefCollapseExamples

open Silmaril

section TwoUndefined

local instance : HasDefinedness (Bool ⊕ ℕ) := ⟨fun x => x.isRight = true⟩
local instance : DecidablePred (IsDefined : Bool ⊕ ℕ → Prop) := fun x =>
  inferInstanceAs (Decidable (x.isRight = true))

theorem inlFalse_undefined : IsUndefined (.inl false : Bool ⊕ ℕ) := by
  simp [IsUndefined, IsDefined]

theorem inlTrue_undefined : IsUndefined (.inl true : Bool ⊕ ℕ) := by
  simp [IsUndefined, IsDefined]

/-- One supplied undefined value. -/
def undefFalse : UndefinedValues (Bool ⊕ ℕ) := ⟨.inl false, inlFalse_undefined⟩

/-- Another. -/
def undefTrue : UndefinedValues (Bool ⊕ ℕ) := ⟨.inl true, inlTrue_undefined⟩

example : Collapse.equivUndef undefFalse (Collapse.mk (Sum.inr 3 : Bool ⊕ ℕ)) =
    .defined ⟨Sum.inr 3, rfl⟩ := rfl

/-- The undefined value not supplied also goes to `.undef`. -/
example : Collapse.equivUndef undefFalse (Collapse.mk (Sum.inl true : Bool ⊕ ℕ)) = .undef := rfl

example : Collapse.equivUndef undefFalse (Collapse.mk (Sum.inl true : Bool ⊕ ℕ)) = .undef :=
  Collapse.equivUndef_mk_of_isUndefined _ inlTrue_undefined

example : Collapse.equivUndef undefFalse = Collapse.equivUndef undefTrue :=
  Collapse.equivUndef_eq _ _

example : (Collapse.equivUndef undefFalse).symm .undef = Collapse.mk (Sum.inl true) :=
  Collapse.equivUndef_symm_undef_eq_mk _ inlTrue_undefined

end TwoUndefined

section UniqueMarker

local instance : HasDefinedness (WithBot ℕ) := ⟨fun x => x ≠ ⊥⟩
local instance : HasUndef (WithBot ℕ) := ⟨⊥, fun h => h rfl⟩
local instance : DecidablePred (IsDefined : WithBot ℕ → Prop) := fun x =>
  inferInstanceAs (Decidable (x ≠ ⊥))

theorem withBot_unique : UniqueUndefined (WithBot ℕ) :=
  fun a b (ha : ¬ a ≠ ⊥) (hb : ¬ b ≠ ⊥) => by simp_all

example : equivUndefOfUnique withBot_unique (⊥ : WithBot ℕ) = .undef :=
  equivUndefOfUnique_of_isUndefined _ undef_not_defined

example : equivUndefOfUnique withBot_unique ((2 : ℕ) : WithBot ℕ) =
    .defined ⟨(2 : ℕ), WithBot.coe_ne_bot⟩ :=
  equivUndefOfUnique_of_isDefined _ WithBot.coe_ne_bot

example : (equivUndefOfUnique withBot_unique).symm .undef = ⊥ := rfl

example (a : WithBot ℕ) :
    Collapse.equivUndefOfHasUndef (Collapse.mk a) = equivUndefOfUnique withBot_unique a :=
  Collapse.equivUndef_mk withBot_unique _ a

end UniqueMarker

end Silmaril.UndefCollapseExamples
