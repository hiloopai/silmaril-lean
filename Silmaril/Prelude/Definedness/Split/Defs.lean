module

public import Silmaril.Prelude.Definedness.Defs
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Logic.Equiv.Basic

/-! # The defined/undefined split

The canonical sets `definedSet α` and `undefinedSet α`, the subtypes `DefinedValues α` and
`UndefinedValues α` (distinct names from the many topic-local `Defined` predicates), and the
split `α ≃ DefinedValues α ⊕ UndefinedValues α`:

* `definedSplit α` is computed by a supplied `DecidablePred IsDefined`; every such instance is
  coherent with `IsDefined` by its type, and `Thms` shows they all give the same split;
* `definedSplitClassical α` decides definedness classically.

With a chosen marker that is the only undefined value, `equivOptionOfUnique` and
`equivSumUnitOfUnique` give `α` the shape `Option (DefinedValues α)` /
`DefinedValues α ⊕ Unit`.
-/

@[expose] public section

namespace Silmaril

universe u

variable (α : Type u) [HasDefinedness α]

/-- The defined values, as a set. -/
def definedSet : Set α := {a | IsDefined a}

/-- The undefined values, as a set. -/
def undefinedSet : Set α := {a | IsUndefined a}

/-- The subtype of defined values. -/
abbrev DefinedValues : Type u := {a : α // IsDefined a}

/-- The subtype of undefined values. -/
abbrev UndefinedValues : Type u := {a : α // IsUndefined a}

/-- Split `α` into its defined and undefined values, by the supplied decision procedure. -/
def definedSplit [DecidablePred (IsDefined : α → Prop)] :
    α ≃ DefinedValues α ⊕ UndefinedValues α :=
  (Equiv.sumCompl (IsDefined : α → Prop)).symm

/-- Split `α` into its defined and undefined values, deciding definedness classically. -/
noncomputable def definedSplitClassical : α ≃ DefinedValues α ⊕ UndefinedValues α := by
  classical exact definedSplit α

variable {α}

/-- With no undefined value, the defined values are everything. -/
def equivOfAllDefined (h : AllDefined α) : DefinedValues α ≃ α := Equiv.subtypeUnivEquiv h

instance [HasUndef α] : Inhabited (UndefinedValues α) := ⟨⟨undef, undef_not_defined⟩⟩

/-- With a unique undefined value, the marker: `α ≃ Option (DefinedValues α)`. -/
def equivOptionOfUnique [HasUndef α] [DecidablePred (IsDefined : α → Prop)]
    (hU : UniqueUndefined α) : α ≃ Option (DefinedValues α) where
  toFun a := if h : IsDefined a then some ⟨a, h⟩ else none
  invFun
    | none => undef
    | some a => a.1
  left_inv a := by
    by_cases h : IsDefined a
    · simp [h]
    · simpa [h] using hU _ _ undef_not_defined h
  right_inv
    | none => by simp [show ¬ IsDefined (undef : α) from undef_not_defined]
    | some a => by simp [a.2]

/-- With a unique undefined value: `α ≃ DefinedValues α ⊕ Unit`. -/
def equivSumUnitOfUnique [HasUndef α] [DecidablePred (IsDefined : α → Prop)]
    (hU : UniqueUndefined α) : α ≃ DefinedValues α ⊕ Unit :=
  (equivOptionOfUnique hU).trans (Equiv.optionEquivSumPUnit.{0} _)

end Silmaril
