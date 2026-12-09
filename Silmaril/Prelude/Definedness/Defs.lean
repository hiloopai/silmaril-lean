module

public import Mathlib.Order.Max

/-! # Definedness, a distinguished undefined value, and relative order

A generic vocabulary for types whose values are split into a *defined* and an *undefined*
stratum. Nothing here fixes what "undefined" means, how many undefined values there are, or how
they are ordered: those are separate, named hypotheses.

* `HasDefinedness α` is the single structure: a predicate `IsDefined`. `IsUndefined` is its
  negation, and `AllDefined` / `NoneDefined` name the two degenerate splits.
* `HasUndef α` chooses one undefined value. It takes the definedness as a parameter rather than
  extending it, so a type has one definedness predicate however many markers are considered,
  and it does not assert that the marker is the only undefined value.
* `UndefinedRelated r` says that any two undefined values are `r`-related. Instantiated with
  equality it is `UniqueUndefined`; with `≤` it is `UndefinedEquivalent` (mutual `≤`, without
  antisymmetry); with a supplied setoid it says the undefined values form one class.
  `DefinednessRespects r` says definedness is invariant along `r`.
* `PreservesDefinedBy P Q f`, `PreservesUndefinedBy P Q f` and `PreservesDefinednessBy P Q f`
  (both) are the conditions on a map `f : α → β` with definedness given by explicit predicates.
  `PreservesDefined f`, `PreservesUndefined f` and `PreservesDefinedness f` are the same
  conditions read from the `HasDefinedness` instances (abbreviations, so lemmas transfer).
* `BelowDefined`, `AboveDefined` and `IncomparableDefined` place a value relative to the
  *defined* stratum only. They are kept apart from the global notions Mathlib's `IsBot`, `IsTop`
  and `IsIsolated` below, which quantify over all values. `Thms` relates the two under
  uniqueness or preorder equivalence.

Order predicates need only `LE`; preorder facts are stated in `Thms`. No instances are declared
here: concrete carriers attach their own definedness.
-/

@[expose] public section

namespace Silmaril

universe u v

/-- A definedness predicate on `α`: the one piece of structure every other notion here uses. -/
class HasDefinedness (α : Type u) where
  /-- The value is in the defined stratum. -/
  IsDefined : α → Prop

export HasDefinedness (IsDefined)

variable {α : Type u}

/-- The value is in the undefined stratum: the negation of `IsDefined`. -/
def IsUndefined [HasDefinedness α] (a : α) : Prop := ¬ IsDefined a

/-- Every value is defined: the undefined stratum is empty. -/
def AllDefined (α : Type u) [HasDefinedness α] : Prop := ∀ a : α, IsDefined a

/-- No value is defined: the defined stratum is empty. -/
def NoneDefined (α : Type u) [HasDefinedness α] : Prop := ∀ a : α, IsUndefined a

/-- A chosen undefined value. Only the marker's undefinedness is required; other undefined values
may exist (see `UniqueUndefined`). -/
class HasUndef (α : Type u) [HasDefinedness α] where
  /-- The chosen undefined value. -/
  undef : α
  /-- The chosen value is not defined. -/
  undef_not_defined : IsUndefined undef

export HasUndef (undef undef_not_defined)

/-- Any two undefined values are related by `r`. -/
def UndefinedRelated [HasDefinedness α] (r : α → α → Prop) : Prop :=
  ∀ a b : α, IsUndefined a → IsUndefined b → r a b

/-- There is at most one undefined value (equality-based uniqueness). -/
abbrev UniqueUndefined (α : Type u) [HasDefinedness α] : Prop :=
  UndefinedRelated (α := α) Eq

/-- Undefined values are mutually `≤`. In a preorder this is equivalence (`AntisymmRel`), which
need not be equality. -/
abbrev UndefinedEquivalent (α : Type u) [HasDefinedness α] [LE α] : Prop :=
  UndefinedRelated (α := α) (· ≤ ·)

/-- Definedness is invariant along `r`. For a setoid `s`, `DefinednessRespects s.r` means
`IsDefined` descends to the quotient; `UndefinedRelated s.r` means the undefined values form a
single class. -/
def DefinednessRespects [HasDefinedness α] (r : α → α → Prop) : Prop :=
  ∀ a b : α, r a b → (IsDefined a ↔ IsDefined b)

section MapsBy

variable {β : Type v}

/-- With definedness given by explicit predicates, `f` sends `P`-values to `Q`-values. -/
def PreservesDefinedBy (P : α → Prop) (Q : β → Prop) (f : α → β) : Prop :=
  ∀ a : α, P a → Q (f a)

/-- With definedness given by explicit predicates, `f` sends non-`P` values to non-`Q` values. -/
def PreservesUndefinedBy (P : α → Prop) (Q : β → Prop) (f : α → β) : Prop :=
  ∀ a : α, ¬ P a → ¬ Q (f a)

/-- `PreservesDefinedBy P Q f ∧ PreservesUndefinedBy P Q f`. -/
def PreservesDefinednessBy (P : α → Prop) (Q : β → Prop) (f : α → β) : Prop :=
  PreservesDefinedBy P Q f ∧ PreservesUndefinedBy P Q f

end MapsBy

section Maps

variable {β : Type v} [HasDefinedness α] [HasDefinedness β]

/-- `f` sends defined values to defined values. -/
abbrev PreservesDefined (f : α → β) : Prop :=
  PreservesDefinedBy (IsDefined : α → Prop) (IsDefined : β → Prop) f

/-- `f` sends undefined values to undefined values. -/
abbrev PreservesUndefined (f : α → β) : Prop :=
  PreservesUndefinedBy (IsDefined : α → Prop) (IsDefined : β → Prop) f

/-- `f` preserves both strata: `PreservesDefined f ∧ PreservesUndefined f`. -/
abbrev PreservesDefinedness (f : α → β) : Prop :=
  PreservesDefinednessBy (IsDefined : α → Prop) (IsDefined : β → Prop) f

end Maps

section Relative

variable [HasDefinedness α] [LE α]

/-- `u` is below every defined value. Nothing is said about other undefined values. -/
def BelowDefined (u : α) : Prop := ∀ a : α, IsDefined a → u ≤ a

/-- `u` is above every defined value. Nothing is said about other undefined values. -/
def AboveDefined (u : α) : Prop := ∀ a : α, IsDefined a → a ≤ u

/-- `u` is comparable with no defined value. Nothing is said about other undefined values. -/
def IncomparableDefined (u : α) : Prop := ∀ a : α, IsDefined a → ¬ u ≤ a ∧ ¬ a ≤ u

end Relative

/-- `u` is comparable with no value other than itself: the global counterpart of
`IncomparableDefined`, as `IsBot` and `IsTop` are of `BelowDefined` and `AboveDefined`. -/
def IsIsolated [LE α] (u : α) : Prop := ∀ a : α, a ≠ u → ¬ u ≤ a ∧ ¬ a ≤ u

end Silmaril
