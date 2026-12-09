module

public import Mathlib.Logic.Equiv.Defs

/-! # Execution undefined behaviour as a result tag

`UB α` is the result of a step that either returns an ordinary value `.ok a` or has undefined
behaviour `.ub`. It is a tag on an *execution result*, not a value-level marker: compare
`Undef`, `Poison` and `Uninit`, which are values (`docs/undef-sets.md`). Nothing here fixes a
process semantics, whether behaviour before the undefined step is kept, or any order.

Recognising UB and choosing a UB value are separate, as `HasDefinedness` and `HasUndef` are:

* `RecognizesUB α` is a predicate `IsUB : α → Prop` on results; `NoUB` is its negation, decidable
  whenever `IsUB` is.
* `HasUB α` chooses one result `HasUB.ub` that `IsUB` recognises. Other UB results may exist;
  `UniqueUB α` is the separate hypothesis that there are none.

On `UB α` itself, `IsUB x` is `x = .ub` and the chosen value is `.ub`.

* `UB.map` is also the `Functor UB` instance (lawful, `Thms`); there is no `Monad` instance.
* `UB.flatten : UB (UB α) → UB α` collapses a nested tag (the join).
* `UB.fold : UB α → α`, given `HasUB α`: `.ok a ↦ a` and an outer `.ub ↦ HasUB.ub`. It is an
  algebra for `flatten` (`UB.fold_ok`, `UB.fold_flatten` in `Thms`) and on `UB (UB β)` it is
  `flatten`.

Assertions take a predicate `P : α → Prop` on a payload `a : α`:

* `UB.assert P a : UB α` is `.ok a` if `P a` and `.ub` otherwise, given `Decidable (P a)`;
* `UB.assert' P a : UB α` is the same by classical choice (noncomputable);
* `assertOn P a : α`, given `HasUB α`, is `UB.fold (UB.assert P a)`: `a` if `P a` and the chosen
  `HasUB.ub` otherwise. Its source and result live in the same type, so on success it returns
  `a` unchanged: `assertOn` reports UB exactly when the check fails **or** `a` was already UB
  (`NoUB (assertOn P a) ↔ P a ∧ NoUB a`). `UB.assert` instead recognises only the failed check:
  `IsUB (UB.assert P a) ↔ ¬ P a`, whatever `a` is.
-/

@[expose] public section

namespace Silmaril

universe u v

/-- An ordinary result, or undefined behaviour. -/
inductive UB (α : Type u) where
  /-- The step returned an ordinary result. -/
  | ok (a : α)
  /-- The step has undefined behaviour. -/
  | ub
  deriving DecidableEq, Repr

/-- Which results are undefined behaviour. -/
class RecognizesUB (α : Type u) where
  /-- The result is undefined behaviour. -/
  IsUB : α → Prop

export RecognizesUB (IsUB)

/-- A chosen undefined-behaviour result. Only that it is recognised as UB is required; other UB
results may exist (see `UniqueUB`). The field is not exported, to keep it apart from the
constructor `UB.ub`. -/
class HasUB (α : Type u) [RecognizesUB α] where
  /-- The chosen UB result. -/
  ub : α
  /-- The chosen result is recognised as UB. -/
  ub_isUB : IsUB ub

variable {α : Type u} {β : Type v}

/-- The result is not undefined behaviour. -/
def NoUB [RecognizesUB α] (a : α) : Prop := ¬ IsUB a

instance [RecognizesUB α] (a : α) [Decidable (IsUB a)] : Decidable (NoUB a) :=
  inferInstanceAs (Decidable (¬ IsUB a))

/-- There is at most one UB result. -/
def UniqueUB (α : Type u) [RecognizesUB α] : Prop := ∀ a b : α, IsUB a → IsUB b → a = b

namespace UB

/-- On the tag, UB is the constructor `.ub`. -/
instance : RecognizesUB (UB α) := ⟨(· = ub)⟩

/-- Decided by the constructor, with no requirement on `α`. -/
instance : (x : UB α) → Decidable (IsUB x)
  | ok _ => isFalse nofun
  | ub => isTrue rfl

instance : HasUB (UB α) := ⟨ub, rfl⟩

/-- Apply `f` to an ordinary result; keep `.ub`. -/
def map (f : α → β) : UB α → UB β
  | ok a => ok (f a)
  | ub => ub

/-- `map` as a `Functor` instance, so that UB-tagged steps can be framed with `<$>`. The laws are
`UB.instLawfulFunctor` in `Thms`. No `Monad` instance is given here. -/
instance instFunctor : Functor UB where
  map := map

/-- Collapse a nested tag: an inner result is kept, either `.ub` gives `.ub`. -/
def flatten : UB (UB α) → UB α
  | ok x => x
  | ub => ub

/-- Read an ordinary result as itself and an outer `.ub` as the chosen UB result of `α`. -/
def fold [RecognizesUB α] [HasUB α] : UB α → α
  | ok a => a
  | ub => HasUB.ub

/-- `.ok a` if `P a` holds, `.ub` otherwise. Constructive: needs `Decidable (P a)`. -/
def assert (P : α → Prop) (a : α) [Decidable (P a)] : UB α :=
  if P a then ok a else ub

open Classical in
/-- `.ok a` if `P a` holds, `.ub` otherwise, deciding `P a` classically. -/
noncomputable def assert' (P : α → Prop) (a : α) : UB α :=
  if P a then ok a else ub

/-- The shape equivalence with `Option α` (`ub ↦ none`). Not an instance or a coercion:
`none` as outer absence and `.ub` as undefined behaviour are different readings. -/
def equivOption : UB α ≃ Option α where
  toFun | ok a => some a | ub => none
  invFun | some a => ok a | none => ub
  left_inv | ok _ => rfl | ub => rfl
  right_inv | some _ => rfl | none => rfl

end UB

/-- `a` if `P a` holds, the chosen UB result otherwise: `UB.fold (UB.assert P a)`. On success
`a` is returned unchanged, so a UB `a` stays UB. -/
def assertOn [RecognizesUB α] [HasUB α] (P : α → Prop) (a : α) [Decidable (P a)] : α :=
  UB.fold (UB.assert P a)

/-- `assertOn` with `P a` decided classically: `UB.fold (UB.assert' P a)`. -/
noncomputable def assertOn' [RecognizesUB α] [HasUB α] (P : α → Prop) (a : α) : α :=
  UB.fold (UB.assert' P a)

end Silmaril
