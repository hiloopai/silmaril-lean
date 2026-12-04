module

public import Silmaril.Prelude.UndefSet.Defs

/-! # Value-level `poison` and `uninit` markers

Two carriers with the shape of `Undef α`, kept as separate nominal types:

* `Poison α`: an ordinary value `.defined a`, or the marker `.poison`;
* `Uninit α`: an ordinary value `.defined a`, or the marker `.uninit`.

Neither is `Undef α` or `Option α` by definition, so an instance or law placed on one does not
reach the others. The markers carry **no** semantics: there is no `HasDefinedness` instance, no
order, no propagation through operations, no readability rule and no link to execution
undefined behaviour. A language model that gives `poison` or `uninit` a meaning states it on top
of these types.

Shared shape, named and never a coercion or instance:

* `map` acts on the ordinary branch and keeps the marker; `elim` eliminates both branches.
* `equivOption` is the shape equivalence with `Option α` that every law about `map` transfers
  through (`Thms`).
* `equivUndef` relabels the marker as `Undef.undef`. It is an *interpretation*, chosen
  explicitly at a use site: it says nothing about whether poison or an uninitialised read is
  `undef` in a given language. Composing two of them (`Poison α ≃ Undef α ≃ Uninit α`) is
  likewise only a relabelling. A model that has both markers keeps them apart, for example in
  `Poison (Uninit α)` (`Examples`).

Recognising a marker and choosing one are separate classes, as for `RecognizesUB`/`HasUB`:

* `RecognizesPoison α` gives `IsPoison : α → Prop`; `HasPoison α` chooses `HasPoison.poison`
  with `HasPoison.poison_isPoison`. Likewise `RecognizesUninit`/`IsUninit` and
  `HasUninit`/`HasUninit.uninit`/`HasUninit.uninit_isUninit`.
* The chosen values are not exported, to keep them apart from the constructors `Poison.poison` and
  `Uninit.uninit`. No uniqueness is required, and nothing relates the two recognisers to each
  other, to `IsUB`, to definedness or to unreachability: one type may carry several, overlapping
  or not.
* The nominal carriers recognise exactly their constructor: `IsPoison x ↔ x = .poison` and
  `IsUninit x ↔ x = .uninit`, decidable with no requirement on `α`, and choose that constructor.
  No other type receives an instance here.
-/

@[expose] public section

namespace Silmaril

universe u v w

/-- A value, or the marker `poison`. No order, definedness or propagation is attached. -/
inductive Poison (α : Type u) where
  /-- An ordinary value. -/
  | defined (a : α)
  /-- The poison marker. -/
  | poison
  deriving DecidableEq, Repr

/-- A value, or the marker `uninit`. No order, definedness or readability is attached. -/
inductive Uninit (α : Type u) where
  /-- An ordinary value. -/
  | defined (a : α)
  /-- The uninitialised marker. -/
  | uninit
  deriving DecidableEq, Repr

/-- Which values are poison. -/
class RecognizesPoison (α : Type u) where
  /-- The value is poison. -/
  IsPoison : α → Prop

export RecognizesPoison (IsPoison)

/-- A chosen poison value. Only that it is recognised as poison is required; other poison values
may exist. The field is not exported, to keep it apart from the constructor `Poison.poison`. -/
class HasPoison (α : Type u) [RecognizesPoison α] where
  /-- The chosen poison value. -/
  poison : α
  /-- The chosen value is recognised as poison. -/
  poison_isPoison : IsPoison poison

/-- Which values are uninitialised. -/
class RecognizesUninit (α : Type u) where
  /-- The value is uninitialised. -/
  IsUninit : α → Prop

export RecognizesUninit (IsUninit)

/-- A chosen uninitialised value. Only that it is recognised as uninitialised is required; other
uninitialised values may exist. The field is not exported, to keep it apart from the constructor
`Uninit.uninit`. -/
class HasUninit (α : Type u) [RecognizesUninit α] where
  /-- The chosen uninitialised value. -/
  uninit : α
  /-- The chosen value is recognised as uninitialised. -/
  uninit_isUninit : IsUninit uninit

variable {α : Type u} {β : Type v} {γ : Type w}

namespace Poison

/-- On the nominal carrier, poison is the constructor `.poison`. -/
instance : RecognizesPoison (Poison α) := ⟨(· = poison)⟩

/-- Decided by the constructor, with no requirement on `α`. -/
instance : (x : Poison α) → Decidable (IsPoison x)
  | defined _ => isFalse nofun
  | poison => isTrue rfl

instance : HasPoison (Poison α) := ⟨poison, rfl⟩

/-- Eliminate a possibly poisoned value: `p` for the marker, `f` for an ordinary value. -/
def elim (p : γ) (f : α → γ) : Poison α → γ
  | defined a => f a
  | poison => p

/-- Apply `f` to an ordinary value; keep the marker. -/
def map (f : α → β) : Poison α → Poison β
  | defined a => defined (f a)
  | poison => poison

/-- The shape equivalence with `Option α` (`poison ↦ none`). Not an instance or a coercion. -/
def equivOption : Poison α ≃ Option α where
  toFun | defined a => some a | poison => none
  invFun | some a => defined a | none => poison
  left_inv | defined _ => rfl | poison => rfl
  right_inv | some _ => rfl | none => rfl

/-- Interpretation only: read `poison` as `Undef.undef`. A modelling choice made at the use
site, not a semantic identification of the two markers. -/
def equivUndef : Poison α ≃ Undef α where
  toFun | defined a => .defined a | poison => .undef
  invFun | .defined a => defined a | .undef => poison
  left_inv | defined _ => rfl | poison => rfl
  right_inv | .defined _ => rfl | .undef => rfl

end Poison

namespace Uninit

/-- On the nominal carrier, uninitialised is the constructor `.uninit`. -/
instance : RecognizesUninit (Uninit α) := ⟨(· = uninit)⟩

/-- Decided by the constructor, with no requirement on `α`. -/
instance : (x : Uninit α) → Decidable (IsUninit x)
  | defined _ => isFalse nofun
  | uninit => isTrue rfl

instance : HasUninit (Uninit α) := ⟨uninit, rfl⟩

/-- Eliminate a possibly uninitialised value: `u` for the marker, `f` for an ordinary value. -/
def elim (u : γ) (f : α → γ) : Uninit α → γ
  | defined a => f a
  | uninit => u

/-- Apply `f` to an ordinary value; keep the marker. -/
def map (f : α → β) : Uninit α → Uninit β
  | defined a => defined (f a)
  | uninit => uninit

/-- The shape equivalence with `Option α` (`uninit ↦ none`). Not an instance or a coercion. -/
def equivOption : Uninit α ≃ Option α where
  toFun | defined a => some a | uninit => none
  invFun | some a => defined a | none => uninit
  left_inv | defined _ => rfl | uninit => rfl
  right_inv | some _ => rfl | none => rfl

/-- Interpretation only: read `uninit` as `Undef.undef`. A modelling choice made at the use
site, not a semantic identification of the two markers. -/
def equivUndef : Uninit α ≃ Undef α where
  toFun | defined a => .defined a | uninit => .undef
  invFun | .defined a => defined a | .undef => uninit
  left_inv | defined _ => rfl | uninit => rfl
  right_inv | .defined _ => rfl | .undef => rfl

end Uninit

end Silmaril
