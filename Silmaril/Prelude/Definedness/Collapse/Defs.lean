module

public import Silmaril.Prelude.Definedness.Split.Defs

/-! # Collapsing the undefined values

`CollapseRel x y` holds when `x = y` or both are undefined; it needs only `HasDefinedness`.
`Collapse α` is the quotient by it: the defined values are kept apart and all undefined values
become one. Definedness descends to `Collapse α`, where the undefined value is unique.

* `Collapse.lift` factors a map that is constant on undefined values; `Collapse.liftEquiv` is
  the universal property.
* `Collapse.equivOption u` identifies `Collapse α` with `Option (DefinedValues α)` given a
  supplied undefined value `u` and a decision procedure for definedness;
  `Collapse.equivOfAllDefined` identifies it with `DefinedValues α` when nothing is undefined.
  Both read representatives only through `Quotient.lift`: no representative is extracted.
* For a supplied relation `r`: `SeparatesDefined r` (distinct defined values are unrelated) and
  `NoCrossStratum r` (no defined value is related to an undefined one, either way) are what it
  takes, on top of `UndefinedRelated r`, for `r` to be the collapse; `Collapse.toQuotient`
  maps the collapse onto the quotient by any setoid relating the undefined values.
-/

@[expose] public section

namespace Silmaril

universe u v

variable {α : Type u} [HasDefinedness α]

/-- `x` and `y` are equal or both undefined. -/
def CollapseRel (x y : α) : Prop := x = y ∨ (IsUndefined x ∧ IsUndefined y)

theorem collapseRel_equivalence : Equivalence (CollapseRel (α := α)) where
  refl _ := .inl rfl
  symm := fun h => h.elim (fun h => .inl h.symm) fun h => .inr ⟨h.2, h.1⟩
  trans := fun h₁ h₂ => h₁.elim (fun e => e ▸ h₂) fun ⟨hx, hy⟩ =>
    h₂.elim (fun e => .inr ⟨hx, e ▸ hy⟩) fun ⟨_, hz⟩ => .inr ⟨hx, hz⟩

variable (α) in
/-- The collapse setoid. -/
def collapseSetoid : Setoid α := ⟨CollapseRel, collapseRel_equivalence⟩

variable (α) in
/-- `α` with all undefined values identified. -/
def Collapse : Type u := Quotient (collapseSetoid α)

/-- Distinct defined values are unrelated. -/
def SeparatesDefined (r : α → α → Prop) : Prop :=
  ∀ x y : α, IsDefined x → IsDefined y → r x y → x = y

/-- No defined value is related to an undefined one, in either direction. -/
def NoCrossStratum (r : α → α → Prop) : Prop :=
  ∀ x y : α, IsDefined x → IsUndefined y → ¬ r x y ∧ ¬ r y x

namespace Collapse

/-- The class of a value. -/
def mk (a : α) : Collapse α := Quotient.mk (collapseSetoid α) a

/-- Induction on classes. -/
theorem ind {p : Collapse α → Prop} (h : ∀ a, p (mk a)) (q : Collapse α) : p q :=
  Quotient.ind h q

/-- Factor a map that takes one value on all undefined values. -/
def lift {β : Sort v} (f : α → β) (hf : UndefinedRelated fun x y => f x = f y) :
    Collapse α → β :=
  Quotient.lift f fun x y h => h.elim (congrArg f) fun ⟨hx, hy⟩ => hf x y hx hy

/-- Definedness of a class is definedness of any representative. -/
instance : HasDefinedness (Collapse α) :=
  ⟨lift (fun a => IsDefined a) fun _ _ hx hy => propext (iff_of_false hx hy)⟩

/-- The universal property: maps constant on undefined values are maps out of the collapse. -/
def liftEquiv {β : Sort v} :
    {f : α → β // UndefinedRelated fun x y => f x = f y} ≃ (Collapse α → β) where
  toFun f := lift f.1 f.2
  invFun g := ⟨g ∘ mk, fun _ _ hx hy => congrArg g (Quotient.sound (Or.inr ⟨hx, hy⟩))⟩
  left_inv _ := rfl
  right_inv _ := funext fun q => Quotient.inductionOn q fun _ => rfl

section Option

variable [DecidablePred (IsDefined : α → Prop)]

/-- Read the defined value of a class, if any. -/
def toOption : Collapse α → Option (DefinedValues α) :=
  lift (fun a => if h : IsDefined a then some ⟨a, h⟩ else none) fun x y hx hy => by
    simp [show ¬ IsDefined x from hx, show ¬ IsDefined y from hy]

theorem toOption_mk_of_isDefined {a : α} (h : IsDefined a) :
    toOption (mk a) = some ⟨a, h⟩ := by
  simp [toOption, lift, mk, h]

theorem toOption_mk_of_isUndefined {a : α} (h : IsUndefined a) : toOption (mk a) = none := by
  simp [toOption, lift, mk, show ¬ IsDefined a from h]

/-- Given an undefined value `u`, the collapse is `Option (DefinedValues α)`. -/
def equivOption (u : UndefinedValues α) : Collapse α ≃ Option (DefinedValues α) where
  toFun := toOption
  invFun
    | none => mk u.1
    | some a => mk a.1
  left_inv q := by
    induction q using ind with | h a => ?_
    simp only
    by_cases h : IsDefined a
    · rw [toOption_mk_of_isDefined h]
    · rw [toOption_mk_of_isUndefined h]
      exact Quotient.sound (Or.inr ⟨u.2, h⟩)
  right_inv
    | none => toOption_mk_of_isUndefined u.2
    | some a => toOption_mk_of_isDefined a.2

/-- Given an undefined value `u`, the collapse is `DefinedValues α ⊕ Unit`. -/
def equivSumUnit (u : UndefinedValues α) : Collapse α ≃ DefinedValues α ⊕ Unit :=
  (equivOption u).trans (Equiv.optionEquivSumPUnit.{0} _)

end Option

/-- With nothing undefined, the collapse is the defined values. -/
def equivOfAllDefined (h : AllDefined α) : Collapse α ≃ DefinedValues α where
  toFun := lift (fun a => ⟨a, h a⟩) fun x _ hx _ => absurd (h x) hx
  invFun a := mk a.1
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl

/-- The collapse maps onto the quotient by any setoid relating all undefined values. -/
def toQuotient (s : Setoid α) (h : UndefinedRelated s.r) : Collapse α → Quotient s :=
  lift (Quotient.mk s) fun x y hx hy => Quotient.sound (h x y hx hy)

end Collapse

end Silmaril
