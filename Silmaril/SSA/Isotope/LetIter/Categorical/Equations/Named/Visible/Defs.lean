module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Defs

/-! # The slots of a named context that lookup selects

`visibleCtx Γ` keeps, oldest first, each slot that native lookup selects for
some name, once, with that slot's type. Anonymous and shadowed slots are
dropped. Lookup, and so typing, is unchanged.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named

universe w u v r

section Context

variable {ν : Type w} [DecidableEq ν] {τ : Type u}

/-- Remove every slot named `x`. Anonymous slots stay. -/
def eraseName (x : ν) : Ctx ν τ → Ctx ν τ
  | .nil => .nil
  | .snoc Γ none A => .snoc (eraseName x Γ) none A
  | .snoc Γ (some y) A => if y = x then eraseName x Γ else .snoc (eraseName x Γ) (some y) A

/-- The slots that native lookup selects, each once, oldest first, with the
selected slot's type. -/
def visibleCtx : Ctx ν τ → Ctx ν τ
  | .nil => .nil
  | .snoc Γ none _ => visibleCtx Γ
  | .snoc Γ (some x) A => .snoc (eraseName x (visibleCtx Γ)) (some x) A

/-- Every slot has a name, and no name repeats. -/
def NamesDistinct : Ctx ν τ → Prop
  | .nil => True
  | .snoc _ none _ => False
  | .snoc Γ (some x) _ => NamesDistinct Γ ∧ Γ.lookup x = none

end Context

/-- Every slot that no name selects has a type inhabited by a pure term in `Γ`
with no bound variables, at purity test `pe`. Contexts whose slots are all
visible satisfy this vacuously. -/
def HiddenSlotsInhabited {ν : Type w} [DecidableEq ν] {τ : Type u} [TypeFormers τ]
    (Φ : Type v) [HasTy Φ τ] {ε : Type r} [HasEff Φ ε] (pe : ε) (Γ : Ctx ν τ) : Prop :=
  ∀ i : Fin Γ.length,
    (∀ x, Semantics.Categorical.Syntactic.NamedContext.lookupSlot x Γ ≠ some i) →
    ∃ v : Tm ν Φ 0,
      HasType Φ Γ .nil v ((Semantics.Categorical.Syntactic.NamedContext.freeSlots Γ).get i) ∧
        Pure pe v

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named
