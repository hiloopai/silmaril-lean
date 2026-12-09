module

public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Thms

/-! # The native LetCase syntactic computation homs

A first slice of a native separating model for LetCase, built from LetCase
syntax alone (no LetIter, no iteration):

- objects are LetCase types (`Obj`);
- a hom `X ⟶ Y` is a class of exactly typed one-variable LetCase terms
  `x : X ⊢ t : Y` modulo repaired LetCase equivalence `AbortEquiv` (`Hom`);
- `theory R` adds LetCase abort sequencing to a primitive refinement theory
  `R`, and `SubstClosed pe R` says `R` is closed under pure typed substitution.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Objects of the native syntactic category. -/
structure Obj (τ Φ : Type) {ε : Type} (pe : ε) where
  ty : τ

/-- Exactly typed one-variable LetCase terms. -/
def Carrier (Φ : Type) [HasTy Φ τ] (X Y : τ) : Type :=
  {t : Tm Empty Φ 1 // HasType Φ Γ₀ (.snoc .nil X) t Y}

/-- Repaired LetCase equivalence on one-variable terms. -/
def setoid (pe : ε) (X Y : τ) : Setoid (Carrier Φ X Y) where
  r a b := AbortEquiv pe Γ₀ (.snoc .nil X) a.1 b.1 Y
  iseqv := ⟨fun a => Refinement.refl a.2, AbortEquiv.symm, Refinement.trans⟩

/-- Native syntactic computation homs. -/
abbrev Hom (Φ : Type) [HasTy Φ τ] [HasEff Φ ε] (pe : ε) (X Y : τ) : Type := Quotient (setoid (Φ := Φ) pe X Y)

/-- A primitive LetCase theory together with LetCase abort sequencing. -/
def theory (R : TypedRelation Empty Φ τ) : TypedRelation Empty Φ τ :=
  fun β a b A => R β a b A ∨ AbortSequence Γ₀ β a b A

/-- A primitive LetCase theory closed under pure typed substitution. -/
def SubstClosed (pe : ε) (R : TypedRelation Empty Φ τ) : Prop :=
  ∀ {n m : Nat} {β : BoundCtx τ n} {β' : BoundCtx τ m} {a b : Tm Empty Φ n} {A : τ}
    {σ : Fin n → Tm Empty Φ m},
    PureTypedSubst pe Γ₀ β β' σ → R β a b A → R β' (Tm.bsubst σ a) (Tm.bsubst σ b) A

end Silmaril.Isotope.LetCase.Syntactic
