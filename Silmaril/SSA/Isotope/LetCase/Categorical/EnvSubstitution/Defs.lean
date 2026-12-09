module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Packing.Defs

/-! # Environment substitution of exact LetCase derivations

`Derivation.substAll dρ dσ d` substitutes a whole environment into a
derivation `d` over `Γ, β`, from derivations of the replacement terms over
another free context `Γ'` (possibly over another name universe) and bound
context `δ`:
- `dρ` derives each name `x` that `Γ` resolves to `B` at type `B`;
- `dσ` derives each bound index at its exact type.

The result derives `substAll ρ σ t` over `Γ', δ` and keeps every intermediate
type.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.LocallyNameless.Derivation

open Silmaril.Isotope.LetCase.Syntactic (substAll)

variable {τ : Type} [TypeFormers τ] {Φ : Type} [HasTy Φ τ] {ν ν' : Type}
  [DecidableEq ν] [DecidableEq ν'] {Γ : Ctx ν τ} {Γ' : Ctx ν' τ}

/-- Substitute a whole environment at supplied exact derivations. -/
def substAll : {n m : Nat} → {β : BoundCtx τ n} → {δ : BoundCtx τ m} →
    {ρ : ν → Tm ν' Φ m} → {σ : Fin n → Tm ν' Φ m} →
    (∀ {x : ν} {B : τ}, Γ.lookup x = some B → Derivation Φ Γ' δ (ρ x) B) →
    DerivSubst (Γ := Γ') β δ σ →
    {t : Tm ν Φ n} → {A : τ} → Derivation Φ Γ β t A →
      Derivation Φ Γ' δ (Syntactic.substAll ρ σ t) A
  | _, _, _, _, _, _, dρ, _, _, _, .fv h => dρ h
  | _, _, _, _, _, _, _, dσ, _, _, .bv (ι := i) => dσ i
  | _, _, _, _, _, _, dρ, dσ, _, _, .op h => .op (substAll dρ dσ h)
  | _, _, _, _, _, _, dρ, dσ, _, _, .let₁ h k =>
      .let₁ (substAll dρ dσ h) (substAll (fun hx => (dρ hx).lift) (dσ.up _) k)
  | _, _, _, _, _, _, _, _, _, _, .unit => .unit
  | _, _, _, _, _, _, dρ, dσ, _, _, .pair h k => .pair (substAll dρ dσ h) (substAll dρ dσ k)
  | _, _, _, _, _, _, dρ, dσ, _, _, .let₂ h k =>
      .let₂ (substAll dρ dσ h) (substAll (fun hx => (dρ hx).lift.lift) ((dσ.up _).up _) k)
  | _, _, _, _, _, _, dρ, dσ, _, _, .inl h => .inl (substAll dρ dσ h)
  | _, _, _, _, _, _, dρ, dσ, _, _, .inr h => .inr (substAll dρ dσ h)
  | _, _, _, _, _, _, dρ, dσ, _, _, .case h l r =>
      .case (substAll dρ dσ h) (substAll (fun hx => (dρ hx).lift) (dσ.up _) l)
        (substAll (fun hx => (dρ hx).lift) (dσ.up _) r)
  | _, _, _, _, _, _, dρ, dσ, _, _, .abort h => .abort (substAll dρ dσ h)

end Silmaril.Isotope.LetCase.LocallyNameless.Derivation
