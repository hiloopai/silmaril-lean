module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Packing.Defs

/-! # Typed pure environment substitutions

`substAll ρ σ` replaces the free names of a term over `ν` by `ρ` and its bound
indices by `σ`, landing in terms over another name universe `ν'`.
`PureEnvSubst pe Γ Γ' β δ ρ σ` says this replacement is typed and pure:
- every name `x` that `Γ` resolves to `B` is sent to a term of type `B` over
  `Γ'` and `δ`;
- every bound index `i` of `β` is sent to a term of type `β.get i`;
- every replacement term is pure.

Purity protects the pure-let beta premise; typing protects the exact typing of
every axiom instance. Names that `Γ` does not resolve carry no typing
obligation, but their images must still be pure.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

/-- A typed pure substitution of a whole environment. -/
structure PureEnvSubst (pe : ε) {ν ν' : Type} [DecidableEq ν] [DecidableEq ν']
    (Γ : Ctx ν τ) (Γ' : Ctx ν' τ) {n m : Nat} (β : BoundCtx τ n) (δ : BoundCtx τ m)
    (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m) : Prop where
  free_typed : ∀ {x B}, Γ.lookup x = some B → HasType Φ Γ' δ (ρ x) B
  free_pure : ∀ x, Pure pe (ρ x)
  bound_typed : ∀ i, HasType Φ Γ' δ (σ i) (β.get i)
  bound_pure : ∀ i, Pure pe (σ i)

end Silmaril.Isotope.LetCase.Syntactic
