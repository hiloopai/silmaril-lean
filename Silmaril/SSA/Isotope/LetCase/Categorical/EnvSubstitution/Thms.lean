module

public import Silmaril.SSA.Isotope.LetCase.Categorical.EnvSubstitution.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.EnvSubstitution

/-! # Direct LetCase denotation under environment substitution

For the direct LetCase denotation in any `DistributiveFreydCategory J`:

- `denote_substAll_along`: substituting a whole environment, from a free
  context `Γ` to a free context `Γ'` (possibly over another name universe),
  precomposes an environment map `p : envObj M Γ' δ ⟶ envObj M Γ β`. This
  holds whenever each replaced free name denotes `p` followed by its lookup in
  `Γ`, and each replaced bound index denotes `p` followed by its bound lookup.
  It generalizes `denote_bsubst`, which keeps the free context fixed.
- `denote_substAll_closed`: closed syntax over `β₀`, read in an open context
  through value maps for its bound variables, precomposes the environment map
  `lift (toUnit _) (boundTuple M β₀ q)`. Since the closed free context is
  empty, nothing is required of the free names.
-/

public section

namespace Silmaril.Isotope.LetCase.Semantics.Categorical

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj freeLookup boundVar)

variable {τ : Type} [TypeFormers τ] {ν ν' : Type} [DecidableEq ν] [DecidableEq ν']
  {Φ : Type} [HasTy Φ τ] {Γ : Ctx ν τ} {Γ' : Ctx ν' τ}
  {V : Type*} {C : Type*} [Category V] [Category C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

/-- **Environment substitution precomposes the environment map.** -/
theorem denote_substAll_along {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {t : Tm ν Φ n} {A : τ} (d : Derivation Φ Γ β t A)
    {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (dρ : ∀ {x : ν} {B : τ}, Γ.lookup x = some B → Derivation Φ Γ' δ (ρ x) B)
    (dσ : DerivSubst (Γ := Γ') β δ σ) (p : envObj M Γ' δ ⟶ envObj M Γ β)
    (hρ : ∀ {x : ν} {B : τ} (h : Γ.lookup x = some B),
      denote J M (dρ h) = J.map (p ≫ freeLookup M (β := β) x h))
    (hσ : ∀ i, denote J M (dσ i) = J.map (p ≫ boundVar M (Γ := Γ) i)) :
    denote J M (d.substAll dρ dσ) = J.map p ≫ denote J M d :=
  EnvSubstitutionProofs.denote_substAll_along J M d dρ dσ p hρ hσ

/-- **Closed syntax read in an open context** precomposes the environment map
assembled from the value maps of its bound replacements. -/
theorem denote_substAll_closed {k m : Nat} {β₀ : BoundCtx τ k} {δ : BoundCtx τ m}
    {t : Tm Empty Φ k} {A : τ} (d : Derivation Φ (Ctx.nil : Ctx Empty τ) β₀ t A)
    {σ : Fin k → Tm ν' Φ m} (dσ : DerivSubst (Γ := Γ') β₀ δ σ)
    (q : ∀ i, envObj M Γ' δ ⟶ M.obj (β₀.get i)) (hq : ∀ i, denote J M (dσ i) = J.map (q i)) :
    denote J M (d.substAll (ρ := fun x => x.elim) (fun {x} _ => x.elim) dσ) =
      J.map (lift (toUnit _) (LetIter.Semantics.Categorical.boundTuple M β₀ q)) ≫
        denote J M d :=
  EnvSubstitutionProofs.denote_substAll_closed J M d dσ q hq

end Silmaril.Isotope.LetCase.Semantics.Categorical
