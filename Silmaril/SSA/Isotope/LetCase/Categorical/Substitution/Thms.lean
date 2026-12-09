module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Substitution.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Substitution

/-! # Direct LetCase denotation under substitution, without iteration

For the direct LetCase denotation in a `DistributiveFreydCategory J`, with no
`Iteration` instance:

- `denote_lift`: weakening precomposes `dropSlot`.
- `denote_bsubst`: substitution by derivations denoting value maps precomposes
  the environment map `envSubstMap` built from them.
- `denote_instantiate`: instantiation by a value-denoting derivation.
- `denote_pure_factor`: a pure term denotes a value map, when pure primitives
  are interpreted by value maps.
- `denote_pure_bsubst`: hence pure substitution precomposes a value map.
- `denote_let_beta`: the pure `letBeta` law.
- `denote_pair_eta`: the `pairEta` law (central unit).
-/

public section

universe u v w u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LetCase.Semantics.Categorical

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj envSnocIso dropSlot envSubstMap)

variable {τ : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
  {Φ : Type v} [HasTy Φ τ] {Γ : Ctx ν τ}
  {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

theorem denote_lift {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A B : τ}
    (d : Derivation Φ Γ β t A) :
    denote J M (d.lift (B := B)) = J.map (dropSlot M β B) ≫ denote J M d :=
  SubstitutionProofs.denote_lift J M d

theorem denote_bsubst {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {t : Tm ν Φ n} {A : τ} (d : Derivation Φ Γ β t A)
    {σ : Fin n → Tm ν Φ m} (s : DerivSubst (Γ := Γ) β δ σ)
    (p : ∀ i, envObj M Γ δ ⟶ M.obj (β.get i)) (hs : ∀ i, denote J M (s i) = J.map (p i)) :
    denote J M (d.bsubst s) = J.map (envSubstMap M Γ β δ p) ≫ denote J M d :=
  SubstitutionProofs.denote_bsubst J M d s p hs

theorem denote_instantiate {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {b : Tm ν Φ (n + 1)} {A B : τ}
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ (.snoc β A) b B)
    (f : envObj M Γ β ⟶ M.obj A) (hf : denote J M da = J.map f) :
    denote J M (db.instantiate da) =
      J.map (lift (𝟙 (envObj M Γ β)) f ≫ (envSnocIso M Γ β A).hom) ≫ denote J M db :=
  SubstitutionProofs.denote_instantiate J M da db f hf

theorem denote_pair_eta [FreydCategory.CentralUnit J] {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {A B : τ} (da : Derivation Φ Γ β a (product A B)) :
    denote J M (.let₂ da (.pair (.bv (ι := 1)) (.bv (ι := 0)))) = denote J M da :=
  SubstitutionProofs.denote_pair_eta J M da

variable {ε : Type*} [HasEff Φ ε] {pe : ε}
  (pureInstr : ∀ f : Φ, IsPure pe f →
    ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)

include pureInstr

theorem denote_pure_factor {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (d : Derivation Φ Γ β t A) (hp : Pure pe t) :
    ∃ p : envObj M Γ β ⟶ M.obj A, denote J M d = J.map p :=
  SubstitutionProofs.denote_pure_factor J M pureInstr d hp

theorem denote_pure_bsubst {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {t : Tm ν Φ n} {A : τ} (d : Derivation Φ Γ β t A)
    {σ : Fin n → Tm ν Φ m} (s : DerivSubst (Γ := Γ) β δ σ)
    (hs : ∀ i, Pure pe (σ i)) :
    ∃ p : ∀ i, envObj M Γ δ ⟶ M.obj (β.get i),
      (∀ i, denote J M (s i) = J.map (p i)) ∧
        denote J M (d.bsubst s) = J.map (envSubstMap M Γ β δ p) ≫ denote J M d :=
  SubstitutionProofs.denote_pure_bsubst J M pureInstr d s hs

theorem denote_let_beta {n : Nat} {β : BoundCtx τ n}
    {a : Tm ν Φ n} {b : Tm ν Φ (n + 1)} {A B : τ}
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ (.snoc β A) b B) (p : Pure pe a) :
    denote J M (.let₁ da db) = denote J M (db.instantiate da) :=
  SubstitutionProofs.denote_let_beta J M pureInstr da db p

end Silmaril.Isotope.LetCase.Semantics.Categorical
