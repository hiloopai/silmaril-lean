module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Ordered.Defs
public import Silmaril.Raw.SSA.Isotope.LetCase.LocallyNameless.Refinement
import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Ordered

/-! # Refinement soundness for direct LetCase denotation, without iteration

In a distributive Freyd model whose computation homs carry a preorder
satisfying `FreydLaws` (monotone composition, left whiskering and copairing):

- `extend_mono`, `bind_mono`, `pair_mono`, `caseWithContext_mono`: the
  operations interpreting LetCase are monotone.
- `denote_le_of_refinement`: every LetCase `Refinement` derivation holds
  between the direct denotations of all derivations of its sides. It assumes
  LetCase typing coherence, exact equational soundness and soundness of the
  primitive refinements.

No `Iteration` instance is assumed. `LetCase.Semantics.Categorical.Soundness`
discharges the equational premise for each core law it proves directly.
-/

public section

universe u₁ u₂ v₁ v₂ u v w r

namespace Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (extend bind pair caseWithContext)
open LetIter.Semantics.Categorical (TypeModel InstructionModel)

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [∀ X Y : C, Preorder (X ⟶ Y)]
  (J : V ⥤ C) [DistributiveFreydCategory J] (L : FreydLaws C)

include L

theorem extend_mono {R A : V} {f f' : J.obj R ⟶ J.obj A} (h : f ≤ f') : extend J f ≤ extend J f' :=
  extend_mono_proof J L h

theorem bind_mono {R A B : V} {f f' : J.obj R ⟶ J.obj A} {g g' : J.obj (R ⊗ A) ⟶ J.obj B}
    (hf : f ≤ f') (hg : g ≤ g') : bind J f g ≤ bind J f' g' :=
  bind_mono_proof J L hf hg

theorem pair_mono {R A B : V} {f f' : J.obj R ⟶ J.obj A} {g g' : J.obj R ⟶ J.obj B}
    (hf : f ≤ f') (hg : g ≤ g') : pair J f g ≤ pair J f' g' :=
  pair_mono_proof J L hf hg

theorem caseWithContext_mono {R A B D : V} {e e' : J.obj R ⟶ J.obj (A ⨿ B)}
    {l l' : J.obj (R ⊗ A) ⟶ J.obj D} {r r' : J.obj (R ⊗ B) ⟶ J.obj D}
    (he : e ≤ e') (hl : l ≤ l') (hr : r ≤ r') :
    caseWithContext J e l r ≤ caseWithContext J e' l' r' :=
  caseWithContext_mono_proof J L he hl hr

variable {τ : Type u} [TypeFormers τ] (M : TypeModel τ V)
  {ν : Type w} [DecidableEq ν] {Φ : Type v} [HasTy Φ τ] [InstructionModel J M Φ]
  {ε : Type r} [HasEff Φ ε]

/-- **Direct LetCase refinement soundness**, given equational soundness. -/
theorem denote_le_of_refinement {pe : ε} {Γ : Ctx ν τ} {R : TypedRelation ν Φ τ}
    (coh : TypingCoherent J M ν Φ)
    (hEq : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, Equiv pe Γ β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da = denote J M db)
    (hR : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, R β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (h : Refinement pe Γ R β a b A)
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) : denote J M da ≤ denote J M db :=
  denote_le_of_refinement_proof J L M coh hEq hR h da db

end Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered
