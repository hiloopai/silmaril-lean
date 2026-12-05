module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Soundness.Thms
public import Silmaril.Raw.SSA.Isotope.LetIter.LocallyNameless.Refinement
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered

/-! # Soundness of LetIter refinement in ordered strong Elgot Freyd models

Per constructor, the semantic premises of `LetIter.LocallyNameless.Refinement`
are:
- `op`, `inl`, `inr`, `abort`: postcomposition by a fixed arrow. `comp_mono`
  suffices.
- `let₁`, `let₂`: `bind`, which runs `extend`. This needs `comp_mono` and
  `whiskerLeft_mono` (`extend_mono`, `bind_mono`).
- `pair`: two binds (`pair_mono`).
- `case`: `bind` and copairing (`caseWithContext_mono`). This needs `desc_mono`.
- `iter`: `bind` and contextual iteration. `contextualLoop_mono` is derived
  from `iterate_mono`, `whiskerLeft_mono` and `comp_mono`; it is not assumed.
- `equiv`: equational soundness, supplied by the existing
  `denote_equiv_of_coherent_shared_tensor`.
- `primitive`: the given primitive refinements must hold in the model.
- `trans`: transitivity of the hom preorder.

`denote_le_of_refinement` states soundness with equational soundness as a
hypothesis. `denote_le_of_refinement_shared` discharges that hypothesis under
the existing hypotheses (typing coherence, shared tensor comparisons, pure
primitive interpretations).

Not claimed: completeness, which would need an ordered syntactic (free) model
that separates non-refinements.
-/

public section

universe u₁ u₂ v₁ v₂ u v w r

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.LocallyNameless
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical
  (extend bind pair caseWithContext retainLeft contextualLoop)

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] [∀ X Y : C, Preorder (X ⟶ Y)]
  (J : V ⥤ C) [StrongElgotFreydCategory J] (L : Laws C)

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

/-- Contextual iteration is monotone in its body (derived, not assumed). -/
theorem contextualLoop_mono {R A B : V} {f f' : J.obj (R ⊗ A) ⟶ J.obj (B ⨿ A)} (h : f ≤ f') :
    contextualLoop J f ≤ contextualLoop J f' :=
  contextualLoop_mono_proof J L h

variable {τ : Type u} [TypeFormers τ] (M : TypeModel τ V)
  {ν : Type w} [DecidableEq ν] {Φ : Type v} [HasTy Φ τ] [InstructionModel J M Φ]
  {ε : Type r} [HasEff Φ ε]

/-- **Refinement soundness**, given equational soundness. -/
theorem denote_le_of_refinement {pe : ε} {Γ : Ctx ν τ} {R : TypedRelation ν Φ τ}
    (coh : TypingCoherent (ν := ν) J M Φ)
    (hEq : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, Equiv pe Γ β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da = denote J M db)
    (hR : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, R β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (h : Refinement pe Γ R β a b A)
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) : denote J M da ≤ denote J M db :=
  denote_le_of_refinement_proof J L M coh hEq hR h da db

/-- **Refinement soundness** under the existing equational-soundness hypotheses. -/
theorem denote_le_of_refinement_shared [FreydCategory.CentralUnit J] {pe : ε} {Γ : Ctx ν τ}
    {R : TypedRelation ν Φ τ} (coh : TypingCoherent (ν := ν) J M Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    (hR : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, R β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (h : Refinement pe Γ R β a b A)
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) : denote J M da ≤ denote J M db :=
  denote_le_of_refinement J L M coh
    (fun h da db => denote_equiv_of_coherent_shared_tensor J M coh shared pureInstr h da db) hR h da db

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered
