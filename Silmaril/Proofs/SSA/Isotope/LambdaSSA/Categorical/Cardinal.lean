module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.Cardinal.Defs
import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Two exact witnesses for the cardinal swap -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.Cardinal

open Silmaril Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical.Cardinal
open Silmaril.Isotope.LetIter.Semantics.Categorical (extend_map pair_maps_eq_map_lift)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

attribute [local instance] instructions

private theorem map_injective {X Y : Type} {f g : X ⟶ Y} (h : pureJ.map f = pureJ.map g) :
    f = g := by
  ext x
  have := congrArg (fun k : pureJ.obj X ⟶ pureJ.obj Y => k.of x) h
  change (pure (f x) : Part Y) = pure (g x) at this
  exact Part.some_injective this

private theorem separated {a b : Fin 4} (h : a = b) (ha : a.val = 2) (hb : b.val = 1) : False := by
  omega

/-- The two derivations of `swapTerm` have exact witnesses with different
arrows: on the input `1`, the `2 × 2` reading returns `2` and the `1 × 4`
reading returns `1`. -/
theorem swap_witnesses : ∃ f g, Denotes pureJ model swapTerm_typed_two_two f ∧
    Denotes pureJ model swapTerm_typed_two_two g ∧ f ≠ g := by
  have d₁ := Denotes.let₂ (J := pureJ) (M := model) (Φ := Empty)
    (Denotes.var (show At [code 4] 0 (Silmaril.product (code 2) (code 2)) from rfl))
    (Denotes.pair (Denotes.var (show At [code 2, code 2, code 4] 0 (code 2) from rfl))
      (Denotes.var (show At [code 2, code 2, code 4] 1 (code 2) from rfl)))
  have d₂ := Denotes.let₂ (J := pureJ) (M := model) (Φ := Empty)
    (Denotes.var (show At [code 4] 0 (Silmaril.product (code 1) (code 4)) from rfl))
    (Denotes.pair (Denotes.var (show At [code 4, code 1, code 4] 0 (code 4) from rfl))
      (Denotes.var (show At [code 4, code 1, code 4] 1 (code 1) from rfl)))
  refine ⟨_, _, d₁, d₂, fun h => ?_⟩
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_map,
    pair_maps_eq_map_lift, ← Functor.map_comp] at h
  have h' := ConcreteCategory.congr_hom (map_injective h)
    (show ctxObj model [code 4] from ((PUnit.unit, (1 : Fin 4)) : PUnit × Fin 4))
  exact separated h' (by decide) (by decide)

theorem not_typingCoherent : ¬ TypingCoherent (Φ := Empty) pureJ model := fun hc => by
  obtain ⟨f, g, df, dg, hne⟩ := swap_witnesses
  exact hne (hc.denotes_eq df dg)

/-- A retraction of the only exit injection. -/
private noncomputable def onlyExit : labelObj model [code 4] ⟶ model.obj (code 4) :=
  Sigma.desc fun j : Fin 1 => eqToHom (congrArg model.obj (by rw [Subsingleton.elim j 0]; rfl))

private theorem labelInject_onlyExit :
    labelInject model 0 (show At [code 4] 0 (code 4) from rfl) ≫ onlyExit = 𝟙 _ := by
  simp only [labelInject, onlyExit]
  erw [Category.assoc, Sigma.ι_comp_desc]
  simp

theorem not_regionTypingCoherent : ¬ RegionTypingCoherent (Φ := Empty) pureJ model := fun hc => by
  obtain ⟨f, g, df, dg, hne⟩ := swap_witnesses
  have h := hc.denotes_eq (h := swapRegion_typed)
    (RegionDenotes.br (h := (show At [code 4] 0 (code 4) from rfl)) df)
    (RegionDenotes.br (h := (show At [code 4] 0 (code 4) from rfl)) dg)
  apply hne
  have := congrArg (· ≫ pureJ.map onlyExit) h
  simpa [← Functor.map_comp, labelInject_onlyExit] using this

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.Cardinal
