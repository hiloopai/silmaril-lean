module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenCompleteness.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.EnvSubstitution.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Equations.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Completeness

/-! # Proofs: open LetCase refinement against all lawful models

A model satisfying a closed theory satisfies each typed pure interpretation of
its instances in an open context (`openInstance_valid`). Both sides of the
interpreted instance precompose the same environment map
(`denote_substAll_closed`), and precomposition is monotone. Direct ordered
soundness then gives soundness, and the native model gives completeness.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenCompletenessProofs

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Derivation Refinement Tm TypedRelation DerivSubst)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote TypingCoherent)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

section Semantic

variable {V C : Type*} [Category V] [Category C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [∀ X Y : C, Preorder (X ⟶ Y)]
  (J : V ⥤ C) [DistributiveFreydCategory J] (M : TypeModel τ V) [InstructionModel J M Φ]

/-- **A model satisfying a closed theory satisfies its typed pure
interpretations in any open context.** -/
theorem openInstance_valid (L : Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered.FreydLaws C)
    (coh : TypingCoherent J M ν Φ)
    (pureInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {R : TypedRelation Empty Φ τ}
    (hR : ∀ {k : Nat} {γ : BoundCtx τ k} {x y : Tm Empty Φ k} {B : τ}, R γ x y B →
      ∀ (dx : Derivation Φ Γ₀ γ x B) (dy : Derivation Φ Γ₀ γ y B), denote J M dx ≤ denote J M dy)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (h : OpenInstance pe R Γ β a b A) :
    ∀ (dx : Derivation Φ Γ β a A) (dy : Derivation Φ Γ β b A), denote J M dx ≤ denote J M dy := by
  cases h with
  | interp h₀ ha hb hσ hp =>
    intro dx dy
    obtain ⟨da⟩ := Derivation.ofHasType ha
    obtain ⟨db⟩ := Derivation.ofHasType hb
    let dσ : DerivSubst (Γ := Γ) _ β _ := fun i => Classical.choice (Derivation.ofHasType (hσ i))
    choose q hq using fun i =>
      Silmaril.Isotope.LetCase.Semantics.Categorical.denote_pure_factor J M pureInstr (dσ i) (hp i)
    rw [coh dx (da.substAll (ρ := fun x => x.elim) (fun {x} _ => x.elim) dσ),
      coh dy (db.substAll (ρ := fun x => x.elim) (fun {x} _ => x.elim) dσ),
      Silmaril.Isotope.LetCase.Semantics.Categorical.denote_substAll_closed J M da dσ q hq,
      Silmaril.Isotope.LetCase.Semantics.Categorical.denote_substAll_closed J M db dσ q hq]
    exact L.comp_mono le_rfl (hR h₀ da db)

end Semantic

variable {R : TypedRelation Empty Φ τ}

/-- **Soundness**: open refinement over the pullback of any closed theory holds
in every lawful model satisfying the theory. -/
theorem modelValid_of_refinement {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n}
    {A : τ} (h : Refinement pe Γ (openTheory pe R Γ) β a b A) : OpenModelValid pe R Γ β a b A := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L _ cohν shared pureInstr hRm da db
  exact Silmaril.Isotope.LetCase.Semantics.Categorical.denote_le_of_refinement J M L cohν shared
    pureInstr (fun hi => openInstance_valid pe J M L cohν pureInstr hRm hi) h da db

/-- **Completeness and soundness** for a substitution-closed closed theory over
a name-resolved free context. -/
theorem refinement_iff_modelValid (hR : SubstClosed pe R) {Γ : Ctx ν τ} (hΓ : NameResolved Γ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A) :
    Refinement pe Γ (openTheory pe R Γ) β a b A ↔ OpenModelValid pe R Γ β a b A := by
  refine ⟨modelValid_of_refinement pe, fun hv => ?_⟩
  obtain ⟨da⟩ := Derivation.ofHasType ha
  obtain ⟨db⟩ := Derivation.ofHasType hb
  let _ : ∀ X Y : Obj τ Φ pe, Preorder (X ⟶ Y) := fun X Y => order pe R X Y
  have := hv (Value τ Φ pe) (Obj τ Φ pe) (valueInclusion pe) (nativeTypeModel pe)
    (freydLaws pe hR) (typingCoherent pe Empty) (typingCoherent pe ν)
    (CompletenessProofs.native_shared pe) (CompletenessProofs.native_pureInstr pe)
    (fun h dx dy => native_validates pe hR h dx dy) da db
  exact (open_refinement_iff pe hR hΓ da db).1 this

/-- **Completeness and soundness for an arbitrary closed theory**, through its
least typed substitution closure. -/
theorem closure_refinement_iff_modelValid {Γ : Ctx ν τ} (hΓ : NameResolved Γ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b A) :
    Refinement pe Γ (openTheory pe (SubstClosure pe R) Γ) β a b A ↔
      OpenModelValid pe R Γ β a b A := by
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L coh₀ cohν shared pureInstr hRm da db
    exact modelValid_of_refinement pe h V C J M L coh₀ cohν shared pureInstr
      (fun hc => CompletenessProofs.closure_valid pe J M L coh₀ pureInstr hRm hc) da db
  · intro hv
    refine (refinement_iff_modelValid pe (closure_substClosed pe R) hΓ ha hb).2 ?_
    intro V C _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ L coh₀ cohν shared pureInstr hRc da db
    exact hv V C J M L coh₀ cohν shared pureInstr
      (fun hr dx dy => hRc (.base hr dx.toHasType dy.toHasType) dx dy) da db

end Silmaril.Isotope.LetCase.Syntactic.OpenCompletenessProofs
