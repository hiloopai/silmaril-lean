module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Coherence.Defs
public import Silmaril.Raw.SSA.Isotope.LetIter.LocallyNameless.Refinement

/-! # Proofs: refinement soundness in ordered strong Elgot Freyd models -/

public section

universe u₁ u₂ v₁ v₂ u v w r

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.LocallyNameless
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical
  (extend bind pair retainedContext caseWithContext retainLeft contextualLoop)

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] [∀ X Y : C, Preorder (X ⟶ Y)]
  (J : V ⥤ C) [StrongElgotFreydCategory J] (L : Laws C)

include L

theorem extend_mono_proof {R A : V} {f f' : J.obj R ⟶ J.obj A} (h : f ≤ f') : extend J f ≤ extend J f' := by
  unfold extend PremonoidalCategory.leftTensor
  exact L.comp_mono le_rfl (L.comp_mono le_rfl
    (L.comp_mono (L.comp_mono le_rfl (L.whiskerLeft_mono _ h)) le_rfl))

theorem bind_mono_proof {R A B : V} {f f' : J.obj R ⟶ J.obj A} {g g' : J.obj (R ⊗ A) ⟶ J.obj B}
    (hf : f ≤ f') (hg : g ≤ g') : bind J f g ≤ bind J f' g' :=
  L.comp_mono (extend_mono_proof J L hf) hg

theorem pair_mono_proof {R A B : V} {f f' : J.obj R ⟶ J.obj A} {g g' : J.obj R ⟶ J.obj B}
    (hf : f ≤ f') (hg : g ≤ g') : pair J f g ≤ pair J f' g' :=
  bind_mono_proof J L hf (bind_mono_proof J L (L.comp_mono le_rfl hg) le_rfl)

theorem caseWithContext_mono_proof {R A B D : V} {e e' : J.obj R ⟶ J.obj (A ⨿ B)}
    {l l' : J.obj (R ⊗ A) ⟶ J.obj D} {r r' : J.obj (R ⊗ B) ⟶ J.obj D}
    (he : e ≤ e') (hl : l ≤ l') (hr : r ≤ r') :
    caseWithContext J e l r ≤ caseWithContext J e' l' r' :=
  bind_mono_proof J L he (L.comp_mono le_rfl (L.comp_mono le_rfl (L.desc_mono hl hr)))

theorem retainLeft_mono_proof {R X Y : V} {f f' : J.obj X ⟶ J.obj Y} (h : f ≤ f') :
    retainLeft J (R := R) f ≤ retainLeft J (R := R) f' := by
  unfold retainLeft PremonoidalCategory.leftTensor
  exact L.comp_mono le_rfl (L.comp_mono (L.comp_mono le_rfl (L.whiskerLeft_mono _ h)) le_rfl)

/-- Monotonicity of contextual iteration in its body is a consequence of the
four laws, through `retainLeft_mono_proof` and `iterate_mono`. -/
theorem contextualLoop_mono_proof {R A B : V} {f f' : J.obj (R ⊗ A) ⟶ J.obj (B ⨿ A)} (h : f ≤ f') :
    contextualLoop J f ≤ contextualLoop J f' := by
  unfold contextualLoop
  exact L.comp_mono (L.iterate_mono (L.comp_mono le_rfl (L.comp_mono (retainLeft_mono_proof J L h) le_rfl)))
    le_rfl

variable {τ : Type u} [TypeFormers τ] (M : TypeModel τ V)
  {ν : Type w} [DecidableEq ν] {Φ : Type v} [HasTy Φ τ] [InstructionModel J M Φ]
  {ε : Type r} [HasEff Φ ε]

/-- **Refinement soundness.** In an ordered model, with typing coherence,
equational soundness and sound primitive refinements, every derivable LetIter
refinement holds between the denotations of all derivations of its sides. -/
theorem denote_le_of_refinement_proof {pe : ε} {Γ : Ctx ν τ} {R : TypedRelation ν Φ τ}
    (coh : TypingCoherent (ν := ν) J M Φ)
    (hEq : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, Equiv pe Γ β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da = denote J M db)
    (hR : ∀ {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}, R β a b A →
      ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (h : Refinement pe Γ R β a b A) :
    ∀ (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A), denote J M da ≤ denote J M db := by
  induction h with
  | equiv h => exact fun da db => le_of_eq (hEq h da db)
  | primitive h _ _ => exact hR h
  | trans h k ih ik =>
    intro da dc
    obtain ⟨db⟩ := Derivation.ofHasType h.hasType.2
    exact le_trans (ih da db) (ik db dc)
  | op h0 ih0 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    rw [coh da (.op d0), coh db (.op d0')]
    exact L.comp_mono (ih0 d0 d0') le_rfl
  | let₁ h0 h1 ih0 ih1 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    obtain ⟨d1⟩ := Derivation.ofHasType h1.hasType.1
    obtain ⟨d1'⟩ := Derivation.ofHasType h1.hasType.2
    rw [coh da (.let₁ d0 d1), coh db (.let₁ d0' d1')]
    exact bind_mono_proof J L (ih0 d0 d0') (L.comp_mono le_rfl (ih1 d1 d1'))
  | pair h0 h1 ih0 ih1 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    obtain ⟨d1⟩ := Derivation.ofHasType h1.hasType.1
    obtain ⟨d1'⟩ := Derivation.ofHasType h1.hasType.2
    rw [coh da (.pair d0 d1), coh db (.pair d0' d1')]
    exact L.comp_mono (pair_mono_proof J L (ih0 d0 d0') (ih1 d1 d1')) le_rfl
  | let₂ h0 h1 ih0 ih1 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    obtain ⟨d1⟩ := Derivation.ofHasType h1.hasType.1
    obtain ⟨d1'⟩ := Derivation.ofHasType h1.hasType.2
    rw [coh da (.let₂ d0 d1), coh db (.let₂ d0' d1')]
    exact bind_mono_proof J L (ih0 d0 d0') (L.comp_mono le_rfl (L.comp_mono le_rfl (ih1 d1 d1')))
  | inl h0 ih0 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    rw [coh da (.inl d0), coh db (.inl d0')]
    exact L.comp_mono (ih0 d0 d0') le_rfl
  | inr h0 ih0 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    rw [coh da (.inr d0), coh db (.inr d0')]
    exact L.comp_mono (ih0 d0 d0') le_rfl
  | case h0 h1 h2 ih0 ih1 ih2 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    obtain ⟨d1⟩ := Derivation.ofHasType h1.hasType.1
    obtain ⟨d1'⟩ := Derivation.ofHasType h1.hasType.2
    obtain ⟨d2⟩ := Derivation.ofHasType h2.hasType.1
    obtain ⟨d2'⟩ := Derivation.ofHasType h2.hasType.2
    rw [coh da (.case d0 d1 d2), coh db (.case d0' d1' d2')]
    exact caseWithContext_mono_proof J L (L.comp_mono (ih0 d0 d0') le_rfl) (L.comp_mono le_rfl (ih1 d1 d1'))
      (L.comp_mono le_rfl (ih2 d2 d2'))
  | abort h0 ih0 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    rw [coh da (.abort d0), coh db (.abort d0')]
    exact L.comp_mono (ih0 d0 d0') le_rfl
  | iter h0 h1 ih0 ih1 =>
    intro da db
    obtain ⟨d0⟩ := Derivation.ofHasType h0.hasType.1
    obtain ⟨d0'⟩ := Derivation.ofHasType h0.hasType.2
    obtain ⟨d1⟩ := Derivation.ofHasType h1.hasType.1
    obtain ⟨d1'⟩ := Derivation.ofHasType h1.hasType.2
    rw [coh da (.iter d0 d1), coh db (.iter d0' d1')]
    exact bind_mono_proof J L (ih0 d0 d0')
      (contextualLoop_mono_proof J L (L.comp_mono le_rfl (L.comp_mono (ih1 d1 d1') le_rfl)))

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered
