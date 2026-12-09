module

public import Silmaril.SSA.Isotope.LetCase.Categorical.EnvSubstitution.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Substitution

/-! # Proofs: direct LetCase denotation under environment substitution

The single-context proof of `denote_bsubst_along`, generalized to environment
maps `p : envObj M Γ' δ ⟶ envObj M Γ β` between two free contexts, possibly
over different name universes. A replaced free name must denote `p` followed
by its lookup; a replaced bound index must denote `p` followed by its bound
lookup.
-/

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.dsimp.instances true

namespace Silmaril.Isotope.LetCase.Semantics.Categorical.EnvSubstitutionProofs

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj envSnocIso envPairHom
  freeLookup boundVar boundLookup dropSlot ctxObj boundObj ctxLookup
  bind_pre_map pair_pre_map case_pre_map)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (caseWithContext)
open SubstitutionProofs (dropSlot_free dropSlot_bound envPairHom_expand denote_lift)

section Environment

variable {τ : Type} [TypeFormers τ] {ν ν' : Type} {V : Type*} [Category V]
  [CartesianMonoidalCategory V] [HasFiniteCoproducts V] (M : TypeModel τ V)
  {Γ : Ctx ν τ} {Γ' : Ctx ν' τ}

/-- Extend a cross-context environment map past a new newest slot. -/
def liftMap {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) (A : τ) :
    envObj M Γ' (.snoc δ A) ⟶ envObj M Γ (.snoc β A) :=
  (envSnocIso M Γ' δ A).inv ≫ (p ▷ M.obj A) ≫ (envSnocIso M Γ β A).hom

@[reassoc] theorem snoc_liftMap {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) (A : τ) :
    (envSnocIso M Γ' δ A).hom ≫ liftMap M p A = (p ▷ M.obj A) ≫ (envSnocIso M Γ β A).hom := by
  simp [liftMap]

@[reassoc] theorem liftMap_drop {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) (A : τ) :
    liftMap M p A ≫ dropSlot M β A = dropSlot M δ A ≫ p := by
  simp [liftMap, dropSlot, Category.assoc]

@[reassoc] theorem liftMap_zero {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) (A : τ) :
    liftMap M p A ≫ boundVar M (Γ := Γ) (β := .snoc β A) 0 =
      boundVar M (Γ := Γ') (β := .snoc δ A) 0 := by
  simp only [liftMap, boundVar, envSnocIso, Category.assoc]
  change (α_ _ _ _).inv ≫ (p ▷ M.obj A) ≫ (α_ _ _ _).hom ≫ snd _ _ ≫ snd _ _ =
    snd _ _ ≫ snd _ _
  rw [associator_hom_snd_snd]
  exact (congrArg (fun f => (α_ (ctxObj M Γ') (boundObj M δ) (M.obj A)).inv ≫ f)
    (whiskerRight_snd p (M.obj A))).trans (associator_inv_snd _ _ _)

@[reassoc] theorem liftMap_succ {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) (A : τ) (i : Fin n) :
    liftMap M p A ≫ boundVar M (Γ := Γ) (β := .snoc β A) i.succ =
      dropSlot M δ A ≫ p ≫ boundVar M i := by
  exact (congrArg (fun f => liftMap M p A ≫ f) (dropSlot_bound M β A i).symm).trans
    (liftMap_drop_assoc M p A _)

@[reassoc] theorem liftMap_free {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) (A : τ) :
    liftMap M p A ≫ fst (ctxObj M Γ) (boundObj M (β.snoc A)) =
      dropSlot M δ A ≫ p ≫ fst (ctxObj M Γ) (boundObj M β) := by
  exact (congrArg (fun f => liftMap M p A ≫ f) (dropSlot_free M β A).symm).trans
    (liftMap_drop_assoc M p A _)

@[reassoc] theorem envPair_liftMap {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) (A B : τ) :
    envPairHom M Γ' δ A B ≫ liftMap M (liftMap M p A) B =
      (p ▷ (M.obj A ⊗ M.obj B)) ≫ envPairHom M Γ β A B := by
  rw [envPairHom_expand, envPairHom_expand]
  simp only [liftMap, MonoidalCategory.comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp,
    MonoidalCategory.associator_inv_naturality_left_assoc]

end Environment

section Denotation

variable {τ : Type} [TypeFormers τ] {ν ν' : Type} [DecidableEq ν] [DecidableEq ν']
  {Φ : Type} [HasTy Φ τ] {Γ : Ctx ν τ} {Γ' : Ctx ν' τ}
  {V : Type*} {C : Type*} [Category V] [Category C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

local notation "bindContext" => Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind

omit [DecidableEq ν] [DecidableEq ν'] in
theorem let_transport {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) {A B : τ}
    (f : J.obj (envObj M Γ β) ⟶ J.obj (M.obj A))
    (g : J.obj (envObj M Γ (.snoc β A)) ⟶ J.obj (M.obj B)) :
    bindContext J (J.map p ≫ f)
      (J.map (envSnocIso M Γ' δ A).hom ≫ J.map (liftMap M p A) ≫ g) =
    J.map p ≫ bindContext J f (J.map (envSnocIso M Γ β A).hom ≫ g) := by
  rw [← J.map_comp_assoc, snoc_liftMap, J.map_comp_assoc, bind_pre_map]

omit [DecidableEq ν] [DecidableEq ν'] in
theorem pairLet_transport {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) {A B D : τ}
    (f : J.obj (envObj M Γ β) ⟶ J.obj (M.obj (product A B)))
    (g : J.obj (envObj M Γ (.snoc (.snoc β A) B)) ⟶ J.obj (M.obj D)) :
    bindContext J (J.map p ≫ f)
      (J.map (envObj M Γ' δ ◁ (M.productIso A B).hom) ≫ J.map (envPairHom M Γ' δ A B) ≫
        J.map (liftMap M (liftMap M p A) B) ≫ g) =
    J.map p ≫ bindContext J f
      (J.map (envObj M Γ β ◁ (M.productIso A B).hom) ≫ J.map (envPairHom M Γ β A B) ≫ g) := by
  have exchange : (envObj M Γ' δ ◁ (M.productIso A B).hom) ≫
      (p ▷ (M.obj A ⊗ M.obj B)) =
      (p ▷ M.obj (product A B)) ≫ (envObj M Γ β ◁ (M.productIso A B).hom) := by
    exact MonoidalCategory.whisker_exchange _ _
  rw [← J.map_comp_assoc (envPairHom M Γ' δ A B), envPair_liftMap,
    J.map_comp_assoc, ← J.map_comp_assoc (envObj M Γ' δ ◁ (M.productIso A B).hom),
    exchange, J.map_comp_assoc, bind_pre_map]

omit [DecidableEq ν] [DecidableEq ν'] in
theorem case_transport {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) {A B D : τ}
    (f : J.obj (envObj M Γ β) ⟶ J.obj (M.obj (coprod A B)))
    (l : J.obj (envObj M Γ (.snoc β A)) ⟶ J.obj (M.obj D))
    (r : J.obj (envObj M Γ (.snoc β B)) ⟶ J.obj (M.obj D)) :
    caseWithContext J (J.map p ≫ f ≫ J.map (M.coprodIso A B).hom)
      (J.map (envSnocIso M Γ' δ A).hom ≫ J.map (liftMap M p A) ≫ l)
      (J.map (envSnocIso M Γ' δ B).hom ≫ J.map (liftMap M p B) ≫ r) =
    J.map p ≫ caseWithContext J (f ≫ J.map (M.coprodIso A B).hom)
      (J.map (envSnocIso M Γ β A).hom ≫ l) (J.map (envSnocIso M Γ β B).hom ≫ r) := by
  rw [← J.map_comp_assoc (envSnocIso M Γ' δ A).hom,
    ← J.map_comp_assoc (envSnocIso M Γ' δ B).hom, snoc_liftMap, snoc_liftMap,
    J.map_comp_assoc, J.map_comp_assoc, case_pre_map]

theorem unit_transport' {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    (p : envObj M Γ' δ ⟶ envObj M Γ β) :
    denote J M (Derivation.unit (Φ := Φ) (Γ := Γ') (β := δ)) =
      J.map p ≫ denote J M (Derivation.unit (Φ := Φ) (Γ := Γ) (β := β)) := by
  simp only [denote, ← J.map_comp, ← Category.assoc]
  congr 2
  exact isTerminalTensorUnit.hom_ext _ _

/-- The free-name hypothesis survives one new bound slot. -/
theorem free_up {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m}
    (dρ : ∀ {x : ν} {B : τ}, Γ.lookup x = some B → Derivation Φ Γ' δ (ρ x) B)
    (p : envObj M Γ' δ ⟶ envObj M Γ β)
    (hρ : ∀ {x : ν} {B : τ} (h : Γ.lookup x = some B),
      denote J M (dρ h) = J.map (p ≫ freeLookup M (β := β) x h)) (A : τ)
    {x : ν} {B : τ} (h : Γ.lookup x = some B) :
    denote J M ((dρ h).lift (B := A)) =
      J.map (liftMap M p A ≫ freeLookup M (β := β.snoc A) x h) := by
  rw [denote_lift, hρ h, ← J.map_comp]
  congr 1
  simp only [freeLookup]
  rw [liftMap_free_assoc]

omit [DecidableEq ν] in
theorem bound_up {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {σ : Fin n → Tm ν' Φ m} (s : DerivSubst (Γ := Γ') β δ σ)
    (p : envObj M Γ' δ ⟶ envObj M Γ β)
    (h : ∀ i, denote J M (s i) = J.map (p ≫ boundVar M (Γ := Γ) i)) (A : τ) :
    ∀ i, denote J M (s.up A i) = J.map (liftMap M p A ≫ boundVar M (Γ := Γ) i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg J.map (liftMap_zero M p A).symm
  · change denote J M ((s j).lift (B := A)) =
      J.map (liftMap M p A ≫ boundVar M (Γ := Γ) (β := .snoc β A) j.succ)
    rw [denote_lift, h j, ← J.map_comp, liftMap_succ]

/-- **Environment substitution precomposes the environment map.** -/
theorem denote_substAll_along {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (d : Derivation Φ Γ β t A) :
    ∀ {m : Nat} {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
      (dρ : ∀ {x : ν} {B : τ}, Γ.lookup x = some B → Derivation Φ Γ' δ (ρ x) B)
      (dσ : DerivSubst (Γ := Γ') β δ σ) (p : envObj M Γ' δ ⟶ envObj M Γ β),
      (∀ {x : ν} {B : τ} (h : Γ.lookup x = some B),
        denote J M (dρ h) = J.map (p ≫ freeLookup M (β := β) x h)) →
      (∀ i, denote J M (dσ i) = J.map (p ≫ boundVar M (Γ := Γ) i)) →
        denote J M (d.substAll dρ dσ) = J.map p ≫ denote J M d := by
  induction d with
  | fv h =>
    intro m δ ρ σ dρ dσ p hρ _
    exact (hρ h).trans (J.map_comp _ _)
  | @bv n β i =>
    intro m δ ρ σ dρ dσ p _ hσ
    exact (hσ i).trans (J.map_comp _ _)
  | op _ ih =>
    intro m δ ρ σ dρ dσ p hρ hσ
    simp [Derivation.substAll, denote, ih dρ dσ p hρ hσ, Category.assoc]
  | let₁ _ _ ih ih' =>
    intro m δ ρ σ dρ dσ p hρ hσ
    simp [Derivation.substAll, denote, ih dρ dσ p hρ hσ,
      ih' _ _ _ (free_up J M dρ p hρ _) (bound_up J M dσ p hσ _)]
    exact let_transport J M p _ _
  | unit =>
    intro m δ ρ σ dρ dσ p _ _
    exact unit_transport' J M p
  | pair _ _ ih ih' =>
    intro m δ ρ σ dρ dσ p hρ hσ
    simp [Derivation.substAll, denote, ih dρ dσ p hρ hσ, ih' dρ dσ p hρ hσ, pair_pre_map J,
      Category.assoc]
  | let₂ _ _ ih ih' =>
    intro m δ ρ σ dρ dσ p hρ hσ
    simp [Derivation.substAll, denote, ih dρ dσ p hρ hσ,
      ih' _ _ _ (free_up J M _ _ (free_up J M dρ p hρ _) _)
        (bound_up J M _ _ (bound_up J M dσ p hσ _) _)]
    exact pairLet_transport J M p _ _
  | inl _ ih | inr _ ih | abort _ ih =>
    intro m δ ρ σ dρ dσ p hρ hσ
    simp [Derivation.substAll, denote, ih dρ dσ p hρ hσ, Category.assoc]
  | case _ _ _ ih il ir =>
    intro m δ ρ σ dρ dσ p hρ hσ
    simp [Derivation.substAll, denote, ih dρ dσ p hρ hσ,
      il _ _ _ (free_up J M dρ p hρ _) (bound_up J M dσ p hσ _),
      ir _ _ _ (free_up J M dρ p hρ _) (bound_up J M dσ p hσ _)]
    exact case_transport J M p _ _ _

/-- Closed syntax read in an open context through value maps for its bound
variables precomposes the assembled environment map. -/
theorem denote_substAll_closed {k : Nat} {β₀ : BoundCtx τ k} {t : Tm Empty Φ k} {A : τ}
    (d : Derivation Φ (Ctx.nil : Ctx Empty τ) β₀ t A) {m : Nat} {δ : BoundCtx τ m}
    {σ : Fin k → Tm ν' Φ m} (dσ : DerivSubst (Γ := Γ') β₀ δ σ)
    (q : ∀ i, envObj M Γ' δ ⟶ M.obj (β₀.get i)) (hq : ∀ i, denote J M (dσ i) = J.map (q i)) :
    denote J M (d.substAll (ρ := fun x => x.elim) (fun {x} _ => x.elim) dσ) =
      J.map (lift (toUnit _) (LetIter.Semantics.Categorical.boundTuple M β₀ q)) ≫
        denote J M d := by
  refine denote_substAll_along J M d _ dσ _ (fun {x} _ => x.elim) (fun i => ?_)
  rw [hq i]
  congr 1
  exact ((lift_snd_assoc _ _ _).trans (SubstitutionProofs.boundTuple_lookup M β₀ q i)).symm

end Denotation

end Silmaril.Isotope.LetCase.Semantics.Categorical.EnvSubstitutionProofs
