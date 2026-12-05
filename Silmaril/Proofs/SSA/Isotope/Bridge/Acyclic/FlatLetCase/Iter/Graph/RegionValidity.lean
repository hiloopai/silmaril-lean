module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Case.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph

/-! # Proofs: native region validity of compiled flat graphs -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CartesianMonoidalCategory (snd)
open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (RegionDenotes RegionTypingCoherent denoteRegion ctxObj labelObj
  labelInject labelMap unpackLabel packLabel)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj envSnocIso)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Positional.Iter (bvD)

universe u v w h k

local notation "Γ₀" => (Ctx.nil : Ctx Empty _)

namespace RegionValidity

/-- A tensor with an initial object is initial in a distributive Cartesian category. -/
def tensorInitial {V : Type v} [Category.{h} V] [CartesianMonoidalCategory V] [HasBinaryCoproducts V]
    [DistributiveTensor V] (R Z : V) (initial : IsInitial Z) : IsInitial (R ⊗ Z) := by
  have injections : (coprod.inl : R ⊗ Z ⟶ (R ⊗ Z) ⨿ (R ⊗ Z)) = coprod.inr := by
    apply (cancel_mono (DistributiveTensor.leftHom R Z Z)).mp
    rw [DistributiveTensor.inl_leftHom, DistributiveTensor.inr_leftHom,
      initial.hom_ext (coprod.inl : Z ⟶ Z ⨿ Z) coprod.inr]
  refine IsInitial.ofUniqueHom (fun X => snd R Z ≫ initial.to X) (fun X f => ?_)
  let g := snd R Z ≫ initial.to X
  exact (coprod.inl_desc f g).symm.trans
    ((congrArg (fun h => h ≫ coprod.desc f g) injections).trans (coprod.inr_desc f g))

variable {τ : Type u} [TypeFormers τ] {V : Type v} [Category.{h} V]
  [CartesianMonoidalCategory V] [HasFiniteCoproducts V] (M : TypeModel τ V)

theorem labelInject_index {L : LCtx τ} {i j : Nat} (e : i = j) {A : τ} (hi : At L i A) (hj : At L j A) :
    labelInject M i hi = labelInject M j hj := by
  subst e
  rfl

/-- With no blocks, the exit renaming of `decodeAll` is the identity. -/
theorem labelMap_exit_zero {exits : Nat} (R : Fin 0 → τ) (D : Fin exits → τ) :
    labelMap M (ren_exit R D) ≫ eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D)) =
      𝟙 (labelObj M (List.ofFn D)) := by
  apply LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelHom_ext M
  intro i A hi
  rw [LambdaSSA.Semantics.Categorical.labelInject_labelMap_assoc,
    Graph.labelInject_cast M (SSA.FiniteSum.ofFn_append R D) _ (by simpa using hi)]
  exact (labelInject_index M (Nat.zero_add i) _ hi).trans (Category.comp_id _).symm

end RegionValidity

open RegionValidity

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

section Zero

variable {exits c : Nat} {g : FiniteCFG Φ 0 exits c} {β : BoundCtx τ c}
  {R : Fin 0 → τ} {D : Fin exits → τ}

theorem Witness.graphD_denotes_zero_proof [FreydCategory.CentralUnit J] (w : Witness g β R D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) :
    RegionDenotes J M hg
      (J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D))) := by
  have he : Region.HasType β.toList g.entry.erase (List.ofFn R ++ List.ofFn D) :=
    SSA.FiniteSum.ofFn_append R D ▸ w.entry.toHasType.erase
  have hb : ∀ i, Region.HasType (R i :: β.toList) (g.block i).erase (List.ofFn R ++ List.ofFn D) :=
    fun i => i.elim0
  have de := Graph.regionDenotes_labels J M (SSA.FiniteSum.ofFn_append R D) (hr' := he)
    (w.entry.iterD_denotes J M)
  have W := LambdaSSA.Semantics.Categorical.RegionDenotes.cfgZero (J := J) (M := M) (R := R) he hb de
  -- The compiled loop branch starts from the empty packed state.
  have hR : IsInitial (M.obj (packedExitType (List.ofFn R))) := by
    rw [show List.ofFn R = [] from List.ofFn_zero]
    exact M.emptyIsInitial
  have init : IsInitial (J.obj (envObj M Γ₀ β ⊗ M.obj (packedExitType (List.ofFn R)))) :=
    (tensorInitial _ _ hR).isInitialObj J _
  have hL : J.map (envSnocIso M Γ₀ β (packedExitType (List.ofFn D))).hom ≫
      denote J M (bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := packedExitType (List.ofFn D))) =
      J.map (snd (envObj M Γ₀ β) (M.obj (packedExitType (List.ofFn D)))) :=
    (J.map_comp _ _).symm.trans (congrArg J.map (Graph.envSnoc_boundVar M β _))
  obtain ⟨X, hX⟩ : ∃ X, denote J M w.graphD = caseWithContext J
      (denote J M w.entry.iterD ≫ J.map (M.coprodIso _ _).hom)
      (J.map (envSnocIso M Γ₀ β (packedExitType (List.ofFn D))).hom ≫
        denote J M (bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := packedExitType (List.ofFn D)))) X :=
    ⟨_, rfl⟩
  rw [hL] at hX
  let q : M.obj (packedExitType (List.ofFn R)) ⟶ labelObj M (List.ofFn D) :=
    unpackLabel M (List.ofFn R) ≫ labelMap M (ren_local R D) ≫
      eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D))
  have hdec : decodeAll M R D ≫ eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D)) =
      (M.coprodIso _ _).hom ≫ coprod.desc (unpackLabel M (List.ofFn D)) q := by
    simp only [decodeAll, Category.assoc, coprod.desc_comp, q]
    rw [labelMap_exit_zero M R D]
    erw [Category.comp_id]
    rfl
  have key : (J.map (contextMap M β) ≫ denote J M w.entry.iterD ≫ J.map (decodeAll M R D)) ≫
      J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D))) =
      J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D)) := by
    rw [hX, LetIter.Semantics.Categorical.case_postcomp, ← J.map_comp,
      init.hom_ext (X ≫ J.map (unpackLabel M (List.ofFn D))) (J.map (snd _ _ ≫ q)),
      LetIter.Semantics.Categorical.case_return_map]
    simp only [Category.assoc, ← J.map_comp, hdec]
    rfl
  exact key ▸ W

end Zero

section Any

variable {blocks exits c : Nat} {g : FiniteCFG Φ blocks exits c} {β : BoundCtx τ c}
  {R : Fin blocks → τ} {D : Fin exits → τ}

theorem Witness.graphD_denotes_any_proof [FreydCategory.CentralUnit J] (w : Witness g β R D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv))
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) :
    RegionDenotes J M hg
      (J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D))) := by
  cases blocks with
  | zero => exact w.graphD_denotes_zero_proof J M hg
  | succ n => exact w.graphD_denotes J M central

end Any

omit [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] in
/-- The context comparison and the exit decoder are invertible, so they cancel. -/
theorem transport_cancel_proof {c : Nat} {β : BoundCtx τ c} {L : LCtx τ}
    {x y : J.obj (envObj M Γ₀ β) ⟶ J.obj (M.obj (packedExitType L))} :
    J.map (contextMap M β) ≫ x ≫ J.map (unpackLabel M L) =
        J.map (contextMap M β) ≫ y ≫ J.map (unpackLabel M L) ↔ x = y := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have := contextMap_isIso M β
  have e' := (cancel_epi (J.map (contextMap M β))).1 e
  have back : ∀ z : J.obj (envObj M Γ₀ β) ⟶ J.obj (M.obj (packedExitType L)),
      z = (z ≫ J.map (unpackLabel M L)) ≫ J.map (packLabel M L) := fun z => by
    rw [Category.assoc, ← J.map_comp, LambdaSSA.Semantics.Categorical.unpackLabel_packLabel, J.map_id,
      Category.comp_id]
  rw [back x, back y, e']

section Compare

variable {blocks blocks' exits c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx τ c} {R : Fin blocks → τ} {R' : Fin blocks' → τ} {D : Fin exits → τ}

theorem Witness.denoteRegion_eq_iff_proof [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M]
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv))
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D)) :
    denoteRegion J M hg = denoteRegion J M hg' ↔ denote J M w.graphD = denote J M w'.graphD := by
  rw [← (w.graphD_denotes_any_proof J M central hg).eq_denote J M,
    ← (w'.graphD_denotes_any_proof J M central hg').eq_denote J M]
  exact transport_cancel_proof J M

theorem Witness.denote_eq_of_regionDenotes_proof [FreydCategory.CentralUnit J]
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv))
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (agree : ∀ f f', RegionDenotes J M hg f → RegionDenotes J M hg' f' → f = f') :
    denote J M w.graphD = denote J M w'.graphD :=
  (transport_cancel_proof J M).1
    (agree _ _ (w.graphD_denotes_any_proof J M central hg) (w'.graphD_denotes_any_proof J M central hg'))

theorem Witness.regionDenotes_common_proof [FreydCategory.CentralUnit J]
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv))
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (e : denote J M w.graphD = denote J M w'.graphD) :
    ∃ f, RegionDenotes J M hg f ∧ RegionDenotes J M hg' f :=
  ⟨_, w.graphD_denotes_any_proof J M central hg, e ▸ w'.graphD_denotes_any_proof J M central hg'⟩

end Compare

section Classes

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {blocks blocks' exits c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx τ c} {R : Fin blocks → τ} {R' : Fin blocks' → τ} {D : Fin exits → τ}

theorem Witness.regionValidity_iff_proof (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ RepairedCoherentValidity pe w.graphD w'.graphD := by
  constructor
  · intro H V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared pure
    obtain ⟨e, he⟩ := shared (ctxObj M β.toList) (ctxObj M β.toList)
    have central := LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
    exact (w.denoteRegion_eq_iff_proof J M w' central hg hg').1 (H J M coh shared pure)
  · intro H V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared pure
    obtain ⟨e, he⟩ := shared (ctxObj M β.toList) (ctxObj M β.toList)
    have central := LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
    exact (w.denoteRegion_eq_iff_proof J M w' central hg hg').2 (H J M coh shared pure)

end Classes

section FreeCodes

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)

theorem repairedCoherentValidity_iff_freeCodes_proof {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : ITm Empty Φ n} {A : Ty α}
    (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A) :
    RepairedCoherentValidity pe da db ↔
      LetIter.Semantics.Categorical.Syntactic.RepairedLocallySmallValidity pe da db := by
  constructor
  · intro H V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared pure
    have := RegionTypingCoherent.freeCodes (Φ := Φ) J M
    exact H J M coh shared pure
  · intro H V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared pure
    exact H J M coh shared pure

end FreeCodes

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
