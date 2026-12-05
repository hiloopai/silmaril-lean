module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Region.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Case.Thms

/-! # Proofs: flat CFG code as LetIter code -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical
  (Denotes RegionDenotes labelInject labelObj labelMap unpackLabel packLabel packedLabelInject)
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Positional.Iter (inj injD embedD)

universe u v w h k

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ] {blocks exits : Nat}
  {R : Fin blocks → τ} {D : Fin exits → τ}

theorem Body.toHasType_proof {m : Nat} {γ : BoundCtx τ m} {f : Flat Φ (blocks + exits) m}
    (b : Body Φ (append R D) γ f) : Flat.HasType (append R D) γ f := by
  induction b with
  | br i a => exact .br a.2.toHasType
  | let₁ a _ ih => exact .let₁ a.2.toHasType ih
  | let₂ a _ ih => exact .let₂ a.2.toHasType ih
  | case e _ _ ihl ihr => exact .case e.2.toHasType ihl ihr

variable {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] in
theorem iterPli_unpack {L : List τ} {i : Nat} {A : τ} (hi : At L i A) :
    packedLabelInject M i hi ≫ unpackLabel M L = labelInject M i hi := by
  rw [← LambdaSSA.Semantics.Categorical.labelInject_packLabel_assoc,
    LambdaSSA.Semantics.Categorical.packLabel_unpackLabel, Category.comp_id]

omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] in
theorem iterLabelInject_congr {L : List τ} {i i' : Nat} {A : τ} (e : i = i') (hi : At L i A) (hi' : At L i' A) :
    labelInject M i hi = labelInject M i' hi' := by
  subst e
  rfl

theorem denote_castTm {m : Nat} {β : BoundCtx τ m} {t t' : ITm Empty Φ m} {A : τ} (e : t = t')
    (d : IDer Φ (Ctx.nil : Ctx Empty τ) β t A) :
    LetIter.Semantics.Categorical.denote J M (castTm e d) = LetIter.Semantics.Categorical.denote J M d := by
  subst e
  rfl

omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] in
theorem iterDecode_local (i : Fin (blocks + exits)) (hb : i.val < blocks) :
    packedLabelInject M i.val (append_local (R := R) (D := D) i hb) ≫ coprod.inr ≫
        (M.coprodIso _ _).inv ≫ decodeAll M R D =
      labelInject M i.val (SSA.FiniteSum.at_ofFn (append R D) i) := by
  simp only [decodeAll, Iso.inv_hom_id_assoc, coprod.inr_desc]
  rw [← Category.assoc, iterPli_unpack, LambdaSSA.Semantics.Categorical.labelInject_labelMap]
  rfl

omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] in
theorem iterDecode_exit (i : Fin (blocks + exits)) (hb : ¬ i.val < blocks) :
    packedLabelInject M (i.val - blocks) (append_exit (R := R) (D := D) i hb) ≫ coprod.inl ≫
        (M.coprodIso _ _).inv ≫ decodeAll M R D =
      labelInject M i.val (SSA.FiniteSum.at_ofFn (append R D) i) := by
  simp only [decodeAll, Iso.inv_hom_id_assoc, coprod.inl_desc]
  rw [← Category.assoc, iterPli_unpack, LambdaSSA.Semantics.Categorical.labelInject_labelMap]
  exact iterLabelInject_congr M (by omega) _ _

theorem Body.iterD_denotes_proof {m : Nat} {γ : BoundCtx τ m} {f : Flat Φ (blocks + exits) m}
    (b : Body Φ (append R D) γ f) :
    RegionDenotes J M b.toHasType_proof.erase
      (J.map (contextMap M γ) ≫ LetIter.Semantics.Categorical.denote J M b.iterD ≫
        J.map (decodeAll M R D)) := by
  induction b with
  | br i a =>
    by_cases hb : i.val < blocks
    · have hd : LetIter.Semantics.Categorical.denote J M (Body.iterD (R := R) (D := D) (.br i a)) =
          LetIter.Semantics.Categorical.denote J M (embedD a.2) ≫
            J.map (packedLabelInject M i.val (append_local (R := R) (D := D) i hb) ≫ coprod.inr ≫
              (M.coprodIso _ _).inv) := by
        simp only [Body.iterD, hb, ↓reduceDIte]
        rw [denote_castTm]
        exact (congrArg (· ≫ _) (Positional.Iter.injD_denote J M _ _ _)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (J.map_comp _ _).symm))
      have key : J.map (contextMap M _) ≫ LetIter.Semantics.Categorical.denote J M
            (Body.iterD (R := R) (D := D) (.br i a)) ≫ J.map (decodeAll M R D) =
          (J.map (contextMap M _) ≫ LetCase.Semantics.Categorical.denote J M a.2) ≫
            J.map (labelInject M i.val (SSA.FiniteSum.at_ofFn (append R D) i)) := by
        rw [hd, Positional.Iter.embedD_denote, Category.assoc, Category.assoc, ← J.map_comp,
          Category.assoc, Category.assoc, iterDecode_local M i hb]
      rw [key]
      exact RegionDenotes.br (operandDenotes J M a.2)
    · have hd : LetIter.Semantics.Categorical.denote J M (Body.iterD (R := R) (D := D) (.br i a)) =
          LetIter.Semantics.Categorical.denote J M (embedD a.2) ≫
            J.map (packedLabelInject M (i.val - blocks) (append_exit (R := R) (D := D) i hb) ≫
              coprod.inl ≫ (M.coprodIso _ _).inv) := by
        simp only [Body.iterD, hb, ↓reduceDIte]
        rw [denote_castTm]
        exact (congrArg (· ≫ _) (Positional.Iter.injD_denote J M _ _ _)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (J.map_comp _ _).symm))
      have key : J.map (contextMap M _) ≫ LetIter.Semantics.Categorical.denote J M
            (Body.iterD (R := R) (D := D) (.br i a)) ≫ J.map (decodeAll M R D) =
          (J.map (contextMap M _) ≫ LetCase.Semantics.Categorical.denote J M a.2) ≫
            J.map (labelInject M i.val (SSA.FiniteSum.at_ofFn (append R D) i)) := by
        rw [hd, Positional.Iter.embedD_denote, Category.assoc, Category.assoc, ← J.map_comp,
          Category.assoc, Category.assoc, iterDecode_exit M i hb]
      rw [key]
      exact RegionDenotes.br (operandDenotes J M a.2)
  | @let₁ m' γ' A a t tail ih =>
    have key : J.map (contextMap M _) ≫ LetIter.Semantics.Categorical.denote J M
          (Body.iterD (R := R) (D := D) (.let₁ a tail)) ≫ J.map (decodeAll M R D) =
        LetIter.ProofRelevant.Semantics.Categorical.bind J
          (J.map (contextMap M _) ≫ LetCase.Semantics.Categorical.denote J M a.2)
          (J.map (contextMap M (γ'.snoc A)) ≫ LetIter.Semantics.Categorical.denote J M tail.iterD ≫
            J.map (decodeAll M R D)) := by
      rw [contextMap_bind]
      change J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.bind J
        (LetIter.Semantics.Categorical.denote J M (embedD a.2))
        (J.map _ ≫ LetIter.Semantics.Categorical.denote J M tail.iterD) ≫ _ = _
      rw [Positional.Iter.embedD_denote]
      simp only [LetIter.ProofRelevant.Semantics.Categorical.bind, Category.assoc]
    rw [key]
    exact RegionDenotes.let₁ (operandDenotes J M a.2) ih
  | @let₂ m' γ' A B a t tail ih =>
    have key : J.map (contextMap M _) ≫ LetIter.Semantics.Categorical.denote J M
          (Body.iterD (R := R) (D := D) (.let₂ a tail)) ≫ J.map (decodeAll M R D) =
        LetIter.ProofRelevant.Semantics.Categorical.bind J
          (J.map (contextMap M _) ≫ LetCase.Semantics.Categorical.denote J M a.2)
          (J.map ((𝟙 _) ⊗ₘ (M.productIso _ _).hom) ≫
            J.map (LambdaSSA.Semantics.Categorical.ctxPairIso M _ _ _).hom ≫
              J.map (contextMap M ((γ'.snoc A).snoc B)) ≫ LetIter.Semantics.Categorical.denote J M tail.iterD ≫
                J.map (decodeAll M R D)) := by
      rw [contextMap_bind_pair]
      change J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.bind J
        (LetIter.Semantics.Categorical.denote J M (embedD a.2))
        (J.map _ ≫ J.map _ ≫ LetIter.Semantics.Categorical.denote J M tail.iterD) ≫ _ = _
      rw [Positional.Iter.embedD_denote]
      simp only [LetIter.ProofRelevant.Semantics.Categorical.bind, Category.assoc]
    rw [key]
    exact RegionDenotes.let₂ (operandDenotes J M a.2) ih
  | @case m' γ' A B e l r left right ihl ihr =>
    have key : J.map (contextMap M _) ≫ LetIter.Semantics.Categorical.denote J M
          (Body.iterD (R := R) (D := D) (.case e left right)) ≫ J.map (decodeAll M R D) =
        LetIter.ProofRelevant.Semantics.Categorical.caseWithContext J
          ((J.map (contextMap M _) ≫ LetCase.Semantics.Categorical.denote J M e.2) ≫
            J.map (M.coprodIso _ _).hom)
          (J.map (contextMap M (γ'.snoc A)) ≫ LetIter.Semantics.Categorical.denote J M left.iterD ≫
            J.map (decodeAll M R D))
          (J.map (contextMap M (γ'.snoc B)) ≫ LetIter.Semantics.Categorical.denote J M right.iterD ≫
            J.map (decodeAll M R D)) := by
      rw [contextMap_case]
      change J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.caseWithContext J
        (LetIter.Semantics.Categorical.denote J M (embedD e.2) ≫ J.map _)
        (J.map _ ≫ LetIter.Semantics.Categorical.denote J M left.iterD)
        (J.map _ ≫ LetIter.Semantics.Categorical.denote J M right.iterD) ≫ _ = _
      rw [Positional.Iter.embedD_denote, LetIter.Semantics.Categorical.case_postcomp]
      simp only [Category.assoc]
    rw [key]
    exact RegionDenotes.case (operandDenotes J M e.2) ihl ihr

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
