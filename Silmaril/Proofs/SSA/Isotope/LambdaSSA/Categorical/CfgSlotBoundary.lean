module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.CfgReadback.SlotMaps.Boundary.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.CfgReadback.SlotMaps.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Restriction.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Labels.Thms

/-! # Coordinates of the finite state map on an ordered boundary -/

public section

universe u u₁ v₁

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.CfgSlotBoundary

open Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel)

variable {V : Type u₁} [Category.{v₁} V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V]
  {κ : Type u} (M : TypeModel (Ty κ) V) {n : Nat} {P Q : Fin n → Ty κ}

private theorem local_look (P : Fin n → Ty κ) (i : Fin n) : At (List.ofFn P) i (P i) :=
  by simp [At, i.isLt]

private theorem merge_split (P : Fin n → Ty κ) (L : LCtx (Ty κ)) :
    mergeLabels M P L ≫ labelAppendSplit M (List.ofFn P) L = 𝟙 _ := by
  apply coprod.hom_ext
  · rw [mergeLabels, Category.comp_id, coprod.inl_desc_assoc]
    apply labelHom_ext M
    intro i A h
    rw [labelInject_labelMap_assoc, labelAppendSplit_exit]
  · rw [mergeLabels, Category.comp_id, coprod.inr_desc_assoc]
    apply labelHom_ext M
    intro i A h
    have lt : i < n := by simpa using (List.getElem?_eq_some_iff.mp h).1
    let j : Fin n := ⟨i, lt⟩
    have eq : P j = A := Option.some.inj ((local_look P j).symm.trans h)
    subst A
    change labelInject M j (local_look P j) ≫ _ = _
    rw [labelInject_labelMap_assoc]
    exact labelAppendSplit_local M P L j _ _

theorem split_along (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) {K W : LCtx (Ty κ)}
    (out : labelObj M K ⟶ labelObj M W) :
    mapSlotBoundaryAlong M slot out ≫ labelAppendSplit M (List.ofFn Q) W =
      labelAppendSplit M (List.ofFn P) K ≫ coprod.map out (mapSlotLabels M slot) := by
  simp only [mapSlotBoundaryAlong, Category.assoc, merge_split, Category.comp_id]

theorem local_along (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) {K W : LCtx (Ty κ)}
    (out : labelObj M K ⟶ labelObj M W) (i : Fin n)
    (hi : At (List.ofFn P ++ K) i (P i)) (hj : At (List.ofFn Q ++ W) i (Q i)) :
    labelInject M i hi ≫ mapSlotBoundaryAlong M slot out = slot i ≫ labelInject M i hj := by
  rw [mapSlotBoundaryAlong, ← Category.assoc, labelAppendSplit_local M P K i hi (local_look P i),
    Category.assoc, ← Category.assoc coprod.inr, coprod.inr_map, Category.assoc,
    mapSlotLabels_inject_assoc M slot i (local_look P i) (local_look Q i),
    mergeLabels, coprod.inr_desc, labelInject_labelMap]
  rfl

theorem exit_along (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) {K W : LCtx (Ty κ)}
    (out : labelObj M K ⟶ labelObj M W) {i : Nat} {A B : Ty κ}
    (hi : At K i A) (hj : At W i B) (payload : M.obj A ⟶ M.obj B)
    (coord : labelInject M i hi ≫ out = payload ≫ labelInject M i hj)
    (hp : At (List.ofFn P ++ K) (n+i) A) (hq : At (List.ofFn Q ++ W) (n+i) B) :
    labelInject M (n+i) hp ≫ mapSlotBoundaryAlong M slot out = payload ≫ labelInject M (n+i) hq := by
  rw [mapSlotBoundaryAlong, ← Category.assoc, labelAppendSplit_exit M P K hi,
    Category.assoc, ← Category.assoc coprod.inl, coprod.inl_map]
  have shifted := congrArg (fun f => f ≫ coprod.inl ≫ mergeLabels M Q W) coord
  simp only [Category.assoc] at shifted ⊢
  rw [shifted, mergeLabels, coprod.inl_desc, labelInject_labelMap]

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.CfgSlotBoundary
