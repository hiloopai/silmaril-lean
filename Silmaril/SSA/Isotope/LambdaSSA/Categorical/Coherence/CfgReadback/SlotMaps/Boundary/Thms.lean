module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.CfgSlotBoundary

/-! # Coordinates of the finite state map on an ordered boundary -/

public section

universe u u₁ v₁

namespace Silmaril.Isotope.LambdaSSA.Semantics.Categorical

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel)

variable {V : Type u₁} [Category.{v₁} V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V]
  {κ : Type u} (M : TypeModel (Ty κ) V) {n : Nat} {P Q : Fin n → Ty κ}

/-- Splitting the mapped boundary exposes the local and outward maps. -/
theorem mapSlotBoundaryAlong_split (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) {K W : LCtx (Ty κ)}
    (out : labelObj M K ⟶ labelObj M W) :
    mapSlotBoundaryAlong M slot out ≫ labelAppendSplit M (List.ofFn Q) W =
      labelAppendSplit M (List.ofFn P) K ≫ coprod.map out (mapSlotLabels M slot) :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.CfgSlotBoundary.split_along M slot out

theorem mapSlotBoundaryAlong_local (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) {K W : LCtx (Ty κ)}
    (out : labelObj M K ⟶ labelObj M W) (i : Fin n)
    (hi : At (List.ofFn P ++ K) i (P i)) (hj : At (List.ofFn Q ++ W) i (Q i)) :
    labelInject M i hi ≫ mapSlotBoundaryAlong M slot out = slot i ≫ labelInject M i hj :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.CfgSlotBoundary.local_along M slot out i hi hj

/-- Pass the outward payload map through the local label prefix. -/
theorem mapSlotBoundaryAlong_exit (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) {K W : LCtx (Ty κ)}
    (out : labelObj M K ⟶ labelObj M W) {i : Nat} {A B : Ty κ}
    (hi : At K i A) (hj : At W i B) (payload : M.obj A ⟶ M.obj B)
    (coord : labelInject M i hi ≫ out = payload ≫ labelInject M i hj)
    (hp : At (List.ofFn P ++ K) (n+i) A) (hq : At (List.ofFn Q ++ W) (n+i) B) :
    labelInject M (n+i) hp ≫ mapSlotBoundaryAlong M slot out = payload ≫ labelInject M (n+i) hq :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.CfgSlotBoundary.exit_along M slot out hi hj payload coord hp hq

/-- Splitting after the boundary map gives the indexed state map and the same exits. -/
theorem mapSlotBoundary_split (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) (L : LCtx (Ty κ)) :
    mapSlotBoundary M slot L ≫ labelAppendSplit M (List.ofFn Q) L =
      labelAppendSplit M (List.ofFn P) L ≫ coprod.map (𝟙 _) (mapSlotLabels M slot) :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.CfgSlotBoundary.split_along M slot (𝟙 (labelObj M L))

theorem mapSlotBoundary_local (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) (L : LCtx (Ty κ)) (i : Fin n)
    (hi : At (List.ofFn P ++ L) i (P i)) (hj : At (List.ofFn Q ++ L) i (Q i)) :
    labelInject M i hi ≫ mapSlotBoundary M slot L = slot i ≫ labelInject M i hj :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.CfgSlotBoundary.local_along M slot (𝟙 (labelObj M L)) i hi hj

theorem mapSlotBoundary_exit (slot : ∀ i, M.obj (P i) ⟶ M.obj (Q i)) (L : LCtx (Ty κ)) {i : Nat} {A : Ty κ}
    (hi : At L i A) (hp : At (List.ofFn P ++ L) (n + i) A) (hq : At (List.ofFn Q ++ L) (n + i) A) :
    labelInject M (n + i) hp ≫ mapSlotBoundary M slot L = labelInject M (n + i) hq := by
  simpa only [mapSlotBoundary, Category.id_comp] using
    mapSlotBoundaryAlong_exit M slot (𝟙 (labelObj M L)) hi hi (𝟙 (M.obj A)) (by simp) hp hq

end Silmaril.Isotope.LambdaSSA.Semantics.Categorical
