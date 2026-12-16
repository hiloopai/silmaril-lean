module

public import Silmaril.SSA.HeapLocal.LinearHom.Thms

import Silmaril.Proofs.SSA.HeapLocal.BiMaps

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

theorem pull_post (u : Arr b U V) (k : Hom V Y.A) (f : Y ⟶ Z) :
    pull Z u (k.comp (underlying f)) = (pull Y u k).comp (underlying f) :=
  Proofs.pull_post u k f

theorem right_post {k : Hom (tensor U X.A) Y.A} (h : LinearRight U X Y k) (f : Y ⟶ Z) :
    LinearRight U X Z (k.comp (underlying f)) :=
  Proofs.right_post h f

theorem flip_right {k : Hom (tensor X.A U) Z.A} (h : LinearLeft X U Z k) :
    LinearRight U X Z ((swap U X.A).comp k) :=
  Proofs.flip_right h

theorem flip_left {k : Hom (tensor U X.A) Z.A} (h : LinearRight U X Z k) :
    LinearLeft X U Z ((swap X.A U).comp k) :=
  Proofs.flip_left h

theorem pre_left (f : W ⟶ X) {k : Hom (tensor X.A Y.A) Z.A} (h : Bilinear X Y Z k) :
    Bilinear W Y Z ((tensorMap (underlying f) (Hom.id Y.A)).comp k) :=
  Proofs.pre_left f h

theorem flip_bilinear {k : Hom (tensor X.A Y.A) Z.A} (h : Bilinear X Y Z k) :
    Bilinear Y X Z ((swap Y.A X.A).comp k) :=
  Proofs.flip_bilinear h

theorem pre_both {D : Alg A H b} (f : W ⟶ X) (g : D ⟶ Y) {k : Hom (tensor X.A Y.A) Z.A}
    (h : Bilinear X Y Z k) : Bilinear W D Z ((tensorMap (underlying f) (underlying g)).comp k) :=
  Proofs.pre_both f g h

theorem restrict_comp (f : tensorAlg X Y ⟶ Z) (g : Z ⟶ W) :
    restrict (f ≫ g) = (restrict f).comp (underlying g) := rfl

theorem restrict_id (X Y : Alg A H b) : restrict (𝟙 (tensorAlg X Y)) = generators X Y := rfl

noncomputable def both (f : X ⟶ Y) (g : Z ⟶ W) : tensorAlg X Z ⟶ tensorAlg Y W :=
  tensorDesc (pre_both f g (generators_bilinear Y W))

theorem both_fac (f : X ⟶ Y) (g : Z ⟶ W) :
    restrict (both f g) = (tensorMap (underlying f) (underlying g)).comp (generators Y W) :=
  tensor_fac (pre_both f g (generators_bilinear Y W))

theorem both_pre {D : Alg A H b} (f : X ⟶ Y) (g : Z ⟶ W) (k : tensorAlg Y W ⟶ D) :
    restrict (both f g ≫ k) = (tensorMap (underlying f) (underlying g)).comp (restrict k) := by
  rw [restrict_comp, both_fac]; rfl

theorem both_id (X Y : Alg A H b) : both (𝟙 X) (𝟙 Y) = 𝟙 (tensorAlg X Y) :=
  tensor_ext (both_fac (𝟙 X) (𝟙 Y))

theorem both_comp {P Q : Alg A H b} (f : X ⟶ Y) (g : Z ⟶ W) (h : Y ⟶ P) (k : W ⟶ Q) :
    both f g ≫ both h k = both (f ≫ h) (g ≫ k) := by
  apply tensor_ext
  rw [both_pre, both_fac, both_fac]; rfl

noncomputable def exchange (X Y : Alg A H b) : tensorAlg X Y ⟶ tensorAlg Y X :=
  tensorDesc (flip_bilinear (generators_bilinear Y X))

theorem exchange_fac (X Y : Alg A H b) :
    restrict (exchange X Y) = (swap X.A Y.A).comp (generators Y X) :=
  tensor_fac (flip_bilinear (generators_bilinear Y X))

theorem exchange_pre (k : tensorAlg Y X ⟶ Z) :
    restrict (exchange X Y ≫ k) = (swap X.A Y.A).comp (restrict k) := by
  rw [restrict_comp, exchange_fac]; rfl

theorem exchange_twice (X Y : Alg A H b) : exchange X Y ≫ exchange Y X = 𝟙 _ := by
  apply tensor_ext
  rw [exchange_pre, exchange_fac]; rfl

theorem exchange_natural (f : X ⟶ Y) (g : Z ⟶ W) :
    both f g ≫ exchange Y W = exchange X Z ≫ both g f := by
  apply tensor_ext
  rw [both_pre, exchange_pre, exchange_fac, both_fac]; rfl

noncomputable def braid (X Y : Alg A H b) : tensorAlg X Y ≅ tensorAlg Y X where
  hom := exchange X Y
  inv := exchange Y X
  hom_inv_id := exchange_twice X Y
  inv_hom_id := exchange_twice Y X

theorem closed_natural (f : W ⟶ X) (k : tensorAlg X Y ⟶ Z) :
    closedEquiv W Y Z (both f (𝟙 Y) ≫ k) = f ≫ closedEquiv X Y Z k :=
  untranspose_injective (both_pre f (𝟙 Y) k)

noncomputable def tensorWith (Y : Alg A H b) : Alg A H b ⥤ Alg A H b where
  obj X := tensorAlg X Y
  map f := both f (𝟙 Y)
  map_id X := both_id X Y
  map_comp f g := by rw [both_comp, Category.id_comp]

noncomputable def internalHom (Y : Alg A H b) : Alg A H b ⥤ Alg A H b :=
  Adjunction.rightAdjointOfEquiv (F := tensorWith Y) (fun X Z => closedEquiv X Y Z)
    (fun _ _ _ f k => closed_natural f k)

/-- Tensoring a heap algebra on the right is left adjoint to the linear heap wand. -/
noncomputable def tensorAdjunction (Y : Alg A H b) : tensorWith Y ⊣ internalHom Y :=
  Adjunction.adjunctionOfEquivRight (F := tensorWith Y) (fun X Z => closedEquiv X Y Z)
    (fun _ _ _ f k => closed_natural f k)

end Silmaril.SSA.HeapLocal.Algebra
