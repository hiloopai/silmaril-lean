module

public import Silmaril.SSA.HeapSlice.Adjunction
public import Silmaril.SSA.HeapSlice.Names

/-! # Applying the separating function space to heaps -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

variable {A : Type} [DecidableEq A] {X Y Z : Obj A}

/-- Eliminate a heap wand using only the disjointness of heap domains. -/
def applyWand (f : wand X Y) (x : X) (hd : Disjoint ((wand X Y).fp f).dom (X.fp x).dom) : Y :=
  ev X Y (pair f x hd)

@[simp] theorem applyWand_fp (f : wand X Y) (x : X)
    (hd : Disjoint ((wand X Y).fp f).dom (X.fp x).dom) :
    Y.fp (applyWand f x hd) = Heap.union ((wand X Y).fp f) (X.fp x) :=
  (ev X Y).map_fp _

@[simp] theorem applyWand_curry (f : Hom (tensor Z X) Y) (z : Z) (x : X)
    (hd : Disjoint (Z.fp z).dom (X.fp x).dom) :
    applyWand (curry f z) x hd = f (pair z x hd) := rfl

variable [Infinite A]

theorem fp_support (x : X) : supp (𝔸 := A) (X.fp x) ⊆ supp x :=
  supp_map_subset X.fp X.fp_smul x

theorem curry_support (f : Hom (tensor Z X) Y) (z : Z) :
    supp (𝔸 := A) (curry f z) ⊆ supp z :=
  supp_map_subset (curry f) (curry f).map_smul z

end Silmaril.SSA.HeapSlice
