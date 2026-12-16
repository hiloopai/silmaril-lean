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

namespace Split

variable {W : Type} [Nominal A W] {R : Split A W} {U V : Family A W}

theorem pair_support (p : R.Pair U V) : supp (𝔸 := A) p ⊆ supp p.fst ∪ supp p.snd :=
  supp_subset fun π h => Pair.ext
    (supp_supports p.fst π fun a k => h a (Finset.mem_union_left _ k))
    (supp_supports p.snd π fun a k => h a (Finset.mem_union_right _ k))

/-- (P3) for application on the compatible domain, including cartesian functions. -/
theorem app_support (f : R.wand U V) (x : U) {w : W} (j : R.rel f.val.fp (U.fp x) w) :
    supp (𝔸 := A) (f.val.app x j) ⊆ supp f ∪ supp x :=
  let p : R.tensor (R.wand U V) U := ⟨f, x, w, j⟩
  (supp_map_subset (R.ev U V) (R.ev U V).map_smul p).trans (pair_support p)

end Split

theorem fp_support (x : X) : supp (𝔸 := A) (X.fp x) ⊆ supp x :=
  supp_map_subset X.fp X.fp_smul x

theorem curry_support (f : Hom (tensor Z X) Y) (z : Z) :
    supp (𝔸 := A) (curry f z) ⊆ supp z :=
  supp_map_subset (curry f) (curry f).map_smul z

end Silmaril.SSA.HeapSlice
