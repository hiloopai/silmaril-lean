module

public import Silmaril.SSA.HeapSlice.Truth
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-! # Direct images of invariant subsets in Neel Krishnaswami's slice (§2.6) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA.Nom CategoryTheory Limits

variable {A W : Type} [Nominal A W] {X Y : Family A W}

namespace Predicate

/-- Direct image computes the range after restricting the source. -/
theorem image_eq_range (P : Predicate X) (f : X ⟶ Y) : P.image f = range (P.incl ≫ f) :=
  ext fun _ => ⟨fun ⟨x, h, e⟩ => ⟨⟨x, h⟩, e⟩, fun ⟨x, e⟩ => ⟨x.val, x.property, e⟩⟩

def rangeFactor (f : X ⟶ Y) : MonoFactorisation f where
  I := (range f).sub
  m := (range f).incl
  e := (range f).factor f (fun x => ⟨x, rfl⟩)
  fac := rfl

/-- The set-theoretic range satisfies the categorical universal property. -/
noncomputable def rangeIsImage (f : X ⟶ Y) : IsImage (rangeFactor f) where
  lift F := liftThrough F.m (range f).incl fun x => by
    obtain ⟨a, h⟩ := x.property
    exact ⟨F.e a, (congr_apply F.fac a).trans h⟩
  lift_fac _ := liftThrough_comp _ _ _

end Predicate

instance : HasImages (Family A W) where
  has_image f := HasImage.mk ⟨_, Predicate.rangeIsImage f⟩

end Silmaril.SSA.HeapSlice
