module

public import Silmaril.SSA.HeapSlice.BaseChange

/-!
# Dependent product of nominal families

Sections in a fibre must have finite support under conjugation. The
right adjoint is a subfamily of the cartesian exponential.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

namespace BaseChange

variable {A B W : Type} [Nominal A B] [Nominal A W] (f : nominalSet A B ⟶ nominalSet A W)
  (X : Family A W) (Y : Family A B)

abbrev source := push f (base A B)

/-- In addition to preserving the footprint in `W`, a section must return
an element of the original fibre at each argument in `B`. -/
def sections : Predicate (exponential (source f) (push f Y)) where
  holds u := ∀ b w (h : (diagonal A W).rel u.val.fp (f b) w), Y.fp (u.val.app b h) = b
  rename π u k b w h := by
    change Y.fp ((π • u.val).app b _) = b
    erw [Split.Arrow.smul_app, Y.fp_smul, k, smul_inv_smul]

abbrev prod := (sections f Y).sub

/-- Exchange the base point and the parameter. -/
def flip : product X (source f) ≅ push f (pull f X) where
  hom := ⟨fun p => ⟨p.snd, p.fst, p.fp, p.join.2, p.join.1⟩,
    fun _ _ => rfl, fun p => p.join.2⟩
  inv := ⟨fun p => ⟨p.snd, p.fst, p.fp, p.join.2, p.join.1⟩,
    fun _ _ => rfl, fun p => p.join.1.symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {X Y}

def into (k : pull f X ⟶ Y) : X ⟶ prod f Y :=
  (sections f Y).factor ((diagonal A W).curry ((flip f X).hom ≫ (sigma f).map k))
    (fun x b w h => Hom.map_fp k ⟨b, x, w, h.2, h.1⟩)

def outOf (u : X ⟶ prod f Y) : pull f X ⟶ Y :=
  let k := (flip f X).inv ≫ (diagonal A W).uncurry (u ≫ (sections f Y).incl)
  ⟨k, Hom.map_smul k, fun p => (u p.snd).property p.fst p.fp _⟩

theorem from_into (k : pull f X ⟶ Y) : outOf f (into f k) = k := rfl

theorem into_from (u : X ⟶ prod f Y) : into f (outOf f u) = u :=
  Hom.ext fun x => Subtype.ext (Subtype.ext (Split.Arrow.ext (Hom.map_fp u x).symm
    (fun _ _ _ _ => rfl)))

variable (X Y)

def prodEquiv : (pull f X ⟶ Y) ≃ (X ⟶ prod f Y) where
  toFun := into f
  invFun := outOf f
  left_inv := from_into f
  right_inv := into_from f

theorem prod_natural (X' X : Family A W) (Y : Family A B) (g : X' ⟶ X) (k : pull f X ⟶ Y) :
    prodEquiv f X' Y ((reindex f).map g ≫ k) = g ≫ prodEquiv f X Y k :=
  Hom.ext fun x => Subtype.ext (Subtype.ext (Split.Arrow.ext (Hom.map_fp g x).symm
    (fun _ _ _ _ => congrArg k (Split.Pair.ext rfl rfl))))

/-- Dependent product along an equivariant base map. -/
@[implicit_reducible] def pi : Family A B ⥤ Family A W :=
  Adjunction.rightAdjointOfEquiv (F := reindex f) (prodEquiv f) (prod_natural f)

def prodAdjunction : reindex f ⊣ pi f :=
  Adjunction.adjunctionOfEquivRight (F := reindex f) (prodEquiv f) (prod_natural f)

end BaseChange
end Silmaril.SSA.HeapSlice
