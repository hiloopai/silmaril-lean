module

public import Silmaril.SSA.HeapSlice.Monoidal
public import Silmaril.SSA.HeapSlice.Currying
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# The heap slice is symmetric monoidal closed

New proof of Neel Krishnaswami, *ssa-v2*, `notes/heap-monad.md` §2.4.
The right tensor adjunction has evaluation as counit. Braiding gives
Mathlib's left tensor convention for `MonoidalClosed`.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

open MonoidalCategory

namespace Split

variable {A W : Type} [Nominal A W] (R : Split A W) (X : Family A W)

/-- Tensor on the right by the argument object. -/
@[implicit_reducible] def times : Family A W ⥤ Family A W where
  obj Z := R.tensor Z X
  map f := R.map f (Hom.id X)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem homEquiv_natural (Z' Z Y : Family A W) (k : Z' ⟶ Z) (f : (R.times X).obj Z ⟶ Y) :
    R.homEquiv X Z' Y ((R.times X).map k ≫ f) = k ≫ R.homEquiv X Z Y f :=
  R.curry_natural k f

/-- Right adjoint on objects and arrows. -/
@[implicit_reducible] def internalHom : Family A W ⥤ Family A W :=
  Adjunction.rightAdjointOfEquiv (F := R.times X) (R.homEquiv X) (R.homEquiv_natural X)

def adjunction : R.times X ⊣ R.internalHom X :=
  Adjunction.adjunctionOfEquivRight (F := R.times X) (R.homEquiv X) (R.homEquiv_natural X)

theorem counit_eval (Y : Family A W) : (R.adjunction X).counit.app Y = R.ev X Y := rfl

theorem map_post {Y Z : Family A W} (f : Y ⟶ Z) :
    (R.internalHom X).map f = R.curry ((R.ev X Y).comp f) := rfl

/-- Closure for any nominal partial commutative monoid. -/
@[instance_reducible] noncomputable def Monoid.closed {R : Split A W} (M : R.Monoid) :
    @MonoidalClosed (Family A W) _ M.monoidal := by
  letI := M.monoidal
  letI := M.symmetric
  exact ⟨fun Y => ⟨R.internalHom Y, (R.adjunction Y).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight Y).symm⟩⟩

end Split

variable {A W : Type} [NomSepAlg A W] (X : Family A W)

abbrev internalHom := (separation A W).internalHom X

def adjunction : tensorRight X ⊣ internalHom X := (separation A W).adjunction X

theorem counit_eval (Y : Family A W) : (adjunction X).counit.app Y = ev X Y := rfl

noncomputable instance closed : MonoidalClosed (Family A W) := (laws A W).closed

end Silmaril.SSA.HeapSlice
