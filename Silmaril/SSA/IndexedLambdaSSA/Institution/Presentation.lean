module

public import Silmaril.SSA.IndexedProducts.Institution

/-! # Change the sentence presentation of an existing institution -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Institution

open CategoryTheory Silmaril.Logic.Institution

universe u v s m n

variable {Sign : Type u} [Category.{v} Sign] (I : Sign ⥤ Room.{s,m,n})
    {E : Sign → Type s} (e : ∀ X, E X ≃ (I.obj X).Sen)

/-- Keep all models, morphisms and the native satisfaction test. -/
def room (X : Sign) : Room.{s,m,n} :=
  ⟨E X, (I.obj X).Mod, fun M a => (I.obj X).Sat M (e X a)⟩

def roomIso (X : Sign) : room I e X ≅ I.obj X :=
  IndexedProducts.roomIso (e X) (Iso.refl _) (fun _ _ => Iff.rfl)

/-- Conjugate the existing signature action by the two sentence translations. -/
def present : Sign ⥤ Room.{s,m,n} :=
  I.copyObj (room I e) (fun X => (roomIso I e X).symm)

def toBinary : present I e ≅ I :=
  (I.isoCopyObj (room I e) (fun X => (roomIso I e X).symm)).symm

theorem map_expand {X Y : Sign} (f : X ⟶ Y) (a : E X) :
    e Y (((present I e).map f).sen a) = (I.map f).sen (e X a) :=
  (e Y).apply_symm_apply _

theorem reduct {X Y : Sign} (f : X ⟶ Y) :
    ((present I e).map f).mod = (I.map f).mod := rfl

theorem satisfaction {X : Sign} (M : (I.obj X).Mod) (a : E X) :
    ((present I e).obj X).Sat M a ↔ (I.obj X).Sat M (e X a) := Iff.rfl

end Silmaril.SSA.IndexedLambdaSSA.Institution
