module

public import Silmaril.SSA.Krishnaswami.Model.Heap.Thms
public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Thms
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Neel Krishnaswami's families over heaps

New formalization of *ssa-v2*, `notes/heap-monad.md` §2.1, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
The category only needs a nominal base. `Obj` specializes it to Krishnaswami's heaps.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA.Nom
open CategoryTheory

/-- A nominal set with an equivariant map into the base. -/
structure Family (A W : Type) [Nominal A W] where
  carrier : Type
  [nominal : Nominal A carrier]
  fp : carrier → W
  fp_smul (π : FinPerm A) (x : carrier) : fp (π • x) = π • fp x

attribute [instance] Family.nominal
attribute [simp] Family.fp_smul

/-- The slice over the pinned heap of numeric and name values. -/
abbrev Obj (A : Type) [DecidableEq A] := Family A (_root_.SSA.Heap A)

variable {A W : Type} [Nominal A W]
instance : CoeSort (Family A W) Type := ⟨Family.carrier⟩

/-- Values with a specific footprint. -/
abbrev Family.fiber (X : Family A W) (h : W) := {x : X // X.fp x = h}

/-- Maps in the slice preserve both the action and the exact footprint. -/
structure Hom (X Y : Family A W) where
  toFun : X → Y
  map_smul (π : FinPerm A) (x : X) : toFun (π • x) = π • toFun x
  map_fp (x : X) : Y.fp (toFun x) = X.fp x

variable {X Y Z : Family A W}
instance : CoeFun (Hom X Y) (fun _ => X → Y) := ⟨Hom.toFun⟩

attribute [simp] Hom.map_smul Hom.map_fp

@[ext] theorem Hom.ext {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; cases funext h; rfl

def Hom.id (X : Family A W) : Hom X X := ⟨fun x => x, fun _ _ => rfl, fun _ => rfl⟩

/-- Composition in diagram order. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x => g (f x), by simp, by simp⟩

instance : Category (Family A W) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : CoeFun (X ⟶ Y) (fun _ => X → Y) := ⟨Hom.toFun⟩

@[simp] theorem id_apply (x : X) : (𝟙 X) x = x := rfl

@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl

end Silmaril.SSA.HeapSlice
