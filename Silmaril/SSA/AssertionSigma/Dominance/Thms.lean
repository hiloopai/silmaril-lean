module

public import Silmaril.SSA.AssertionSigma.Dominance.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Dominance

/-! # The category of partial maps with open domain -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B E F : PSh C}

theorem open_comp (p : D.Map A B) (q : D.Map B E) {i : C} (x : A.obj (op i)) :
    D.Open ((p.toPartialGraph.comp q.toPartialGraph).domain x) :=
  Proofs.open_comp p q x

def Map.comp (p : D.Map A B) (q : D.Map B E) : D.Map A E :=
  ⟨p.toPartialGraph.comp q.toPartialGraph, open_comp p q⟩

@[simp] theorem ofHom_comp_val (f : A ⟶ B) (q : D.Map B E) (i : C) (x : A.obj (op i)) :
    ((D.ofHom f).comp q).val i x = q.val i (f.app (op i) x) := by
  ext z
  simp [Map.comp, ofHom, PartialGraph.comp]

@[simp] theorem id_comp (q : D.Map A B) : (D.ofHom (𝟙 A)).comp q = q := by
  ext i x y
  simp

@[simp] theorem comp_id (p : D.Map A B) : p.comp (D.ofHom (𝟙 B)) = p := by
  ext i x y
  simp [Map.comp, ofHom, PartialGraph.comp]

theorem comp_assoc (p : D.Map A B) (q : D.Map B E) (r : D.Map E F) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  ext i x z
  exact ⟨fun ⟨w, ⟨y, a, b⟩, c⟩ => ⟨y, a, w, b, c⟩, fun ⟨y, a, w, b, c⟩ => ⟨w, ⟨y, a, b⟩, c⟩⟩

theorem ofHom_comp (D : Dominance C) (f : A ⟶ B) (g : B ⟶ E) :
    D.ofHom (f ≫ g) = (D.ofHom f).comp (D.ofHom g) := by
  ext i x z
  rw [ofHom_comp_val]
  rfl

/-- Presheaves with D-open partial maps as morphisms. -/
structure Partial (D : Dominance C) where
  obj : PSh C

instance : Category D.Partial where
  Hom A B := D.Map A.obj B.obj
  id A := D.ofHom (𝟙 A.obj)
  comp := Map.comp
  id_comp := id_comp
  comp_id := comp_id
  assoc := comp_assoc

/-- Embed total presheaf maps. -/
def inclusion (D : Dominance C) : PSh C ⥤ D.Partial where
  obj A := ⟨A⟩
  map := D.ofHom
  map_id _ := rfl
  map_comp := D.ofHom_comp

end Silmaril.SSA.AssertionSigma.Dominance
