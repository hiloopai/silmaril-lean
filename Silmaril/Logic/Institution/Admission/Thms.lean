module

public import Silmaril.Logic.Institution.Admission.Defs
public import Silmaril.Logic.Institution.Morphism

@[expose] public section

namespace Silmaril.Logic.Institution.Admission

open CategoryTheory

universe u
variable {α : Type u}

@[simp] theorem reduct_val {A B : Predicate α} (h : A ≤ B) (M : A) :
    (reduct h M).val = M.val := rfl

/-- The original and reduced model satisfy the same candidate predicates. -/
theorem satisfaction {A B : (Predicate α)ᵒᵖ} (f : A ⟶ B) (M : (room B.unop).Mod)
    (φ : Predicate α) :
    (room B.unop).Sat M φ ↔ (room A.unop).Sat ((corridor f).mod.obj M) φ := Iff.rfl

@[simp] theorem corridor_id (A : (Predicate α)ᵒᵖ) : corridor (𝟙 A) = 𝟙 (room A.unop) :=
  Corridor.ext rfl (Discrete.functor_ext (fun _ => rfl))

@[simp] theorem corridor_comp {A B C : (Predicate α)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) :
    corridor (f ≫ g) = corridor f ≫ corridor g :=
  Corridor.ext rfl (Discrete.functor_ext (fun _ => rfl))

/-- The signature functor for the institution of admitted candidates. -/
def toRooms (α : Type u) : (Predicate α)ᵒᵖ ⥤ Room.{u, u, u} where
  obj A := room A.unop
  map := corridor
  map_id := corridor_id
  map_comp := corridor_comp

/-- The admission institution over a single common candidate domain. -/
def institution (α : Type u) : Inst.{u, u, u, u, u} where
  Sign := (Predicate α)ᵒᵖ
  I := toRooms α

end Silmaril.Logic.Institution.Admission
