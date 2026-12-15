module

public import Silmaril.SSA.IndexedProducts.Endpoints
public import Mathlib.CategoryTheory.HomCongr
import Silmaril.Proofs.SSA.IndexedProducts.Endpoints

/-!
# Comparing categorical arrows with mixed endpoints

Endpoint conversion is contravariant at the source and covariant at the
target. Composition cancels the intermediate representation change.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Categorical

open CategoryTheory

universe u v w
variable {C : Type u} [Category.{v} C] {α : Type w} {p : Profile}

theorem endpointIso_trans (L K N : Layout p C) (t : Shape p α) :
    endpointIso L K t ≪≫ endpointIso K N t = endpointIso L N t :=
  Silmaril.Proofs.SSA.IndexedProducts.endpointIso_trans L K N t

theorem binaryEndpoint (B : BinaryChoices C) (t : Shape p α) (ρ : α → C) :
    (endpoint (binaryLayout B) t).obj ρ = Ty.fold B.algebra ρ t.expand :=
  (Silmaril.Proofs.SSA.IndexedProducts.binaryEndpoint B t ρ).trans
    (Shape.eval_expand B.algebra ρ t).symm

/-- A raw endpoint checked against the binary interface. -/
structure Port (p : Profile) (T : Ty α) where
  tree : Shape p α
  typeOf : tree.expand = T

namespace Port

variable {T : Ty α}

def quote (p : Profile) (T : Ty α) : Port p T :=
  ⟨Shape.quote p T, Shape.expand_quote p T⟩

def obj (a : Port p T) (L : Layout p C) (ρ : α → C) := (endpoint L a.tree).obj ρ

/-- Use the canonical change of layout, then transport along the checked expansion. -/
def iso (a : Port p T) (B : BinaryChoices C) (L : Layout p C) (ρ : α → C) :
    a.obj L ρ ≅ Ty.fold B.algebra ρ T :=
  (endpointIso L (binaryLayout B) a.tree).app ρ ≪≫
    eqToIso ((binaryEndpoint B a.tree ρ).trans (congrArg (Ty.fold B.algebra ρ) a.typeOf))

end Port

variable (B : BinaryChoices C) (L : Layout p C) (ρ : α → C)
  {X Y Z : Ty α}

abbrev BinaryArrow (X Y : Ty α) := Ty.fold B.algebra ρ X ⟶ Ty.fold B.algebra ρ Y

/-- Both raw endpoint trees and the arrow itself may vary at one normalized judgment. -/
structure Arrow (X Y : Ty α) where
  src : Port p X
  tgt : Port p Y
  hom : src.obj L ρ ⟶ tgt.obj L ρ

namespace Arrow

def equiv (x : Port p X) (y : Port p Y) :
    (x.obj L ρ ⟶ y.obj L ρ) ≃ BinaryArrow B ρ X Y :=
  (x.iso B L ρ).homCongr (y.iso B L ρ)

def expand (f : Arrow L ρ X Y) : BinaryArrow B ρ X Y :=
  equiv B L ρ f.src f.tgt f.hom

/-- Use the inverse representation changes at the quoted binary endpoints. -/
def split (X Y : Ty α) : Split (Arrow L ρ X Y) (BinaryArrow B ρ X Y) where
  expand := expand B L ρ
  quote f := ⟨.quote p X, .quote p Y, (equiv B L ρ (.quote p X) (.quote p Y)).symm f⟩
  expand_quote f := (equiv B L ρ (.quote p X) (.quote p Y)).apply_symm_apply f

/-- With matching physical intermediate ports the encoding respects composition. -/
theorem equiv_comp (x : Port p X) (y : Port p Y) (z : Port p Z)
    (f : x.obj L ρ ⟶ y.obj L ρ) (g : y.obj L ρ ⟶ z.obj L ρ) :
    equiv B L ρ x z (f ≫ g) = equiv B L ρ x y f ≫ equiv B L ρ y z g :=
  Iso.homCongr_comp _ _ _ f g

/-- When the physical intermediate ports differ, insert the change of
representation through their shared binary type. -/
def comp (f : Arrow L ρ X Y) (g : Arrow L ρ Y Z) : Arrow L ρ X Z :=
  ⟨f.src, g.tgt, f.hom ≫ (f.tgt.iso B L ρ).hom ≫ (g.src.iso B L ρ).inv ≫ g.hom⟩

theorem expand_comp (f : Arrow L ρ X Y) (g : Arrow L ρ Y Z) :
    expand B L ρ (comp B L ρ f g) = expand B L ρ f ≫ expand B L ρ g := by
  dsimp [expand, comp, equiv, Iso.homCongr]
  simp only [Category.assoc]

variable {D : Type*} [Category* D] (M : C ⥤ D)

/-- Encode first or interpret first and transport the resulting arrow. -/
theorem map_expand (f : Arrow L ρ X Y) :
    M.map (expand B L ρ f) =
      (M.mapIso (f.src.iso B L ρ)).homCongr (M.mapIso (f.tgt.iso B L ρ)) (M.map f.hom) :=
  M.map_homCongr _ _ f.hom

/-- Representation change preserves and reflects the native test on parallel arrows. -/
theorem map_eq_iff (x : Port p X) (y : Port p Y) (f g : x.obj L ρ ⟶ y.obj L ρ) :
    M.map (equiv B L ρ x y f) = M.map (equiv B L ρ x y g) ↔ M.map f = M.map g := by
  unfold equiv
  rw [M.map_homCongr, M.map_homCongr, Equiv.apply_eq_iff_eq]

end Arrow
end Silmaril.SSA.IndexedProducts.Categorical
