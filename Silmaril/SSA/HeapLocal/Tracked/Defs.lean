module

public import Silmaril.SSA.HeapLocal.Predicate.Thms
public import Silmaril.SSA.Krishnaswami.Cat.ElgotMonad.Thms
public import Silmaril.Semantics.Calco2019.KleisliTriple

/-!
# Ordinary sets with predicates on states, heap note §5.4

Arrows are total functions preserving the predicates. Equality of arrows
compares the underlying functions on the whole carrier.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Predicate

open _root_.SSA _root_.SSA.SepAlg CategoryTheory

structure Object (W : Type) where
  carrier : Type
  holds : carrier → Set W

variable {W : Type} {X X' Y Y' Z : Object W}

instance : CoeSort (Object W) Type := ⟨Object.carrier⟩

structure Tracked (X Y : Object W) where
  app : X → Y
  track : ∀ x, X.holds x ⊆ Y.holds (app x)

instance : CoeFun (Tracked X Y) (fun _ => X → Y) := ⟨Tracked.app⟩

theorem Tracked.ext {f g : Tracked X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; cases funext h; rfl

instance : Category (Object W) where
  Hom := Tracked
  id _ := ⟨id, fun _ => Set.Subset.rfl⟩
  comp f g := ⟨g.app ∘ f.app, fun x => (f.track x).trans (g.track (f x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable [SepAlg W]

@[implicit_reducible] def pairObj (X Y : Object W) : Object W :=
  ⟨X × Y, post X.holds Y.holds⟩

@[implicit_reducible] def idle (W : Type) [SepAlg W] : Object W := ⟨Unit, fun _ => {emp}⟩

def pairMap (f : Tracked X X') (g : Tracked Y Y') : Tracked (pairObj X Y) (pairObj X' Y') :=
  ⟨Prod.map f g, fun _ _ ⟨u, v, hu, hv, h⟩ => ⟨u, v, f.track _ hu, g.track _ hv, h⟩⟩

def flip (X Y : Object W) : Tracked (pairObj X Y) (pairObj Y X) :=
  ⟨Prod.swap, fun _ _ ⟨u, v, hu, hv, h⟩ => ⟨v, u, hv, hu, join_comm h⟩⟩

def braid (X Y : Object W) : pairObj X Y ≅ pairObj Y X where
  hom := flip X Y
  inv := flip Y X
  hom_inv_id := rfl
  inv_hom_id := rfl

def leftUnit (X : Object W) : pairObj (idle W) X ≅ X where
  hom := ⟨Prod.snd, fun _ _ ⟨_, v, e, hv, h⟩ => by
    subst_vars
    exact (join_func (join_comm (join_emp v)) h) ▸ hv⟩
  inv := ⟨fun x => ((), x), fun _ _ h => ⟨emp, _, rfl, h, join_comm (join_emp _)⟩⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def reassociate (X Y Z : Object W) : pairObj (pairObj X Y) Z ≅ pairObj X (pairObj Y Z) where
  hom := ⟨fun p => (p.1.1, (p.1.2, p.2)), fun _ _ ⟨_, c, ⟨a, b, ha, hb, hab⟩, hc, h⟩ => by
    obtain ⟨bc, hbc, he⟩ := join_assoc hab h
    exact ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, he⟩⟩
  inv := ⟨fun p => ((p.1, p.2.1), p.2.2), fun _ _ ⟨a, _, ha, ⟨b, c, hb, hc, hbc⟩, h⟩ => by
    obtain ⟨ab, hab, he⟩ := join_assoc' h hbc
    exact ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, he⟩⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

instance : MonoidalCategory (Object W) where
  tensorObj := pairObj
  tensorUnit := idle W
  tensorHom := pairMap
  whiskerLeft X {_ _} f := pairMap (𝟙 X) f
  whiskerRight f Y := pairMap f (𝟙 Y)
  associator := reassociate
  leftUnitor := leftUnit
  rightUnitor X := braid X (idle W) ≪≫ leftUnit X
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : SymmetricCategory (Object W) where
  braiding := braid
  braiding_naturality_right _ {_ _} _ := rfl
  braiding_naturality_left _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

end Silmaril.SSA.HeapLocal.Predicate
