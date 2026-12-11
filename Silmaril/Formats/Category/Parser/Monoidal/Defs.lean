module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Silmaril.Formats.Category.Parser.Defs

@[expose] public section

namespace Silmaril.Formats
open CategoryTheory MonoidalCategory

namespace RelParser

def product (X Y : RelParser) : RelParser :=
  ⟨X.Input × Y.Input, X.Output × Y.Output, fun x a => X.rel x.1 a.1 ∧ Y.rel x.2 a.2⟩

def unit : RelParser := ⟨Unit, Unit, fun _ _ => True⟩

def pair {X Y U V : RelParser} (f : X ⟶ Y) (g : U ⟶ V) : product X U ⟶ product Y V :=
  ⟨fun x => (f.transport x.1).bind fun y => (g.transport x.2).map (y, ·),
    Prod.map f.project g.project, by
      rintro x a ⟨ha, hb⟩
      obtain ⟨y, hy, hya⟩ := f.preserves ha
      obtain ⟨v, hv, hvb⟩ := g.preserves hb
      exact ⟨(y, v), by simp [hy, hv, Option.map], hya, hvb⟩⟩

def isoOfEquiv {X Y : RelParser} (e : X.Input ≃ Y.Input) (d : X.Output ≃ Y.Output)
    (h : ∀ x a, X.rel x a ↔ Y.rel (e x) (d a)) : X ≅ Y where
  hom := ⟨some ∘ e, d, fun ok => ⟨_, rfl, (h _ _).mp ok⟩⟩
  inv := ⟨some ∘ e.symm, d.symm, fun {x a} ok =>
    ⟨_, rfl, (h _ _).mpr (by simpa using ok)⟩⟩
  hom_inv_id := Hom.ext (funext fun x => congrArg some (e.symm_apply_apply x)) (funext d.symm_apply_apply)
  inv_hom_id := Hom.ext (funext fun x => congrArg some (e.apply_symm_apply x)) (funext d.apply_symm_apply)

instance : MonoidalCategoryStruct RelParser where
  tensorObj := product
  whiskerLeft X _ _ f := pair (𝟙 X) f
  whiskerRight f X := pair f (𝟙 X)
  tensorHom := pair
  tensorUnit := unit
  associator _ _ _ := isoOfEquiv (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    fun _ _ => and_assoc
  leftUnitor _ := isoOfEquiv (Equiv.punitProd _) (Equiv.punitProd _) fun _ _ => Iff.of_eq (true_and _)
  rightUnitor _ := isoOfEquiv (Equiv.prodPUnit _) (Equiv.prodPUnit _) fun _ _ => Iff.of_eq (and_true _)

def swap (X Y : RelParser) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfEquiv (Equiv.prodComm ..) (Equiv.prodComm ..) fun _ _ => and_comm

theorem comp_transport {X Y Z : RelParser} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.Input) :
    (f ≫ g).transport x = (f.transport x).bind g.transport := rfl

theorem pair_transport {X Y U V : RelParser} (f : X ⟶ Y) (g : U ⟶ V)
    (x : (X ⊗ U).Input) :
    (f ⊗ₘ g).transport x = (f.transport x.1).bind (fun y => (g.transport x.2).map (y, ·)) := rfl

def copy (X : RelParser) : X ⟶ X ⊗ X :=
  ⟨fun x => some (x, x), fun a => (a, a), fun h => ⟨_, rfl, h, h⟩⟩

def discard (X : RelParser) : X ⟶ 𝟙_ RelParser :=
  ⟨fun _ => some (), fun _ => (), fun _ => ⟨(), rfl, trivial⟩⟩

def fanout {X Y Z : RelParser} (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ Y ⊗ Z :=
  copy X ≫ (f ⊗ₘ g)

end RelParser
end Silmaril.Formats
