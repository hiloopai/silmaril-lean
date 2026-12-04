module

public import Silmaril.Formats.Category.Parser.Monoidal.Rel.Thms
public import Mathlib.CategoryTheory.Monoidal.Transport

@[expose] public section

namespace Silmaril.Formats.DecoderParser
open CategoryTheory MonoidalCategory

def product (X Y : DecoderParser) : DecoderParser :=
  ⟨X.Input × Y.Input, X.Output × Y.Output,
    fun x => (X.parse x.1).bind (fun a => (Y.parse x.2).map (a, ·))⟩

def unit : DecoderParser := ⟨Unit, Unit, fun _ => some ()⟩

theorem product_success (X Y : DecoderParser) (x : (X.product Y).Input) (a : (X.product Y).Output) :
    (X.product Y).parse x = some a ↔ X.parse x.1 = some a.1 ∧ Y.parse x.2 = some a.2 := by
  rcases a with ⟨a, b⟩
  change (X.parse x.1).bind (fun y => (Y.parse x.2).map (y, ·)) = some (a, b) ↔ _
  simp [Option.bind_eq_some_iff, Option.map_eq_some_iff]

def pair {X Y U V : DecoderParser} (f : X ⟶ Y) (g : U ⟶ V) :
    X.product U ⟶ Y.product V :=
  ⟨fun x => (f.transport x.1).bind (fun y => (g.transport x.2).map (y, ·)),
    Prod.map f.project g.project, by
      intro x a h
      obtain ⟨hl, hr⟩ := (product_success X U x a).mp h
      obtain ⟨y, hy, hya⟩ := Option.bind_eq_some_iff.mp (f.preserves hl)
      obtain ⟨v, hv, hvb⟩ := Option.bind_eq_some_iff.mp (g.preserves hr)
      exact Option.bind_eq_some_iff.mpr
        ⟨(y, v), by simp [hy, hv, Option.map], (product_success Y V _ _).mpr ⟨hya, hvb⟩⟩⟩

def isoOfGraph {X Y : DecoderParser} (e : graph X ≅ graph Y) : X ≅ Y where
  hom := Hom.ofGraph e.hom
  inv := Hom.ofGraph e.inv
  hom_inv_id := Hom.ext (congrArg (fun f => f.hom.transport) e.hom_inv_id)
    (congrArg (fun f => f.hom.project) e.hom_inv_id)
  inv_hom_id := Hom.ext (congrArg (fun f => f.hom.transport) e.inv_hom_id)
    (congrArg (fun f => f.hom.project) e.inv_hom_id)

def isoOfEquiv {X Y : DecoderParser} (e : X.Input ≃ Y.Input) (d : X.Output ≃ Y.Output)
    (h : ∀ x a, X.parse x = some a ↔ Y.parse (e x) = some (d a)) : X ≅ Y :=
  isoOfGraph (RelParser.IsFunctional.isoMk (RelParser.isoOfEquiv e d h))

instance : MonoidalCategoryStruct DecoderParser where
  tensorObj := product
  tensorUnit := unit
  whiskerLeft X _ _ f := pair (𝟙 X) f
  whiskerRight f X := pair f (𝟙 X)
  tensorHom := pair
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) (by
    intro x a
    simp only [product_success, and_assoc]
    rfl)
  leftUnitor X := isoOfEquiv (Equiv.punitProd _) (Equiv.punitProd _) (by
    intro x a
    rw [product_success]
    exact ⟨And.right, fun h => ⟨rfl, h⟩⟩)
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit _) (Equiv.prodPUnit _) (by
    intro x a
    rw [product_success]
    exact ⟨And.left, fun h => ⟨h, rfl⟩⟩)

def swap (X Y : DecoderParser) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfEquiv (X := X.product Y) (Y := Y.product X) (Equiv.prodComm ..) (Equiv.prodComm ..) (by
    intro x a
    rw [product_success, product_success]
    exact and_comm)

instance : toFunRel.Faithful where
  map_injective h := Hom.ext (congrArg (fun f => f.hom.transport) h)
    (congrArg (fun f => f.hom.project) h)

/-- The comparison is the identity on both carriers. Its proof identifies a
successful product decode with simultaneous success of both component decoders. -/
def graphTensorIso (X Y : DecoderParser) : graph X ⊗ graph Y ≅ graph (X ⊗ Y) :=
  RelParser.IsFunctional.isoMk (RelParser.isoOfEquiv (.refl _) (.refl _)
    (fun x a => (product_success X Y x a).symm))

def graphUnitIso : (𝟙_ FunRelParser) ≅ graph (𝟙_ DecoderParser) :=
  RelParser.IsFunctional.isoMk (RelParser.isoOfEquiv (.refl _) (.refl _) fun _ _ =>
    ⟨fun _ => rfl, fun _ => trivial⟩)

def copy (X : DecoderParser) : X ⟶ X ⊗ X :=
  ⟨fun x => some (x, x), fun a => (a, a),
    fun h => (product_success X X _ _).mpr ⟨h, h⟩⟩

def discard (X : DecoderParser) : X ⟶ 𝟙_ DecoderParser :=
  ⟨fun _ => some (), fun _ => (), fun _ => rfl⟩

def fanout {X Y Z : DecoderParser} (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ Y ⊗ Z :=
  copy X ≫ (f ⊗ₘ g)

end Silmaril.Formats.DecoderParser
