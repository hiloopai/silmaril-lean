module

public import Silmaril.Formats.Category.Parser.Monoidal.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Category.Parser.Monoidal
open Silmaril.Formats CategoryTheory MonoidalCategory
open RelParser

theorem relPair_def {X Y U V : RelParser} (f : X ⟶ Y) (g : U ⟶ V) :
    f ⊗ₘ g = (f ▷ U) ≫ (Y ◁ g) := by
  apply RelParser.Hom.ext
  · funext x
    change (f.transport x.1).bind (fun y => (g.transport x.2).map (y, ·)) =
      ((f.transport x.1).bind (fun y => some (y, x.2))).bind (fun p => (g.transport p.2).map (p.1, ·))
    cases f.transport x.1 <;> rfl
  · rfl

theorem relPair_comp {X Y Z U V W : RelParser} (f : X ⟶ Y) (g : U ⟶ V)
    (h : Y ⟶ Z) (k : V ⟶ W) : (f ⊗ₘ g) ≫ (h ⊗ₘ k) = (f ≫ h) ⊗ₘ (g ≫ k) := by
  apply RelParser.Hom.ext
  · funext x
    change ((f.transport x.1).bind (fun a => (g.transport x.2).map (a, ·))).bind
        (fun p => (h.transport p.1).bind (fun a => (k.transport p.2).map (a, ·))) =
      ((f.transport x.1).bind h.transport).bind
        (fun a => ((g.transport x.2).bind k.transport).map (a, ·))
    cases f.transport x.1 with
    | none => rfl
    | some a =>
      cases g.transport x.2 <;> simp only [Option.bind, Option.map]
      split <;> rfl
  · rfl

theorem relAssoc {X Y Z U V W : RelParser} (f : X ⟶ U) (g : Y ⟶ V) (h : Z ⟶ W) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ U V W).hom = (α_ X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  apply RelParser.Hom.ext
  · funext x
    change (((f ⊗ₘ g) ⊗ₘ h).transport x).bind (fun y => some (y.1.1, y.1.2, y.2)) =
      (f.transport x.1.1).bind (fun a =>
        ((g.transport x.1.2).bind (fun b => (h.transport x.2).map (b, ·))).map (a, ·))
    simp only [pair_transport]
    cases f.transport x.1.1 <;> cases g.transport x.1.2 <;> cases h.transport x.2 <;> rfl
  · rfl

theorem relLeft {X Y : RelParser} (f : X ⟶ Y) :
    ((𝟙_ RelParser) ◁ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  apply RelParser.Hom.ext
  · funext x
    change ((f.transport x.2).map (x.1, ·)).bind (fun a => some a.2) = f.transport x.2
    cases f.transport x.2 <;> rfl
  · rfl

theorem relRight {X Y : RelParser} (f : X ⟶ Y) :
    (f ▷ 𝟙_ RelParser) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  apply RelParser.Hom.ext
  · funext x
    change ((f.transport x.1).bind (fun a => some (a, x.2))).bind (fun a => some a.1) = f.transport x.1
    cases f.transport x.1 <;> rfl
  · rfl

theorem swapRight (X : RelParser) {Y Z : RelParser} (f : Y ⟶ Z) :
    (X ◁ f) ≫ (swap X Z).hom = (swap X Y).hom ≫ (f ▷ X) := by
  apply RelParser.Hom.ext
  · funext x
    change ((f.transport x.2).map (x.1, ·)).bind (fun a => some (a.2, a.1)) =
      (f.transport x.2).bind (fun a => some (a, x.1))
    cases f.transport x.2 <;> rfl
  · rfl

theorem swapLeft {X Y : RelParser} (f : X ⟶ Y) (Z : RelParser) :
    (f ▷ Z) ≫ (swap Y Z).hom = (swap X Z).hom ≫ (Z ◁ f) := by
  apply RelParser.Hom.ext
  · funext x
    change ((f.transport x.1).bind (fun a => some (a, x.2))).bind (fun a => some (a.2, a.1)) =
      (f.transport x.1).map (x.2, ·)
    cases f.transport x.1 <;> rfl
  · rfl

theorem copyNatural {X Y : RelParser} (f : X ⟶ Y) :
    f ≫ copy Y = copy X ≫ (f ⊗ₘ f) := by
  apply RelParser.Hom.ext
  · funext x
    change (f.transport x).bind (fun y => some (y, y)) =
      (f.transport x).bind (fun y => (f.transport x).map (y, ·))
    cases f.transport x <;> rfl
  · rfl

theorem discardTotal {X Y : RelParser} (f : X ⟶ Y) :
    f ≫ discard Y = discard X ↔ ∀ x, (f.transport x).isSome := by
  constructor
  · intro h x
    have eq := congrFun (congrArg RelParser.Hom.transport h) x
    change (f.transport x).bind (fun _ => some ()) = some () at eq
    cases ht : f.transport x <;> simp [ht, Option.bind] at eq ⊢
  · intro total
    apply RelParser.Hom.ext
    · funext x
      change (f.transport x).bind (fun _ => some ()) = some ()
      specialize total x
      cases ht : f.transport x <;> simp [ht, Option.bind] at total ⊢
    · rfl

end Silmaril.Proofs.Formats.Category.Parser.Monoidal
