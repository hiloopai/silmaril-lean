module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms

/-! # Two API extensions of the same Sail memory machine -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix

open CategoryTheory Control
open Extension (sum Extended)

variable {I A B : Interface.{0, 0}} {T E F G : Type}

/-- Both APIs see the whole state, including any metadata used to guard memory. -/
structure Model (I A B : Interface.{0, 0}) (T E F G : Type) where
  base : Extension.Model I T E
  left : Handler A T F base.State
  right : Handler B T G base.State

/-- One simulation, including environment steps, shared by all three vocabularies. -/
structure Model.Hom (X Y : Model I A B T E F G) where
  base : X.base ⟶ Y.base
  left : ∀ {t c r e s u}, X.left t c r e s u → Y.left t c r e (base.fn s) (base.fn u)
  right : ∀ {t c r e s u}, X.right t c r e s u → Y.right t c r e (base.fn s) (base.fn u)

instance : Category.{0} (Model I A B T E F G) where
  Hom := Model.Hom
  id X := ⟨𝟙 X.base, fun h => h, fun h => h⟩
  comp f g := ⟨f.base ≫ g.base, fun h => g.left (f.left h), fun h => g.right (f.right h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def swap : Model I A B T E F G ⥤ Model I B A T E G F where
  obj X := ⟨X.base, X.right, X.left⟩
  map f := ⟨f.base, f.right, f.left⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def keepLeft : Model I A B T E F G ⥤ Extended I A T E F where
  obj X := ⟨X.base, X.left⟩
  map f := ⟨f.base, f.left⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def keepRight : Model I A B T E F G ⥤ Extended I B T E G := swap ⋙ keepLeft

/-- Make the whole interface the base for a further extension. -/
def realize : Extended I A T E F ⥤ Extension.Model (sum I A) T (E ⊕ F) where
  obj X := ⟨X.base.State, X.handle, X.base.env⟩
  map f := ⟨f.base.fn, fun h => Extended.Hom.handles f h, fun h => f.base.steps h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Present the combined machine as a second ordinary Sail extension. -/
def layer : Model I A B T E F G ⥤ Extended (sum I A) B T (E ⊕ F) G where
  obj X := ⟨realize.obj (keepLeft.obj X), X.right⟩
  map f := ⟨realize.map (keepLeft.map f), f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev joint : Model I A B T E F G ⥤ Extension.Model (sum (sum I A) B) T ((E ⊕ F) ⊕ G) :=
  layer ⋙ realize

/-- The second embedding skips the middle summand. -/
def skip (I A B : Interface.{0, 0}) : Interface.Hom (sum I B) (sum (sum I A) B) where
  cmdMap := Sum.map Sum.inl id
  replyMap c := match c with
    | .inl _ => id
    | .inr _ => id

/-- Carry a second resource unchanged across effects of the first. -/
def liftLeft {S L : Type} (h : Handler A T F S) : Handler A T F (S × L) :=
  fun t c r e s u => h t c r e s.1 u.1 ∧ s.2 = u.2

/-- Attach an API whose handler can inspect and update the shared state. -/
abbrev attach (X : Extended I A T E F) (L : Type)
    (h : Handler B T G (X.base.State × L)) : Model I A B T E F G :=
  ⟨Extension.frame X.base L, liftLeft X.extra, h⟩

/-- This stronger projection drops an inert frame as well as the second vocabulary. -/
def attachProj (X : Extended I A T E F) (L : Type) (h : Handler B T G (X.base.State × L)) :
    keepLeft.obj (attach X L h) ⟶ X :=
  ⟨Extension.frameProj X.base L, fun a => a.1⟩

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix
