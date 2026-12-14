module

public import Silmaril.Calculi.Forth.Variants.Maps.Defs
public import Silmaril.Calculi.Forth.Effects.Thms
import Silmaril.Proofs.Calculi.Forth.Variants.Maps.Changes

/-! # The category of effectful Forth dialects and its operational meaning -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants.Dialect

open CategoryTheory Alphabet Transport

universe v
variable {m : Type → Type v}

instance [Functor m] [LawfulFunctor m] : Category (Dialect m) where
  Hom := Hom
  id D := {
    map := 𝟙 D.sig
    world := id
    dict n := by
      change D.rules.dict n = _
      cases D.rules.dict n <;> simp
    test _ := rfl
    prim := by exact Maps.Proofs.primId }
  comp f g := {
    map := f.map ≫ g.map
    world := g.world ∘ f.world
    dict n := by
      rw [show (f.map ≫ g.map).name n = g.map.name (f.map.name n) from rfl, g.dict, f.dict]
      rw [Option.map_map, show mapCode (f.map ≫ g.map) = _ from funext (mapCode_comp _ _)]
      rfl
    test a := (g.test _).trans (f.test a)
    prim := by exact Maps.Proofs.primComp f g }

/-- Expose the syntax of a dialect, retaining the induced maps of words. -/
def forget (m : Type → Type v) [Functor m] [LawfulFunctor m] : Dialect m ⥤ Alphabet where
  obj := sig
  map f := f.map

def ofPresentation {X Y : Presentation} (f : X ⟶ Y) {W V : Type} (g : W → V) :
    pure X W ⟶ pure Y V where
  map := f.map
  world := g
  dict := f.dict
  test := f.test
  prim := by exact Maps.Proofs.purePrim f g

def lift (W : Type) : Presentation ⥤ Dialect Id where
  obj X := pure X W
  map f := ofPresentation f id

variable [Monad m] [LawfulMonad m] {D E : Dialect m} (f : D ⟶ E) (c : D.Config)

theorem stepM_map :
    Effects.stepM E.rules E.handler (config f.map f.world c) =
      result f.map f.world <$> Effects.stepM D.rules D.handler c :=
  Maps.Proofs.stepMap f c

/-- Equality of computations, including when effects precede suspension or failure. -/
theorem runM_map (n : Nat) :
    Effects.runM E.rules E.handler n (config f.map f.world c) =
      result f.map f.world <$> Effects.runM D.rules D.handler n c :=
  Maps.Proofs.runMap f n c

/-- Target results are precisely the direct image, even if the translations
identify different source cells or worlds. -/
theorem within_map_iff (O : Effects.Support m) (n : Nat)
    (r : Effects.Result E.sig.Atom E.sig.Name E.sig.Op E.World) :
    Effects.Within E.rules (O.spec E.handler) n (config f.map f.world c) r ↔
      ∃ t, Effects.Within D.rules (O.spec D.handler) n c t ∧ result f.map f.world t = r :=
  Maps.Proofs.withinMap f c O n r

theorem exec_map_iff (O : Effects.Support m) (o : E.Reply) :
    Effects.Exec E.rules (O.spec E.handler) (config f.map f.world c) o ↔
      ∃ t, Effects.Exec D.rules (O.spec D.handler) c t ∧ reply f.map.atom f.world t = o :=
  Maps.Proofs.execMap f c O o

end Silmaril.Calculi.Forth.Variants.Dialect
