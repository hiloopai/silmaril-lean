module

public import Silmaril.Machine.MemInterface.Defs

/-!
# Structural lemmas for the dependent interface category

These lemmas expose the definitional behaviour of identity and composition
morphisms, so that clients can reason about `MemInterface.Interface` morphisms
without unfolding the category instance.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.Interface

open CategoryTheory

universe uCmd uReply

variable {A B C : Interface.{uCmd, uReply}}

/-- On a single pair of universes, raw composition is category composition. -/
theorem comp_eq (f : A ⟶ B) (g : B ⟶ C) : f ≫ g = Hom.comp f g := rfl

@[simp]
theorem id_cmdMap (a : A.Cmd) : (𝟙 A : A ⟶ A).cmdMap a = a := rfl

@[simp]
theorem id_replyMap (a : A.Cmd) (r : A.Reply a) : (𝟙 A : A ⟶ A).replyMap a r = r := rfl

@[simp]
theorem comp_cmdMap (f : A ⟶ B) (g : B ⟶ C) (a : A.Cmd) :
    (f ≫ g).cmdMap a = g.cmdMap (f.cmdMap a) := rfl

@[simp]
theorem comp_replyMap (f : A ⟶ B) (g : B ⟶ C) (a : A.Cmd)
    (r : C.Reply (g.cmdMap (f.cmdMap a))) :
    (f ≫ g).replyMap a r = f.replyMap a (g.replyMap (f.cmdMap a) r) := rfl

end Silmaril.Machine.MemInterface.Interface
