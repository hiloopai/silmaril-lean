module

import Silmaril.Machine.MemInterface.Thms

/-! # Independent command and reply universes -/

namespace Silmaril.Machine.MemInterface

open CategoryTheory

universe u v w x y z

example (A B : Interface.{u, v}) : (A ⟶ B) = Interface.Hom A B := rfl

example {A : Interface.{u, v}} {B : Interface.{w, x}} {C : Interface.{y, z}}
    (f : Interface.Hom A B) (g : Interface.Hom B C)
    (c : A.Cmd) (r : C.Reply (g.cmdMap (f.cmdMap c))) :
    (f.comp g).replyMap c r = f.replyMap c (g.replyMap (f.cmdMap c) r) := rfl

private abbrev typeCommand : Interface.{1, 0} := ⟨Type, fun _ => Prop⟩
private abbrev typeReply : Interface.{0, 1} := ⟨Unit, fun _ => Type⟩

/-- Return the proposition that the incoming type equals the requested type. -/
private def compareTypes : Interface.Hom typeCommand typeReply where
  cmdMap _ := ()
  replyMap T U := T = U

example : compareTypes.replyMap Nat Nat := rfl

end Silmaril.Machine.MemInterface
