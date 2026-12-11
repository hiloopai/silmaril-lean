module

public import Silmaril.Logic.Lem.Recursion.Ranked.Elaborate
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # The original conditional with a fresh named recursive reference -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Origin
open Core Indreln.Binders
variable {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b)

abbrev world (r : o.Ranks) :=
  w.install (o.primitives r)

def rhs : Term (w.frag.sum o.signature.fragment) (params o.input o.acc) o.out :=
  let sh := Directives.Inline.shift (one o.input) o.acc
  let test := (rename sh o.arms.stop).map Hom.left
  let key := (rename sh o.arms.next).map Hom.left
  let f := (o.signature.function 0).map Hom.right
  .app (.app (.app ((Data.cond o.out).map (w.data.comp Hom.left)) test) (o.arms.result.map Hom.left))
    (.app (.app f key) (o.arms.update.map Hom.left))

variable (r : o.Ranks)

def entry : Elaboration.Entry (w.frag.sum o.signature.fragment) :=
  ⟨o.signature.scheme 0, .inr (.fn 0)⟩

theorem lookup : (o.world r).lookup (s.key (Source.name b)) = some o.entry := by
  simp only [world, Elaboration.World.install, Elaboration.World.batch, primitives, Plan.names, ite_true]
  rfl

def Forms : Prop :=
  Elaboration.Lowers (o.world r) s.visible [] [o.split.y.val, o.split.x.val] (params o.input o.acc)
    b.body.val o.out o.rhs.erase

end Silmaril.Logic.Lem.Recursion.Ranked.Origin
