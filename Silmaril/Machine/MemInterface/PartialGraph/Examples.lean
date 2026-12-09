module

import Silmaril.Machine.MemInterface.PartialGraph.Thms

/-! # Observing requests through the graph functor -/

namespace Silmaril.Machine.MemInterface

open CategoryTheory Interface RelInterface

private abbrev port : Partial := Partial.ofInterface ⟨Bool, fun d => if d then Bool else Unit⟩

private def absent : port ⟶ port := (⊥ : PartialHom port.toInterface port.toInterface)
private def issued : port ⟶ port := PartialHom.requestOnly false true

/-- Both reply types are inhabited, but neither arrow adapts a reply. -/
example (b : Bool) (a : Unit) :
    ¬ (partialGraph.map absent).reply false true b a ∧
    ¬ (partialGraph.map issued).reply false true b a :=
  ⟨id, id⟩

/-- Only the second arrow sends the request. -/
example : ¬ (partialGraph.map absent).request false true ∧
    (partialGraph.map issued).request false true :=
  ⟨id, rfl, rfl⟩

example : partialGraph.map issued ≠ partialGraph.map absent :=
  fun h => PartialHom.requestOnly_ne_bot (partialGraph.map_injective h)

/-! ## All three categories in the same scope -/

universe u v w x y z

example : (inferInstance : Category (Interface.{u, v})) = Interface.instCategory := rfl
example : (inferInstance : Category (Partial.{u, v})) = Partial.instCategory := rfl
example : (inferInstance : Category (RelInterface.{u, v})) = RelInterface.instCategory := rfl

example (A B : Interface.{u, v}) : (A ⟶ B) = Interface.Hom A B := rfl
example (A B : Interface.{u, v}) :
    (Partial.ofInterface A ⟶ Partial.ofInterface B) = PartialHom A B := rfl
example (A B : Interface.{u, v}) :
    (RelInterface.ofInterface A ⟶ RelInterface.ofInterface B) = Interface.RelHom A B := rfl

example (A : Interface.{u, v}) : (partialGraph.obj (toPartial.obj A)).toInterface = A := rfl
example : toPartial.{u, v} ⋙ partialGraph = totalGraph := toPartial_comp_partialGraph
example : (toPartial.{u, v} ⋙ partialGraph).Faithful := inferInstance
example : totalGraph.{u, v}.Faithful := inferInstance

/-! ## Mixed endpoints -/

example {A : Interface.{u, v}} {B : Interface.{w, x}} {C : Interface.{y, z}}
    (f : Interface.Hom A B) (g : Interface.Hom B C) :
    (PartialHom.ofHom (f.comp g)).toRel = (Interface.RelHom.ofHom f).comp (Interface.RelHom.ofHom g) := by
  rw [PartialHom.ofHom_homComp, PartialHom.toRel_comp, PartialHom.toRel_ofHom, PartialHom.toRel_ofHom]

example {A : Interface.{u, v}} {B : Interface.{w, x}} (f g : PartialHom A B) :
    PartialHom.toRelEmbedding A B f ≤ PartialHom.toRelEmbedding A B g ↔ f ≤ g :=
  (PartialHom.toRelEmbedding A B).le_iff_le

private abbrev typeCommand : Interface.{1, 0} := ⟨Type, fun _ => Bool⟩
private abbrev typeReply : Interface.{0, 1} := ⟨Unit, fun _ => Type⟩

/-- A command and a reply can themselves be types, with no lifting. -/
example : (partialGraph.map (𝟙 (toPartial.obj typeCommand))).request Nat Nat := rfl
example : (partialGraph.map (𝟙 (toPartial.obj typeReply))).reply () () Nat Nat := ⟨rfl, rfl⟩

end Silmaril.Machine.MemInterface
