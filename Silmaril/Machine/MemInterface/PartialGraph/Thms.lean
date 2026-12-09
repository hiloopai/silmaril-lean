module

public import Silmaril.Machine.MemInterface.PartialGraph.Defs

/-!
# Faithfulness and order properties of the partial graph functor

The total graph functor factors through partial adapters. On each hom-set
the embedding preserves bottom, meets and compatible joins. A relational
join belongs to the image exactly when its two partial inputs are compatible.
-/

public section

namespace Silmaril.Machine.MemInterface

open CategoryTheory

universe uCmd uReply vCmd vReply

namespace Interface.PartialHom

variable {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}}

@[simp] theorem request_toRel (f : PartialHom A B) (c : A.Cmd) (d : B.Cmd) :
    f.toRel.request c d ↔ f.request c d := Iff.rfl

@[simp] theorem reply_toRel (f : PartialHom A B) (c : A.Cmd) (d : B.Cmd)
    (rB : B.Reply d) (rA : A.Reply c) :
    f.toRel.reply c d rB rA ↔ f.reply c d rB rA := Iff.rfl

@[simp] theorem toRelEmbedding_apply (f : PartialHom A B) :
    toRelEmbedding A B f = f.toRel := rfl

theorem toRel_injective : Function.Injective (toRel : PartialHom A B → RelHom A B) :=
  (toRelEmbedding A B).injective

@[simp] theorem toRel_bot : (⊥ : PartialHom A B).toRel = ⊥ := rfl

@[simp] theorem toRel_inf (f g : PartialHom A B) :
    (f ⊓ g).toRel = f.toRel ⊓ g.toRel := rfl

@[simp] theorem toRel_union (f g : PartialHom A B) (h : Compatible f g) :
    (union f g h).toRel = f.toRel ⊔ g.toRel := rfl

theorem compatible_iff_sup_mem_range (f g : PartialHom A B) :
    Compatible f g ↔ f.toRel ⊔ g.toRel ∈ Set.range toRel := by
  refine ⟨fun h => ⟨union f g h, toRel_union f g h⟩, fun ⟨u, hu⟩ => ?_⟩
  exact compatible_of_le ((toRel_le_toRel f u).mp (hu.symm ▸ le_sup_left))
    ((toRel_le_toRel g u).mp (hu.symm ▸ le_sup_right))

@[simp] theorem toRel_ofHom (f : Hom A B) : (ofHom f).toRel = RelHom.ofHom f := rfl

end Interface.PartialHom

namespace RelInterface

@[simp] theorem partialGraph_obj (X : Interface.Partial) :
    partialGraph.obj X = RelInterface.ofInterface X.toInterface := rfl

theorem partialGraph_map {X Y : Interface.Partial} (f : X ⟶ Y) :
    partialGraph.map f = Interface.PartialHom.toRel f := rfl

instance partialGraph_faithful : partialGraph.{uCmd, uReply}.Faithful where
  map_injective h := Interface.PartialHom.toRel_injective h

/-- Equality of bundled functors. Both routes retag the same interface
and use the same equality to transport replies along the total command map. -/
@[simp] theorem toPartial_comp_partialGraph :
    Interface.toPartial.{uCmd, uReply} ⋙ partialGraph = totalGraph := rfl

end RelInterface

end Silmaril.Machine.MemInterface
