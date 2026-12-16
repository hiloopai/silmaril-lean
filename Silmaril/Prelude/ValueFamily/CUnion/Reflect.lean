module

public import Silmaril.Prelude.ValueFamily.CUnion.Bundle

/-! # Typed bindings for the payload and the enclosing tagged record -/

@[expose] public section
namespace Silmaril.ValueFamily

open LayoutTree (Tree)
open CReflect (HasShape shapeOf HasBindingIn HasBinding CTypeLikeIn CTypeLike)

universe k
variable {Fam : Type k} {A ι : Type} (abi : A) (F : Fam) [Family.{k,0,0} F] [Ordered F] [Labels F]
    [l : ArmLayouts abi F] [r : ArmTrees abi F ι] {packed payloadPacked : Bool}

namespace CUnion

instance : HasShape (CUnion abi F packed) := ⟨r.bundle.shape⟩
instance : SlotMap F (shapeOf (CUnion abi F packed)).variants := r.bundle.slots

def tree (packed := false) : Tree ι := r.bundle.payload packed

theorem tree_layout (packed : Bool) :
    (tree abi F packed).layout = (placement abi F packed).field := by
  rw [tree, ArmBundle.payload_layout, r.member_eq]; rfl

instance : HasLayoutTreeIn abi (CUnion abi F packed) ι :=
  ⟨tree abi F packed, tree_layout abi F packed⟩
instance : HasLayoutTree (CUnion abi F packed) ι :=
  ⟨tree abi F packed, tree_layout abi F packed⟩
instance : HasBindingIn abi (CUnion abi F packed) ι := ⟨.union (r.bundle.repack packed)⟩
instance : CTypeLikeIn abi (CUnion abi F packed) ι :=
  ⟨r.bundle.providers, r.bundle.repack_agrees packed⟩
instance : HasBinding (CUnion abi F packed) ι := HasBindingIn.select abi _ rfl
instance : CTypeLike (CUnion abi F packed) ι := CTypeLikeIn.select abi _ rfl

end CUnion

namespace TaggedUnion

variable (Code : Type)

instance : HasShape (TaggedUnion abi F Code packed payloadPacked) := ⟨r.bundle.shape⟩
instance : SlotMap F (shapeOf (TaggedUnion abi F Code packed payloadPacked)).variants := r.bundle.slots

variable [HasLayoutIn abi Code] [HasLayoutTreeIn abi Code ι]

def members (payloadPacked : Bool) : Fin 2 → Tree ι :=
  [Tree.named "tag" (treeIn abi Code), Tree.named "payload" (CUnion.tree abi F payloadPacked)].get

def tree (packed := false) (payloadPacked := false) : Tree ι :=
  .record .struct packed 2 (members abi F Code payloadPacked)

private theorem members_layout (p : Bool) :
    (fun j => (members abi F Code p j).layout) =
      [layoutIn abi Code, (CUnion.placement abi F p).field].get := by
  funext j
  exact Fin.cases HasLayoutTreeIn.layout_eq (Fin.cases (CUnion.tree_layout abi F p) (fun i => Fin.elim0 i)) j

variable [StoredTags F Code]

theorem tree_layout (packed payloadPacked : Bool) :
    (tree abi F Code packed payloadPacked).layout =
      (placement abi F Code packed payloadPacked).field :=
  congrArg (fun fs => (CLayout.aggregate .struct packed fs).field) (members_layout abi F Code payloadPacked)

instance : HasLayoutTreeIn abi (TaggedUnion abi F Code packed payloadPacked) ι :=
  ⟨tree abi F Code packed payloadPacked, tree_layout abi F Code packed payloadPacked⟩
instance : HasLayoutTree (TaggedUnion abi F Code packed payloadPacked) ι :=
  ⟨tree abi F Code packed payloadPacked, tree_layout abi F Code packed payloadPacked⟩

def outer (packed payloadPacked : Bool) :
    CReflect.Group .struct (CReflect.envelope Code) (tree abi F Code packed payloadPacked) :=
  ⟨packed, members abi F Code payloadPacked, rfl, Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))⟩

instance : HasBindingIn abi (TaggedUnion abi F Code packed payloadPacked) ι :=
  ⟨.tagged Code (outer abi F Code packed payloadPacked) (r.bundle.repack payloadPacked)⟩
instance : CTypeLikeIn abi (TaggedUnion abi F Code packed payloadPacked) ι :=
  ⟨(.explicit abi (T := Code), r.bundle.providers), rfl, r.bundle.repack_agrees payloadPacked⟩
instance : HasBinding (TaggedUnion abi F Code packed payloadPacked) ι := HasBindingIn.select abi _ rfl
instance : CTypeLike (TaggedUnion abi F Code packed payloadPacked) ι := CTypeLikeIn.select abi _ rfl

end TaggedUnion
end Silmaril.ValueFamily
