module

public import Silmaril.Prelude.ValueFamily.CUnion.Layout
public import Silmaril.Prelude.ValueFamily.FieldProviders

/-! # Reuse grouped and independently laid-out alternatives -/

@[expose] public section
namespace Silmaril.ValueFamily

open LayoutTree (Tree)
open CReflect (Shape Alternatives ArmProviders Binding)

universe k
variable {Fam : Type k} {A : Type} (abi : A) (F : Fam) [Family.{k,0,0} F] [Ordered F] [Labels F]

/-- A selected payload declaration. A grouped arm certifies its ordered tuple and
the providers of its constituent fields, without a layout dictionary for the tuple. -/
structure ArmBundle (ι : Type) where
  shape : Shape
  slots : SlotMap F shape.variants
  tree : Tree ι
  arms : Alternatives shape tree
  providers : ArmProviders (.explicit abi) ι shape
  agrees : arms.agrees providers

namespace ArmBundle

variable {ι : Type} {sh : Shape} {t : Tree ι}

/-- A tag-only enum and a struct cannot supply overlapping payload storage. -/
abbrev hasArms : Binding sh t → Prop
  | .union _ | .tagged .. => True
  | .record _ | .enum _ => False

/-- Retain the typed payload of a union or tagged binding. An outer tag, if any,
is deliberately excluded and can be composed separately. -/
def ofBinding {T : Type} [m : SlotMap F sh.variants]
    (b : Binding sh t) (r : b.Providers (.explicit abi)) (h : b.agrees T r)
    (ok : hasArms b) : ArmBundle abi F ι :=
  match b, m with
  | .union a, m => ⟨_, m, _, a, r, h⟩
  | .tagged _ _ a, m => ⟨_, m, _, a, r.2, h.2⟩
  | .record _, _ | .enum _, _ => False.elim ok

def of (T : Type) [CReflect.HasShape T] [HasLayoutIn abi T] [HasLayoutTreeIn abi T ι]
    [CReflect.HasBindingIn abi T ι] [c : CReflect.CTypeLikeIn abi T ι]
    [SlotMap F (CReflect.shapeOf T).variants] (ok : hasArms (CReflect.bindingIn abi T)) :
    ArmBundle abi F ι :=
  ofBinding abi F (CReflect.bindingIn abi T) c.providers c.agrees ok

variable {abi F} (b : ArmBundle abi F ι)

@[instance_reducible] def layouts : ArmLayouts abi F :=
  ⟨fun j => (b.arms.group.members (j.cast b.slots.count_eq)).layout⟩

/-- Repack only the immediate union members. Preserve each whole arm tree. -/
def payload (packed : Bool) : Tree ι :=
  .record .union packed b.shape.variants.count b.arms.group.members

theorem payload_original : b.payload b.arms.group.packed = CReflect.root b.tree :=
  b.arms.group.eq.symm

def repack (packed : Bool) : Alternatives b.shape (b.payload packed) :=
  ⟨⟨packed, b.arms.group.members, rfl, b.arms.group.names⟩, b.arms.products⟩

theorem repack_agrees (packed : Bool) : (b.repack packed).agrees b.providers :=
  b.agrees

private theorem cast_layout {n k : Nat} (h : n = k) (ms : Fin k → Tree ι) (packed : Bool) :
    (Tree.record .union packed k ms).layout =
      (CLayout.aggregate .union packed fun j : Fin n => (ms (j.cast h)).layout).field := by
  cases h; rfl

theorem payload_layout (packed : Bool) :
    (b.payload packed).layout = (CLayout.aggregate .union packed b.layouts.member).field :=
  cast_layout b.slots.count_eq _ packed

end ArmBundle

/-- Typed reflection must agree with the selected geometry *arm by arm*. -/
class ArmTrees (ι : outParam Type) [l : ArmLayouts abi F] where
  bundle : ArmBundle abi F ι
  member_eq : bundle.layouts.member = l.member

@[instance_reducible] def ArmBundle.trees {abi : A} {ι : Type} {F : Fam}
    [Family.{k,0,0} F] [Ordered F] [Labels F] (b : ArmBundle abi F ι) :
    @ArmTrees _ _ abi F _ _ _ ι b.layouts := @ArmTrees.mk _ _ abi F _ _ _ ι b.layouts b rfl

namespace ArmBundle

variable {ι : Type} [l : FieldLayouts abi F] [r : FieldTrees abi F ι]

/-- Independent arms each store one value of the type at their tag. -/
abbrev directShape : Shape :=
  .union (orderedSlots F) fun t => .single "value" (El F t)

def directMembers (j : Fin (Ordered.count F)) : Tree ι :=
  let t := fromFin F j
  .named ((orderedSlots F).name t) (fieldProvider abi F t).tree

def directArms : Alternatives (directShape F)
    (.record .union false _ (directMembers abi F) : Tree ι) :=
  ⟨⟨false, directMembers abi F, rfl, fun _ => rfl⟩, fun _ => .direct rfl⟩

theorem direct_member (t : Tag F) :
    (directArms abi F).group.member t = (fieldProvider abi F t).tree := by
  change (fieldProvider abi F (fromFin F (toFin F t))).tree = _
  rw [show fromFin F (toFin F t) = t from Ordered.from_to t]

def direct : ArmBundle abi F ι where
  shape := directShape F
  slots := inferInstanceAs (SlotMap F (orderedSlots F))
  tree := .record .union false _ (directMembers abi F)
  arms := directArms abi F
  providers := ⟨fun t _ => fieldProvider abi F t, fun t => some (fieldProvider abi F t)⟩
  agrees := ⟨fun t _ => congrArg CReflect.unlabel (direct_member abi F t),
    fun t => congrArg CReflect.unlabel (direct_member abi F t)⟩

instance (priority := low) : ArmTrees abi F ι where
  bundle := direct abi F
  member_eq := funext fun j => (r.atTag (fromFin F j)).layout_eq

end ArmBundle
end Silmaril.ValueFamily
