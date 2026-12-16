module

public import Silmaril.Prelude.PointerMeta.Examples

/-! Stored tags and independent arms with the same geometry as a free word. -/

@[expose] public section
namespace Silmaril.PointerMeta.Examples
open CReflect ScalarABI

structure Handle where
  raw : UInt64

instance : PointerDecl Handle := ⟨none, some true⟩
instance : CLayout.HasType Handle := ⟨CLayout.HasType.ty UInt64⟩

example : pointerInfo Handle = .direct := rfl
example : treeOf Handle = treeOf UInt64 := rfl

structure Word where
  raw : UInt64

instance : CLayout.HasType Word := ⟨CLayout.HasType.ty UInt64⟩

structure Status (Code : Type) where
  code : Code

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar] (Code : Type) [CLayout.HasType Code]

instance : HasShape (Status Code) := ⟨.union (.single "ok" Unit) fun _ => .empty⟩
instance : CLayout.HasType (Status Code) := ⟨CLayout.HasType.ty Code⟩
instance : HasBinding (Status Code) CScalar := ⟨.enum Code⟩
instance : HasBindingIn abi (Status Code) CScalar := ⟨.enum Code⟩
instance : CTypeLike (Status Code) CScalar := ⟨.default, .default (T := Code), rfl⟩
instance : CTypeLikeIn abi (Status Code) CScalar := ⟨.explicit abi (T := Code), rfl⟩

instance [Child Code] : Children (Status Code) :=
  ⟨fun _ i => Fin.elim0 i, policyOf (bindingOf (Status Code)) CTypeLike.providers⟩

structure Packet (Tag Arm : Type) where
  tag : Tag
  payload : Arm

variable (Tag Arm : Type) [CLayout.HasType Tag] [CLayout.HasType Arm]

instance : HasShape (Packet Tag Arm) :=
  ⟨.union (.single "data" Arm) fun _ => .single "bits" UInt64⟩

instance : CLayout.HasType (Packet Tag Arm) :=
  ⟨.record .struct false 2 fun i => if i = 0 then CLayout.HasType.ty Tag
    else .record .union false 1 fun _ => CLayout.HasType.ty UInt64⟩

instance : HasBindingIn abi (Packet Tag Arm) CScalar where
  binding := .tagged Tag
    ⟨false, fun i => LayoutTree.resolve abi (if i = 0 then CLayout.HasType.ty Tag
      else .record .union false 1 fun _ => CLayout.HasType.ty UInt64), rfl, fun _ => resolve_name abi _ _⟩
    ⟨⟨false, fun _ => treeIn abi UInt64, rfl, fun _ => trivial⟩, fun _ => .direct rfl⟩

class WordArm (U : Type) [CLayout.HasType U] : Prop where
  eq : CLayout.HasType.ty U = CLayout.HasType.ty UInt64

instance : WordArm Handle := ⟨rfl⟩
instance : WordArm Word := ⟨rfl⟩
instance : WordArm UInt64 := ⟨rfl⟩

variable [WordArm Arm]

instance : CTypeLikeIn abi (Packet Tag Arm) CScalar where
  providers := (.explicit abi (T := Tag), ⟨fun _ _ => .explicit abi (T := UInt64),
    fun _ => some (.explicit abi (T := Arm))⟩)
  agrees := ⟨resolve_member abi _, fun _ _ => rfl, fun _ =>
    congrArg (fun ty => unlabel (LayoutTree.resolve abi ty)) (WordArm.eq (U := Arm)).symm⟩

instance : HasBinding (Packet Tag Arm) CScalar := HasBindingIn.select Target.x86_64SysV _ rfl
instance : CTypeLike (Packet Tag Arm) CScalar := CTypeLikeIn.select Target.x86_64SysV _ rfl

instance [Child Tag] : Children (Packet Tag Arm) :=
  ⟨fun _ _ => inferInstanceAs (HasPointerInfo UInt64),
    policyOf (bindingOf (Packet Tag Arm)) CTypeLike.providers⟩

-- Missing independent metadata cannot be reconstructed from the payload field.
example : pointerInfo (Cell (Packet UInt32 UInt64)) = .unknown := rfl
example : ¬Full (Packet UInt32 UInt64) CScalar := by decide +kernel
example : ¬FullIn abi (Packet UInt32 UInt64) CScalar := of_decide_eq_false rfl

instance [arm : Child Arm] : ArmInfo (Packet Tag Arm) := ⟨fun _ => arm.evidence⟩

example : Full (Status UInt32) CScalar := inferInstance
example : FullIn abi (Status UInt32) CScalar := inferInstance
example : Full (Packet UInt32 UInt64) CScalar := inferInstance
example : FullIn abi (Packet UInt32 UInt64) CScalar := inferInstance
example : pointerInfo (Status Handle) = .direct := rfl
example : pointerInfo (Packet Handle UInt64) = .indirect := by decide +kernel
example : (ArmInfo.child (T := Packet UInt32 Handle) (0 : Fin 1)).info = .direct := rfl
example : pointerInfo (Status Word) = .unknown := rfl
example : pointerInfo (Packet Word UInt64) = .unknown := by decide +kernel

example : ¬PointerFree (Status Handle) := by decide +kernel
example : ¬PointerFree (Status Word) := by decide +kernel
example : ¬PointerFree (Packet Handle UInt64) := by decide +kernel
example : ¬PointerFree (Packet Word UInt64) := by decide +kernel

-- The nominal arm contributes even if its independent tree looks like a free field.
example : pointerInfo (Packet UInt32 Handle) = .indirect := rfl
example : pointerInfo (Packet UInt32 Word) = .unknown := rfl
example : pointerInfo (Packet Word Handle) = .indirect := rfl
example : pointerInfo (Packet Handle Word) = .indirect := rfl
example : pointerInfo (Cell (Status Handle)) = .indirect := rfl
example : pointerInfo (Cell (Status Word)) = .unknown := rfl
example : (indirectPaths (Cell (Packet UInt32 Handle))).length = 1 := by decide +kernel
example : (unknownPaths (Cell (Packet UInt32 Word))).length = 1 := by decide +kernel
example : ¬Full (Cell (Packet UInt32 Handle)) CScalar := by decide +kernel
example : ¬FullIn abi (Cell (Packet UInt32 Word)) CScalar := of_decide_eq_false rfl
example : ¬PointerFree (Cell (Vector (Packet UInt32 Handle) 2)) := by decide +kernel
example : ¬PointerFree (Cell (Vector (Packet UInt32 Word) 2)) := by decide +kernel
example : PointerFree (Cell (Vector (Packet UInt32 Word) 0)) := inferInstance

example (U : Type) [HasShape U] [Children U] [Overrides U] [ArmInfo U]
    (v : (shapeOf U).variants.Index) {k : Info} (hk : nominal? U v = some k) (hne : k ≠ .free)
    (n : Nat) (hn : n ≠ 0) : ¬PointerFree (Cell (Vector U n)) := by
  have child := stored_nonfree_of_nominal U v hk hne
  have arr : (stored U).array n ≠ .free := fun h => ((Info.array_free_iff _ _).mp h).elim hn child
  exact fun h => stored_nonfree_of_field (Cell (Vector U n)) (0 : Fin 1) (0 : Fin 1) rfl arr (Check.proof h)

section WrongGrouping

local instance : ArmInfo (Packet UInt32 UInt64) := ArmInfo.grouped _

example : ¬Full (Packet UInt32 UInt64) CScalar := by decide +kernel
example : ¬FullIn abi (Packet UInt32 UInt64) CScalar := of_decide_eq_false rfl

end WrongGrouping

-- Even a policy chosen entirely from the integer tree has to pass the typed checks.
section TreeOnly

local instance : Children (Status Code) :=
  ⟨fun _ i => Fin.elim0 i, treePolicy (bindingOf (Status Code)) CTypeLike.providers⟩

local instance : Children (Packet Tag Arm) :=
  ⟨fun _ _ => inferInstanceAs (HasPointerInfo UInt64),
    treePolicy (bindingOf (Packet Tag Arm)) CTypeLike.providers⟩

example : PointerFree (Status Handle) := inferInstance
example : PointerFree (Packet Handle UInt64) := inferInstance
example : ¬PointerFree (Packet UInt32 Handle) := by decide +kernel
example : ¬Full (Status Handle) CScalar := by decide +kernel
example : ¬FullIn abi (Status Handle) CScalar := of_decide_eq_false rfl
example : ¬Full (Status Word) CScalar := by decide +kernel
example : ¬FullIn abi (Status Word) CScalar := of_decide_eq_false rfl
example : ¬Full (Packet Handle UInt64) CScalar := by decide +kernel
example : ¬FullIn abi (Packet Handle UInt64) CScalar := of_decide_eq_false rfl
example : ¬Full (Packet Word UInt64) CScalar := by decide +kernel
example : ¬FullIn abi (Packet Word UInt64) CScalar := of_decide_eq_false rfl
example : ¬Full (Packet UInt32 Handle) CScalar := by decide +kernel
example : ¬FullIn abi (Packet UInt32 Handle) CScalar := of_decide_eq_false rfl
example : ¬Full (Packet UInt32 Word) CScalar := by decide +kernel
example : ¬FullIn abi (Packet UInt32 Word) CScalar := of_decide_eq_false rfl
example : True := by
  fail_if_success have : Full (Status Handle) CScalar := inferInstance
  fail_if_success have : FullIn abi (Packet UInt32 Handle) CScalar := inferInstance
  trivial

end TreeOnly
end Silmaril.PointerMeta.Examples
