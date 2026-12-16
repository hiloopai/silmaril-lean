module

import ReflectFixture
import Silmaril.Prelude.CEnum.Reflection.Pointer
import Silmaril.Prelude.CReflect.Thms
import Silmaril.Prelude.Pointer.Representation
import Silmaril.Prelude.LayoutTree.Normal.Family

open Silmaril ReflectFixture
open ScalarABI (Target CScalar)
open CReflect (shapeOf bindingOf bindingIn CTypeLikeIn)
namespace ReflectImports

theorem item {T : Type} (x : Slot T) :
    (Slot.reflectedFields Slot.field.item).get x = x.item := rfl

theorem arms (x : Payload) :
    Payload.reflectedArms.Fields 1 = (UInt32 × Ref) ∧
    Payload.reflectedArms.put (Payload.variant x) (Payload.reflectedArms.get x) = x :=
  ⟨rfl, Payload.reflectedArms.put_get x⟩

theorem source :
    (shapeOf Packet).variants.count = 1 ∧
    (shapeOf Payload).variants.count = 2 ∧
    ((shapeOf Payload).fields (1 : Fin 2)).name (1 : Fin 2) = "data" ∧
    ((shapeOf Payload).fields (1 : Fin 2)).type (1 : Fin 2) = Ref :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem layoutAgreement {A : Type} (abi : A) [ABI.Aligned abi CScalar]
    (v : (shapeOf Payload).variants.Index) (i : ((shapeOf Payload).fields v).Index) :
    let b := bindingIn abi Payload
    (b.field v i).node.layout = (b.fieldProvider (CTypeLikeIn.providers (abi := abi) (T := Payload)) v i).layout :=
  (bindingIn abi Payload).field_layout _ CTypeLikeIn.agrees v i

private def standard : CReflect.Provider UInt64 CScalar (.explicit Target.x86_64SysV) :=
  .explicit Target.x86_64SysV

theorem standardTree : standard.tree = .leaf .unsignedLongLong ⟨8, 8, by decide⟩ := rfl

theorem checkCaptured :
    let b := bindingIn Target.x86_64SysV Short
    let r := CTypeLikeIn.providers (abi := Target.x86_64SysV) (T := Short)
    let i := (0 : Fin 1)
    ((shapeOf Short).fields i).type i = UInt64 ∧
    (b.fieldProvider r i i).matches (b.field i i).node ∧
    ¬ standard.matches (b.field i i).node := by
  refine ⟨rfl, (bindingIn Target.x86_64SysV Short).field_matches _ CTypeLikeIn.agrees _ _, ?_⟩
  intro h
  have bad : 1 = 8 := congrArg (·.size) h.layout_eq
  contradiction

theorem profiles :
    (layoutOf Packet).toPair = (24, 8) ∧
    (layoutIn Target.i386SysV Packet).toPair = (12, 4) ∧
    ((bindingOf Payload).field (1 : Fin 2) (1 : Fin 2)).offset = 8 ∧
    ((bindingIn Target.i386SysV Payload).field (1 : Fin 2) (1 : Fin 2)).offset = 4 :=
  by decide +kernel

theorem alternatives (i : (dnfOf Packet).alternatives.Index) :
    (UnionLike.arm (dnfOf Packet) i).layout = layoutOf Packet := by
  fail_if_success have := conjOf Packet
  exact dnfOf_layout Packet

theorem pointer :
    PointerDefault Ref ∧ PointerIn Target.win64 Ref ∧
    PointerIn Target.i386SysV (TypedPtr Handle UInt32) ∧
    PointerDecl.target? (NonNull Ref) = some Handle ∧
    PointerDecl.nullable? (NonNull Ref) = some false ∧
    PointerDecl.nullable? Ref = some true :=
  ⟨inferInstance, inferInstance, inferInstance, rfl, rfl, rfl⟩

theorem sameSize :
    layoutOf Ref = layoutOf UInt64 ∧
    ¬ (CReflect.Provider.default (T := UInt64)).matches (treeOf Ref) := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

theorem mismatch : ¬ PointerIn Target.i386SysV Ref := by
  fail_if_success have := layoutOf Handle
  fail_if_success have := (inferInstance : PointerIn Target.i386SysV Ref)
  intro h
  have bad : 8 = 4 := h.width_eq
  contradiction

theorem bytes : ByteStruct.CWidth Target.x86_64SysV Ref := by
  fail_if_success have := (inferInstance : ByteStruct.CWidth Target.i386SysV Ref)
  fail_if_success have := layoutRepIn Target.i386SysV Ref
  infer_instance

theorem arrays :
    pointerInfo (NonNull Ref) = .direct ∧
    pointerInfo (Vector Ref 2) = .indirect ∧
    PointerFree (Vector Ref 0) ∧
    pointerInfo (Vector Handle 1) = .unknown ∧
    pointerInfo (Handle × Ref) = .indirect :=
  ⟨rfl, rfl, inferInstance, rfl, rfl⟩

theorem occurrences :
    PointerMeta.direct Payload (1 : Fin 2) = [(1 : Fin 2)] ∧
    PointerMeta.indirect Packet (0 : Fin 1) = [Packet.field.payload] ∧
    PointerMeta.either (Slot Handle) (0 : Fin 1) = [] ∧
    PointerMeta.unknown (Slot Handle) (0 : Fin 1) = [Slot.field.item] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem generic (T : Type) [HasPointerInfo T] [PointerFree T] :
    PointerFree (Slot T) := inferInstance

theorem typedSlot {A : Type} (abi : A) [ABI.Aligned abi CScalar] (T : Type)
    [CLayout.HasType T] [HasLayoutIn abi T] [HasLayoutTreeIn abi T CScalar]
    [ByteStruct.ReflectedField.Matches abi T] :
    Nonempty (CTypeLikeIn abi (Slot T) CScalar) := ⟨inferInstance⟩

theorem selected :
    CReflect.CTypeLike.profile (T := Slot Payload) = .explicit Target.i386SysV ∧
    PointerMeta.Full (Slot Payload) CScalar := ⟨rfl, inferInstance⟩

theorem agreement {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    PointerMeta.FullIn abi (Slot Payload) CScalar ∧
    PointerMeta.FullIn abi Packet CScalar :=
  ⟨inferInstance, inferInstance⟩

section
local instance : HasPointerInfo Payload := ⟨.free⟩

theorem incompatible : ¬ PointerMeta.Full (Slot Payload) CScalar := by
  fail_if_success have := (inferInstance : PointerMeta.Full (Slot Payload) CScalar)
  decide +kernel

end

theorem unknown :
    ¬ PointerFree (Slot Handle) ∧
    ¬ PointerMeta.Info.direct.Refines .free := by
  fail_if_success have := pointerInfo Handle
  fail_if_success have := (inferInstance : PointerFree (Slot Handle))
  exact ⟨by decide +kernel, by simp [PointerMeta.Info.Refines]⟩

theorem erased (p : Ref) :
    (CEnum.variant (Status.ready p)).val = 0 ∧
    CEnum.codeAt Status 0 = (41 : UInt8) ∧
    CEnum.index? Status (0 : UInt8) = none := by
  fail_if_success have := layoutOf Status
  exact ⟨rfl, rfl, rfl⟩

theorem stored :
    ((shapeOf Status.Tag).fields Status.Tag.ready).count = 0 ∧
    (bindingOf Status.Tag).variant? Status.Tag.ready = none ∧
    PointerFree (CEnum.Closed Status) ∧ PointerMeta.Full Status.Tag CScalar := by
  fail_if_success have := pointerInfo Status
  exact ⟨rfl, rfl, inferInstance, inferInstance⟩

section
local instance : HasPointerInfo UInt8 := ⟨.unknown⟩

theorem unresolvedTag : ¬ PointerMeta.Full Status.Tag CScalar := by
  fail_if_success have := (inferInstance : PointerMeta.Full Status.Tag CScalar)
  decide +kernel

end
end ReflectImports
