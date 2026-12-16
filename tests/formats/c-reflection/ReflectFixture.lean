module

public import Silmaril.Prelude.ByteStruct.Thms
public import Silmaril.Prelude.CUnion.Thms
public import Silmaril.Prelude.CEnum.Thms
public import Silmaril.Prelude.Pointer.Defs
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.CUnion.Derive
import Silmaril.Prelude.CEnum.Derive

/-! Downstream consumers see the generated instances without importing the generators. -/

@[expose] public section
namespace ReflectFixture
open Silmaril

inductive Handle : Type
abbrev Ref := TypedPtr Handle

@[c_struct layout=ScalarABI.Target.i386SysV]
structure Slot (T : Type) where
  item : T

@[c_enum UInt8 (ready = 41, empty = 7)]
inductive Status where
  | ready (handle : Ref)
  | empty

@[c_union]
inductive Payload where
  | samples (values : Vector UInt32 2)
  | buffer (length : UInt32) (data : Ref)

@[c_struct]
structure Packet where
  tag : Status.Tag
  payload : Payload

/- The child dictionaries below apply only while constructing this witness. -/
structure Short where
  value : UInt64

namespace Short
open CReflect ScalarABI
abbrev sysv := Target.x86_64SysV

instance : CReflect.StructLike Short := ⟨.single "value" UInt64⟩

abbrev node : LayoutTree.Tree CScalar := .leaf .unsignedLongLong (.packed 1)
abbrev tree : LayoutTree.Tree CScalar := .record .struct false 1 (fun _ => node)

instance : HasLayoutIn sysv Short := ⟨tree.layout⟩
instance : HasLayoutTreeIn sysv Short CScalar := ⟨tree, rfl⟩
instance : HasBindingIn sysv Short CScalar :=
  ⟨.record ⟨false, fun _ => node, rfl, fun _ => trivial⟩⟩

instance : CTypeLikeIn sysv Short CScalar :=
  letI : HasLayoutIn sysv UInt64 := ⟨node.layout⟩
  letI : HasLayoutTreeIn sysv UInt64 CScalar := ⟨node, rfl⟩
  ⟨fun _ => Provider.explicit sysv (T := UInt64), ⟨rfl, fun _ => rfl⟩⟩

end Short
end ReflectFixture
