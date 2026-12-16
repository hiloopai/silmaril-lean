module

public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive
public import Silmaril.Prelude.ByteStruct.PrivateImport
import Silmaril.Prelude.CReflect.Thms
meta import Silmaril.Prelude.CReflect.Projection
meta import Silmaril.Prelude.ByteStruct.Reflection.Defs

/-! Type and projection recovery without a byte provider for the payload. -/

@[expose] public section
namespace Silmaril.ByteStruct.Reflection.Examples

@[c_struct packed]
structure Checked (T : Type) where
  code : UInt8
  nonzero : code ≠ 0
  item : T

example {T : Type} (x : Checked T) :
    (Checked.reflectedFields Checked.field.item).get x = x.item := rfl

example (T : Type) : (Checked.reflectedFields (T := T) Checked.field.code).type = UInt8 := rfl

example : Checked.field.item.val = 1 := rfl
example : (layoutOf (Checked Float)).toPair = (9, 1) := by decide +kernel
#check_failure Checked.field.nonzero
#check_failure Checked.getter.nonzero

@[c_struct]
structure Witness : Type where
  valid : True

example : (layoutOf Witness).size = 0 := rfl

example (x : PrivateImport.Entry) :
    (PrivateImport.Entry.reflectedFields PrivateImport.Entry.field.tag).get x = x.tag := rfl

@[c_struct packed]
structure Prefix (n : Nat) where
  magic : Blob.FixedBytes n
  flags : UInt16

example (n : Nat) : (Prefix.byteLayout (n := n)).width = (Prefix.defaultLayout (n := n)).size :=
  Prefix.width_eq

@[c_struct]
structure Batch where
  items : Vector PrivateImport.Entry 2
  empty : Vector UInt64 0

example : (layoutOf Batch).toPair = (8, 8) := by decide +kernel
example : ((treeOf Batch).leafAt? [0, 1, 0]).map (·.path) =
    some [.member .struct false 0, .name "items", .element 1, .member .struct false 0, .name "tag"] :=
  by decide +kernel
example : Batch.byteLayout.width = 8 := by decide +kernel

example (n : Nat) (abi : ScalarABI.Target) : CWidth abi (Vector UInt16 n) := inferInstance

open CReflect ScalarABI
open PrivateImport

example : CTypeLike (Box UInt32) CScalar := inferInstance
example : PointerMeta.Full (Box UInt32) CScalar := inferInstance
example : HasConjLayoutTree (Box UInt32) CScalar := inferInstance
example : HasConjLayoutTreeIn Target.win64 (Box UInt32) CScalar := inferInstance
example : HasConjLayoutTree (Box (Vector (Box Entry) 2)) CScalar := inferInstance
example (abi : Target) (T : Type) [CLayout.HasType T] [ReflectedField.Product T] :
    HasConjLayoutTreeIn abi (Box T) CScalar := inferInstance

inductive DataRef
inductive CallbackRef
instance : CLayout.HasType DataRef := ⟨.leaf .pointer⟩
instance : CLayout.HasType CallbackRef := ⟨.leaf .pointer⟩

example : (PointerMeta.fields (Box DataRef) (0 : Fin 1)).unknown = [0] := by decide +kernel
#check_failure (inferInstance : PointerMeta.Full (Box DataRef) CScalar)

instance : PointerDecl DataRef := ⟨none, none⟩
instance : PointerDecl CallbackRef := ⟨some (UInt32 → Unit), none⟩

example : PointerDecl.target? DataRef = none := rfl
example : @PointerDecl.target? ((StructLike.fields (Box CallbackRef)).type Box.field.item)
    (inferInstanceAs (PointerDecl CallbackRef)) = some (UInt32 → Unit) := rfl
example : PointerDecl.nullable? CallbackRef = none := rfl
example : (PointerMeta.fields (Box CallbackRef) (0 : Fin 1)).direct = [0] := by decide +kernel
example : PointerMeta.Full (Box DataRef) CScalar := inferInstance
example : PointerMeta.FullIn Target.i386SysV (Box CallbackRef) CScalar := inferInstance
#check_failure (inferInstance : Pointer CallbackRef)
#check_failure (inferInstance : PointerDefault DataRef)
#check_failure (inferInstance : Blob.Image CallbackRef)
#check_failure (inferInstance : PointerFree (Box DataRef))

example (P : Type) [Pointer P] : (PointerMeta.fields (Box P) (0 : Fin 1)).direct = [0] := rfl
example : PointerDecl.target? (TypedPtr Entry) = some Entry := rfl
example : PointerDecl.nullable? (TypedPtr Entry) = some true := rfl
example : PointerDefault (TypedPtr Entry) := inferInstance

inductive Choice
instance : CLayout.HasType Choice := ⟨.record .union false 2 [.leaf .int, .leaf .float].get⟩
example : CTypeLike (Box Choice) CScalar := inferInstance
example : (bindingOf (Box Choice)).flatten.layout = layoutOf (Box Choice) := treeOf_layout _
#check_failure (inferInstance : HasConjLayoutTree (Box Choice) CScalar)
#check_failure (inferInstance : HasConjLayoutTreeIn Target.win64 (Box (Vector Choice 0)) CScalar)

example (T : Type) [HasPointerInfo T] [PointerFree T] : PointerFree (Box (Box T)) := inferInstance
example (T : Type) [HasPointerInfo T] [PointerFree T] [HasPointerInfo Future] [PointerFree Future] :
    PointerFree (Late T) := inferInstance
example : (PointerMeta.fields (Late UInt32) (0 : Fin 1)).unknown = [0] := by decide +kernel
#check_failure (inferInstance : PointerFree (Late UInt32))
section
local instance : HasPointerInfo Future := ⟨.free⟩
example : PointerFree (Late UInt32) := inferInstance
example (T : Type) [HasPointerInfo T] [PointerFree T] : PointerFree (Late T) := inferInstance
#check_failure (inferInstance : PointerFree (Late (TypedPtr Unit)))
end

inductive HandleArm
instance : CLayout.HasType HandleArm := ⟨.record .union false 1 [.leaf .unsignedLongLong].get⟩
instance : HasShape HandleArm :=
  ⟨.union (.single "handle" (TypedPtr Unit)) fun _ => .single "bits" UInt64⟩
instance : PointerMeta.Children HandleArm :=
  ⟨fun _ _ => inferInstanceAs (HasPointerInfo UInt64), .payloads⟩

example : CTypeLike (Box HandleArm) CScalar := inferInstance
example : pointerInfo (Box HandleArm) = .unknown := rfl
#check_failure (inferInstance : PointerFree (Box HandleArm))
#check_failure (inferInstance : PointerMeta.Full (Box HandleArm) CScalar)

section
local instance : PointerMeta.ArmInfo HandleArm :=
  ⟨fun _ => some (inferInstanceAs (HasPointerInfo (TypedPtr Unit)))⟩

example : CTypeLikeIn Target.win64 (Box HandleArm) CScalar := inferInstance
example : pointerInfo (Box HandleArm) = .indirect := rfl
example : (PointerMeta.fields (Box (Vector HandleArm 2)) (0 : Fin 1)).indirect = [0] := by decide +kernel
example : PointerFree (Box (Vector HandleArm 0)) := inferInstance
#check_failure (inferInstance : PointerFree (Box (Box HandleArm)))
#check_failure (inferInstance : PointerMeta.FullIn Target.win64 (Box HandleArm) CScalar)
end

example (T : Type) : (shapeOf (Checked T)).variants.count = 1 := rfl
example (T : Type) : (shapeOf (Checked T)).variants.type (0 : Fin 1) = Checked T := rfl
example (T : Type) : (StructLike.fields (Checked T)).Index = Fin 2 := rfl
example (T : Type) (i : Fin 2) :
    (StructLike.fields (Checked T)).toFin ((StructLike.fields (Checked T)).fromFin i) = i := rfl
example (T : Type) : (StructLike.fields (Checked T)).type Checked.field.item = T := rfl
example : (StructLike.fields Batch).name Batch.field.items = "items" := rfl
example : (StructLike.fields Witness).count = 0 := rfl
example : HasBinding (Checked Float) CScalar := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] (T : Type) [CLayout.HasType T] :
    HasBindingIn abi (Checked T) CScalar := inferInstance

inductive Opaque
instance : CLayout.HasType Opaque := ⟨.leaf .unsignedLongLong⟩

@[c_struct]
structure Pair where
  fst : Opaque
  snd : Opaque

example : (PointerMeta.fields Pair (0 : Fin 1)).unknown = [0, 1] := by decide +kernel
example : ¬ PointerFree Pair := by decide +kernel

section
local instance : HasPointerInfo Opaque := ⟨.direct⟩
example : (PointerMeta.fields Pair (0 : Fin 1)).direct = [0, 1] := by decide +kernel
example : pointerInfo Pair = .indirect := by decide +kernel
end

example : CTypeLike Witness CScalar := inferInstance
example : CTypeLike Batch CScalar := inferInstance
example (n : Nat) : CTypeLike (Prefix n) CScalar := inferInstance
example (T : Type) [CLayout.HasType T] : CTypeLike (Checked T) CScalar := inferInstance
example (abi : Target) : CTypeLikeIn abi (Checked PrivateImport.Entry) CScalar := inferInstance
example : PointerFree Batch := inferInstance
example (n : Nat) : PointerFree (Prefix n) := inferInstance
example (T : Type) [HasPointerInfo T] [PointerFree T] : PointerFree (Checked T) := inferInstance
#check_failure (inferInstance : PointerFree (Checked Opaque))

@[c_struct layout=Target.i386SysV]
structure Callback where
  mode : UInt8
  data : TypedPtr Opaque

@[c_struct packed]
structure Operations where
  callback : Callback
  next : TypedPtr Callback
  slots : Vector (TypedPtr Opaque) 2
  unused : Vector (TypedPtr Opaque) 0
  pending : Opaque

example : CTypeLike Operations CScalar := inferInstance
example : CTypeLike Callback CScalar := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    CTypeLikeIn abi Operations CScalar := inferInstance
example : (bindingOf Callback).tag? = none := rfl
example : ((bindingOf Callback).field (0 : Fin 1) Callback.field.data).offset = 4 := by decide +kernel
example : ((bindingIn Target.x86_64SysV Callback).field (0 : Fin 1) Callback.field.data).offset = 8 :=
  by decide +kernel
example : (bindingOf Operations).flatten.layout = layoutOf Operations := treeOf_layout _
example : ((bindingOf Operations).field (0 : Fin 1) Operations.field.callback).effective.toPair =
    (16, 1) := by decide +kernel
example : (PointerMeta.fields Operations (0 : Fin 1)).direct = [1] := by decide +kernel
example : (PointerMeta.fields Operations (0 : Fin 1)).indirect = [0, 2] := by decide +kernel
example : (PointerMeta.fields Operations (0 : Fin 1)).either = [0, 1, 2] := by decide +kernel
example : (PointerMeta.fields Operations (0 : Fin 1)).unknown = [4] := by decide +kernel
example : ¬ PointerFree Operations := by decide +kernel
example : PointerIn Target.x86_64SysV (TypedPtr Opaque) := inferInstance
#check_failure (inferInstance : PointerIn Target.i386SysV (TypedPtr Opaque))

section
local instance : HasLayoutTreeIn Target.x86_64SysV Opaque CScalar :=
  ⟨.leaf .double (layoutIn Target.x86_64SysV Opaque), rfl⟩

example : HasBinding Pair CScalar := inferInstance
#check_failure (inferInstance : CTypeLike Pair CScalar)
#check_failure (inferInstance : CTypeLikeIn Target.x86_64SysV Pair CScalar)
example : CTypeLikeIn Target.win64 Pair CScalar := inferInstance
end

example : PointerMeta.Full Batch CScalar := inferInstance
example : PointerMeta.Full Callback CScalar := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] (T : Type) :
    PointerMeta.FullIn abi (Checked (TypedPtr T)) CScalar := inferInstance
#check_failure (inferInstance : PointerFree Pair)
#check_failure (inferInstance : PointerMeta.Full Pair CScalar)
#check_failure (inferInstance : PointerMeta.Full Operations CScalar)

section
local instance : HasPointerInfo UInt8 := ⟨.direct⟩
example : pointerInfo (Checked UInt32) = .indirect := by decide +kernel
#check_failure (inferInstance : PointerFree (Checked UInt32))
end

@[c_struct]
private structure Block where
  (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Opaque)
  (c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7 : Opaque)
example : (StructLike.fields Block).count = 32 := rfl
example : (StructLike.fields Block).equivFin Block.field.d7 = 31 := rfl
example : HasConjLayoutTree Block CScalar := inferInstance
example : CTypeLike Block CScalar := inferInstance
example : (PointerMeta.fields Block (0 : Fin 1)).unknown.length = 32 := by decide +kernel

#guard (PointerMeta.fields Block (0 : Fin 1)).unknown == List.finRange 32
#guard ((List.finRange 32).map fun (i : Fin 32) =>
    ((bindingOf Block).fieldProvider (CTypeLike.providers (T := Block)) (0 : Fin 1) i).layout.size)
    == List.replicate 32 8

inductive Uniform where
  | slot

instance : ABI.Aligned Uniform.slot CScalar where
  size _ := 16
  alignment _ := 8
  positive _ := by decide

@[c_struct layout=Uniform.slot]
structure Wide where
  first : Opaque
  second : Opaque

example : CTypeLike Wide CScalar := inferInstance
example : ((bindingOf Wide).field (0 : Fin 1) Wide.field.second).offset = 16 := by decide +kernel
example : (layoutOf Wide).toPair = (32, 8) := by decide +kernel
example : (layoutIn Target.i386SysV Wide).toPair = (16, 4) := by decide +kernel

end Silmaril.ByteStruct.Reflection.Examples
