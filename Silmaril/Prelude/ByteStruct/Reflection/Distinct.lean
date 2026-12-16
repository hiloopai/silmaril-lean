module

import Silmaril.Prelude.ByteStruct.Derive

/-! Search budgets for records with many independently selected child providers. -/

namespace Silmaril.ByteStruct.Reflection.Distinct

open CReflect ScalarABI

@[c_struct]
structure Handles where
  f1 : TypedPtr (Fin 1)
  f2 : TypedPtr (Fin 2)
  f3 : TypedPtr (Fin 3)
  f4 : TypedPtr (Fin 4)
  f5 : TypedPtr (Fin 5)
  f6 : TypedPtr (Fin 6)
  f7 : TypedPtr (Fin 7)
  f8 : TypedPtr (Fin 8)
  f9 : TypedPtr (Fin 9)
  f10 : TypedPtr (Fin 10)
  f11 : TypedPtr (Fin 11)
  f12 : TypedPtr (Fin 12)
  f13 : TypedPtr (Fin 13)
  f14 : TypedPtr (Fin 14)
  f15 : TypedPtr (Fin 15)
  f16 : TypedPtr (Fin 16)
  f17 : TypedPtr (Fin 17)
  f18 : TypedPtr (Fin 18)
  f19 : TypedPtr (Fin 19)
  f20 : TypedPtr (Fin 20)
  f21 : TypedPtr (Fin 21)
  f22 : TypedPtr (Fin 22)
  f23 : TypedPtr (Fin 23)
  f24 : TypedPtr (Fin 24)
  f25 : TypedPtr (Fin 25)
  f26 : TypedPtr (Fin 26)
  f27 : TypedPtr (Fin 27)
  f28 : TypedPtr (Fin 28)
  f29 : TypedPtr (Fin 29)
  f30 : TypedPtr (Fin 30)
  f31 : TypedPtr (Fin 31)
  f32 : TypedPtr (Fin 32)

example : ValueFamily.Product Handles Handles.FieldFamily := inferInstance
example : ValueFamily.ProjectFieldTo Handles Handles.FieldFamily Handles.FieldTag.f32
    (TypedPtr (Fin 32)) := inferInstance

@[c_struct]
structure Chunks where
  f1 : Blob.FixedBytes 1
  f2 : Blob.FixedBytes 2
  f3 : Blob.FixedBytes 3
  f4 : Blob.FixedBytes 4
  f5 : Blob.FixedBytes 5
  f6 : Blob.FixedBytes 6
  f7 : Blob.FixedBytes 7
  f8 : Blob.FixedBytes 8
  f9 : Blob.FixedBytes 9
  f10 : Blob.FixedBytes 10
  f11 : Blob.FixedBytes 11
  f12 : Blob.FixedBytes 12
  f13 : Blob.FixedBytes 13
  f14 : Blob.FixedBytes 14
  f15 : Blob.FixedBytes 15
  f16 : Blob.FixedBytes 16
  f17 : Blob.FixedBytes 17
  f18 : Blob.FixedBytes 18
  f19 : Blob.FixedBytes 19
  f20 : Blob.FixedBytes 20
  f21 : Blob.FixedBytes 21
  f22 : Blob.FixedBytes 22
  f23 : Blob.FixedBytes 23
  f24 : Blob.FixedBytes 24
  f25 : Blob.FixedBytes 25
  f26 : Blob.FixedBytes 26
  f27 : Blob.FixedBytes 27
  f28 : Blob.FixedBytes 28
  f29 : Blob.FixedBytes 29
  f30 : Blob.FixedBytes 30
  f31 : Blob.FixedBytes 31
  f32 : Blob.FixedBytes 32

example : (StructLike.fields Handles).type Handles.field.f32 = TypedPtr (Fin 32) := rfl
example : (StructLike.fields Chunks).type Chunks.field.f17 = Blob.FixedBytes 17 := rfl
example : StructLayout.PackedStruct Chunks := inferInstance
example : Chunks.byteLayout.width = Chunks.defaultLayout.size := Chunks.width_eq

section
local instance : PointerMeta.Children Handles := Handles.instPointerChildren
local instance : CTypeLikeIn Target.x86_64SysV Handles CScalar :=
  Handles.instCTypeLikeIn Target.x86_64SysV
local instance : CTypeLikeIn Target.win64 Handles CScalar :=
  Handles.instCTypeLikeIn Target.win64

local instance : PointerMeta.Children Chunks := Chunks.instPointerChildren
local instance : CTypeLikeIn Target.x86_64SysV Chunks CScalar :=
  Chunks.instCTypeLikeIn Target.x86_64SysV
local instance : CTypeLikeIn Target.win64 Chunks CScalar :=
  Chunks.instCTypeLikeIn Target.win64

example : PointerMeta.Full Chunks CScalar := inferInstance
example : PointerMeta.FullIn Target.win64 Chunks CScalar := inferInstance

example : PointerMeta.Full Handles CScalar := inferInstance
example : PointerMeta.FullIn Target.win64 Handles CScalar := inferInstance
end

section
set_option synthInstance.maxSize 256

example : CTypeLike Handles CScalar := inferInstance
example : CTypeLikeIn Target.win64 Handles CScalar := inferInstance
example : PointerMeta.Full Handles CScalar := inferInstance
example : PointerMeta.FullIn Target.win64 Handles CScalar := inferInstance
example : (PointerMeta.fields Handles (0 : Fin 1)).direct = List.finRange 32 := by decide +kernel

example : CTypeLike Chunks CScalar := inferInstance
example : CTypeLikeIn Target.win64 Chunks CScalar := inferInstance
example : PointerMeta.Full Chunks CScalar := inferInstance
example : PointerMeta.FullIn Target.win64 Chunks CScalar := inferInstance
example : PointerFree Chunks := inferInstance

local instance : HasLayoutTreeIn Target.win64 (TypedPtr (Fin 17)) CScalar :=
  ⟨.leaf .unsignedLongLong (layoutIn Target.win64 (TypedPtr (Fin 17))), rfl⟩

example : HasBindingIn Target.win64 Handles CScalar := inferInstance
#check_failure (inferInstance : CTypeLikeIn Target.win64 Handles CScalar)
example : CTypeLike Handles CScalar := inferInstance
end

end Silmaril.ByteStruct.Reflection.Distinct
