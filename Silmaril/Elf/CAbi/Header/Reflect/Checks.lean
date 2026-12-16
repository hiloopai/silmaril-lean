module

import Silmaril.Elf.CAbi.Header.Reflect.Thms
import Silmaril.Elf.CAbi.Header.Reflect.Pointers

open Silmaril CReflect Elf.CAbi.Header

example : (shapeOf Elf32_Ehdr).variants.count = 1 := rfl
example : (StructLike.fields Elf64_Ehdr).count = 14 := rfl
example : (StructLike.fields Elf32_Ehdr).type .e_entry = UInt32 := rfl
example : (StructLike.fields Elf64_Ehdr).type .e_shoff = UInt64 := rfl
example : (StructLike.fields Elf64_Ehdr).name (Field.atPosition 6) = "e_shoff" := rfl
example : (layoutOf Elf64_Ehdr).toPair = (64, 8) := rfl
example : (layoutIn ScalarABI.Target.i386SysV Elf64_Ehdr).toPair = (64, 4) := rfl
example : (layoutOf Elf32_Ehdr).toPair = (52, 4) := rfl

-- Width belongs to the concrete type even for malformed selectors.
private def raw : Elf32_Ehdr :=
  ⟨⟨0x7f, 0x45, 0x4c, 0x46, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0xff⟩,
    ET_EXEC, EM_386, 1, 0x89abcdef, 52, 0, 0, 52, 0, 0, 0, 0, 0⟩

example : raw.getField .e_entry = (0x89abcdef : UInt32) := rfl
example : (raw.getField .e_ident : EIdent).ei_pad6 = 0xff := rfl
example : ((Shaped.elf32 raw).encode.drop 24).take 4 = [0x89, 0xab, 0xcd, 0xef] :=
  by decide +kernel

example (h : Elf64_Ehdr) : (h.getField .e_shoff : UInt64).toBitVec = h.e_shoff := rfl

example : True := by
  fail_if_success have : HasLayout Shaped := inferInstance
  trivial

example : CTypeLike Elf32_Ehdr ScalarABI.CScalar := inferInstance
example (a : ScalarABI.Target) : CTypeLikeIn a Elf64_Ehdr ScalarABI.CScalar := inferInstance
example : PointerMeta.direct Elf64_Ehdr (0 : Fin 1) = [] ∧ PointerMeta.indirect Elf64_Ehdr (0 : Fin 1) = [] ∧
    PointerMeta.unknown Elf64_Ehdr (0 : Fin 1) = [] := by decide +kernel
example : PointerMeta.either Elf32_Ehdr (0 : Fin 1) = [] ∧ PointerMeta.unknown Elf32_Ehdr (0 : Fin 1) = [] :=
  by decide +kernel
example : True := by
  fail_if_success have : Pointer ((StructLike.fields Elf64_Ehdr).type .e_entry) := inferInstance
  trivial

example : PointerFree Elf32_Ehdr := inferInstance
example : PointerMeta.Full Elf32_Ehdr ScalarABI.CScalar := inferInstance
example (abi : ScalarABI.Target) : PointerMeta.FullIn abi Elf32_Ehdr ScalarABI.CScalar :=
  inferInstance

example : PointerFree Elf64_Ehdr := inferInstance
example : PointerMeta.Full Elf64_Ehdr ScalarABI.CScalar := inferInstance
example (abi : ScalarABI.Target) : PointerMeta.FullIn abi Elf64_Ehdr ScalarABI.CScalar :=
  inferInstance
