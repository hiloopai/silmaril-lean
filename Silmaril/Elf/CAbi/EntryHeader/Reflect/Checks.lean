module

import Silmaril.Elf.CAbi.EntryHeader.Reflect.Thms
import Silmaril.Elf.CAbi.EntryHeader.Reflect.Pointers

open Silmaril Elf.CAbi EntryHeader CReflect

private def ph : Program.Elf64_Phdr := ⟨1, 4, 256, 2^64 - 1, 0, 8, 8, 16⟩
private def sh : Section.Elf64_Shdr := ⟨1, 2, 0, 0, 16, 24, 2^32 - 1, 0, 8, 0⟩

example : (StructLike.fields Program.Elf64_Phdr).type .p_vaddr = Nat := rfl
example : (StructLike.fields (Checked .program)).type .p_vaddr = UInt64 := rfl
example : (StructLike.fields (Checked .sectionHeader)).type .sh_link = UInt32 := rfl
example : ((check? .program ph).map fun h => (h.getField .p_vaddr : UInt64).toNat)
    = some (2^64 - 1) := by decide +kernel
example : ((check? .sectionHeader sh).map fun h => (h.getField .sh_link : UInt32).toNat)
    = some (2^32 - 1) := by decide +kernel
example : (check? .program { ph with p_offset := 2^64 }).isNone := by decide +kernel
example : (check? .sectionHeader { sh with sh_link := 2^32 }).isNone := by decide +kernel

example : True := by
  fail_if_success have : HasLayout Program.Elf64_Phdr := inferInstance
  fail_if_success have : HasLayout Section.Elf64_Shdr := inferInstance
  trivial

example : PointerFree (Checked .program) := inferInstance
example : PointerMeta.Full (Checked .program) ScalarABI.CScalar := inferInstance
example (abi : ScalarABI.Target) : PointerMeta.FullIn abi (Checked .program) ScalarABI.CScalar :=
  inferInstance

example : PointerFree (Checked .sectionHeader) := inferInstance
example : PointerMeta.Full (Checked .sectionHeader) ScalarABI.CScalar := inferInstance
example (abi : ScalarABI.Target) : PointerMeta.FullIn abi (Checked .sectionHeader) ScalarABI.CScalar :=
  inferInstance
