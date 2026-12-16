module

public import Silmaril.Elf.CAbi.Header.Reflect.Defs
public import Silmaril.Prelude.PointerMeta.Full

/-! Pointer metadata describes the stored members, including the unsigned entry address. -/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

instance : HasPointerInfo EIdent :=
  ⟨PointerMeta.ofTy PointerMeta.scalar (CLayout.HasType.ty EIdent)⟩

@[instance_reducible] def Field.pointerEvidence (Addr : Type) [HasPointerInfo Addr] (f : Field) :
    HasPointerInfo (valueType Addr f) := by cases f <;> infer_instance

instance : PointerMeta.Children Elf32_Ehdr where
  child _ := Field.pointerEvidence UInt32
  policy := .payloads

instance : PointerMeta.Children Elf64_Ehdr where
  child _ := Field.pointerEvidence UInt64
  policy := .payloads

theorem Elf32_Ehdr.pointerFree : PointerFree Elf32_Ehdr := by decide +kernel
theorem Elf64_Ehdr.pointerFree : PointerFree Elf64_Ehdr := by decide +kernel

end Silmaril.Elf.CAbi.Header
