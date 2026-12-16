module

public import Silmaril.Elf.CAbi.Header.Reflect.Defs
public import Silmaril.Prelude.CReflect.Projection

/-! Agreement with the existing ELF field spans on the three modeled x86 targets. -/

public section
namespace Silmaril.Elf.CAbi.Header

open ScalarABI (Target)

theorem Elf32_Ehdr.geometry (abi : Target) :
    (layoutIn abi Elf32_Ehdr).toPair = (Layout.elf32.size, 4) := by cases abi <;> rfl

theorem Elf64_Ehdr.geometry (abi : Target) :
    (layoutIn abi Elf64_Ehdr).toPair = (Layout.elf64.size, abi.wide.align) := by cases abi <;> rfl

theorem Field.placement (abi : Target) (Addr : Type) [CLayout.HasType Addr] :
    (group abi Addr).placement = (record Addr).layout abi := by
  simp only [CReflect.Group.placement, LayoutTree.resolve_layout, CLayout.Record.layout, record]

theorem Field.member32 (abi : Target) (f : Field) :
    (((record UInt32).layout abi).row f.position).span = f.span32 := by
  cases abi <;> cases f <;> rfl

theorem Field.member64 (abi : Target) (f : Field) :
    (((record UInt64).layout abi).row f.position).span = f.span64 := by
  cases abi <;> cases f <;> rfl

theorem Elf32_Ehdr.projection (abi : Target) (f : Field) :
    let p := (CReflect.bindingIn abi Elf32_Ehdr).field (0 : Fin 1) f
    Span.mk p.offset p.node.layout.size = f.span32 := by cases abi <;> cases f <;> rfl

theorem Elf64_Ehdr.projection (abi : Target) (f : Field) :
    let p := (CReflect.bindingIn abi Elf64_Ehdr).field (0 : Fin 1) f
    Span.mk p.offset p.node.layout.size = f.span64 := by cases abi <;> cases f <;> rfl

end Silmaril.Elf.CAbi.Header
