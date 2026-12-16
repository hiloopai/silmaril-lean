module

public import Silmaril.Elf.CAbi.Header.Fields.Defs
public import Silmaril.Elf.CAbi.Header.Wire.Defs
public import Silmaril.Prelude.CReflect.Typed

/-! # The declared members of the two fixed ELF header types

Geometry follows the integer widths of the selected class. File byte order
and interpretation of the identification bytes remain with the wire model.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

instance : CLayout.HasType EIdent := ⟨.array (.leaf .unsignedChar) EI_NIDENT⟩

namespace Field

def label : Field → String
  | .e_ident => "e_ident"
  | .e_type => "e_type"
  | .e_machine => "e_machine"
  | .e_version => "e_version"
  | .e_entry => "e_entry"
  | .e_phoff => "e_phoff"
  | .e_shoff => "e_shoff"
  | .e_flags => "e_flags"
  | .e_ehsize => "e_ehsize"
  | .e_phentsize => "e_phentsize"
  | .e_phnum => "e_phnum"
  | .e_shentsize => "e_shentsize"
  | .e_shnum => "e_shnum"
  | .e_shstrndx => "e_shstrndx"

def position (f : Field) : Fin 14 := ⟨f.ctorIdx, by cases f <;> decide⟩

def atPosition (i : Fin 14) : Field := all.get i

/-- Use the unsigned scalar of the corresponding width for each numeric slot. -/
abbrev valueType (Addr : Type) : Field → Type
  | .e_ident => EIdent
  | .e_entry | .e_phoff | .e_shoff => Addr
  | .e_version | .e_flags => UInt32
  | _ => UInt16

abbrev slots (Addr : Type) : CReflect.Slots where
  count := 14
  Index := Field
  toFin := position
  fromFin := atPosition
  from_to f := by cases f <;> rfl
  to_from := by decide +kernel
  name := label
  type := valueType Addr

/-- Resolve the member from its reflected type, including the identification array. -/
@[instance_reducible] def memberType (Addr : Type) [CLayout.HasType Addr] (f : Field) :
    CLayout.HasType (valueType Addr f) := by cases f <;> infer_instance

def record (Addr : Type) [CLayout.HasType Addr] : CLayout.Record ScalarABI.CScalar 14 where
  members i := (memberType Addr (atPosition i)).ty

end Field

instance : CReflect.StructLike Elf32_Ehdr := ⟨Field.slots UInt32⟩
instance : CReflect.StructLike Elf64_Ehdr := ⟨Field.slots UInt64⟩
instance : CLayout.HasType Elf32_Ehdr := ⟨(Field.record UInt32).ty⟩
instance : CLayout.HasType Elf64_Ehdr := ⟨(Field.record UInt64).ty⟩

/-- Share the common fields. Supply the three class-specific values without narrowing. -/
def Field.project {Addr : Type} (h : Elf64_Ehdr) (entry phoff shoff : Addr) :
    (f : Field) → Field.valueType Addr f
  | .e_ident => h.e_ident
  | .e_type => UInt16.ofBitVec h.e_type
  | .e_machine => UInt16.ofBitVec h.e_machine
  | .e_version => UInt32.ofBitVec h.e_version
  | .e_entry => entry
  | .e_phoff => phoff
  | .e_shoff => shoff
  | .e_flags => UInt32.ofBitVec h.e_flags
  | .e_ehsize => UInt16.ofBitVec h.e_ehsize
  | .e_phentsize => UInt16.ofBitVec h.e_phentsize
  | .e_phnum => UInt16.ofBitVec h.e_phnum
  | .e_shentsize => UInt16.ofBitVec h.e_shentsize
  | .e_shnum => UInt16.ofBitVec h.e_shnum
  | .e_shstrndx => UInt16.ofBitVec h.e_shstrndx

def Elf32_Ehdr.getField (h : Elf32_Ehdr) (f : Field) : (Field.slots UInt32).type f :=
  Field.project (Shaped.elf32 h).fields
    (UInt32.ofBitVec h.e_entry) (UInt32.ofBitVec h.e_phoff) (UInt32.ofBitVec h.e_shoff) f

def Elf64_Ehdr.getField (h : Elf64_Ehdr) (f : Field) : (Field.slots UInt64).type f :=
  Field.project h
    (UInt64.ofBitVec h.e_entry) (UInt64.ofBitVec h.e_phoff) (UInt64.ofBitVec h.e_shoff) f

open ScalarABI (CScalar Target)

abbrev Field.group (abi : Target) (Addr : Type) [CLayout.HasType Addr] :
    CReflect.Group .struct (slots Addr) (LayoutTree.resolve abi (record Addr).ty) where
  packed := false
  members i := LayoutTree.resolve abi ((record Addr).members i)
  eq := rfl
  names i := by cases (record Addr).members i <;> trivial

instance (abi : Target) : CReflect.HasBindingIn abi Elf32_Ehdr CScalar :=
  ⟨.record (Field.group abi UInt32)⟩

instance : CReflect.HasBinding Elf32_Ehdr CScalar :=
  CReflect.HasBindingIn.select Target.x86_64SysV Elf32_Ehdr rfl

instance (abi : Target) : CReflect.HasBindingIn abi Elf64_Ehdr CScalar :=
  ⟨.record (Field.group abi UInt64)⟩

instance : CReflect.HasBinding Elf64_Ehdr CScalar :=
  CReflect.HasBindingIn.select Target.x86_64SysV Elf64_Ehdr rfl

def Field.providers (abi : Target) (Addr : Type) [CLayout.HasType Addr] :
    CReflect.FieldProviders (.explicit abi) CScalar (slots Addr) := fun f =>
  letI := memberType Addr f
  .explicit abi

instance (abi : Target) : CReflect.CTypeLikeIn abi Elf32_Ehdr CScalar where
  providers := Field.providers abi UInt32
  agrees := ⟨rfl, by intro f; cases f <;> rfl⟩

instance : CReflect.CTypeLike Elf32_Ehdr CScalar :=
  CReflect.CTypeLikeIn.select Target.x86_64SysV Elf32_Ehdr rfl

instance (abi : Target) : CReflect.CTypeLikeIn abi Elf64_Ehdr CScalar where
  providers := Field.providers abi UInt64
  agrees := ⟨rfl, by intro f; cases f <;> rfl⟩

instance : CReflect.CTypeLike Elf64_Ehdr CScalar :=
  CReflect.CTypeLikeIn.select Target.x86_64SysV Elf64_Ehdr rfl

end Silmaril.Elf.CAbi.Header
