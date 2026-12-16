module

public import Silmaril.Elf.CAbi.Program.Defs
public import Silmaril.Elf.CAbi.Section.Defs
public import Silmaril.Prelude.CReflect.Typed

/-! ELF64 program and section headers retain natural numbers in the source
model. Only the width-checked view has a fixed physical layout. -/

@[expose] public section
namespace Silmaril.Elf.CAbi

namespace Program

def Field.all : List Field :=
  [.p_type, .p_flags, .p_offset, .p_vaddr, .p_paddr, .p_filesz, .p_memsz, .p_align]

def Field.label : Field → String
  | .p_type => "p_type"
  | .p_flags => "p_flags"
  | .p_offset => "p_offset"
  | .p_vaddr => "p_vaddr"
  | .p_paddr => "p_paddr"
  | .p_filesz => "p_filesz"
  | .p_memsz => "p_memsz"
  | .p_align => "p_align"

def Elf64_Phdr.getField (h : Elf64_Phdr) : Field → Nat
  | .p_type => h.p_type
  | .p_flags => h.p_flags
  | .p_offset => h.p_offset
  | .p_vaddr => h.p_vaddr
  | .p_paddr => h.p_paddr
  | .p_filesz => h.p_filesz
  | .p_memsz => h.p_memsz
  | .p_align => h.p_align

instance : CReflect.StructLike Elf64_Phdr where
  fields := {
    count := 8, Index := Field
    toFin f := ⟨f.ctorIdx, by cases f <;> decide⟩
    fromFin := Field.all.get
    from_to f := by cases f <;> rfl
    to_from := by decide +kernel
    name := Field.label, type := fun _ => Nat }

end Program

namespace Section

def Field.all : List Field :=
  [.sh_name, .sh_type, .sh_flags, .sh_addr, .sh_offset, .sh_size, .sh_link, .sh_info,
   .sh_addralign, .sh_entsize]

def Field.label : Field → String
  | .sh_name => "sh_name"
  | .sh_type => "sh_type"
  | .sh_flags => "sh_flags"
  | .sh_addr => "sh_addr"
  | .sh_offset => "sh_offset"
  | .sh_size => "sh_size"
  | .sh_link => "sh_link"
  | .sh_info => "sh_info"
  | .sh_addralign => "sh_addralign"
  | .sh_entsize => "sh_entsize"

def Elf64_Shdr.getField (h : Elf64_Shdr) : Field → Nat
  | .sh_name => h.sh_name
  | .sh_type => h.sh_type
  | .sh_flags => h.sh_flags
  | .sh_addr => h.sh_addr
  | .sh_offset => h.sh_offset
  | .sh_size => h.sh_size
  | .sh_link => h.sh_link
  | .sh_info => h.sh_info
  | .sh_addralign => h.sh_addralign
  | .sh_entsize => h.sh_entsize

instance : CReflect.StructLike Elf64_Shdr where
  fields := {
    count := 10, Index := Field
    toFin f := ⟨f.ctorIdx, by cases f <;> decide⟩
    fromFin := Field.all.get
    from_to f := by cases f <;> rfl
    to_from := by decide +kernel
    name := Field.label, type := fun _ => Nat }

end Section

namespace EntryHeader

open ScalarABI (CScalar Target)
open CReflect

inductive Kind where | program | sectionHeader

abbrev Kind.Source : Kind → Type
  | .program => Program.Elf64_Phdr
  | .sectionHeader => Section.Elf64_Shdr

abbrev Kind.fields : Kind → Slots
  | .program => StructLike.fields Program.Elf64_Phdr
  | .sectionHeader => StructLike.fields Section.Elf64_Shdr

def Kind.slice : (k : Kind) → k.fields.Index → Nat × Nat
  | .program => Program.Field.slice
  | .sectionHeader => Section.Field.slice

def Kind.value : (k : Kind) → k.Source → k.fields.Index → Nat
  | .program => Program.Elf64_Phdr.getField
  | .sectionHeader => Section.Elf64_Shdr.getField

def Kind.wide (k : Kind) (f : k.fields.Index) := (k.slice f).2 == 8

abbrev Word : Bool → Type
  | true => UInt64
  | false => UInt32

def Word.limit : Bool → Nat
  | true => UInt64.size
  | false => UInt32.size

def Word.toNat : (wide : Bool) → Word wide → Nat
  | true => UInt64.toNat
  | false => UInt32.toNat

def Word.pack : (wide : Bool) → (n : Nat) → n < Word.limit wide → Word wide
  | true, n, h => UInt64.ofNatLT n h
  | false, n, h => UInt32.ofNatLT n h

/-- Check representability only. Unknown type and flag codes remain intact. -/
abbrev Kind.Fits (k : Kind) (h : k.Source) : Prop :=
  ∀ i : Fin k.fields.count,
    k.value h (k.fields.fromFin i) < Word.limit (k.wide (k.fields.fromFin i))

structure Checked (k : Kind) where
  raw : k.Source
  fits : k.Fits raw

def check? (k : Kind) (h : k.Source) : Option (Checked k) :=
  if p : k.Fits h then some ⟨h, p⟩ else none

abbrev Kind.slots (k : Kind) : Slots :=
  { k.fields with type := fun f => Word (k.wide f) }

def Checked.getField {k : Kind} (h : Checked k) (f : k.fields.Index) : k.slots.type f :=
  Word.pack (k.wide f) (k.value h.raw f) (by simpa only [Slots.from_to] using h.fits (k.fields.toFin f))

@[instance_reducible] def Word.descriptor (wide : Bool) : CLayout.HasType (Word wide) := by
  cases wide <;> infer_instance

def Kind.record (k : Kind) : CLayout.Record CScalar k.fields.count where
  members i := (Word.descriptor (k.wide (k.fields.fromFin i))).ty

instance (k : Kind) : StructLike (Checked k) := ⟨k.slots⟩
instance (k : Kind) : CLayout.HasType (Checked k) := ⟨k.record.ty⟩

abbrev Kind.group (k : Kind) (abi : Target) :
    Group .struct k.slots (LayoutTree.resolve abi k.record.ty) where
  packed := false
  members i := LayoutTree.resolve abi (k.record.members i)
  eq := rfl
  names i := by cases k.record.members i <;> trivial

instance (abi : Target) (k : Kind) : HasBindingIn abi (Checked k) CScalar :=
  ⟨.record (k.group abi)⟩

instance (k : Kind) : HasBinding (Checked k) CScalar :=
  HasBindingIn.select Target.x86_64SysV (Checked k) rfl

def Kind.providers (k : Kind) (abi : Target) : FieldProviders (.explicit abi) CScalar k.slots :=
  fun f =>
    letI := Word.descriptor (k.wide f)
    .explicit abi

instance (abi : Target) (k : Kind) : CTypeLikeIn abi (Checked k) CScalar where
  providers := k.providers abi
  agrees := ⟨rfl, by cases k <;> intro f <;> cases f <;> rfl⟩

instance (k : Kind) : CTypeLike (Checked k) CScalar :=
  CTypeLikeIn.select Target.x86_64SysV (Checked k) rfl

end EntryHeader
end Silmaril.Elf.CAbi
