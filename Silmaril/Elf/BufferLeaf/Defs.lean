module

public import Silmaril.Elf.Link.ElfBind.Defs
public import Silmaril.Elf.Check.Defs
public import Silmaril.X86.BufferLeaf.Defs

/-! # File binding for checked x86-64 buffer leaves

An untrusted row selects a static symbol-table index, supplies its expected
name, virtual address, and whole body, and chooses a typed rule. The symbol
reader checks the record and its name. The existing ELF reader checks the
same address and extent in a file-backed, read-only executable PT_LOAD.
-/

@[expose] public section

namespace Silmaril.Elf.BufferLeaf

open Silmaril.Elf.Link
open Silmaril.Elf.Link.DynElf (Name Rd blobRead)
open Silmaril.X86 (Byte Word)
open Silmaril.X86.BufferLeaf (Rule)
open Silmaril.X86.Link (Blob)

/-- One claimed local function and its exact bytes. -/
structure Function where
  name : Name
  symbolIndex : Nat
  address : Nat
  code : List Byte

/-- Check the selected local STT_FUNC record and its name in the section-linked
string table. The entry size must equal the length of the supplied code. -/
def Function.symbolRead (f : Function) : Rd Unit := do
  let sections ← ElfBind.Elf.shdrs
  let (symtab, index) ← Rd.ofOption (sections.zipIdx.find? fun row => row.1.kind == 2)
  let sectionOffset ← DynElf.Elf.u64 0x28
  let entrySize ← DynElf.Elf.u64 (sectionOffset + 64 * index + 56)
  Rd.guard (entrySize = 24 ∧ symtab.size % 24 = 0 ∧ f.symbolIndex < symtab.size / 24)
  let strings ← Rd.ofOption sections[symtab.link]?
  Rd.guard (strings.kind = 3)
  let offset := symtab.off + 24 * f.symbolIndex
  let sym ← ElfBind.Elf.symAt offset
  let size ← DynElf.Elf.u64 (offset + 16)
  Rd.guard (sym.bind = 0 ∧ sym.type = 2 ∧ 0 < sym.shndx ∧ sym.shndx < 0xff00 ∧
    sym.shndx < sections.length ∧ sym.value = f.address ∧ size = f.code.length)
  Rd.guard (!f.name.isEmpty && f.name.all (fun byte => decide (0 < byte ∧ byte < 256)))
  Rd.guard (sym.name + f.name.length + 1 ≤ strings.size)
  Rd.guard (← DynElf.Elf.strIs (strings.off + sym.name) f.name)

/-- Check symbol and file-backed executable bytes with one byte oracle. -/
def checkLayout (read : Check.Src) (f : Function) : Bool :=
  f.symbolRead.run read == some () &&
    (ElfBind.codeRead f.address f.code.length).run read == some (Blob.valueLE f.code)

/-- Check the file claim and the chosen rule. -/
def check (read : Check.Src) (f : Function) (rule : Rule) : Bool :=
  checkLayout read f && Silmaril.X86.BufferLeaf.check rule f.code

/-- The symbol and the executable bytes agree with the declared ELF file. -/
structure Layout (file : Blob) (f : Function) : Prop where
  symbol : f.symbolRead.run (blobRead file) = some ()
  code : ElfBind.CodeAt file f.address f.code

/-- File and machine evidence for the given rule. -/
structure Verified (file : Blob) (f : Function) (rule : Rule) : Prop where
  layout : Layout file f
  correct : ∀ entry : Word, Silmaril.X86.BufferLeaf.Correct rule entry f.code

end Silmaril.Elf.BufferLeaf
