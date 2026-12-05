module

public import Silmaril.Elf.CAbi.Records.Dynamic.Defs
public import Silmaril.Elf.Ast.Defs
public import Silmaril.Elf.Link.Dyn.Elf.Defs

/-!
# Dynamic entries and the existing ELF readers

The loader model (`Silmaril.Elf.Link.DynElf.Elf.dynFrom`) and the AST
(`Silmaril.Elf.Dyn`, in `Silmaril.Elf.Ast.Defs`) carry a dynamic entry as two natural numbers. `toAst` is that view
of an `Elf64_Dyn`: the tag's unsigned 64-bit pattern and the union storage. It forgets the
sign convention, and `ofAst?` recovers the raw record when both numbers fit in 64 bits.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Records.Elf64_Dyn

def toAst (entry : Elf64_Dyn) : Silmaril.Elf.Dyn :=
  ⟨entry.d_tag.toUInt64.toNat, entry.d_un.toNat⟩

def ofAst? (entry : Silmaril.Elf.Dyn) : Option Elf64_Dyn :=
  if entry.tag < 2 ^ 64 ∧ entry.val < 2 ^ 64 then
    some ⟨Int64.ofUInt64 (UInt64.ofNat entry.tag), UInt64.ofNat entry.val⟩
  else none

end Silmaril.Elf.CAbi.Records.Elf64_Dyn
