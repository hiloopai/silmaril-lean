module

public import Silmaril.Elf.CAbi.Records.Defs
import Silmaril.Proofs.Elf.CAbi.Records.Basic

/-! # ELF64 C ABI record laws

The laws are byte-level.  They establish fixed extents, bounded reads, raw-bit
preservation for nibble fields, and the ELF64 `r_info` split/join convention.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Records

@[simp] theorem Elf64_Sym.encode_len (value : Elf64_Sym) :
    (Elf64_Sym.encode value).len = 24 := by
  rfl

@[simp] theorem Elf64_Rel.encode_len (value : Elf64_Rel) :
    (Elf64_Rel.encode value).len = 16 := by
  rfl

@[simp] theorem Elf64_Rela.encode_len (value : Elf64_Rela) :
    (Elf64_Rela.encode value).len = 24 := by
  rfl

@[simp] theorem Elf64_Nhdr.encode_len (value : Elf64_Nhdr) :
    (Elf64_Nhdr.encode value).len = 12 := by
  rfl

@[simp] theorem stInfoBinding_set (value binding : UInt8) :
    stInfoBinding (setStInfoBinding value binding) = UInt8.ofNat (binding.toNat % 16) :=
  Proofs.Elf.CAbi.Records.stInfoBinding_set value binding

@[simp] theorem stInfoType_set (value typ : UInt8) :
    stInfoType (setStInfoType value typ) = UInt8.ofNat (typ.toNat % 16) :=
  Proofs.Elf.CAbi.Records.stInfoType_set value typ

@[simp] theorem stOtherVisibility_set (value visibility : UInt8) :
    stOtherVisibility (setStOtherVisibility value visibility) =
      UInt8.ofNat (visibility.toNat % 4) :=
  Proofs.Elf.CAbi.Records.stOtherVisibility_set value visibility

@[simp] theorem setStInfoBinding_stInfoType (value binding : UInt8) :
    stInfoType (setStInfoBinding value binding) = stInfoType value :=
  Proofs.Elf.CAbi.Records.setStInfoBinding_stInfoType value binding

@[simp] theorem setStInfoType_stInfoBinding (value typ : UInt8) :
    stInfoBinding (setStInfoType value typ) = stInfoBinding value :=
  Proofs.Elf.CAbi.Records.setStInfoType_stInfoBinding value typ

@[simp] theorem setStOtherVisibility_high (value visibility : UInt8) :
    (setStOtherVisibility value visibility).toNat / 4 = value.toNat / 4 :=
  Proofs.Elf.CAbi.Records.setStOtherVisibility_high value visibility

@[simp] theorem rInfoSymbol_join (symbol typ : UInt32) :
    rInfoSymbol (joinRInfo symbol typ) = symbol :=
  Proofs.Elf.CAbi.Records.rInfoSymbol_join symbol typ

@[simp] theorem rInfoType_join (symbol typ : UInt32) :
    rInfoType (joinRInfo symbol typ) = typ :=
  Proofs.Elf.CAbi.Records.rInfoType_join symbol typ

@[simp] theorem joinRInfo_split (value : UInt64) :
    joinRInfo (rInfoSymbol value) (rInfoType value) = value :=
  Proofs.Elf.CAbi.Records.joinRInfo_split value

end Silmaril.Elf.CAbi.Records
