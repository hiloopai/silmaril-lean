module

public import Silmaril.Elf.CAbi.Adapters.Defs
public import Silmaril.Elf.CAbi.Parsing.Thms
import Silmaril.Proofs.Elf.CAbi.Adapters.Records

/-! # Laws for ELF64 C ABI record adapters

Every raw fixed-width record decoder (`elf64Sym`, `elf64Rel`, `elf64Rela`,
`elf64Nhdr`) is proved total on exact-width `ByteVec` inputs and proved to agree
with the corresponding `Silmaril.Elf.CAbi.Records` decoder on any well-formed
`KBytes` carrying the same byte sequence.
-/

@[expose] public section

namespace Silmaril.Elf.CAbi.Adapters

open Silmaril Silmaril.Elf.CAbi.Parsing Silmaril.Elf.CAbi.Records

@[simp] theorem toKBytes_wf {n : Nat} (bytes : ByteVec n) :
    (toKBytes bytes).wf = true := rfl

@[simp] theorem toKBytes_toList {n : Nat} (bytes : ByteVec n) :
    (toKBytes bytes).toList = bytes.toListLE := rfl

@[simp] theorem elf64Sym_width : elf64Sym.width = 24 := rfl
@[simp] theorem elf64Rel_width : elf64Rel.width = 16 := rfl
@[simp] theorem elf64Rela_width : elf64Rela.width = 24 := rfl
@[simp] theorem elf64Nhdr_width : elf64Nhdr.width = 12 := rfl
@[simp] theorem elf64SymGeneric_width : elf64SymGeneric.width = 24 := rfl

theorem elf64Sym_isTotal : elf64Sym.IsTotal :=
  Proofs.Elf.CAbi.Adapters.elf64Sym_isTotal

theorem elf64Rel_isTotal : elf64Rel.IsTotal :=
  Proofs.Elf.CAbi.Adapters.elf64Rel_isTotal

theorem elf64Rela_isTotal : elf64Rela.IsTotal :=
  Proofs.Elf.CAbi.Adapters.elf64Rela_isTotal

theorem elf64Nhdr_isTotal : elf64Nhdr.IsTotal :=
  Proofs.Elf.CAbi.Adapters.elf64Nhdr_isTotal

theorem elf64Sym_decode_eq_kbytes (bytes : ByteVec Elf64_Sym.byteSize) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) :
    elf64Sym.decode bytes = Elf64_Sym.decode t 0 :=
  Proofs.Elf.CAbi.Adapters.elf64Sym_decode_eq_kbytes bytes t ht hList

theorem elf64Rel_decode_eq_kbytes (bytes : ByteVec Elf64_Rel.byteSize) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) :
    elf64Rel.decode bytes = Elf64_Rel.decode t 0 :=
  Proofs.Elf.CAbi.Adapters.elf64Rel_decode_eq_kbytes bytes t ht hList

theorem elf64Rela_decode_eq_kbytes (bytes : ByteVec Elf64_Rela.byteSize) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) :
    elf64Rela.decode bytes = Elf64_Rela.decode t 0 :=
  Proofs.Elf.CAbi.Adapters.elf64Rela_decode_eq_kbytes bytes t ht hList

theorem elf64Nhdr_decode_eq_kbytes (bytes : ByteVec Elf64_Nhdr.byteSize) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) :
    elf64Nhdr.decode bytes = Elf64_Nhdr.decode t 0 :=
  Proofs.Elf.CAbi.Adapters.elf64Nhdr_decode_eq_kbytes bytes t ht hList

theorem elf64SymGeneric_decode_eq_some_iff (bytes : ByteVec Elf64_Sym.byteSize)
    (v : { sym : Elf64_Sym // GenericSymbolProfile sym }) :
    elf64SymGeneric.decode bytes = some v ↔ elf64Sym.decode bytes = some v.val :=
  Decoder.refine_decode_eq_some_iff elf64Sym GenericSymbolProfile bytes v

theorem elf64SymGeneric_apply_invalid_of_not_profile {bytes : ByteVec Elf64_Sym.byteSize}
    {sym : Elf64_Sym} (hd : elf64Sym.decode bytes = some sym)
    (hNot : ¬ GenericSymbolProfile sym) :
    elf64SymGeneric.apply bytes = .error .invalid :=
  Decoder.refine_apply_invalid_of_not elf64Sym GenericSymbolProfile hd hNot

end Silmaril.Elf.CAbi.Adapters
