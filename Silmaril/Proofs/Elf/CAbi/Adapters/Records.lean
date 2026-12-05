module

public import Silmaril.Elf.CAbi.Adapters.Defs
public import Silmaril.Elf.CAbi.Parsing.Thms
public import Silmaril.Prelude.Bytes.Thms
public import Silmaril.Prelude.ByteVec.Thms

public section

namespace Silmaril.Proofs.Elf.CAbi.Adapters

open Silmaril Silmaril.Elf.CAbi.Parsing Silmaril.Elf.CAbi.Records Silmaril.Elf.CAbi.Adapters

theorem toKBytes_readLE_eq {n : Nat} (bytes : ByteVec n) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) (off w : Nat) :
    (toKBytes bytes).readLE off w = t.readLE off w := by
  have hwf : (toKBytes bytes).wf = true := rfl
  rw [KBytes.readLE_eq (toKBytes bytes) hwf off w, KBytes.readLE_eq t ht off w]
  have hToList : (toKBytes bytes).toList = t.toList := hList
  rw [hToList]

theorem elf64Sym_decode_eq_kbytes (bytes : ByteVec Elf64_Sym.byteSize) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) :
    elf64Sym.decode bytes = Elf64_Sym.decode t 0 := by
  have h := toKBytes_readLE_eq bytes t ht hList
  simp [elf64Sym, Elf64_Sym.decode, Wire.readU32, Wire.readU8, Wire.readU16, Wire.readU64, h]

theorem elf64Rel_decode_eq_kbytes (bytes : ByteVec Elf64_Rel.byteSize) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) :
    elf64Rel.decode bytes = Elf64_Rel.decode t 0 := by
  have h := toKBytes_readLE_eq bytes t ht hList
  simp [elf64Rel, Elf64_Rel.decode, Wire.readU64, h]

theorem elf64Rela_decode_eq_kbytes (bytes : ByteVec Elf64_Rela.byteSize) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) :
    elf64Rela.decode bytes = Elf64_Rela.decode t 0 := by
  have h := toKBytes_readLE_eq bytes t ht hList
  simp [elf64Rela, Elf64_Rela.decode, Wire.readU64, Wire.readI64, h]

theorem elf64Nhdr_decode_eq_kbytes (bytes : ByteVec Elf64_Nhdr.byteSize) (t : KBytes)
    (ht : t.wf = true) (hList : bytes.toListLE = t.toList) :
    elf64Nhdr.decode bytes = Elf64_Nhdr.decode t 0 := by
  have h := toKBytes_readLE_eq bytes t ht hList
  simp [elf64Nhdr, Elf64_Nhdr.decode, Wire.readU32, h]

theorem elf64Sym_isTotal : elf64Sym.IsTotal := by
  intro bytes
  simp [elf64Sym, toKBytes, Elf64_Sym.decode, Elf64_Sym.byteSize,
    Wire.readU32, Wire.readU8, Wire.readU16, Wire.readU64, KBytes.readLE, KBytes.len]

theorem elf64Rel_isTotal : elf64Rel.IsTotal := by
  intro bytes
  simp [elf64Rel, toKBytes, Elf64_Rel.decode, Elf64_Rel.byteSize,
    Wire.readU64, KBytes.readLE, KBytes.len]

theorem elf64Rela_isTotal : elf64Rela.IsTotal := by
  intro bytes
  simp [elf64Rela, toKBytes, Elf64_Rela.decode, Elf64_Rela.byteSize,
    Wire.readU64, Wire.readI64, KBytes.readLE, KBytes.len]

theorem elf64Nhdr_isTotal : elf64Nhdr.IsTotal := by
  intro bytes
  simp [elf64Nhdr, toKBytes, Elf64_Nhdr.decode, Elf64_Nhdr.byteSize,
    Wire.readU32, KBytes.readLE, KBytes.len]

end Silmaril.Proofs.Elf.CAbi.Adapters
