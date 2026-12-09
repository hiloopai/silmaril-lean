module

public import Silmaril.Elf.CAbi.Adapters.Header.Defs
public import Silmaril.Elf.CAbi.Parsing.Thms
import Silmaril.Proofs.Elf.CAbi.Adapters.Header

/-! # Laws for ELF64 file header (`Elf64_Ehdr`) adapters

* `elf64Ehdr` is total on exact-width 64-byte `ByteVec` inputs (`elf64Ehdr_isTotal`).
* `elf64Ehdr` and `elf64EhdrX86_64` agree with `Header.parseLE` and `Header.parseStrict`
  on `ByteVec 64`, on exact 64-byte `ByteArray` inputs, and on arbitrary `ByteArray`
  inputs under prefix semantics (`decodePrefixByteArray`).
* On inputs longer than 64 bytes, `exactByteArray` rejects with `Error.tooLong` while
  `Header.parseLE` still returns `some`, explicitly distinguishing exact framing from
  `Header.parseLE`'s prefix-like behavior.
* `validateX86_64`, `StrictX86_64Profile`, and `LinuxGnuMachineProfile` share one
  validation policy with `Header.parseStrict`.
-/

@[expose] public section

namespace Silmaril.Elf.CAbi.Adapters

open Silmaril Silmaril.Elf.CAbi.Parsing Silmaril.Elf.CAbi.Header

@[simp] theorem elf64Ehdr_width : elf64Ehdr.width = 64 := rfl
@[simp] theorem elf64EhdrX86_64_width : elf64EhdrX86_64.width = 64 := rfl
@[simp] theorem elf64EhdrLinuxGnu_width (machine : Elf64_Half) :
    (elf64EhdrLinuxGnu machine).width = 64 := rfl

theorem elf64Ehdr_isTotal : elf64Ehdr.IsTotal :=
  Decoder.total_isTotal headerSize decodeRawEhdr

theorem parseStrict_eq_bind_validateX86_64 (bs : ByteArray) :
    parseStrict bs = (parseLE bs).bind validateX86_64 := rfl

theorem validateX86_64_eq_some_iff (h : RawEhdr) (v : X86_64Ehdr) :
    validateX86_64 h = some v ↔ StrictX86_64Profile h ∧ v.1.1.1.1 = h :=
  Proofs.Elf.CAbi.Adapters.validateX86_64_eq_some_iff h v

theorem validateX86_64_isSome_iff (h : RawEhdr) :
    (validateX86_64 h).isSome = true ↔ StrictX86_64Profile h :=
  Proofs.Elf.CAbi.Adapters.validateX86_64_isSome_iff h

/-! ## Agreement with `Header.parseLE` and `Header.parseStrict` -/

theorem elf64Ehdr_decode_eq_parseLE (bytes : ByteVec headerSize) :
    elf64Ehdr.decode bytes = parseLE bytes.toByteArray :=
  Proofs.Elf.CAbi.Adapters.elf64Ehdr_decode_eq_parseLE bytes

theorem elf64EhdrX86_64_decode_eq_parseStrict (bytes : ByteVec headerSize) :
    elf64EhdrX86_64.decode bytes = parseStrict bytes.toByteArray :=
  Proofs.Elf.CAbi.Adapters.elf64EhdrX86_64_decode_eq_parseStrict bytes

/-- Prefix-like `Header.parseLE` agrees with `elf64Ehdr.decodePrefixByteArray` on every
`ByteArray` (both short inputs and inputs with trailing bytes). -/
theorem elf64Ehdr_decodePrefixByteArray_toOption_fst (bs : ByteArray) :
    (elf64Ehdr.decodePrefixByteArray bs).toOption.map Prod.fst = parseLE bs :=
  Proofs.Elf.CAbi.Adapters.elf64Ehdr_decodePrefixByteArray_toOption_fst bs

/-- Prefix-like `Header.parseStrict` agrees with `elf64EhdrX86_64.decodePrefixByteArray`
on every `ByteArray`. -/
theorem elf64EhdrX86_64_decodePrefixByteArray_toOption_fst (bs : ByteArray) :
    (elf64EhdrX86_64.decodePrefixByteArray bs).toOption.map Prod.fst = parseStrict bs :=
  Proofs.Elf.CAbi.Adapters.elf64EhdrX86_64_decodePrefixByteArray_toOption_fst bs

theorem elf64Ehdr_decodePrefixByteArray_of_ge (bs : ByteArray) (h : headerSize ≤ bs.size) :
    ∃ hdr, elf64Ehdr.decodePrefixByteArray bs = .ok (hdr, bs.extract headerSize bs.size) ∧
      parseLE bs = some hdr :=
  Proofs.Elf.CAbi.Adapters.elf64Ehdr_decodePrefixByteArray_of_ge bs h

theorem elf64EhdrX86_64_decodePrefixByteArray_eq_ok_iff (bs : ByteArray)
    (h : headerSize ≤ bs.size) (v : X86_64Ehdr) (rest : ByteArray) :
    elf64EhdrX86_64.decodePrefixByteArray bs = .ok (v, rest) ↔
      parseStrict bs = some v ∧ rest = bs.extract headerSize bs.size :=
  Proofs.Elf.CAbi.Adapters.elf64EhdrX86_64_decodePrefixByteArray_eq_ok_iff bs h v rest

/-- Exact-width agreement on `ByteArray` inputs of size exactly 64. -/
theorem elf64Ehdr_exactByteArray_toOption_of_size (bs : ByteArray) (h : bs.size = headerSize) :
    (elf64Ehdr.exactByteArray bs).toOption = parseLE bs :=
  Proofs.Elf.CAbi.Adapters.elf64Ehdr_exactByteArray_toOption_of_size bs h

/-- Exact-width strict agreement on `ByteArray` inputs of size exactly 64. -/
theorem elf64EhdrX86_64_exactByteArray_toOption_of_size (bs : ByteArray)
    (h : bs.size = headerSize) :
    (elf64EhdrX86_64.exactByteArray bs).toOption = parseStrict bs :=
  Proofs.Elf.CAbi.Adapters.elf64EhdrX86_64_exactByteArray_toOption_of_size bs h

/-- Explicit contrast between exact framing and `Header.parseLE`'s prefix-like semantics:
when `bs.size > 64`, `exactByteArray` rejects with `Error.tooLong` while `parseLE` still
returns `some`. -/
theorem elf64Ehdr_exactByteArray_tooLong_while_parseLE_isSome (bs : ByteArray)
    (h : headerSize < bs.size) :
    elf64Ehdr.exactByteArray bs = .error (.tooLong bs.size headerSize) ∧
      (parseLE bs).isSome = true :=
  Proofs.Elf.CAbi.Adapters.elf64Ehdr_exactByteArray_tooLong_while_parseLE_isSome bs h

/-! ## Profile refinement and compatibility -/

theorem elf64EhdrX86_64_decode_eq_some_iff (bytes : ByteVec headerSize) (v : X86_64Ehdr) :
    elf64EhdrX86_64.decode bytes = some v ↔ elf64Ehdr.decode bytes = some v.1.1.1.1 :=
  Proofs.Elf.CAbi.Adapters.elf64EhdrX86_64_decode_eq_some_iff bytes v

theorem elf64EhdrX86_64_apply_invalid_of_not_profile {bytes : ByteVec headerSize}
    (hNot : ¬ StrictX86_64Profile (decodeRawEhdr bytes)) :
    elf64EhdrX86_64.apply bytes = .error .invalid :=
  Proofs.Elf.CAbi.Adapters.elf64EhdrX86_64_apply_invalid_of_not_profile hNot

theorem elf64EhdrLinuxGnu_decode_eq_some_iff (machine : Elf64_Half)
    (bytes : ByteVec headerSize) (v : { h : RawEhdr // LinuxGnuMachineProfile machine h }) :
    (elf64EhdrLinuxGnu machine).decode bytes = some v ↔ elf64Ehdr.decode bytes = some v.val :=
  Decoder.refine_decode_eq_some_iff elf64Ehdr (LinuxGnuMachineProfile machine) bytes v

theorem elf64EhdrLinuxGnu_apply_invalid_of_not_profile (machine : Elf64_Half)
    {bytes : ByteVec headerSize}
    (hNot : ¬ LinuxGnuMachineProfile machine (decodeRawEhdr bytes)) :
    (elf64EhdrLinuxGnu machine).apply bytes = .error .invalid :=
  Decoder.refine_apply_invalid_of_not elf64Ehdr (LinuxGnuMachineProfile machine) rfl hNot

/-- `elf64EhdrX86_64` and `elf64EhdrLinuxGnu EM_X86_64` enforce the exact same profile
and project to the same raw header on every 64-byte input. -/
theorem elf64EhdrX86_64_compatible_with_linuxGnu (bytes : ByteVec headerSize) :
    (elf64EhdrX86_64.decode bytes).map (fun v => v.1.1.1.1) =
      ((elf64EhdrLinuxGnu EM_X86_64).decode bytes).map Subtype.val :=
  Proofs.Elf.CAbi.Adapters.elf64EhdrX86_64_compatible_with_linuxGnu bytes

end Silmaril.Elf.CAbi.Adapters
