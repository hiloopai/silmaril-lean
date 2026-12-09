module

public import Silmaril.Elf.Sqlelf.Headers.Defs
public import Silmaril.Elf.Parse.Thms
public import Silmaril.Elf.CAbi.Adapters.Header.Thms
import Silmaril.Proofs.Elf.Sqlelf.Headers.Basic

/-! # SQLELF `elf_headers` from the ELF parse: what the row is

PROVED (standard axioms):

* `ofBlob_invalid_iff`: the outcome is `invalid` exactly when the parse rejects the bytes, so
  `invalid` is never confused with `unsupported` or a projected table;
* `ofFile_rows`, `ofFile_rows_length`: a `rows` outcome is always a singleton `HeadersTable String`
  containing the file's `row?`;
* `row?_eq_some`: a row carries the explicit path, the LIEF names of `e_type`, `e_machine` and
  `e_ident[EI_VERSION]` (`"CURRENT"`), `e_entry`, and the modeled `is_pie` value;
* `readHeader_cabi`: any certified header decoded by `Silmaril.Formats.ELF.readHeader` agrees
  field-for-field with `Silmaril.Elf.CAbi.Header.parseLE` and the fixed-width adapter
  `Silmaril.Elf.CAbi.Adapters.elf64Ehdr.decodePrefixByteArray` without requiring the narrow
  Linux/GNU `ei_osabi = 3` profile;
* `ofBlob_rows_cabi`: a `rows` outcome determines the parse, certified `readHeader`, raw C ABI
  `Elf64_Ehdr` (`parseLE` and `elf64Ehdr.decodePrefixByteArray`), and matches every header-derived
  column to the raw header fields (using `e_ident[EI_VERSION]`, not `e_version`);
* `ofBlob_rows_strict_x86_64`: under the additional strict Linux/GNU x86-64 conditions
  (`e_version = 1`, `ei_osabi = 3`, `ei_abiversion = 0`, `e_machine = 62`), the same bytes also
  decode through `parseStrict` and `elf64EhdrX86_64.decodePrefixByteArray`.

NOT CLAIMED. Agreement with upstream SQLELF/LIEF is checked on the x86-64 fixtures in `Tests`
against a pinned upstream run (`sqlelf` `b6546b0`, LIEF `0.17.6`), not proved in general. LIEF may
reject a file that `Silmaril.Elf.parse` accepts, in which case upstream yields no rows.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.Headers

open Silmaril.Elf (Parses File parse)
open Silmaril.Elf.CAbi.Header (RawEhdr X86_64Ehdr HasMagic ELFCLASS64 ELFDATA2LSB EV_CURRENT
  ELFOSABI_LINUX EM_X86_64 parseLE parseStrict)
open Silmaril.Elf.CAbi.Adapters (elf64Ehdr elf64EhdrX86_64)
open Silmaril.Formats.ELF (Header readHeader)
open Silmaril.X86.Link (Blob)

/-- `invalid` means exactly that the parse rejects the bytes. -/
theorem ofBlob_invalid_iff (path : String) (F : Blob) :
    ofBlob path F = .invalid ↔ parse F = none :=
  Proofs.Elf.Sqlelf.Headers.ofBlob_invalid_iff path F

/-- The fields of a projected `HeaderRow`. -/
theorem row?_eq_some {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {r : HeaderRow} (h : row? path bytes A = some r) :
    r.path = path ∧
    fileTypeName? A.header.fileType = some r.type ∧
    machineName? A.header.machine = some r.machine ∧
    r.version = "CURRENT" ∧
    r.entry = A.header.entry ∧
    isPie? bytes A = some r.isPie :=
  Proofs.Elf.Sqlelf.Headers.row?_eq_some h

/-- A `rows` outcome for a file is a singleton table containing its `row?`. -/
theorem ofFile_rows {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {t : HeadersTable String} (h : ofFile path bytes A = .rows t) :
    ∃ r, t.rows = [r] ∧ row? path bytes A = some r :=
  Proofs.Elf.Sqlelf.Headers.ofFile_rows h

/-- A `rows` outcome always has exactly one row. -/
theorem ofFile_rows_length {path : String} {bytes : Silmaril.Formats.ELF.Bytes} {A : File}
    {t : HeadersTable String} (h : ofFile path bytes A = .rows t) :
    t.rows.length = 1 := by
  obtain ⟨r, hr, -⟩ := ofFile_rows h
  simp [hr]

/-- A `rows` outcome comes from a parse of the file. -/
theorem ofBlob_rows {path : String} {F : Blob} {t : HeadersTable String}
    (h : ofBlob path F = .rows t) :
    ∃ A, Parses F A ∧ ofFile path F.bytes A = .rows t :=
  Proofs.Elf.Sqlelf.Headers.ofBlob_rows h

/-- The certified ELF64 header reader agrees with `CAbi.Header.parseLE` and the fixed-width
adapter `elf64Ehdr.decodePrefixByteArray` without requiring `HasLinuxAbi` (`ei_osabi = 3`) or
`e_version = 1`. -/
theorem readHeader_cabi {bytes : Silmaril.Formats.ELF.Bytes} {hd : Header}
    (h : readHeader bytes = some hd) :
    ∃ raw : RawEhdr,
      parseLE (toByteArray bytes) = some raw ∧
      elf64Ehdr.decodePrefixByteArray (toByteArray bytes) =
        .ok (raw, (toByteArray bytes).extract 64 (toByteArray bytes).size) ∧
      HasMagic raw ∧
      raw.e_ident.ei_class = ELFCLASS64 ∧
      raw.e_ident.ei_data = ELFDATA2LSB ∧
      raw.e_ident.ei_version = EV_CURRENT ∧
      raw.e_ident.ei_osabi.toNat = hd.osABI ∧
      raw.e_ident.ei_abiversion.toNat = hd.abiVersion ∧
      raw.e_type.toNat = hd.fileType ∧
      raw.e_machine.toNat = hd.machine ∧
      raw.e_version.toNat = hd.version ∧
      raw.e_entry.toNat = hd.entry :=
  Proofs.Elf.Sqlelf.Headers.readHeader_cabi h

/-- A projected `elf_headers` row agrees with the parse, the certified header reader,
`CAbi.Header.parseLE`, and `elf64Ehdr.decodePrefixByteArray` under their common ELF64 LE profile
(supporting both SysV `ei_osabi = 0` and Linux/GNU `ei_osabi = 3`, and arbitrary `e_version`). -/
theorem ofBlob_rows_cabi {path : String} {F : Blob} {t : HeadersTable String}
    (h : ofBlob path F = .rows t) :
    ∃ A raw r, Parses F A ∧ readHeader F.bytes = some A.header ∧
      parseLE (toByteArray F.bytes) = some raw ∧
      elf64Ehdr.decodePrefixByteArray (toByteArray F.bytes) =
        .ok (raw, (toByteArray F.bytes).extract 64 (toByteArray F.bytes).size) ∧
      t.rows = [r] ∧
      r.path = path ∧
      fileTypeName? raw.e_type.toNat = some r.type ∧
      machineName? raw.e_machine.toNat = some r.machine ∧
      versionName? raw.e_ident.ei_version.toNat = some r.version ∧
      r.entry = raw.e_entry.toNat ∧
      isPie? F.bytes A = some r.isPie :=
  Proofs.Elf.Sqlelf.Headers.ofBlob_rows_cabi h

/-- Under the narrower strict Linux/GNU x86-64 profile (`e_version = 1`, `ei_osabi = 3`,
`ei_abiversion = 0`, `e_machine = 62`), the same bytes also decode through `parseStrict` and
`elf64EhdrX86_64.decodePrefixByteArray`. -/
theorem ofBlob_rows_strict_x86_64 {path : String} {F : Blob} {t : HeadersTable String}
    (h : ofBlob path F = .rows t)
    (hLinux : ∀ A, Parses F A →
      A.header.version = 1 ∧ A.header.osABI = ELFOSABI_LINUX.toNat ∧
      A.header.abiVersion = 0 ∧ A.header.machine = EM_X86_64.toNat) :
    ∃ A v r, Parses F A ∧
      parseStrict (toByteArray F.bytes) = some v ∧
      elf64EhdrX86_64.decodePrefixByteArray (toByteArray F.bytes) =
        .ok (v, (toByteArray F.bytes).extract 64 (toByteArray F.bytes).size) ∧
      t.rows = [r] ∧
      r.machine = "X86_64" ∧
      r.entry = v.1.1.1.1.e_entry.toNat :=
  Proofs.Elf.Sqlelf.Headers.ofBlob_rows_strict_x86_64 h hLinux

end Silmaril.Elf.Sqlelf.Headers
