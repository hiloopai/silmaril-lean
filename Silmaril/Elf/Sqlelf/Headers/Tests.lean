module

public import Silmaril.Elf.Sqlelf.Headers.Defs
public import Silmaril.Elf.CAbi.Bridge.Fixtures

/-! # `elf_headers` regressions

Closed by kernel reduction on `Silmaril.Elf.CAbi.Bridge.Fixtures.fixture` and small x86-64 byte
variants. Expected rows were checked against SQLELF `b6546b0` with LIEF `0.17.6` on the exact same
bytes (`docs/projects/sqlelf.md`):

* `fixture` (SysV `ei_osabi = 0`, `ET_EXEC`, `EM_X86_64`) and its `ELFOSABI_LINUX = 3` variant:
  both produce the same `HeaderRow`;
* `e_version = 0`: `version` remains `"CURRENT"` (`e_ident[EI_VERSION]`, not `e_version`);
* `is_pie` pairs:
  * `ET_DYN` with only `PT_LOAD` (`isPie = false`) vs `ET_DYN` with `PT_INTERP` (`isPie = true`),
    plus `ET_EXEC` with `PT_INTERP` (`isPie = false`);
  * `ET_DYN` with `PT_LOAD`-wrapped `PT_DYNAMIC` + `DT_FLAGS_1 = DF_1_PIE` (`isPie = true`,
    static-PIE style) vs `DT_FLAGS_1 = DF_1_NOW` (`isPie = false`);
* explicit restrictions kept distinct from `invalid`:
  * broken ELF magic -> `invalid`;
  * unknown `e_type` (`0xfe00`) and unknown `e_machine` (`0x1234`) -> `unsupported` (upstream
    raises `AttributeError`);
  * `ET_DYN` with unwrapped `PT_DYNAMIC` -> `unsupported` (LIEF 0.17.6's fallback stream yields no
    dynamic entries).
-/

namespace Silmaril.Elf.Sqlelf.Headers.Tests

open Silmaril.Elf.CAbi.Bridge.Fixtures

/-- `bs` with the `w` bytes at `o` replaced by `v`, little-endian. -/
def setLE (bs : List Nat) (o w v : Nat) : List Nat :=
  bs.take o ++ le v w ++ bs.drop (o + w)

/-- An `Elf64_Phdr` record. -/
def phdr (kind flags offset vaddr paddr filesz memsz align : Nat) : List Nat :=
  le kind 4 ++ le flags 4 ++ le offset 8 ++ le vaddr 8 ++ le paddr 8 ++
    le filesz 8 ++ le memsz 8 ++ le align 8

/-- The `elf_headers` rows of a byte list at `/fixture.elf`. -/
def rowsOf (bs : List Nat) : Option (List HeaderRow) :=
  (ofBlob "/fixture.elf" (Silmaril.Elf.CAbi.Bridge.Fixtures.blob bs)).rows?

/-- The outcome of a byte list as a tag: 0 invalid, 1 unsupported, 2 rows. -/
def tagOf (bs : List Nat) : Nat :=
  match ofBlob "/fixture.elf" (Silmaril.Elf.CAbi.Bridge.Fixtures.blob bs) with
  | .invalid => 0
  | .unsupported => 1
  | .rows _ => 2

/-! ## The fixture: SysV (`ei_osabi = 0`), Linux/GNU (`ei_osabi = 3`), and `e_version = 0` -/

example : rowsOf fixture = some
    [⟨"/fixture.elf", "EXEC", "X86_64", "CURRENT", 0x400078, false⟩] := by
  decide +kernel

/-- Same fixture with `ei_osabi = ELFOSABI_LINUX (3)`. -/
def linuxOsAbi : List Nat := setLE fixture 7 1 3

example : rowsOf linuxOsAbi = some
    [⟨"/fixture.elf", "EXEC", "X86_64", "CURRENT", 0x400078, false⟩] := by
  decide +kernel

/-- Same fixture with `e_version = 0` while `e_ident[EI_VERSION] = 1`. -/
def eVersionZero : List Nat := setLE fixture 20 4 0

example : rowsOf eVersionZero = some
    [⟨"/fixture.elf", "EXEC", "X86_64", "CURRENT", 0x400078, false⟩] := by
  decide +kernel

/-! ## `is_pie` pair 1: `ET_DYN` alone vs `ET_DYN` + `PT_INTERP` (and `ET_EXEC` + `PT_INTERP`) -/

/-- `fixture` with `e_type = ET_DYN` and only `PT_LOAD` (no `PT_INTERP`, no `PT_DYNAMIC`). -/
def etDynNoPie : List Nat := setLE fixture 16 2 3

example : rowsOf etDynNoPie = some
    [⟨"/fixture.elf", "DYN", "X86_64", "CURRENT", 0x400078, false⟩] := by
  decide +kernel

/-- `ET_DYN` with a `PT_INTERP` segment pointing to the leading NUL byte of `.shstrtab`. -/
def etDynInterp : List Nat :=
  setLE (setLE (setLE etDynNoPie 64 4 3) (64 + 8) 8 124) (64 + 32) 8 1

example : rowsOf etDynInterp = some
    [⟨"/fixture.elf", "DYN", "X86_64", "CURRENT", 0x400078, true⟩] := by
  decide +kernel

/-- `ET_EXEC` with `PT_INTERP`: still `isPie = false`. -/
def etExecInterp : List Nat := setLE etDynInterp 16 2 2

example : rowsOf etExecInterp = some
    [⟨"/fixture.elf", "EXEC", "X86_64", "CURRENT", 0x400078, false⟩] := by
  decide +kernel

/-! ## `is_pie` pair 2: `ET_DYN` + `PT_LOAD`-wrapped `PT_DYNAMIC` with/without `DF_1_PIE` -/

/-- Minimal 208-byte x86-64 `ET_DYN` with a `PT_LOAD` wrapping `PT_DYNAMIC` containing a single
`DT_FLAGS_1` entry with value `flags1Val` followed by `DT_NULL`, and no `PT_INTERP`. -/
def dynFlags1Fixture (flags1Val : Nat) : List Nat :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ le 0 8 ++
  le 3 2 ++ le 0x3e 2 ++ le 1 4 ++ le 0x1000 8 ++
  le 64 8 ++ le 0 8 ++ le 0 4 ++
  le 64 2 ++ le 56 2 ++ le 2 2 ++ le 64 2 ++ le 0 2 ++ le 0 2 ++
  phdr 1 5 0 0 0 208 208 0x1000 ++
  phdr 2 6 176 176 176 32 32 8 ++
  le DT_FLAGS_1 8 ++ le flags1Val 8 ++ le 0 8 ++ le 0 8

/-- Static-PIE style: `ET_DYN` + `PT_DYNAMIC` + `DT_FLAGS_1 = DF_1_PIE`. -/
def etDynFlags1Pie : List Nat := dynFlags1Fixture DF_1_PIE

/-- Shared-library style: `ET_DYN` + `PT_DYNAMIC` + `DT_FLAGS_1 = DF_1_NOW (1)`. -/
def etDynFlags1Now : List Nat := dynFlags1Fixture 1

example : rowsOf etDynFlags1Pie = some
    [⟨"/fixture.elf", "DYN", "X86_64", "CURRENT", 0x1000, true⟩] := by
  decide +kernel

example : rowsOf etDynFlags1Now = some
    [⟨"/fixture.elf", "DYN", "X86_64", "CURRENT", 0x1000, false⟩] := by
  decide +kernel

/-! ## `invalid` vs `unsupported` are distinct -/

/-- A broken ELF magic number: rejected by the parse (`invalid`). -/
def badMagic : List Nat := setLE fixture 1 3 0x5a5958

example : tagOf badMagic = 0 := by decide +kernel

/-- Unknown `e_type = 0xfe00`: parses, but `unsupported` (upstream raises `AttributeError`). -/
example : tagOf (setLE fixture 16 2 0xfe00) = 1 := by decide +kernel

/-- Unknown `e_machine = 0x1234`: parses, but `unsupported` (upstream raises `AttributeError`). -/
example : tagOf (setLE fixture 18 2 0x1234) = 1 := by decide +kernel

/-- `ET_DYN` with `PT_DYNAMIC` not wrapped by any `PT_LOAD`: parses, but `unsupported` because
LIEF 0.17.6's fallback stream yields empty `dynamic_entries`. -/
def etDynUnwrappedDynamic : List Nat :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ le 0 8 ++
  le 3 2 ++ le 0x3e 2 ++ le 1 4 ++ le 0x1000 8 ++
  le 64 8 ++ le 0 8 ++ le 0 4 ++
  le 64 2 ++ le 56 2 ++ le 1 2 ++ le 64 2 ++ le 0 2 ++ le 0 2 ++
  phdr 2 6 120 120 120 32 32 8 ++
  le DT_FLAGS_1 8 ++ le DF_1_PIE 8 ++ le 0 8 ++ le 0 8

example : tagOf etDynUnwrappedDynamic = 1 := by decide +kernel

end Silmaril.Elf.Sqlelf.Headers.Tests
