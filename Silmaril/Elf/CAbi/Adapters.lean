module

public import Silmaril.Elf.CAbi.Adapters.Thms
public import Silmaril.Elf.CAbi.Adapters.Header.Thms

/-! # Combined ELF64 C ABI parsing adapters entry point

Re-exports both the fixed-width ELF64 record adapters (`elf64Sym`, `elf64Rel`,
`elf64Rela`, `elf64Nhdr`, `elf64SymGeneric`) from `Silmaril.Elf.CAbi.Adapters.Thms`
and the 64-byte ELF64 file header adapters (`elf64Ehdr`, `elf64EhdrX86_64`,
`elf64EhdrLinuxGnu`, `validateX86_64`) from `Silmaril.Elf.CAbi.Adapters.Header.Thms`.
-/
