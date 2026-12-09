module

public import Silmaril.Elf.Parse.Defs

/-! # A small ELF64 executable for the C ABI bridge regressions

`fixture` is a 408-byte x86-64 `ET_EXEC` file: one `PT_LOAD` program header at offset 64, and
four sections at offset 152: the null section, `.text` (`PROGBITS`, 4 bytes at 120),
`.shstrtab` (`STRTAB`, 22 bytes at 124) and `.bss` (`NOBITS`, 16 bytes, `sh_offset = 146`).
`fixtureWith` varies the type of `.bss`, `e_phentsize`, `e_phnum` and `e_phoff`.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Bridge.Fixtures

open Silmaril.X86.Link (Blob)

/-- `v` as `w` little-endian bytes. -/
def le (v : Nat) : Nat → List Nat
  | 0 => []
  | w + 1 => v % 256 :: le (v / 256) w

/-- An `Elf64_Shdr` record. -/
def shdr (name type flags addr offset size link info align entsize : Nat) : List Nat :=
  le name 4 ++ le type 4 ++ le flags 8 ++ le addr 8 ++ le offset 8 ++ le size 8 ++ le link 4 ++
    le info 4 ++ le align 8 ++ le entsize 8

/-- `.shstrtab`: `"\0.text\0.shstrtab\0.bss\0"`. -/
def shstrtab : List Nat :=
  [0, 0x2e, 0x74, 0x65, 0x78, 0x74, 0, 0x2e, 0x73, 0x68, 0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0,
   0x2e, 0x62, 0x73, 0x73, 0]

/-- The fixture with the given `.bss` type, `e_phoff`, `e_phentsize` and `e_phnum`. -/
def fixtureWith (bssType phoff phentsize phnum : Nat) : List Nat :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ le 0 8 ++
  le 2 2 ++ le 0x3e 2 ++ le 1 4 ++ le 0x400078 8 ++ le phoff 8 ++ le 152 8 ++ le 0 4 ++
  le 64 2 ++ le phentsize 2 ++ le phnum 2 ++ le 64 2 ++ le 4 2 ++ le 2 2 ++
  -- PT_LOAD, PF_R | PF_X
  le 1 4 ++ le 5 4 ++ le 0 8 ++ le 0x400000 8 ++ le 0x400000 8 ++ le 145 8 ++ le 145 8 ++
    le 0x1000 8 ++
  [0x90, 0x90, 0x90, 0xc3] ++ shstrtab ++ List.replicate 6 0 ++
  shdr 0 0 0 0 0 0 0 0 0 0 ++
  shdr 1 1 6 0x400078 120 4 0 0 1 0 ++
  shdr 7 3 0 0 124 22 0 0 1 0 ++
  shdr 17 bssType 3 0x401000 146 16 0 0 8 0

/-- The fixture's bytes. -/
def fixture : List Nat := fixtureWith 8 64 56 1

/-- The blob of a byte list. -/
def blob (bs : List Nat) : Blob := ⟨Silmaril.Elf.Link.DynElf.leVal bs, bs.length⟩

end Silmaril.Elf.CAbi.Bridge.Fixtures
