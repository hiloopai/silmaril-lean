module

public import Silmaril.Elf.CAbi.Header.Defs

/-!
# Reduced `Elf64_Ehdr` representations

Each strict-profile stage fixes some header fields. The structures here store
only the fields a stage leaves free, including the seven `e_ident` padding bytes.
`erase` drops the fixed fields of a raw header and `reinsert` writes the stage's
fixed values back. `Reduced/Thms.lean` proves the equivalences with the
proof-carrying subtypes `MagicEhdr`, `ClassDataVersionEhdr`, `LinuxAbiEhdr` and
`X86_64Ehdr`.

| Stage | Also fixed |
| --- | --- |
| `Magic` | `ei_mag0`–`ei_mag3` |
| `ClassDataVersion` | `ei_class`, `ei_data`, `ei_version`, `e_version` |
| `LinuxAbi` | `ei_osabi`, `ei_abiversion` |
| `X86_64` | `e_machine` |
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header.Reduced

/-- The padding bytes `e_ident[EI_PAD..EI_NIDENT)`, never fixed by the profile. -/
structure Pad where
  ei_pad0 : Byte
  ei_pad1 : Byte
  ei_pad2 : Byte
  ei_pad3 : Byte
  ei_pad4 : Byte
  ei_pad5 : Byte
  ei_pad6 : Byte
  deriving DecidableEq, Repr

/-- The header fields after `e_ident`, except `e_machine` and `e_version`.
No stage fixes them. -/
structure Tail where
  e_type : Elf64_Half
  e_entry : Elf64_Addr
  e_phoff : Elf64_Off
  e_shoff : Elf64_Off
  e_flags : Elf64_Word
  e_ehsize : Elf64_Half
  e_phentsize : Elf64_Half
  e_phnum : Elf64_Half
  e_shentsize : Elf64_Half
  e_shnum : Elf64_Half
  e_shstrndx : Elf64_Half
  deriving DecidableEq, Repr

/-- Free fields once the four magic bytes are fixed. -/
structure Magic where
  ei_class : Byte
  ei_data : Byte
  ei_version : Byte
  ei_osabi : Byte
  ei_abiversion : Byte
  pad : Pad
  e_machine : Elf64_Half
  e_version : Elf64_Word
  tail : Tail
  deriving DecidableEq, Repr

/-- Free fields once class, data and both version fields are also fixed. -/
structure ClassDataVersion where
  ei_osabi : Byte
  ei_abiversion : Byte
  pad : Pad
  e_machine : Elf64_Half
  tail : Tail
  deriving DecidableEq, Repr

/-- Free fields once `ELFOSABI_LINUX` and ABI version zero are also fixed. -/
structure LinuxAbi where
  pad : Pad
  e_machine : Elf64_Half
  tail : Tail
  deriving DecidableEq, Repr

/-- Free fields once `EM_X86_64` is also fixed. -/
structure X86_64 where
  pad : Pad
  tail : Tail
  deriving DecidableEq, Repr

namespace Pad
def erase (i : EIdent) : Pad :=
  ⟨i.ei_pad0, i.ei_pad1, i.ei_pad2, i.ei_pad3, i.ei_pad4, i.ei_pad5, i.ei_pad6⟩
end Pad

namespace Tail
def erase (h : RawEhdr) : Tail :=
  ⟨h.e_type, h.e_entry, h.e_phoff, h.e_shoff, h.e_flags, h.e_ehsize, h.e_phentsize,
    h.e_phnum, h.e_shentsize, h.e_shnum, h.e_shstrndx⟩
end Tail

/-- Assemble a raw header from identity bytes, padding, `e_machine`, `e_version`
and the tail. The stage `reinsert` maps supply their fixed values here. -/
def assemble (mag0 mag1 mag2 mag3 cls data ver osabi abiver : Byte) (p : Pad)
    (machine : Elf64_Half) (version : Elf64_Word) (t : Tail) : RawEhdr :=
  ⟨⟨mag0, mag1, mag2, mag3, cls, data, ver, osabi, abiver,
      p.ei_pad0, p.ei_pad1, p.ei_pad2, p.ei_pad3, p.ei_pad4, p.ei_pad5, p.ei_pad6⟩,
    t.e_type, machine, version, t.e_entry, t.e_phoff, t.e_shoff, t.e_flags, t.e_ehsize,
    t.e_phentsize, t.e_phnum, t.e_shentsize, t.e_shnum, t.e_shstrndx⟩

/-- The `e_version` value required by the strict profile. -/
def EV_CURRENT_WORD : Elf64_Word := BitVec.ofNat 32 1

namespace Magic
def erase (h : RawEhdr) : Magic :=
  ⟨h.e_ident.ei_class, h.e_ident.ei_data, h.e_ident.ei_version, h.e_ident.ei_osabi,
    h.e_ident.ei_abiversion, Pad.erase h.e_ident, h.e_machine, h.e_version, Tail.erase h⟩
def reinsert (m : Magic) : RawEhdr :=
  assemble ELFMAG0 ELFMAG1 ELFMAG2 ELFMAG3 m.ei_class m.ei_data m.ei_version m.ei_osabi
    m.ei_abiversion m.pad m.e_machine m.e_version m.tail
end Magic

namespace ClassDataVersion
def erase (h : RawEhdr) : ClassDataVersion :=
  ⟨h.e_ident.ei_osabi, h.e_ident.ei_abiversion, Pad.erase h.e_ident, h.e_machine, Tail.erase h⟩
def reinsert (m : ClassDataVersion) : RawEhdr :=
  assemble ELFMAG0 ELFMAG1 ELFMAG2 ELFMAG3 ELFCLASS64 ELFDATA2LSB EV_CURRENT m.ei_osabi
    m.ei_abiversion m.pad m.e_machine EV_CURRENT_WORD m.tail
end ClassDataVersion

namespace LinuxAbi
def erase (h : RawEhdr) : LinuxAbi := ⟨Pad.erase h.e_ident, h.e_machine, Tail.erase h⟩
def reinsert (m : LinuxAbi) : RawEhdr :=
  assemble ELFMAG0 ELFMAG1 ELFMAG2 ELFMAG3 ELFCLASS64 ELFDATA2LSB EV_CURRENT ELFOSABI_LINUX 0
    m.pad m.e_machine EV_CURRENT_WORD m.tail
end LinuxAbi

namespace X86_64
def erase (h : RawEhdr) : X86_64 := ⟨Pad.erase h.e_ident, Tail.erase h⟩
def reinsert (m : X86_64) : RawEhdr :=
  assemble ELFMAG0 ELFMAG1 ELFMAG2 ELFMAG3 ELFCLASS64 ELFDATA2LSB EV_CURRENT ELFOSABI_LINUX 0
    m.pad EM_X86_64 EV_CURRENT_WORD m.tail
end X86_64

end Silmaril.Elf.CAbi.Header.Reduced
