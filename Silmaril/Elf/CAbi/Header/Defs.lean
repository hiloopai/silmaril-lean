module

public import Mathlib.Logic.Equiv.Defs
public import Silmaril.Formats.ELF.HeaderSlice.Defs

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

abbrev Byte := BitVec 8
abbrev Elf64_Half := BitVec 16
abbrev Elf64_Word := BitVec 32
abbrev Elf64_Addr := BitVec 64
abbrev Elf64_Off := BitVec 64

structure EIdent where
  ei_mag0 : Byte
  ei_mag1 : Byte
  ei_mag2 : Byte
  ei_mag3 : Byte
  ei_class : Byte
  ei_data : Byte
  ei_version : Byte
  ei_osabi : Byte
  ei_abiversion : Byte
  ei_pad0 : Byte
  ei_pad1 : Byte
  ei_pad2 : Byte
  ei_pad3 : Byte
  ei_pad4 : Byte
  ei_pad5 : Byte
  ei_pad6 : Byte
  deriving DecidableEq, Repr

namespace EIdent
def toList (i : EIdent) : List Byte :=
  [i.ei_mag0, i.ei_mag1, i.ei_mag2, i.ei_mag3, i.ei_class, i.ei_data,
   i.ei_version, i.ei_osabi, i.ei_abiversion, i.ei_pad0, i.ei_pad1,
   i.ei_pad2, i.ei_pad3, i.ei_pad4, i.ei_pad5, i.ei_pad6]
end EIdent

def EI_MAG0 := 0
def EI_MAG1 := 1
def EI_MAG2 := 2
def EI_MAG3 := 3
def EI_CLASS := 4
def EI_DATA := 5
def EI_VERSION := 6
def EI_OSABI := 7
def EI_ABIVERSION := 8
def EI_PAD := 9
def EI_NIDENT := 16

def ELFMAG0 : Byte := 0x7f
def ELFMAG1 : Byte := 0x45
def ELFMAG2 : Byte := 0x4c
def ELFMAG3 : Byte := 0x46
def ELFCLASSNONE : Byte := 0
def ELFCLASS32 : Byte := 1
def ELFCLASS64 : Byte := 2
def ELFDATANONE : Byte := 0
def ELFDATA2LSB : Byte := 1
def ELFDATA2MSB : Byte := 2
def EV_NONE : Byte := 0
def EV_CURRENT : Byte := 1
def ELFOSABI_SYSV : Byte := 0
def ELFOSABI_LINUX : Byte := 3
def ELFOSABI_GNU : Byte := ELFOSABI_LINUX
def ELFOSABI_HPUX : Byte := 1
def ELFOSABI_NETBSD : Byte := 2
def ELFOSABI_SOLARIS : Byte := 6
def ELFOSABI_AIX : Byte := 7
def ELFOSABI_IRIX : Byte := 8
def ELFOSABI_FREEBSD : Byte := 9
def ELFOSABI_TRU64 : Byte := 10
def ELFOSABI_MODESTO : Byte := 11
def ELFOSABI_OPENBSD : Byte := 12
def ELFOSABI_ARM : Byte := 97
def ELFOSABI_STANDALONE : Byte := 255
def ET_NONE : Elf64_Half := 0
def ET_REL : Elf64_Half := 1
def ET_EXEC : Elf64_Half := 2
def ET_DYN : Elf64_Half := 3
def ET_CORE : Elf64_Half := 4
def ET_LOOS : Elf64_Half := 0xfe00
def ET_HIOS : Elf64_Half := 0xfeff
def ET_LOPROC : Elf64_Half := 0xff00
def ET_HIPROC : Elf64_Half := 0xffff
def EM_NONE : Elf64_Half := 0
def EM_386 : Elf64_Half := 3
def EM_ARM : Elf64_Half := 40
def EM_X86_64 : Elf64_Half := 62
def EM_AARCH64 : Elf64_Half := 183
def PN_XNUM : Elf64_Half := 0xffff
def SHN_UNDEF : Elf64_Half := 0
def SHN_LORESERVE : Elf64_Half := 0xff00
def SHN_XINDEX : Elf64_Half := 0xffff

def headerSize : Nat := 64

/-! Fixed ELF64 header offsets and widths in bytes. -/
def e_identOffset : Nat := 0
def e_identSize : Nat := 16
def e_typeOffset : Nat := 16
def e_typeSize : Nat := 2
def e_machineOffset : Nat := 18
def e_machineSize : Nat := 2
def e_versionOffset : Nat := 20
def e_versionSize : Nat := 4
def e_entryOffset : Nat := 24
def e_entrySize : Nat := 8
def e_phoffOffset : Nat := 32
def e_phoffSize : Nat := 8
def e_shoffOffset : Nat := 40
def e_shoffSize : Nat := 8
def e_flagsOffset : Nat := 48
def e_flagsSize : Nat := 4
def e_ehsizeOffset : Nat := 52
def e_ehsizeSize : Nat := 2
def e_phentsizeOffset : Nat := 54
def e_phentsizeSize : Nat := 2
def e_phnumOffset : Nat := 56
def e_phnumSize : Nat := 2
def e_shentsizeOffset : Nat := 58
def e_shentsizeSize : Nat := 2
def e_shnumOffset : Nat := 60
def e_shnumSize : Nat := 2
def e_shstrndxOffset : Nat := 62
def e_shstrndxSize : Nat := 2
structure Elf64_Ehdr where
  e_ident : EIdent
  e_type : Elf64_Half
  e_machine : Elf64_Half
  e_version : Elf64_Word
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
abbrev RawEhdr := Elf64_Ehdr

def byteAt (bytes : ByteArray) (offset : Nat) : Option Byte := (bytes[offset]?).map UInt8.toBitVec
def readLE (bytes : ByteArray) (offset width : Nat) : Option Nat :=
  Silmaril.Formats.ELF.HeaderSlice.readLE (byteAt bytes) offset width
def readHalf (bytes : ByteArray) (offset : Nat) : Option Elf64_Half := (readLE bytes offset 2).map (BitVec.ofNat 16)
def readWord (bytes : ByteArray) (offset : Nat) : Option Elf64_Word := (readLE bytes offset 4).map (BitVec.ofNat 32)
def readWide (bytes : ByteArray) (offset : Nat) : Option Elf64_Addr := (readLE bytes offset 8).map (BitVec.ofNat 64)
def readIdent (bytes : ByteArray) : Option EIdent := do
  let b := byteAt bytes
  pure ⟨← b 0, ← b 1, ← b 2, ← b 3, ← b 4, ← b 5, ← b 6, ← b 7,
    ← b 8, ← b 9, ← b 10, ← b 11, ← b 12, ← b 13, ← b 14, ← b 15⟩

def parseLE (bytes : ByteArray) : Option RawEhdr := do
  guard (headerSize ≤ bytes.size)
  pure ⟨← readIdent bytes, ← readHalf bytes 16, ← readHalf bytes 18, ← readWord bytes 20,
    ← readWide bytes 24, ← readWide bytes 32, ← readWide bytes 40, ← readWord bytes 48,
    ← readHalf bytes 52, ← readHalf bytes 54, ← readHalf bytes 56, ← readHalf bytes 58,
    ← readHalf bytes 60, ← readHalf bytes 62⟩

def HasMagic (h : RawEhdr) : Prop := h.e_ident.ei_mag0 = ELFMAG0 ∧ h.e_ident.ei_mag1 = ELFMAG1 ∧ h.e_ident.ei_mag2 = ELFMAG2 ∧ h.e_ident.ei_mag3 = ELFMAG3
def HasClassDataVersion (h : RawEhdr) : Prop := h.e_ident.ei_class = ELFCLASS64 ∧ h.e_ident.ei_data = ELFDATA2LSB ∧ h.e_ident.ei_version = EV_CURRENT ∧ h.e_version = BitVec.ofNat 32 1
def HasLinuxAbi (h : RawEhdr) : Prop := h.e_ident.ei_osabi = ELFOSABI_LINUX ∧ h.e_ident.ei_abiversion = 0
def IsX86_64 (h : RawEhdr) : Prop := h.e_machine = EM_X86_64
instance (h : RawEhdr) : Decidable (HasMagic h) := by unfold HasMagic; infer_instance
instance (h : RawEhdr) : Decidable (HasClassDataVersion h) := by unfold HasClassDataVersion; infer_instance
instance (h : RawEhdr) : Decidable (HasLinuxAbi h) := by unfold HasLinuxAbi; infer_instance
instance (h : RawEhdr) : Decidable (IsX86_64 h) := by unfold IsX86_64; infer_instance
abbrev MagicEhdr := { h : RawEhdr // HasMagic h }
abbrev ClassDataVersionEhdr := { h : MagicEhdr // HasClassDataVersion h.1 }
abbrev LinuxAbiEhdr := { h : ClassDataVersionEhdr // HasLinuxAbi h.1.1 }
abbrev X86_64Ehdr := { h : LinuxAbiEhdr // IsX86_64 h.1.1.1 }
def parseStrict (bytes : ByteArray) : Option X86_64Ehdr := do
  let h ← parseLE bytes
  if p : HasMagic h then
    if q : HasClassDataVersion h then
      if r : HasLinuxAbi h then
        if s : IsX86_64 h then some ⟨⟨⟨⟨h, p⟩, q⟩, r⟩, s⟩ else none
      else none
    else none
  else none

end Silmaril.Elf.CAbi.Header
