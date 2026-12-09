module

public import Silmaril.Elf.CAbi.Section.Defs

@[expose] public section
namespace Silmaril.Elf.CAbi.Section

/-- Named section types decode to their C constants. -/
example : SectionType.decode 0 = .null := by rfl
example : SectionType.decode 1 = .progbits := by rfl
example : SectionType.decode 8 = .nobits := by rfl
example : SectionType.decode 0x6fffffff = .gnuVersym := by rfl

@[simp] theorem Flags.writable_set (flags : Flags) (enabled : Bool) :
    (flags.setWritable enabled).writable = enabled := by
  cases enabled
  · simp [Flags.setWritable, Flags.writable, bitSet, bitGet]
    split
    · simp [SHF_WRITE] at *
      omega
    · simp [SHF_WRITE] at *
      omega
  · simp [Flags.setWritable, Flags.writable, bitSet, bitGet]
    split
    · simp [SHF_WRITE] at *
      omega
    · simp [SHF_WRITE] at *
      omega

@[simp] theorem Flags.alloc_set (flags : Flags) (enabled : Bool) :
    (flags.setAlloc enabled).alloc = enabled := by
  cases enabled
  · simp [Flags.setAlloc, Flags.alloc, bitSet, bitGet]
    split
    · simp [SHF_ALLOC] at *
      omega
    · simp [SHF_ALLOC] at *
      omega
  · simp [Flags.setAlloc, Flags.alloc, bitSet, bitGet]
    split
    · simp [SHF_ALLOC] at *
      omega
    · simp [SHF_ALLOC] at *
      omega

@[simp] theorem Flags.executable_set (flags : Flags) (enabled : Bool) :
    (flags.setExecutable enabled).executable = enabled := by
  cases enabled
  · simp [Flags.setExecutable, Flags.executable, bitSet, bitGet]
    split
    · simp [SHF_EXECINSTR] at *
      omega
    · simp [SHF_EXECINSTR] at *
      omega
  · simp [Flags.setExecutable, Flags.executable, bitSet, bitGet]
    split
    · simp [SHF_EXECINSTR] at *
      omega
    · simp [SHF_EXECINSTR] at *
      omega

example : Field.slice .sh_offset = (24, 8) := by rfl
example : readLE #[0x08#8, 0, 0, 0, 0x04#8, 0, 0, 0] 4 4 = some 4 := by decide
example : readStrictTable (#[] : Bytes) 0 0 65 0 = none := by decide
example : (readRawTable ((List.replicate 64 (0#8)).toArray) 0 64 1).isSome := by decide
example : (readRaw (#[] : Bytes) 0).isNone := by decide

end Silmaril.Elf.CAbi.Section
