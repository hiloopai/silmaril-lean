module

public import Silmaril.Elf.CAbi.Program.Defs

@[expose] public section
namespace Silmaril.Elf.CAbi.Program

/-- Named program types decode to their C constants. -/
example : ProgramType.decode 0 = .null := by rfl
example : ProgramType.decode 1 = .load := by rfl
example : ProgramType.decode 0x6474e551 = .gnuStack := by rfl

@[simp] theorem Flags.executable_set (flags : Flags) (enabled : Bool) :
    (flags.setExecutable enabled).executable = enabled := by
  cases enabled
  · simp [Flags.setExecutable, Flags.executable, bitSet, bitGet]
    split
    · simp [PF_X] at *
      omega
    · simp [PF_X] at *
      omega
  · simp [Flags.setExecutable, Flags.executable, bitSet, bitGet]
    split
    · simp [PF_X] at *
      omega
    · simp [PF_X] at *
      omega

@[simp] theorem Flags.writable_set (flags : Flags) (enabled : Bool) :
    (flags.setWritable enabled).writable = enabled := by
  cases enabled
  · simp [Flags.setWritable, Flags.writable, bitSet, bitGet]
    split
    · simp [PF_W] at *
      omega
    · simp [PF_W] at *
      omega
  · simp [Flags.setWritable, Flags.writable, bitSet, bitGet]
    split
    · simp [PF_W] at *
      omega
    · simp [PF_W] at *
      omega

@[simp] theorem Flags.readable_set (flags : Flags) (enabled : Bool) :
    (flags.setReadable enabled).readable = enabled := by
  cases enabled
  · simp [Flags.setReadable, Flags.readable, bitSet, bitGet]
    split
    · simp [PF_R] at *
      omega
    · simp [PF_R] at *
      omega
  · simp [Flags.setReadable, Flags.readable, bitSet, bitGet]
    split
    · simp [PF_R] at *
      omega
    · simp [PF_R] at *
      omega

example : Field.slice .p_flags = (4, 4) := by rfl
example : readLE #[0x01#8, 0, 0, 0, 0x05#8, 0, 0, 0] 4 4 = some 5 := by decide
example : readStrictTable (#[] : Bytes) 0 0 57 0 = none := by decide
example : (readRawTable ((List.replicate 56 (0#8)).toArray) 0 56 1).isSome := by decide
example : (readRaw (#[] : Bytes) 0).isNone := by decide

end Silmaril.Elf.CAbi.Program
