module
public import Silmaril.Elf.CAbi.Header.Defs
@[expose] public section
namespace Silmaril.Elf.CAbi.Header

/-- The raw fields retained after fixing each validation stage. -/
structure AfterMagic where
  raw : RawEhdr
  valid : HasMagic raw
  deriving DecidableEq, Repr
structure AfterClassDataVersion where
  raw : RawEhdr
  valid : HasMagic raw ∧ HasClassDataVersion raw
  deriving DecidableEq, Repr
structure AfterLinuxAbi where
  raw : RawEhdr
  valid : HasMagic raw ∧ HasClassDataVersion raw ∧ HasLinuxAbi raw
  deriving DecidableEq, Repr
structure AfterX86_64 where
  raw : RawEhdr
  valid : HasMagic raw ∧ HasClassDataVersion raw ∧ HasLinuxAbi raw ∧ IsX86_64 raw
  deriving DecidableEq, Repr

def magicEquiv : MagicEhdr ≃ AfterMagic where
  toFun h := ⟨h.1, h.2⟩
  invFun o := ⟨o.raw, o.valid⟩
  left_inv h := by cases h; rfl
  right_inv o := by cases o; rfl

def classDataVersionEquiv : ClassDataVersionEhdr ≃ AfterClassDataVersion where
  toFun h := ⟨h.1.1, ⟨h.1.2, h.2⟩⟩
  invFun o := ⟨⟨o.raw, o.valid.1⟩, o.valid.2⟩
  left_inv h := by cases h; rfl
  right_inv o := by cases o; rfl

def linuxAbiEquiv : LinuxAbiEhdr ≃ AfterLinuxAbi where
  toFun h := ⟨h.1.1.1, ⟨h.1.1.2, h.1.2, h.2⟩⟩
  invFun o := ⟨⟨⟨o.raw, o.valid.1⟩, o.valid.2.1⟩, o.valid.2.2⟩
  left_inv h := by cases h; rfl
  right_inv o := by cases o; rfl

def x86_64Equiv : X86_64Ehdr ≃ AfterX86_64 where
  toFun h := ⟨h.1.1.1.1, ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  invFun o := ⟨⟨⟨⟨o.raw, o.valid.1⟩, o.valid.2.1⟩, o.valid.2.2.1⟩, o.valid.2.2.2⟩
  left_inv h := by cases h; rfl
  right_inv o := by cases o; rfl

end Silmaril.Elf.CAbi.Header
