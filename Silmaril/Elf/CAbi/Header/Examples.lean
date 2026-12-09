module
public import Silmaril.Elf.CAbi.Header.Thms
public import Silmaril.Elf.CAbi.Header.Reduced.Thms
namespace Silmaril.Elf.CAbi.Header

private def positive : ByteArray :=
  ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0,
    2, 0, 62, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 64, 0, 56, 0, 0, 0, 64, 0, 0, 0, 0, 0]⟩

private def sysv : ByteArray :=
  ⟨positive.data.set! 7 0⟩

example : parseLE positive |>.isSome := by decide
example : parseStrict positive |>.isSome := by decide
example : parseLE sysv |>.isSome := by decide
example : parseStrict sysv = none := by decide
example : parseLE ⟨#[]⟩ = none := by decide

/-! Reduced representations keep nonzero padding and unknown unfixed values. -/

/-- `positive` with nonzero padding, `e_flags` and an unknown `e_type`. -/
private def padded : ByteArray :=
  ⟨((positive.data.set! 9 0xa5).set! 15 0x5a |>.set! 16 0x34 |>.set! 17 0xfe
    |>.set! 48 0x78 |>.set! 51 0x12)⟩

/-- `positive` with an unknown class byte: magic-only, outside the strict profile. -/
private def oddClass : ByteArray :=
  ⟨(positive.data.set! 4 0x7c).set! 12 0x01⟩

private def magicEhdr? (bytes : ByteArray) : Option MagicEhdr := do
  let h ← parseLE bytes
  if p : HasMagic h then some ⟨h, p⟩ else none

example : (parseStrict padded).map (fun h => x86_64ReducedEquiv.symm (x86_64ReducedEquiv h))
    = parseStrict padded := by decide
example : (parseStrict padded).map (fun h => x86_64ReducedEquiv h) = some
    ⟨⟨0xa5, 0, 0, 0, 0, 0, 0x5a⟩, ⟨0xfe34, 0, 0, 0, 0x12000078, 64, 56, 0, 64, 0, 0⟩⟩ := by
  decide
example : (parseStrict padded).map (fun h => (linuxAbiReducedEquiv h.1).e_machine) =
    some EM_X86_64 := by decide
example : (magicEhdr? oddClass).map (fun h => magicReducedEquiv.symm (magicReducedEquiv h))
    = magicEhdr? oddClass := by decide
example : (magicEhdr? oddClass).map (fun h => ((magicReducedEquiv h).ei_class,
    (magicReducedEquiv h).pad.ei_pad3)) = some (0x7c, 1) := by decide
example : parseStrict oddClass = none := by decide

end Silmaril.Elf.CAbi.Header
