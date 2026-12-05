module
public import Silmaril.Elf.CAbi.Header.Thms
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

end Silmaril.Elf.CAbi.Header
