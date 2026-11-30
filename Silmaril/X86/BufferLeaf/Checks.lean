module

import Silmaril.X86.BufferLeaf.Thms

/-! These examples require only the region bytes and their relative position. -/

namespace Silmaril.X86.BufferLeaf

private def inlineGet : Object := ⟨[0x8b, 0x07, 0x0f, 0xc8], 0x20, .fallthrough⟩
private def inlinePut : Object := ⟨[0x0f, 0xce, 0x89, 0x37], 0x18, .fallthrough⟩

example : ObjectCorrect .get4 inlineGet :=
  checkObject_sound (by decide +kernel)

example : ObjectCorrect .put4 inlinePut :=
  checkObject_sound (by decide +kernel)

example : checkObject .get4 { inlineGet with boundary := .ret } = false := by decide +kernel

example : checkObject .put4 { inlinePut with bytes := inlinePut.bytes ++ [0xc3] } = false := by
  decide +kernel

end Silmaril.X86.BufferLeaf
