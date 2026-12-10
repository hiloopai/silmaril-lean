module

public import Silmaril.Machine.X86.Paging.Linear.Defs
import Silmaril.Machine.VirtualAddress.Thms
import Silmaril.Proofs.Machine.X86.Paging.Linear.Basic

public section

namespace Silmaril.Machine.X86.Paging

theorem Mode.word_preserved (m : Mode) (v : m.Input) :
    v.raw.toBitVec.toNat = v.raw.toNat := rfl

theorem Mode.pack_digits (m : Mode) (v : m.Input) :
    m.pack (m.digits v) (offset4K v.raw.toBitVec) = v.raw.toBitVec :=
  Proofs.Machine.X86.Paging.Linear.pack_digits m v

theorem Mode.root_low (m : Mode) (v : m.Input) :
    (digit v.raw.toBitVec m.top).val < 256 ↔
      VirtualAddress.InRange m.addressWidth .low v.raw :=
  Proofs.Machine.X86.Paging.Linear.root_low m v

theorem Mode.root_high (m : Mode) (v : m.Input) :
    256 ≤ (digit v.raw.toBitVec m.top).val ↔
      VirtualAddress.InRange m.addressWidth .high v.raw := by
  rw [← Nat.not_lt, m.root_low]
  exact ⟨v.inRange.resolve_left, VirtualAddress.high_not_low⟩

end Silmaril.Machine.X86.Paging
