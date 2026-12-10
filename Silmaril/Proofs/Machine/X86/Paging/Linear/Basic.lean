module

public import Silmaril.Machine.X86.Paging.Linear.Defs
import Silmaril.Machine.X86.Paging.Thms
import Silmaril.Machine.VirtualAddress.Thms

public section

namespace Silmaril.Proofs.Machine.X86.Paging.Linear

open Silmaril.Machine.X86.Paging Silmaril.Machine.VirtualAddress

theorem pack_digits (m : Mode) (v : m.Input) :
    m.pack (m.digits v) (offset4K v.raw.toBitVec) = v.raw.toBitVec := by
  have h : m.pack (m.digits v) (offset4K v.raw.toBitVec) =
      (BitVec.ofNat m.width
        (assemble (digit v.raw.toBitVec) (offset4K v.raw.toBitVec) (m.top + 1))).signExtend 64 := by
    cases m <;> rfl
  rw [h, reconstruct]
  have canon := (canonical_iff_signExtend _ _).mp v.inRange
  have hw : m.width = m.addressWidth.bits := by cases m <;> rfl
  rw [hw]
  exact (congrArg (BitVec.signExtend 64) (by
    apply BitVec.eq_of_toNat_eq
    simp)).trans canon

theorem root_low (m : Mode) (v : m.Input) :
    (digit v.raw.toBitVec m.top).val < 256 ↔ InRange m.addressWidth .low v.raw := by
  have h := v.inRange
  have bound : v.raw.toNat < 2 ^ 64 := v.raw.toBitVec.isLt
  change v.raw.toNat / span m.top % 512 < 256 ↔ _
  cases m <;>
    simp only [Mode.addressWidth, InRange, Width.bits, Width.halfSize, Mode.top, span] at h ⊢ <;>
    omega

end Silmaril.Proofs.Machine.X86.Paging.Linear
