module

public import Silmaril.Machine.X86.Paging.Defs
import Silmaril.Proofs.Machine.X86.Paging.Geometry

public section

namespace Silmaril.Machine.X86.Paging

theorem assemble_digit (w : BitVec 64) (n : Nat) :
    assemble (digit w) (offset4K w) n = w.toNat % span n :=
  Proofs.Machine.X86.Paging.assemble_digit w n

/-- The payload includes the sign bit. No high bits of an arbitrary word
are inferred here. -/
theorem reconstruct (m : Mode) (w : BitVec 64) :
    assemble (digit w) (offset4K w) (m.top + 1) = w.toNat % 2 ^ m.width :=
  assemble_digit w (m.top + 1)

variable {p : Profile} {s : Size}

theorem Frame.translate_val (f : Frame p s) (w : BitVec 64) :
    (f.translate w).val = f.base + w.toNat % s.bytes := rfl

theorem Frame.translate_offset (f : Frame p s) (w : BitVec 64) :
    (f.translate w).val % s.bytes = w.toNat % s.bytes := by
  rw [translate_val, Nat.add_mod, f.aligned, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]

theorem Frame.translate_bounds (f : Frame p s) (w : BitVec 64) :
    f.base ≤ (f.translate w).val ∧ (f.translate w).val < f.base + s.bytes ∧
      (f.translate w).val < 2 ^ p.maxPhyAddr := by
  refine ⟨Nat.le_add_right .., Nat.add_lt_add_left ?_ _, (f.translate w).isLt⟩
  exact Nat.mod_lt _ (by cases s <;> decide)

theorem slot_bounds (t : Table p) (i : Index) :
    (slot t i).val % 8 = 0 ∧ (slot t i).val + 8 ≤ t.base + 4096 := by
  have h : t.base % 4096 = 0 := t.aligned
  change (t.base + 8 * i.val) % 8 = 0 ∧ t.base + 8 * i.val + 8 ≤ t.base + 4096
  omega

end Silmaril.Machine.X86.Paging
