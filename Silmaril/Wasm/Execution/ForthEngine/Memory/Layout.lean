module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Thms

/-! # Lowering record addresses to memory32 -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

/-- The last byte may be at 2³² − 1. The exclusive end may be 2³². -/
theorem last_byte_lt {pages : Nat} {loc : Loc} (hf : loc.fits pages) (hp : pages ≤ 65536) :
    loc.address + 3 < 2 ^ 32 := by
  unfold Loc.fits at hf
  omega

/-- Shift the slot index by four and use a static offset for the header and lane. -/
theorem slot_shift {i : Cell} (l : Lane) (h : i < maxSlots) :
    (i <<< 4).toNat + (16 + l.offset) = (Loc.slot l i).address := by
  change i.toNat < 268435455 at h
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Loc.address]
  omega

/-- The unsigned value of the emitted i32 multiply and add, including
the header and lane offset. This covers the last addressable slot. -/
theorem slot_mul_add {i : Cell} (l : Lane) (h : i < maxSlots) :
    (i * 16 + BitVec.ofNat 32 (16 + l.offset)).toNat = (Loc.slot l i).address := by
  have := last_byte_lt ((Loc.slot_fits_max_iff l i).mpr h) (Nat.le_refl _)
  simp only [Loc.address, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (16 : Cell).toNat = 16 from rfl] at *
  omega

end Silmaril.Wasm.Execution.ForthEngine.Memory
