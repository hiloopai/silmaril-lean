module

public import Silmaril.Machine.Ghidra.Varint.Codec.Defs

public section

namespace Silmaril.Machine.Ghidra.Varint.Codec

set_option maxRecDepth 4096 in
/-- Kernel reduction checks all 194 packets, including the padding. -/
theorem validated : validate code = .ok () := rfl

theorem decode_code : decode code = .ok code := by
  simp [decode, validated]

/-- Successful decoding admits exactly the pinned syntax and preserves it. -/
theorem decode_iff {raw out : List Instr} : decode raw = .ok out ↔ raw = code ∧ out = code := by
  by_cases h : raw = code
  · simp [h, decode_code, eq_comm]
  · cases hv : validate raw <;> simp [decode, hv, h]

/-- The fixed entry points can use the pinned lift directly. -/
theorem invokeChecked_code (entry : Entry) (l : Layout) (x : UInt64) (s : State) (fuel : Nat) :
    invokeChecked code entry l x s fuel = invoke code entry l x s fuel := by
  unfold invokeChecked
  rw [decode_code]
  rfl

end Silmaril.Machine.Ghidra.Varint.Codec
