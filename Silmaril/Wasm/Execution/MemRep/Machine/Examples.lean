module

import Silmaril.Wasm.Execution.MemRep.Machine.Thms

/-! Kernel checks for deterministic byte and packed observations. -/

namespace Silmaril.Wasm.Execution

/-- A valid rope with a high digit outside its first leaf's declared width. -/
private def rope : KMem := ⟨.node 3 (.leaf 1 0x1ff) (.leaf 2 0x8000), rfl⟩

private def flat : ByteArray := ⟨#[0xff, 0, 0x80]⟩

example : MemRep.toMachine rope = MemRep.toMachine flat :=
  (MemRep.toMachine_eq_iff rope flat).mpr (by decide +kernel)

example : (MemRep.toMachine flat).readBytes? 0 3 = some [0xff, 0, 0x80] := by
  decide +kernel

example : ((MemRep.toMachine rope).readPacked? ⟨0, 3⟩).map PackedNat.toBitVec =
    some 0x8000ff := by decide +kernel

/-- The nonempty window crosses a 4 KiB leaf boundary and ends at the memory limit. -/
example : (do
    let m ← MemRep.writeBytes (MemRep.zeros 4098 : KMem) 4095 flat
    let v ← (MemRep.toMachine m).readPacked? ⟨4095, 3⟩
    pure v.toBitVec) = some 0x8000ff := by decide +kernel

example : ((MemRep.toMachine rope).readBytes? 2 2).isNone = true := by decide +kernel

example : (MemRep.load flat 3 0).isSome = true := by decide +kernel

/-- The machine read beyond the end succeeds at width zero, while the Wasm load fails. -/
example : ((MemRep.toMachine rope).readPacked? ⟨4, 0⟩).isSome = true ∧
    (MemRep.load rope 4 0).isNone = true := by decide +kernel

end Silmaril.Wasm.Execution
