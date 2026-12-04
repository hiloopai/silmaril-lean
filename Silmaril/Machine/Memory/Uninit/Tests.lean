module

public import Silmaril.Machine.Memory.Agrees

namespace Silmaril.Machine.Memory.UninitTests

open Silmaril Silmaril.Machine Silmaril.PossibleString

private def twoByte : Memory.Uninit where
  point := fun address => if address = 0 then {0x41} else if address = 1 then {0x42} else ∅
  fiber_kind := by
    intro address
    by_cases h0 : address = 0
    · simp [h0, Memory.CellOK]
    · by_cases h1 : address = 1
      · simp [h1, Memory.CellOK]
      · simp [h0, h1, Memory.CellOK]

example : twoByte.point 0 = {0x41} := by simp [twoByte]
example : twoByte.point 1 = {0x42} := by simp [twoByte]
example : twoByte.freeze.point 1 = {0x42} := by simp [twoByte]

private def strict : BytePoint := fun address => if address = 0 then ({0, 1} : Set UInt8) else ∅

example : ¬ Memory.CellOK (strict 0) := by
  intro h
  rcases h with h | h
  · have e : (0 : UInt8) = 1 := h (by simp [strict]) (by simp [strict])
    exact (by decide : (0 : UInt8) ≠ 1) e
  · have h2 : (2 : UInt8) ∈ strict 0 := h ▸ Set.mem_univ 2
    simp [strict] at h2

example : (Memory.ofReader (fun a => if a = 0 then some 0x41 else if a = 1 then some 0x42 else none)).readPacked? ⟨0, 2⟩ =
    some (PackedNat.ofListLEWrap [0x41, 0x42]) := by decide

example : (Memory.ofReader (fun a => if a = 0 then some 0x41 else none)).readPacked? ⟨0, 2⟩ = none := by decide

end Silmaril.Machine.Memory.UninitTests
