module

public import Silmaril.Computability.CappedSpace.BinaryCountdown.Defs
import Silmaril.Proofs.Computability.CappedSpace.BinaryCountdown

public section

namespace Silmaril.Computability.CappedSpace.BinaryCountdown

open Silmaril.Semantics.Operational (StepsN)

theorem encode_length (width n : Nat) : (encode width n).length = width :=
  Proofs.Computability.CappedSpace.BinaryCountdown.encode_length width n

theorem value_encode {width n : Nat} (fits : n < 2 ^ width) : value (encode width n) = n :=
  Proofs.Computability.CappedSpace.BinaryCountdown.value_encode fits

theorem subtractOne_spec (bits : List Bool) :
    ((subtractOne bits).1 = true ↔ 0 < value bits) ∧
      value (subtractOne bits).2 = value bits - 1 ∧ (subtractOne bits).2.length = bits.length :=
  Proofs.Computability.CappedSpace.BinaryCountdown.subtractOne_spec bits

theorem cutoffBits_spec (count : Nat) :
    (cutoffBits count).length = (count - 1).log2 + 1 ∧ value (cutoffBits count) = count - 1 :=
  ⟨encode_length _ _, value_encode Nat.lt_log2_self⟩

theorem workWindow_width (width : Nat) : (workWindow width).width = width + 2 := by
  simp [workWindow, TapeWindow.Window.width]

theorem cutoff_work_cells (count : Nat) :
    (workWindow (cutoffBits count).length).width = (count - 1).log2 + 3 := by
  rw [workWindow_width, (cutoffBits_spec count).1]

theorem input_inside (bits : List Bool) : (workWindow bits.length).Contains (input bits).head := by
  change -(0 : Int) ≤ 1 ∧ (1 : Int) ≤ ((bits.length + 1 : Nat) : Int)
  omega

/-- The entire decrement, including return to coordinate one, stays within
the word and its two markers in native tape semantics. -/
theorem run_subtractOne (bits : List Bool) :
    ∃ n, StepsN (TapeWindow.WindowStep (workWindow bits.length) machine) n (input bits)
      (output (subtractOne bits).1 (subtractOne bits).2) ∧
      machine.step (output (subtractOne bits).1 (subtractOne bits).2) = none :=
  Proofs.Computability.CappedSpace.BinaryCountdown.run_subtractOne bits

end Silmaril.Computability.CappedSpace.BinaryCountdown
