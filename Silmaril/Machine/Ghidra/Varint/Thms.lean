module

public import Silmaril.Machine.Ghidra.Varint.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.Count
import Silmaril.Proofs.Machine.Ghidra.Varint.Run

public section

namespace Silmaril.Machine.Ghidra.Varint

/-- Execution terminates for arbitrary incoming scratch registers, with RDI
zero and RAX equal to the group count. Fuel counts whole instructions. -/
theorem finished (r : Regs) (bound : r.rdi < 2^64) (fuel : Nat) (enough : budget ≤ fuel) :
    ∃ final, execute code fuel 0 r = .ok final ∧
      final.rdi = 0 ∧ final.rax = groups 10 r.rdi := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + budget := ⟨fuel - budget, by omega⟩
  exact Proofs.finished n r bound

/-- All inputs succeed and preserve the entire caller observation. -/
theorem length_eq {σ : Type} (x : UInt64) (caller : σ) :
    runLength x caller = .ok (measured x, caller) :=
  Proofs.length_eq x caller

/-- The result is the least positive number of seven-bit groups holding the input. -/
theorem group_count (x : UInt64) :
    let n := (measured x).toNat
    1 ≤ n ∧ n ≤ 10 ∧ x.toNat < 128 ^ n ∧ (1 < n → 128 ^ (n - 1) ≤ x.toNat) :=
  Proofs.group_count x

/-- Exactly the words with bit 63 set take ten groups. -/
theorem measured_eq_ten_iff (x : UInt64) :
    measured x = 10 ↔ 0x8000000000000000 ≤ x :=
  Proofs.measured_eq_ten_iff x

end Silmaril.Machine.Ghidra.Varint
