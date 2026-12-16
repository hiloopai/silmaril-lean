module

public import Silmaril.Machine.SQLiteSIMD.Shm.Defs
public import Silmaril.Machine.SQLiteSIMD.Thms
import Silmaril.Proofs.Machine.SQLiteSIMD.Shm

/-! Exact statements for the three-instruction mask update. The turn from
a shuffled 128-bit value to two identical 16-bit masks uses lane projection. -/

public section
namespace Silmaril.Machine.SQLiteSIMD.Shm
open MachineIR

theorem valid : wellFormed (table 0x26fcd) = true := by decide +kernel

/-- Works at any load bias in a larger program. On success, the suffix
rechecks code against the memory resulting from the four-byte store. -/
theorem run_mask {code : Code} {s : State} (loaded : Loaded code s) (k : Nat) :
    run (checkedStep code) (k + 3) s =
      match result s with
      | .error fault => .ok (.error fault)
      | .ok t => run (checkedStep code) k t :=
  Proofs.Machine.SQLiteSIMD.Shm.run_mask loaded k

theorem source_mask {code : Code} {s : State} (loaded : Loaded code s) :
    run sourceStep 3 s = .ok (result s) := by
  apply MachineIR.run_sound 3 code s
  have h := run_mask loaded 0
  cases hr : result s <;> simpa only [hr, run] using h

end Silmaril.Machine.SQLiteSIMD.Shm
