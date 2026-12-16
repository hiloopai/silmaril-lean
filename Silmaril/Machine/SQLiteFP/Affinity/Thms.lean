module

public import Silmaril.Machine.SQLiteFP.Affinity.Defs
public import Silmaril.Machine.SQLiteFP.Thms
import Silmaril.Proofs.Machine.SQLiteFP.Affinity

public section
namespace Silmaril.Machine.SQLiteFP.Affinity
open MachineIR
open X86 (Word)

theorem load_valid : validate loadRow.bytes loadRow.op = true :=
  Proofs.Machine.SQLiteFP.Affinity.load_valid

theorem compare_valid : validate compareRow.bytes compareRow.op = true :=
  Proofs.Machine.SQLiteFP.Affinity.compare_valid

/-- Replace a checked MOVSD / COMISD prefix, with arbitrary continuation.
The second fetch needs only the entry memory and the advanced RIP. -/
theorem run_add_two (bias : Word) (s : State) (code : Code) (k : Nat) {i j : Source}
    (pc : s.cpu.core.rip = bias + 0x11c0c)
    (hl : code (bias + 0x11c0c) = some loadRow)
    (hc : code (bias + 0x11c14) = some compareRow)
    (fl : fetch s = .ok (i, loadRow.bytes))
    (fc : fetch (({} : Delta).apply 8 s) = .ok (j, compareRow.bytes)) :
    run (checkedStep code) (k + 2) s =
      resume 12 s (run (checkedStep code) k) (testBound bias s) :=
  Proofs.Machine.SQLiteFP.Affinity.run_add_two bias s code k pc hl hc fl fc

end Silmaril.Machine.SQLiteFP.Affinity
