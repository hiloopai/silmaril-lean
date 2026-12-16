module

public import Silmaril.Machine.SQLiteFP.Defs

/-! Two adjacent instructions in SQLite 3.54.1's `sqlite3VdbeIntegerAffinity`. -/

@[expose] public section
namespace Silmaril.Machine.SQLiteFP.Affinity
open MachineIR
open X86 (Word)
open X86.Float hiding State Result

def loadRow : Row :=
  ⟨[0xf2, 0x0f, 0x10, 0x0d, 0x84, 0xf0, 0x0d, 0x00],
    .prim (.relative ⟨.load, .xmm1, 0xdf084⟩) 8⟩

def compareRow : Row :=
  ⟨[0x66, 0x0f, 0x2f, 0xc8], .prim (.scalar (.comi .double .xmm1 (.reg .xmm0))) 4⟩

/-- A single set of parallel assignments for both instructions. Read the
bound from current memory. No loader or read-only data invariant is needed. -/
def testBound (bias : Word) (s : State) : Except Fault Delta :=
  reading (loadLane .double s.memory (bias + 0xf0c98).toNat) fun bound =>
    let x := lane .double (s.cpu.readX .xmm0)
    let m := s.cpu.mxcsr
    guarded m (Scalar.compareDetected m .double true bound x)
      { xmm := some (.xmm1, zeroLane .double bound)
        flags := some (comisFlags (Scalar.compare m .double true bound x).value) }

end Silmaril.Machine.SQLiteFP.Affinity
