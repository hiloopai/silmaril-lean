module

public import Silmaril.Machine.Ghidra.Backends.Defs
import Silmaril.Proofs.Machine.Ghidra.Backends.Correctness
import Silmaril.Machine.Ghidra.Varint.Thms

public section

namespace Silmaril.Machine.Ghidra.Backends

open Varint

/-- Erasing the trace recovers the unchanged raw interpreter, even on failure. -/
theorem source_result (p : List Instr) (fuel pc : Nat) (r : Regs) :
    (source p fuel pc r).result = execute p fuel pc r :=
  Proofs.source_result p fuel pc r

/-- Successful lowering preserves every completed IMARK and its post-state,
the final registers, and faults (including exhaustion). Fuel is the same on
both sides. This is the shared CFG model, before external code generation. -/
theorem trace_eq (p : List Instr) (g : Graph) (checked : lower p = .ok g)
    (fuel pc : Nat) (r : Regs) (hr : fits r) :
    interpret g fuel pc r = source p fuel pc r :=
  Proofs.trace_eq p g checked fuel pc r hr

theorem lower_length : lower code = .ok lengthCFG := rfl

/-- All representable initial registers, including arbitrary flag bytes. -/
theorem finished (r : Regs) (hr : fits r) (fuel : Nat) (enough : budget ≤ fuel) :
    ∃ final, (interpret lengthCFG fuel 0 r).result = .ok final ∧
      final.rdi = 0 ∧ final.rax = groups 10 r.rdi := by
  rw [trace_eq _ _ lower_length _ _ _ hr, source_result]
  exact Varint.finished r hr.1 fuel enough

theorem length_eq {σ : Type} (x : UInt64) (caller : σ) :
    length x caller = .ok (measured x, caller) :=
  Proofs.length_eq x caller

end Silmaril.Machine.Ghidra.Backends
