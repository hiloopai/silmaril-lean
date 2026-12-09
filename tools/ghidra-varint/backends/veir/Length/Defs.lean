module

public import Length.Fixture
public import Sound
public import Silmaril.Machine.Ghidra.Backends.Defs

@[expose] public section
namespace GhidraReplay.Length
open Veir Silmaril.Machine.Ghidra Varint

/-- No constraints on the interpreter's SSA map or memory. -/
def invariant {ctx : WfIRContext OpCode} (pc : Nat) (r : Regs) (_ : InterpreterState ctx) :=
  pc ∈ pcs ∧ Backends.fits r

def action : Flow → ControlFlowAction
  | .done r => .return (encode r)
  | .next dst r => .branch (encode r) (label dst)

def safe : Flow → Prop
  | .done r => Backends.fits r
  | .next dst r => dst ∈ pcs ∧ Backends.fits r

/-- Express raw post-states in the same ABI and block pointers as VeIR. -/
def encodedTrace (rows : List (Nat × Regs)) : Trace :=
  (rows.map fun (pc, r) => (label pc, encode r)).toArray

/-- Compare completed post-states, including the entire prefix in the
exhaustion case. Only a completed call has a final interpreter state. -/
def Matches {ctx : WfIRContext OpCode} (mem : MemoryState) (pre : Trace)
    (raw : Backends.Run Fault Regs)
    (target : Interp (Trace × Option (InterpreterState ctx × Array RuntimeValue))) : Prop :=
  let history := pre ++ encodedTrace raw.trace
  match raw.result with
  | .error e => e = .exhausted ∧ target = .ok (history, none)
  | .ok r => ∃ s', s'.memory = mem ∧ target = .ok (history, some (s', encode r))

end GhidraReplay.Length
