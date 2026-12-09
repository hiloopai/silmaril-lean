module

public import Silmaril.Machine.BNIL.Ninja.Scalar

@[expose] public section

namespace Silmaril.Machine.BNIL.Ninja

/-- The two assignment forms distinguish SSA names and explicit flags from
    writes to an x86 backing register. Memory widths are byte counts. -/
inductive Instruction where
  | set (dst : Nat) (rhs : Scalar)
  | setReg (dst bytes : Nat) (rhs : Scalar)
  | store (bytes : Nat) (addr value : Scalar)
  deriving Inhabited, Repr

namespace Instruction

def rhs : Instruction → Scalar
  | .set _ e | .setReg _ _ e | .store _ _ e => e

/-- A 32-bit write clears the high half of its backing register. A 64-bit
    write replaces the whole word. Both use the low bits of the operand. -/
def step (l : MemoryLayout) (tag : UInt64) (v : Vars) (s : State) :
    Instruction → Except String (Vars × State)
  | .set dst e => do
    let (x, after) ← e.eval v l tag s
    return (v.set! dst (some x), after)
  | .setReg dst bytes e => do
    let (x, after) ← e.eval v l tag s
    return (v.set! dst (some (mask (8 * bytes) x)), after)
  | .store bytes addr e => do
    let a ← addr.pureEval v
    let (x, after) ← e.eval v l tag s
    checkAccess l a bytes
    let word := mask (8 * bytes) x
    return (v, ⟨storeBytes after.memory a bytes .little word,
      after.trace.push ⟨tag, .store, a, bytes, word⟩⟩)

/-- Undefined inputs are outside the profile for memory faults. In particular,
    the address must be available before evaluating an embedded payload load. -/
def ready (v : Vars) (i : Instruction) : Prop :=
  i.rhs.defined v = true ∧ match i with
  | .store _ addr _ => ∃ a, addr.pureEval v = .ok a
  | _ => True

def safe (scratch : Nat → Bool) (locals : Nat) : Instruction → Bool
  | .set dst e => e.safe scratch locals && !scratch dst && dst < locals
  | .setReg dst bytes e =>
    e.safe scratch locals && !scratch dst && dst < locals && (bytes == 4 || bytes == 8)
  | .store _ addr e =>
    e.safe scratch locals && addr.safe scratch locals && addr.loads.isEmpty

def emit : Instruction → List Stmt
  | .set dst e => e.loads ++ [.assign dst e.expr]
  | .setReg dst bytes e =>
    e.loads ++ [.assign dst (.cast .zext 64 (.cast .trunc (8 * bytes) e.expr))]
  | .store bytes addr e => e.loads ++ [.store bytes .little addr.expr e.expr]

end Instruction

/-- A finite straight-line execution. Errors discard the partial state and
    terminate immediately. No source fuel is consumed by administrative loads. -/
inductive Body (l : MemoryLayout) (tag : UInt64) :
    Vars → State → List Instruction → Except String (Vars × State) → Prop where
  | done {v s} : Body l tag v s [] (.ok (v, s))
  | next {v s i v' s' rest out}
      (step : Instruction.step l tag v s i = .ok (v', s'))
      (more : Body l tag v' s' rest out) : Body l tag v s (i :: rest) out
  | fault {v s i msg rest} (ready : Instruction.ready v i)
      (step : Instruction.step l tag v s i = .error msg)
      (semantic : msg ≠ "instruction budget exhausted") :
      Body l tag v s (i :: rest) (.error msg)

def bodySafe (scratch : Nat → Bool) (locals : Nat) (body : List Instruction) : Bool :=
  body.all (Instruction.safe scratch locals)

def emitBody (body : List Instruction) : List Stmt :=
  body.flatMap Instruction.emit

end Silmaril.Machine.BNIL.Ninja
