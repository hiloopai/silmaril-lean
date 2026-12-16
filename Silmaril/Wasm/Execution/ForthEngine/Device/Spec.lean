module

public import Silmaril.Wasm.Execution.ForthEngine.Defs

/-! # Forth data space in units of 32-bit cells -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

def valid (n : Nat) : Prop := n ≤ 2 ^ 30

def pages (n : Nat) : Nat := (n + 16383) / 16384

abbrev State := Cell → Cell

def State.zero : State := fun _ => 0

def State.put (s : State) (i v : Cell) : State :=
  fun j => if j = i then v else s j

/-- Arguments are in Forth stack order, deepest first. -/
inductive Call
  | fetch (i : Cell)
  | store (v i : Cell)
  deriving DecidableEq, Repr

/-- A trap aborts this invocation only. A caller may catch it and call again. -/
abbrev Reply := Option (List Cell)

/-- Indices are unsigned. The logical capacity may end within a Wasm page. -/
def step (n : Nat) (s : State) : Call → State × Reply
  | .fetch i => if i.toNat < n then (s, some [s i]) else (s, none)
  | .store v i => if i.toNat < n then (s.put i v, some []) else (s, none)

/-- A sequence of separate invocations, including calls after a trap. -/
def session (n : Nat) (s : State) : List Call → State × List Reply
  | [] => (s, [])
  | q :: qs =>
    let (s', r) := step n s q
    let (t, rs) := session n s' qs
    (t, r :: rs)

end Silmaril.Wasm.Execution.ForthEngine.Device
