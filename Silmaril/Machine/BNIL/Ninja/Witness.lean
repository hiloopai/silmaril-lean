module

public import Silmaril.Machine.BNIL.Ninja.Defs

@[expose] public section

namespace Silmaril.Machine.BNIL.Ninja

namespace Witness

def ready (v : Vars) (i : Instruction) : Bool :=
  i.rhs.defined v && match i with
  | .store _ addr _ => (addr.pureEval v).toOption.isSome
  | _ => true

def body (l : MemoryLayout) (tag : UInt64) (v : Vars) (s : State) :
    List Instruction → Option (Except String (Vars × State))
  | [] => some (.ok (v, s))
  | i :: rest =>
    match i.step l tag v s with
    | .ok (v', s') => body l tag v' s' rest
    | .error msg =>
      if ready v i && msg != "instruction budget exhausted" then some (.error msg) else none

/-- A block costs one unit even if its exit is a tail transfer. A completed
    return consumes no additional budget. -/
def follow (src : Lift) (l : MemoryLayout) (tag : UInt64) :
    Nat → Position → State → Option (Except String (UInt64 × State))
  | _, .done x, s => some (.ok (x, s))
  | 0, .active _, _ => none
  | n + 1, .active c, s => do
    let b ← c.fn.blocks.find? (·.label == c.pc)
    let v ← (merge c.prev c.vars b.phis).toOption
    match ← body l tag v s b.body with
    | .error msg => return .error msg
    | .ok (v', s') =>
      let next ← depart src c.fn c.pc v' b.exit
      follow src l tag n next s'

end Witness

/-- Search for a finite source execution. A reported error is a semantic
    fault. Missing inputs, invalid control and insufficient fuel yield none. -/
def outcome? (src : Lift) (l : MemoryLayout) (call : Invocation) (s : State)
    (blocks : Nat) : Option (Except String (UInt64 × State)) := do
  let c ← start src call.target call.args
  Witness.follow src l call.tag blocks (.active c) s

/-- Project successful runs when a caller only needs a normal return. -/
def witness (src : Lift) (l : MemoryLayout) (call : Invocation) (s : State)
    (blocks : Nat) : Option (UInt64 × State) :=
  (outcome? src l call s blocks).bind Except.toOption

/-- The bound applies separately to each invocation. Thread the returned
    memory and trace through the list and stop at the first fault. -/
def outcomes? (src : Lift) (l : MemoryLayout) (calls : List Invocation) (s : State)
    (blocks : Nat) : Option (Except String RunResult) :=
  match calls with
  | [] => some (.ok ⟨#[], s⟩)
  | call :: rest => do
    match ← outcome? src l call s blocks with
    | .error msg => return .error msg
    | .ok (x, mid) =>
      let out ← outcomes? src l rest mid blocks
      return out.map fun r => {r with returns := #[x] ++ r.returns}

end Silmaril.Machine.BNIL.Ninja
