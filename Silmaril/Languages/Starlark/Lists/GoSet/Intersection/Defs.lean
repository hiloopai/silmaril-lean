module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Query the receiver codes in operand order, keeping the operand's actual
values on hits. Even misses consume fuel and must be admitted scalar keys. -/
def selectHits (receiver : List ScalarKey) : Nat → List Value → Except Error (List Value)
  | _, [] => .ok []
  | 0, _ :: _ => .error .setWorkLimit
  | fuel + 1, key :: keys => do
    let code ← Runtime.keyCode key
    let rest ← selectHits receiver fuel keys
    return if code ∈ receiver then key :: rest else rest

/-- Check an exact reached set operand before reading the receiver. Validate
both snapshots, with no language iterator acquisition or mutation guard. -/
def intersectionCandidates (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) := do
  let .set right := operand | .error (.setIntersectionOperand operand)
  let (keys, _) ← Runtime.readCell heap right
  let (members, _) ← Runtime.readCell heap receiver
  let codes ← Snapshot.memberCodes Runtime.inputLimit members
  selectHits codes Runtime.inputLimit keys

def planIntersection (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) := do
  let hits ← intersectionCandidates heap receiver operand
  (Runtime.collect heap Runtime.inputLimit hits empty).map Storage.elements

/-- Only a complete scalar plan appends a fresh mutable result cell. -/
def intersectionAt (receiver : Address) (operand : Value) : Meaning Value := fun state =>
  match planIntersection state.heap receiver operand with
  | .error error => .error error state
  | .ok members => .ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ }

end Silmaril.Languages.Starlark.Lists.GoSet
