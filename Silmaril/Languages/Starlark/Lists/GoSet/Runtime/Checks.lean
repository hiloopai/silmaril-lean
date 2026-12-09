module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs
public import Silmaril.Languages.Starlark.Lists.Freeze.Defs
meta import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs
meta import Silmaril.Languages.Starlark.Lists.Freeze.Defs

namespace Silmaril.Languages.Starlark.Lists.GoSet.Runtime

private def int (n : Int) : Value := .scalar (.int n)
private def one : Value := .scalar (.float 0x3ff0000000000000)
private def minusZero : Value := .scalar (.float 0x8000000000000000)
private def items : List Value := [one, int 1, minusZero, int 0, .scalar (.bool true), .scalar .none]

private def members (operand : Option Value) (state : State) : Option (List Value) := do
  let .ok (.set addr) reached := allocate operand state | none
  (readCell reached.heap addr).toOption.map Prod.fst

public def snapshots : Option (List (String × List Value)) := do
  let base : State := { heap := #[⟨.list items, false⟩, ⟨.tuple (items.reverse) none, false⟩] }
  let .ok _ reached := appendAt 0 (int 2) base | none
  let empty ← members none base
  let list ← members (some (.list 0)) reached
  let tuple ← members (some (.tuple 1)) base
  let count := (List.range 12).reverse.map (fun n => int (Int.ofNat n))
  let grown ← members (some (.list 0)) { heap := #[⟨.list count, false⟩] }
  return [("empty", empty), ("list_result", list), ("tuple_result", tuple), ("grown", grown)]

#guard snapshots == some [("empty", []), ("list_result", [one, minusZero, .scalar (.bool true), .scalar .none, int 2]),
  ("tuple_result", [.scalar .none, .scalar (.bool true), int 0, int 1]),
  ("grown", (List.range 12).reverse.map (fun n => int (Int.ofNat n)))]

-- Allocations of equal contents are distinct, while aliases share the
-- freeze flag. Publication follows the new address through a list root.
#guard (Id.run do
  let .ok (.set a) first := allocate none {} | return false
  let .ok (.set b) second := allocate none first | return false
  let .ok holder third := Lists.allocate [.set a, .set a] second | return false
  let live := { third with iterators := [a] }
  let frozen := live.freeze [holder]
  let .error (.activeIteration active) during := guardMutable a live | return false
  let .error (.frozen sealed) blocked := guardMutable a frozen | return false
  let .ok () ready := guardMutable b frozen | return false
  let .error (.wrongCellKind wrong) unchanged := editCell b (fun _ => .ok (.set [int 3])) ready | return false
  let .ok values observed := membersAt a blocked | return false
  return a != b && active == a && sealed == a && wrong == b && values.isEmpty &&
    during.heap == live.heap && during.iterators == [a] && observed.iterators == [a] &&
    observed.heap[a]? == some ⟨.set [], true⟩ && observed.heap[b]? == some ⟨.set [], false⟩ &&
    unchanged.heap == ready.heap && (match frozen.keyOf (.set a) with
      | .error error => error == .unhashableKey (.set a)
      | _ => false))

-- An already performed operand write survives a bad member. No set cell
-- (not even a partially constructed set) is published.
#guard (Id.run do
  let caller : State := { heap := #[⟨.list [int 7], false⟩], iterators := [91] }
  let .ok _ evaluated := appendAt 0 (.list 0) caller | return false
  let .error (.unhashableKey (.list 0)) reached := allocate (some (.list 0)) evaluated | return false
  return reached.heap == #[⟨.list [int 7, .list 0], false⟩] && reached.iterators == [91])

private def outcome (items : List Value) : Except Error (List Value) :=
  match allocate (some (.list 0)) { heap := #[⟨.list items, false⟩] } with
  | .error err _ => .error err
  | .ok (.set addr) reached => (readCell reached.heap addr).map Prod.fst
  | .ok _ _ => .error (.wrongCellKind 0)

private def faults (out : Except Error (List Value)) (want : Error) : Bool :=
  match out with
  | .error err => err == want
  | _ => false

#guard (outcome (List.replicate inputLimit (int 0))).toOption == some [int 0]
#guard faults (outcome (List.replicate inputLimit (int 0) ++ [int 0])) .setWorkLimit
#guard faults (outcome (List.replicate inputLimit (int 0) ++ [.dict 42])) .setWorkLimit
#guard faults (outcome (List.replicate (inputLimit - 1) (int 0) ++ [.dict 42])) (.unhashableKey (.dict 42))
#guard faults (outcome [int 1, .string "go accepts this"]) (.setKeyProfile (.string "go accepts this"))
#guard faults (project #[] (some (.tuple 1))) (.danglingAddress 1)
#guard faults (project #[⟨.set [], false⟩] (some (.list 0))) (.wrongCellKind 0)
#guard faults (project #[⟨.set [], false⟩] (some (.set 0))) (.setOperand (.set 0))

end Silmaril.Languages.Starlark.Lists.GoSet.Runtime
