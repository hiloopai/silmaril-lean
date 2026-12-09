module

public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryConstructor.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.DictionaryConstructor

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- The staged writes, diagnostics and returned state agree exactly. -/
theorem constructsDict_iff (state : State) (actual : Actual) (out : Outcome Lists.Value) :
    ConstructsDict state actual out ↔ constructDict actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.constructsDict_iff state actual out

/-- A failing constructor leaves exactly its post-operand state. -/
theorem construct_error {state final : State} {actual : Actual} {error : Error}
    (run : ConstructsDict state actual (.error error final)) : final = state :=
  Proofs.Languages.Starlark.Functions.Builtins.construct_error run

/-- Success publishes one fresh mutable cell with the rows from the ordered
update derivation, preserving the rest of the caller, including its stack. -/
theorem construct_layout {state final : State} {actual : Actual} {value : Lists.Value}
    (run : ConstructsDict state actual (.ok value final)) :
    ∃ rows written answer read,
      DictUpdates state.heap.size (dictBuilder state) actual (.ok answer written) ∧
      dictEntries state.heap.size written = .ok rows read ∧
      value = .dict state.heap.size ∧ final = { state with heap := state.heap.push ⟨.dict rows, false⟩ } :=
  Proofs.Languages.Starlark.Functions.Builtins.construct_layout run

end Silmaril.Languages.Starlark.Functions.Builtins
