module

public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Union

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- An equal key preserves every stored representative and its position;
a new key appends its actual value at the end. -/
theorem put_union_keys (entry : Entry) (entries : List Entry) :
    (putEntry entry entries).map Entry.key =
      if (findEntry entry.keyCode entries).isSome then entries.map Entry.key
      else entries.map Entry.key ++ [entry.key] :=
  Proofs.Languages.Starlark.Lists.GoSet.put_union_keys entry entries

theorem scansUnion_input_bound {fuel : Nat} {values : List Value} {initial entries : List Entry}
    (ran : ScansUnion fuel values initial (.ok entries)) : values.length ≤ fuel :=
  Proofs.Languages.Starlark.Lists.GoSet.scansUnion_input_bound ran

theorem scansUnion_output_bound {fuel : Nat} {values : List Value} {initial entries : List Entry}
    (ran : ScansUnion fuel values initial (.ok entries)) : entries.length ≤ initial.length + values.length :=
  Proofs.Languages.Starlark.Lists.GoSet.scansUnion_output_bound ran

/-- The reusable empty-seeded scan projects the first representatives in order. -/
theorem collect_keys_iff (heap : Heap) (fuel : Nat) (values : List Value) (out : Except Error (List Value)) :
    (∃ entries, ScansUnion fuel values [] entries ∧ entries.map (List.map Entry.key) = out) ↔
      (Runtime.collect heap fuel values empty).map Storage.elements = out :=
  Proofs.Languages.Starlark.Lists.GoSet.collect_keys_iff heap fuel values out

theorem plansUnion_iff (heap : Heap) (receiver : Address) (operand : Option Value) (out : Except Error (List Value)) :
    PlansUnion heap receiver operand out ↔ planUnion heap receiver operand = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansUnion_iff heap receiver operand out

theorem unions_iff (state : State) (receiver : Address) (operand : Option Value) (out : Outcome Value) :
    Unions state receiver operand out ↔ unionAt receiver operand state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.unions_iff state receiver operand out

theorem unionAt_error_preserves {state final : State} {receiver : Address} {operand : Option Value} {error : Error}
    (ran : unionAt receiver operand state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.unionAt_error_preserves ran

/-- The one new cell is unfrozen and bounded, while every existing address
and the non-heap frame are unchanged. -/
theorem unionAt_fresh_frame {state final : State} {receiver : Address} {operand : Option Value} {value : Value}
    (ran : unionAt receiver operand state = .ok value final) :
    ∃ members, value = .set state.heap.size ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[state.heap.size]? = some ⟨.set members, false⟩ ∧
      (∀ address, address < state.heap.size → final.heap[address]? = state.heap[address]?) ∧
      final.heap.size = state.heap.size + 1 ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.GoSet.unionAt_fresh_frame ran

end Silmaril.Languages.Starlark.Lists.GoSet
