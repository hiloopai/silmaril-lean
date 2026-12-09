module

public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Specification in terms of the ordered canonical entries, not the
runtime's hash table. Assignment only updates the unused `None` payload on
an equal key, so its stored key and position remain unchanged. -/
inductive ScansUnion : Nat → List Value → List Entry → Except Error (List Entry) → Prop where
  | done {fuel entries} : ScansUnion fuel [] entries (.ok entries)
  | work {key rest entries} : ScansUnion 0 (key :: rest) entries (.error .setWorkLimit)
  | badKey {key error fuel rest entries} : Runtime.ChecksKey key (.error error) →
      ScansUnion (fuel + 1) (key :: rest) entries (.error error)
  | scalar {fuel rest key entries out} : ScansUnion fuel rest (putEntry ⟨.scalar key, [.scalar (ScalarKey.ofValue key)], .scalar .none⟩ entries) out →
      ScansUnion (fuel + 1) (.scalar key :: rest) entries out

inductive ScansSnapshot (heap : Heap) (address : Address) (entries : List Entry) : Except Error (List Entry) → Prop where
  | typedFault {error} : Runtime.Observes heap address (.error error) → ScansSnapshot heap address entries (.error error)
  | scanned {members frozen out} : Runtime.Observes heap address (.ok (members, frozen)) → ScansUnion Runtime.inputLimit members entries out →
      ScansSnapshot heap address entries out

inductive ExtendsUnion (heap : Heap) (entries : List Entry) : Option Value → Except Error (List Entry) → Prop where
  | omitted : ExtendsUnion heap entries none (.ok entries)
  | exact {address out} : ScansSnapshot heap address entries out → ExtendsUnion heap entries (some (.set address)) out
  | excluded {value} : (∀ address, value ≠ .set address) → ExtendsUnion heap entries (some value) (.error (.setUnionOperand value))

inductive PlansUnion (heap : Heap) (receiver : Address) (operand : Option Value) : Except Error (List Value) → Prop where
  | leftFault {error} : ScansSnapshot heap receiver [] (.error error) → PlansUnion heap receiver operand (.error error)
  | rightFault {left error} : ScansSnapshot heap receiver [] (.ok left) → ExtendsUnion heap left operand (.error error) →
      PlansUnion heap receiver operand (.error error)
  | tooLarge {left merged} : ScansSnapshot heap receiver [] (.ok left) → ExtendsUnion heap left operand (.ok merged) →
      Runtime.inputLimit < merged.length → PlansUnion heap receiver operand (.error .setWorkLimit)
  | ready {left merged} : ScansSnapshot heap receiver [] (.ok left) → ExtendsUnion heap left operand (.ok merged) →
      merged.length ≤ Runtime.inputLimit → PlansUnion heap receiver operand (.ok (merged.map Entry.key))

inductive Unions (state : State) (receiver : Address) (operand : Option Value) : Outcome Value → Prop where
  | fault {error} : PlansUnion state.heap receiver operand (.error error) → Unions state receiver operand (.error error state)
  | fresh {members} : PlansUnion state.heap receiver operand (.ok members) → Unions state receiver operand
      (.ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ })

end Silmaril.Languages.Starlark.Lists.GoSet
