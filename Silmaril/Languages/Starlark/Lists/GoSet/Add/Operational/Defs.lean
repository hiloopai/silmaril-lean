module

public import Silmaril.Languages.Starlark.Lists.GoSet.Add.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- The query is checked first, then all bounded stored keys. Duplicates do not
replace a representative, and a fresh key may only extend a non-full set. -/
inductive PlansAdd (members : List Value) (key : Value) : Except Error (Option (List Value)) → Prop where
  | keyFault {error} : Snapshot.CodesKey key (.error error) → PlansAdd members key (.error error)
  | snapshotFault {code error} : Snapshot.CodesKey key (.ok code) →
      Snapshot.CodesMembers Runtime.inputLimit members (.error error) → PlansAdd members key (.error error)
  | duplicate {code codes} : Snapshot.CodesKey key (.ok code) →
      Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) → code ∈ codes → PlansAdd members key (.ok none)
  | full {code codes} : Snapshot.CodesKey key (.ok code) →
      Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) → code ∉ codes →
      Runtime.inputLimit ≤ members.length → PlansAdd members key (.error .setWorkLimit)
  | append {code codes} : Snapshot.CodesKey key (.ok code) →
      Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) → code ∉ codes →
      members.length < Runtime.inputLimit → PlansAdd members key (.ok (some (members ++ [key])))

/-- Independent guarded edit rules, on the state reached after argument evaluation. -/
inductive Adds (state : State) (address : Address) (key : Value) : Outcome Value → Prop where
  | guarded {error} : Runtime.Guards state address (.error error state) → Adds state address key (.error error state)
  | fault {members error} : Runtime.Observes state.heap address (.ok (members, false)) →
      address ∉ state.iterators → PlansAdd members key (.error error) → Adds state address key (.error error state)
  | duplicate {members} : Runtime.Observes state.heap address (.ok (members, false)) →
      address ∉ state.iterators → PlansAdd members key (.ok none) → Adds state address key (.ok (.scalar .none) state)
  | append {members next} : Runtime.Observes state.heap address (.ok (members, false)) →
      address ∉ state.iterators → PlansAdd members key (.ok (some next)) →
      Adds state address key (.ok (.scalar .none) { state with heap := state.heap.setIfInBounds address ⟨.set next, false⟩ })

end Silmaril.Languages.Starlark.Lists.GoSet
