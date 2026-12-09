module

public import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Independent selection rule for validated, aligned members and codes.
A hit names the position by splitting both lists at the same prefix length. -/
inductive ErasesFirst (query : ScalarKey) (members : List Value) (codes : List ScalarKey) :
    Option (List Value) → Prop where
  | absent : query ∉ codes → ErasesFirst query members codes none
  | hit {front rest : List Value} {member : Value} {before after : List ScalarKey} :
      members = front ++ member :: rest → codes = before ++ query :: after →
      front.length = before.length → query ∉ before →
      ErasesFirst query members codes (some (front ++ rest))

inductive PlansDiscard (members : List Value) (key : Value) : Except Error (Option (List Value)) → Prop where
  | keyFault {error} : Snapshot.CodesKey key (.error error) → PlansDiscard members key (.error error)
  | snapshotFault {query error} : Snapshot.CodesKey key (.ok query) →
      Snapshot.CodesMembers Runtime.inputLimit members (.error error) → PlansDiscard members key (.error error)
  | result {query codes next} : Snapshot.CodesKey key (.ok query) →
      Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) → ErasesFirst query members codes next →
      PlansDiscard members key (.ok next)

abbrev Discards (state : State) (address : Address) (key : Value) : Outcome Value → Prop :=
  Runtime.EditsMembers state address (fun members => PlansDiscard members key)

end Silmaril.Languages.Starlark.Lists.GoSet
