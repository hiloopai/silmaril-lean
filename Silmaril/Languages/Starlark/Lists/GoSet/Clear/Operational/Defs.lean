module

public import Silmaril.Languages.Starlark.Lists.GoSet.Clear.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

inductive PlansClear (members : List Value) : Except Error (Option (List Value)) → Prop where
  | fault {error} : Snapshot.CodesMembers Runtime.inputLimit members (.error error) → PlansClear members (.error error)
  | wipe {codes} : Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) → PlansClear members (.ok (some []))

/-- Probe the reached kind and emptiness before considering mutation. Only a
nonempty receiver enters the guarded, whole-snapshot edit rules. -/
inductive Clears (state : State) (address : Address) : Outcome Value → Prop where
  | readFault {error} : Runtime.Observes state.heap address (.error error) → Clears state address (.error error state)
  | empty {frozen} : Runtime.Observes state.heap address (.ok ([], frozen)) → Clears state address (.ok (.scalar .none) state)
  | nonempty {first rest frozen out} : Runtime.Observes state.heap address (.ok (first :: rest, frozen)) →
      Runtime.EditsMembers state address PlansClear out → Clears state address out

end Silmaril.Languages.Starlark.Lists.GoSet
