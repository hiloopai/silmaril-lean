module

public import Silmaril.Languages.Starlark.Lists.GoSet.Remove.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Removal shares discard's validation and representative selection. Only a
validated absence changes policy: it is a fault, not an unchanged success. -/
inductive PlansRemove (members : List Value) (key : Value) : Except Error (Option (List Value)) → Prop where
  | fault {error} : PlansDiscard members key (.error error) → PlansRemove members key (.error error)
  | missing : PlansDiscard members key (.ok none) → PlansRemove members key (.error .setRemoveMissing)
  | hit {next} : PlansDiscard members key (.ok (some next)) → PlansRemove members key (.ok (some next))

abbrev Removes (state : State) (address : Address) (key : Value) : Outcome Value → Prop :=
  Runtime.EditsMembers state address (fun members => PlansRemove members key)

end Silmaril.Languages.Starlark.Lists.GoSet
