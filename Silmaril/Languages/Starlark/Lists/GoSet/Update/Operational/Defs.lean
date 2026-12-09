module

public import Silmaril.Languages.Starlark.Lists.GoSet.Update.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

inductive FinishesUpdate (members : List Value) : List Value → Except Error (Option (List Value)) → Prop where
  | unchanged : FinishesUpdate members [] (.ok none)
  | append {first rest} : members.length + (first :: rest).length ≤ Runtime.inputLimit →
      FinishesUpdate members (first :: rest) (.ok (some (members ++ first :: rest)))
  | overflow {first rest} : Runtime.inputLimit < members.length + (first :: rest).length →
      FinishesUpdate members (first :: rest) (.error .setWorkLimit)

inductive PlansUpdate (operand members : List Value) : Except Error (Option (List Value)) → Prop where
  | receiverFault {error} : Snapshot.CodesMembers Runtime.inputLimit members (.error error) →
      PlansUpdate operand members (.error error)
  | operandFault {stored error} : Snapshot.CodesMembers Runtime.inputLimit members (.ok stored) →
      Snapshot.CodesMembers Runtime.inputLimit operand (.error error) → PlansUpdate operand members (.error error)
  | collectFault {stored incoming candidates error} : Snapshot.CodesMembers Runtime.inputLimit members (.ok stored) →
      Snapshot.CodesMembers Runtime.inputLimit operand (.ok incoming) → KeepsAbsent stored operand incoming candidates →
      ScansUnion Runtime.inputLimit candidates [] (.error error) → PlansUpdate operand members (.error error)
  | done {stored incoming candidates entries out} : Snapshot.CodesMembers Runtime.inputLimit members (.ok stored) →
      Snapshot.CodesMembers Runtime.inputLimit operand (.ok incoming) → KeepsAbsent stored operand incoming candidates →
      ScansUnion Runtime.inputLimit candidates [] (.ok entries) → FinishesUpdate members (entries.map Entry.key) out →
      PlansUpdate operand members out

inductive Updates (state : State) (receiver : Address) : Option Value → Outcome Value → Prop where
  | omitted : Updates state receiver none (.ok (.scalar .none) state)
  | shape {value} : (∀ address, value ≠ .set address) →
      Updates state receiver (some value) (.error (.setUpdateOperand value) state)
  | operandFault {right error} : Runtime.Observes state.heap right (.error error) →
      Updates state receiver (some (.set right)) (.error error state)
  | empty {right frozen} : Runtime.Observes state.heap right (.ok ([], frozen)) →
      Updates state receiver (some (.set right)) (.ok (.scalar .none) state)
  | frozenSelf {first rest} : Runtime.Observes state.heap receiver (.ok (first :: rest, true)) →
      Updates state receiver (some (.set receiver)) (.error (.frozen receiver) state)
  | activeSelf {first rest} : Runtime.Observes state.heap receiver (.ok (first :: rest, false)) →
      Updates state receiver (some (.set receiver)) (.error (.activeIteration receiver) state)
  | distinct {right first rest frozen out} : right ≠ receiver →
      Runtime.Observes state.heap right (.ok (first :: rest, frozen)) →
      Runtime.EditsMembers state receiver (PlansUpdate (first :: rest)) out → Updates state receiver (some (.set right)) out

end Silmaril.Languages.Starlark.Lists.GoSet
