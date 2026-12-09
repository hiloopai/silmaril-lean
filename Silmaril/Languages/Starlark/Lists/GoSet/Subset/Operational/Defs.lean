module

public import Silmaril.Languages.Starlark.Lists.GoSet.Subset.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

inductive PlansSubset (heap : Heap) (receiver : Address) : Value → Except Error Bool → Prop where
  | excluded {value} : (∀ address, value ≠ .set address) → PlansSubset heap receiver value (.error (.setSubsetOperand value))
  | operandFault {right error} : Runtime.Observes heap right (.error error) → PlansSubset heap receiver (.set right) (.error error)
  | receiverFault {right rhs frozen error} : Runtime.Observes heap right (.ok (rhs, frozen)) →
      Runtime.Observes heap receiver (.error error) → PlansSubset heap receiver (.set right) (.error error)
  | receiverKeysFault {right rhs lhs rf lf error} : Runtime.Observes heap right (.ok (rhs, rf)) →
      Runtime.Observes heap receiver (.ok (lhs, lf)) → Snapshot.CodesMembers Runtime.inputLimit lhs (.error error) →
      PlansSubset heap receiver (.set right) (.error error)
  | operandKeysFault {right rhs lhs rf lf leftCodes error} : Runtime.Observes heap right (.ok (rhs, rf)) →
      Runtime.Observes heap receiver (.ok (lhs, lf)) → Snapshot.CodesMembers Runtime.inputLimit lhs (.ok leftCodes) →
      Snapshot.CodesMembers Runtime.inputLimit rhs (.error error) → PlansSubset heap receiver (.set right) (.error error)
  | decided {right rhs lhs rf lf leftCodes rightCodes flag} : Runtime.Observes heap right (.ok (rhs, rf)) →
      Runtime.Observes heap receiver (.ok (lhs, lf)) → Snapshot.CodesMembers Runtime.inputLimit lhs (.ok leftCodes) →
      Snapshot.CodesMembers Runtime.inputLimit rhs (.ok rightCodes) → TestsInclusion rightCodes leftCodes flag →
      PlansSubset heap receiver (.set right) (.ok flag)

inductive SubsetRuns (state : State) (receiver : Address) (operand : Value) : Outcome Value → Prop where
  | fault {error} : PlansSubset state.heap receiver operand (.error error) → SubsetRuns state receiver operand (.error error state)
  | decided {flag} : PlansSubset state.heap receiver operand (.ok flag) →
      SubsetRuns state receiver operand (.ok (.scalar (.bool flag)) state)

end Silmaril.Languages.Starlark.Lists.GoSet
