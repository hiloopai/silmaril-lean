module

public import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- The inclusion scan runs only over fully validated codes. After a miss,
it needs no membership derivation for the remaining operand codes. -/
inductive TestsInclusion (receiver : List ScalarKey) : List ScalarKey → Bool → Prop where
  | empty : TestsInclusion receiver [] true
  | miss {code rest} : code ∉ receiver → TestsInclusion receiver (code :: rest) false
  | hit {code rest flag} : code ∈ receiver → TestsInclusion receiver rest flag →
      TestsInclusion receiver (code :: rest) flag

inductive PlansSuperset (heap : Heap) (receiver : Address) : Value → Except Error Bool → Prop where
  | excluded {value} : (∀ address, value ≠ .set address) → PlansSuperset heap receiver value (.error (.setSupersetOperand value))
  | operandFault {right error} : Runtime.Observes heap right (.error error) → PlansSuperset heap receiver (.set right) (.error error)
  | receiverFault {right rhs frozen error} : Runtime.Observes heap right (.ok (rhs, frozen)) →
      Runtime.Observes heap receiver (.error error) → PlansSuperset heap receiver (.set right) (.error error)
  | receiverKeysFault {right rhs lhs rf lf error} : Runtime.Observes heap right (.ok (rhs, rf)) →
      Runtime.Observes heap receiver (.ok (lhs, lf)) → Snapshot.CodesMembers Runtime.inputLimit lhs (.error error) →
      PlansSuperset heap receiver (.set right) (.error error)
  | operandKeysFault {right rhs lhs rf lf leftCodes error} : Runtime.Observes heap right (.ok (rhs, rf)) →
      Runtime.Observes heap receiver (.ok (lhs, lf)) → Snapshot.CodesMembers Runtime.inputLimit lhs (.ok leftCodes) →
      Snapshot.CodesMembers Runtime.inputLimit rhs (.error error) → PlansSuperset heap receiver (.set right) (.error error)
  | decided {right rhs lhs rf lf leftCodes rightCodes flag} : Runtime.Observes heap right (.ok (rhs, rf)) →
      Runtime.Observes heap receiver (.ok (lhs, lf)) → Snapshot.CodesMembers Runtime.inputLimit lhs (.ok leftCodes) →
      Snapshot.CodesMembers Runtime.inputLimit rhs (.ok rightCodes) → TestsInclusion leftCodes rightCodes flag →
      PlansSuperset heap receiver (.set right) (.ok flag)

inductive SupersetRuns (state : State) (receiver : Address) (operand : Value) : Outcome Value → Prop where
  | fault {error} : PlansSuperset state.heap receiver operand (.error error) → SupersetRuns state receiver operand (.error error state)
  | decided {flag} : PlansSuperset state.heap receiver operand (.ok flag) →
      SupersetRuns state receiver operand (.ok (.scalar (.bool flag)) state)

end Silmaril.Languages.Starlark.Lists.GoSet
