module

public import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

inductive SelectsSymmetricDifference (heap : Heap) (receiver : Address) : Value → Except Error (List Value) → Prop where
  | excluded {value} : (∀ address, value ≠ .set address) → SelectsSymmetricDifference heap receiver value (.error (.setSymmetricDifferenceOperand value))
  | operandFault {right error} : Runtime.Observes heap right (.error error) →
      SelectsSymmetricDifference heap receiver (.set right) (.error error)
  | receiverFault {right keys frozen error} : Runtime.Observes heap right (.ok (keys, frozen)) →
      Runtime.Observes heap receiver (.error error) → SelectsSymmetricDifference heap receiver (.set right) (.error error)
  | receiverKeysFault {right keys members rf lf error} : Runtime.Observes heap right (.ok (keys, rf)) →
      Runtime.Observes heap receiver (.ok (members, lf)) → Snapshot.CodesMembers Runtime.inputLimit members (.error error) →
      SelectsSymmetricDifference heap receiver (.set right) (.error error)
  | operandKeysFault {right keys members rf lf codes error} : Runtime.Observes heap right (.ok (keys, rf)) →
      Runtime.Observes heap receiver (.ok (members, lf)) → Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) →
      Snapshot.CodesMembers Runtime.inputLimit keys (.error error) → SelectsSymmetricDifference heap receiver (.set right) (.error error)
  | selected {right keys members rf lf codes denied leftOnly rightOnly} : Runtime.Observes heap right (.ok (keys, rf)) →
      Runtime.Observes heap receiver (.ok (members, lf)) → Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) →
      Snapshot.CodesMembers Runtime.inputLimit keys (.ok denied) → KeepsAbsent denied members codes leftOnly →
      KeepsAbsent codes keys denied rightOnly →
      SelectsSymmetricDifference heap receiver (.set right) (.ok (leftOnly ++ rightOnly))

inductive PlansSymmetricDifference (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) → Prop where
  | fault {error} : SelectsSymmetricDifference heap receiver operand (.error error) → PlansSymmetricDifference heap receiver operand (.error error)
  | collectFault {selected error} : SelectsSymmetricDifference heap receiver operand (.ok selected) →
      ScansUnion (2 * Runtime.inputLimit) selected [] (.error error) → PlansSymmetricDifference heap receiver operand (.error error)
  | tooLarge {selected rows} : SelectsSymmetricDifference heap receiver operand (.ok selected) →
      ScansUnion (2 * Runtime.inputLimit) selected [] (.ok rows) → Runtime.inputLimit < rows.length →
      PlansSymmetricDifference heap receiver operand (.error .setWorkLimit)
  | ready {selected rows} : SelectsSymmetricDifference heap receiver operand (.ok selected) →
      ScansUnion (2 * Runtime.inputLimit) selected [] (.ok rows) → rows.length ≤ Runtime.inputLimit →
      PlansSymmetricDifference heap receiver operand (.ok (rows.map Entry.key))

inductive SymmetricDifferences (state : State) (receiver : Address) (operand : Value) : Outcome Value → Prop where
  | fault {error} : PlansSymmetricDifference state.heap receiver operand (.error error) → SymmetricDifferences state receiver operand (.error error state)
  | fresh {members} : PlansSymmetricDifference state.heap receiver operand (.ok members) → SymmetricDifferences state receiver operand
      (.ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ })

end Silmaril.Languages.Starlark.Lists.GoSet
