module

public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Build the stable survivor subsequence from the paired receiver snapshot.
A right-side equivalent key deletes a receiver value, never replaces it. -/
inductive KeepsAbsent (excluded : List ScalarKey) : List Value → List ScalarKey → List Value → Prop where
  | done : KeepsAbsent excluded [] [] []
  | drop {value members code codes survivors} : code ∈ excluded → KeepsAbsent excluded members codes survivors →
      KeepsAbsent excluded (value :: members) (code :: codes) survivors
  | keep {value members code codes survivors} : code ∉ excluded → KeepsAbsent excluded members codes survivors →
      KeepsAbsent excluded (value :: members) (code :: codes) (value :: survivors)

inductive SelectsDifference (heap : Heap) (receiver : Address) : Value → Except Error (List Value) → Prop where
  | excluded {value} : (∀ address, value ≠ .set address) → SelectsDifference heap receiver value (.error (.setDifferenceOperand value))
  | operandFault {right error} : Runtime.Observes heap right (.error error) →
      SelectsDifference heap receiver (.set right) (.error error)
  | receiverFault {right keys frozen error} : Runtime.Observes heap right (.ok (keys, frozen)) →
      Runtime.Observes heap receiver (.error error) → SelectsDifference heap receiver (.set right) (.error error)
  | receiverKeysFault {right keys members rf lf error} : Runtime.Observes heap right (.ok (keys, rf)) →
      Runtime.Observes heap receiver (.ok (members, lf)) → Snapshot.CodesMembers Runtime.inputLimit members (.error error) →
      SelectsDifference heap receiver (.set right) (.error error)
  | operandKeysFault {right keys members rf lf codes error} : Runtime.Observes heap right (.ok (keys, rf)) →
      Runtime.Observes heap receiver (.ok (members, lf)) → Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) →
      Snapshot.CodesMembers Runtime.inputLimit keys (.error error) → SelectsDifference heap receiver (.set right) (.error error)
  | selected {right keys members rf lf codes denied survivors} : Runtime.Observes heap right (.ok (keys, rf)) →
      Runtime.Observes heap receiver (.ok (members, lf)) → Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) →
      Snapshot.CodesMembers Runtime.inputLimit keys (.ok denied) → KeepsAbsent denied members codes survivors →
      SelectsDifference heap receiver (.set right) (.ok survivors)

inductive PlansDifference (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) → Prop where
  | fault {error} : SelectsDifference heap receiver operand (.error error) → PlansDifference heap receiver operand (.error error)
  | collect {survivors rows} : SelectsDifference heap receiver operand (.ok survivors) →
      ScansUnion Runtime.inputLimit survivors [] rows → PlansDifference heap receiver operand (rows.map (List.map Entry.key))

inductive Differences (state : State) (receiver : Address) (operand : Value) : Outcome Value → Prop where
  | fault {error} : PlansDifference state.heap receiver operand (.error error) → Differences state receiver operand (.error error state)
  | fresh {members} : PlansDifference state.heap receiver operand (.ok members) → Differences state receiver operand
      (.ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ })

end Silmaril.Languages.Starlark.Lists.GoSet
