module

public import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

inductive SelectsHits (receiver : List ScalarKey) : Nat → List Value → Except Error (List Value) → Prop where
  | done {fuel} : SelectsHits receiver fuel [] (.ok [])
  | work {key rest} : SelectsHits receiver 0 (key :: rest) (.error .setWorkLimit)
  | keyFault {key rest fuel error} : Snapshot.CodesKey key (.error error) →
      SelectsHits receiver (fuel + 1) (key :: rest) (.error error)
  | tailFault {key rest fuel code error} : Snapshot.CodesKey key (.ok code) →
      SelectsHits receiver fuel rest (.error error) → SelectsHits receiver (fuel + 1) (key :: rest) (.error error)
  | hit {key rest fuel code hits} : Snapshot.CodesKey key (.ok code) → code ∈ receiver →
      SelectsHits receiver fuel rest (.ok hits) → SelectsHits receiver (fuel + 1) (key :: rest) (.ok (key :: hits))
  | miss {key rest fuel code hits} : Snapshot.CodesKey key (.ok code) → code ∉ receiver →
      SelectsHits receiver fuel rest (.ok hits) → SelectsHits receiver (fuel + 1) (key :: rest) (.ok hits)

inductive SelectsIntersection (heap : Heap) (receiver : Address) : Value → Except Error (List Value) → Prop where
  | excluded {value} : (∀ address, value ≠ .set address) → SelectsIntersection heap receiver value (.error (.setIntersectionOperand value))
  | operandFault {right error} : Runtime.Observes heap right (.error error) →
      SelectsIntersection heap receiver (.set right) (.error error)
  | receiverFault {right keys frozen error} : Runtime.Observes heap right (.ok (keys, frozen)) →
      Runtime.Observes heap receiver (.error error) → SelectsIntersection heap receiver (.set right) (.error error)
  | snapshotFault {right keys members rf lf error} : Runtime.Observes heap right (.ok (keys, rf)) →
      Runtime.Observes heap receiver (.ok (members, lf)) → Snapshot.CodesMembers Runtime.inputLimit members (.error error) →
      SelectsIntersection heap receiver (.set right) (.error error)
  | selected {right keys members rf lf codes out} : Runtime.Observes heap right (.ok (keys, rf)) →
      Runtime.Observes heap receiver (.ok (members, lf)) → Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) →
      SelectsHits codes Runtime.inputLimit keys out → SelectsIntersection heap receiver (.set right) out

inductive PlansIntersection (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) → Prop where
  | fault {error} : SelectsIntersection heap receiver operand (.error error) → PlansIntersection heap receiver operand (.error error)
  | collect {hits rows} : SelectsIntersection heap receiver operand (.ok hits) →
      ScansUnion Runtime.inputLimit hits [] rows → PlansIntersection heap receiver operand (rows.map (List.map Entry.key))

inductive Intersections (state : State) (receiver : Address) (operand : Value) : Outcome Value → Prop where
  | fault {error} : PlansIntersection state.heap receiver operand (.error error) → Intersections state receiver operand (.error error state)
  | fresh {members} : PlansIntersection state.heap receiver operand (.ok members) → Intersections state receiver operand
      (.ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ })

end Silmaril.Languages.Starlark.Lists.GoSet
