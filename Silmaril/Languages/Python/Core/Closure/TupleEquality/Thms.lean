module

public import Silmaril.Languages.Python.Core.Closure.TupleEquality.Defs
public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs
public import Silmaril.Languages.Python.Core.Module.SeededCall.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.TupleEquality

public section

namespace Silmaril.Languages.Python.Core.Closure.TupleEquality

open Core.Module.TupleDispatch (Element equalContents)

/-- The guard is complete for bounded nonempty lists of exact integers. -/
theorem integers_iff (items : List Element) (values : List Int) :
    integers? items = some values ↔ items = values.map Element.int ∧ 0 < values.length ∧ values.length ≤ 3 :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.integers_iff items values

/-- Boxing a child keeps the original contents and the live witness requirement. -/
theorem returnElement_child (heap : Heap) (object : Core.Module.TupleDispatch.Object)
    (values : List Int) (child : returnElement? heap (.tupleObject object) = some (.intTuple object.address values)) :
    object.contents = values.map Element.int ∧ liveChild? heap object.address values = true :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.returnElement_child heap object values child

/-- Readback requires the actual allocation, not merely a matching payload. -/
theorem prepare_iff (heap : Heap) (object : Core.Module.TupleDispatch.Object) (literal : List Element)
    (left right : List Int) :
    prepare heap (.tupleObject object) (.tuple literal) = .ok (left, right) ↔
      heap.tupleWitness? object = some .allocated ∧ integers? object.contents = some left ∧
        integers? literal = some right :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.prepare_iff heap object literal left right

theorem prepare_unwitnessed (heap : Heap) (object : Core.Module.TupleDispatch.Object) (literal : List Element)
    (invalid : heap.tupleWitness? object ≠ some .allocated) :
    prepare heap (.tupleObject object) (.tuple literal) = .error .unsupportedEqualityOperands := by
  simp only [prepare, ite_eq_right invalid]
  rfl

/-- On exact integers the existing ordered comparison is precisely list
 equality, including length and position. No user comparison can run. -/
theorem equalContents_ints (left right : List Int) :
    equalContents (left.map Element.int) (right.map Element.int) = decide (left = right) :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.equalContents_ints left right

theorem fresh_witness (heap : Heap) (head : Element) (tail : List Element) :
    (heap.materializeFreshTuple (head :: tail)).2.tupleWitness? ⟨some heap.next, head :: tail⟩ =
      some .allocated :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.fresh_witness heap head tail

theorem compare_fresh (heap : Heap) (first : Int) (tail expected : List Int)
    (actualBound : (first :: tail).length ≤ 3) (expectedNonempty : 0 < expected.length)
    (expectedBound : expected.length ≤ 3) :
    let reached := heap.materializeFreshTuple ((first :: tail).map Element.int)
    compare reached.2 reached.1 (.tuple (expected.map Element.int)) =
      .ok (if first :: tail = expected then .equal else .unequal (first :: tail) expected) :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.compare_fresh
    heap first tail expected actualBound expectedNonempty expectedBound

/-- After witness validation, the existing Seeded helper gives the exact
ordered two-tuple assertion payload. This does not authorize the call. -/
theorem seeded_compare (heap : Heap) (object : Core.Module.TupleDispatch.Object) (literal : List Element)
    (left right : List Int) (prepared : prepare heap (.tupleObject object) (.tuple literal) = .ok (left, right)) :
    Core.Module.SeededCall.invoke (.helper .assertEqual) [.tupleObject object, .returnedTuple literal] =
      if left = right then .ok .none else .error (.raised (.assertionError (.tuplePair object.contents literal))) :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.seeded_compare heap object literal left right prepared

/-- The existing literal expectation does not reserve a heap slot in
 either executor presentation. -/
theorem literal_operand {layout : Layout} (globals : Core.Closure.Executor.GlobalLookup)
    (frame : Frame layout) (heap : Core.Closure.Finite.HeapTable) (values : List Int) :
    let operand : Core.Closure.Executor.Operand layout := .argumentTuple (values.map fun value => .literal (Element.int value))
    operand.evalWith Core.Closure.Finite.Executor.preparation globals frame heap = .ok (.tuple (values.map Element.int)) heap ∧
      operand.prepareIn globals heap.project frame = .ok (.tuple (values.map Element.int)) heap.project :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.literal_operand globals frame heap values

/-- The read-only rule sees exactly the projected successful return and
 reached heap. It does not turn an exception, fault, or cutoff into a
 comparison. This is not a theorem about the enclosing helper schedule. -/
theorem compare_finite_prefix (rows : Core.Closure.Finite.Executor.CodeRows) (globals : Core.Closure.Executor.GlobalLookup)
    (builder : Core.Closure.Class.Builder) (fuel : Nat) (source : Core.Closure.Finite.Executor.State) (expected : Value) :
    let observe (state : Core.Closure.Executor.State) := match state with
      | .finished reached (.ok actual) => some (compare reached actual expected)
      | _ => none
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows globals builder fuel source
    let ordinary := Core.Closure.Executor.runPrefixWith rows.project globals builder fuel source.project
    (finite.1, observe finite.2.project) = (ordinary.1, observe ordinary.2) :=
  Proofs.Languages.Python.Core.Closure.TupleEquality.compare_finite_prefix rows globals builder fuel source expected

end Silmaril.Languages.Python.Core.Closure.TupleEquality
