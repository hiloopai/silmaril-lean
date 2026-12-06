module

public import Silmaril.Languages.Python.Core.Closure.TupleEquality.Defs
import Silmaril.Languages.Python.Core.Closure.Thms
public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs
public import Silmaril.Languages.Python.Core.Module.SeededCall.Defs
import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Core.Closure.TupleEquality

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.TupleEquality
open Silmaril.Languages.Python.Core.Module.TupleDispatch (Element equalContents)

private theorem mapM_readback (items : List Element) (values : List Int) :
    items.mapM Element.exactInt? = some values ↔ items = values.map Element.int := by
  induction items generalizing values with
  | nil => cases values <;> simp
  | cons item rest ih =>
    cases item with
    | text text => cases values <;> simp [List.mapM_cons, Element.exactInt?, Element.int]
    | intTuple address child => cases values <;> simp [List.mapM_cons, Element.exactInt?, Element.int]
    | scalar value =>
      cases value <;> cases values <;>
        simp [List.mapM_cons, Element.exactInt?, Element.int, Option.bind]
      · cases rest.mapM Element.exactInt? <;> simp
      · rename_i a b bs
        rw [← ih bs]
        cases rest.mapM Element.exactInt? <;> simp [eq_comm]

theorem integers_iff (items : List Element) (values : List Int) :
    integers? items = some values ↔ items = values.map Element.int ∧ 0 < values.length ∧ values.length ≤ 3 := by
  unfold integers?
  by_cases bound : 0 < items.length ∧ items.length ≤ 3
  · simp only [ite_eq_left bound, mapM_readback]
    exact ⟨fun eq => ⟨eq, by simpa [eq] using bound⟩, And.left⟩
  · simp only [ite_eq_right bound, reduceCtorEq, false_iff]
    rintro ⟨rfl, witness⟩
    exact bound (by simpa using witness)

theorem returnElement_child (heap : Heap) (object : Core.Module.TupleDispatch.Object)
    (values : List Int) (child : returnElement? heap (.tupleObject object) = some (.intTuple object.address values)) :
    object.contents = values.map Element.int ∧ liveChild? heap object.address values = true := by
  cases read : childIntegers? object.contents with
  | none => simp [returnElement?, read, Option.bind] at child
  | some ints =>
    by_cases live : liveChild? heap object.address ints = true
    · have same : ints = values := by simpa [returnElement?, read, Option.bind, live] using child
      subst values
      refine ⟨?_, live⟩
      unfold childIntegers? at read
      split at read
      · exact (mapM_readback _ _).mp read
      · contradiction
    · simp [returnElement?, read, Option.bind, live] at child

theorem prepare_iff (heap : Heap) (object : Core.Module.TupleDispatch.Object) (literal : List Element)
    (left right : List Int) :
    prepare heap (.tupleObject object) (.tuple literal) = .ok (left, right) ↔
      heap.tupleWitness? object = some .allocated ∧ integers? object.contents = some left ∧
        integers? literal = some right := by
  unfold prepare
  by_cases live : heap.tupleWitness? object = some .allocated
  · simp only [ite_eq_left live]
    cases integers? object.contents <;> cases integers? literal <;> simp [live, pure, Except.pure, throw]
  · simp [live, throw]

theorem equalContents_ints (left right : List Int) :
    equalContents (left.map Element.int) (right.map Element.int) = decide (left = right) := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons head rest ih =>
    cases right with
    | nil => rfl
    | cons other tail =>
      change (decide (head = other) && equalContents (rest.map Element.int) (tail.map Element.int)) = _
      rw [ih]
      simp

theorem fresh_witness (heap : Heap) (head : Element) (tail : List Element) :
    (heap.materializeFreshTuple (head :: tail)).2.tupleWitness? ⟨some heap.next, head :: tail⟩ =
      some .allocated := by
  have read := Heap.lookup_allocate_new heap (.tuple (head :: tail))
  change (heap.allocate (.tuple (head :: tail))).2.lookup ⟨heap.next⟩ = _ at read
  simp [Heap.materializeFreshTuple, Heap.tupleWitness?, read]

theorem compare_fresh (heap : Heap) (first : Int) (tail expected : List Int)
    (actualBound : (first :: tail).length ≤ 3) (expectedNonempty : 0 < expected.length)
    (expectedBound : expected.length ≤ 3) :
    let reached := heap.materializeFreshTuple ((first :: tail).map Element.int)
    compare reached.2 reached.1 (.tuple (expected.map Element.int)) =
      .ok (if first :: tail = expected then .equal else .unequal (first :: tail) expected) := by
  have readback := fresh_witness heap (Element.int first) (tail.map Element.int)
  rw [Heap.materializeFreshTuple_nonempty] at readback
  have projected := (prepare_iff (heap.allocate (.tuple ((first :: tail).map Element.int))).2
    ⟨some heap.next, (first :: tail).map Element.int⟩ (expected.map Element.int) (first :: tail) expected).mpr
      ⟨readback, (integers_iff _ _).mpr ⟨rfl, by simp, actualBound⟩,
        (integers_iff _ _).mpr ⟨rfl, expectedNonempty, expectedBound⟩⟩
  exact congrArg (fun result => result.map fun (left, right) =>
    if left = right then Comparison.equal else .unequal left right) projected

theorem seeded_compare (heap : Heap) (object : Core.Module.TupleDispatch.Object) (literal : List Element)
    (left right : List Int) (prepared : prepare heap (.tupleObject object) (.tuple literal) = .ok (left, right)) :
    Core.Module.SeededCall.invoke (.helper .assertEqual) [.tupleObject object, .returnedTuple literal] =
      if left = right then .ok .none else .error (.raised (.assertionError (.tuplePair object.contents literal))) := by
  obtain ⟨_, l, r⟩ := (prepare_iff heap object literal left right).mp prepared
  have eq : equalContents object.contents literal = decide (left = right) := by
    rw [((integers_iff _ _).mp l).1, ((integers_iff _ _).mp r).1, equalContents_ints]
  simp [Core.Module.SeededCall.invoke, Core.Module.SeededCall.Request.decode, eq]

private theorem literal_value {layout : Layout} (globals : Core.Closure.Executor.GlobalLookup)
    (frame : Frame layout) (heap : Heap) (values : List Int) :
    Core.Closure.Executor.evalArgumentTupleIn globals heap frame
        (values.map fun value => .literal (Element.int value)) = .ok (.tuple (values.map Element.int)) := by
  have reads (xs : List Int) : (xs.map fun value => (TupleItem.literal (Element.int value) : TupleItem layout)).mapM
       (Core.Closure.Executor.TupleItem.evalIn globals heap frame) = .ok (xs.map Value.int) := by
    induction xs with
    | nil => rfl
    | cons value tail ih =>
      simp only [List.map_cons, List.mapM_cons, ih]
      rfl
  have contents (xs : List Int) : (xs.map Value.int).mapM Value.tupleElement? = some (xs.map Element.int) := by
    induction xs with
    | nil => rfl
    | cons value tail ih =>
      simp [List.mapM_cons, Value.tupleElement?, ih]
      rfl
  unfold Core.Closure.Executor.evalArgumentTupleIn
  rw [reads]
  change Value.preparedTuple (values.map Value.int) = _
  simp [Value.preparedTuple, contents]

theorem literal_operand {layout : Layout} (globals : Core.Closure.Executor.GlobalLookup)
    (frame : Frame layout) (heap : Core.Closure.Finite.HeapTable) (values : List Int) :
    let operand : Core.Closure.Executor.Operand layout := .argumentTuple (values.map fun value => .literal (Element.int value))
    operand.evalWith Core.Closure.Finite.Executor.preparation globals frame heap = .ok (.tuple (values.map Element.int)) heap ∧
      operand.prepareIn globals heap.project frame = .ok (.tuple (values.map Element.int)) heap.project := by
  constructor <;> simp [Core.Closure.Executor.Operand.prepareIn, Core.Closure.Executor.Operand.evalWith,
    Core.Closure.Executor.readHeap, Core.Closure.Finite.Executor.preparation, Core.Closure.Executor.Preparation.ordinary,
    Core.Closure.Executor.withHeap, literal_value]

theorem compare_finite_prefix (rows : Core.Closure.Finite.Executor.CodeRows) (globals : Core.Closure.Executor.GlobalLookup)
    (builder : Core.Closure.Class.Builder) (fuel : Nat) (source : Core.Closure.Finite.Executor.State) (expected : Value) :
    let observe (state : Core.Closure.Executor.State) := match state with
      | .finished reached (.ok actual) => some (compare reached actual expected)
      | _ => none
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows globals builder fuel source
    let ordinary := Core.Closure.Executor.runPrefixWith rows.project globals builder fuel source.project
    (finite.1, observe finite.2.project) = (ordinary.1, observe ordinary.2) := by
  exact congrArg (fun (events, state) => (events, match state with
    | .finished reached (.ok actual) => some (compare reached actual expected)
    | _ => none)) (Core.Closure.Finite.Executor.runPrefixWith_project rows globals builder fuel source)

end Silmaril.Proofs.Languages.Python.Core.Closure.TupleEquality
