module

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! A read-only equality profile for a fresh flat integer tuple and a closed
literal tuple. This is not installed in the generic helper dispatcher. -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.TupleEquality

open Core.Module.TupleDispatch (Element)

/-- Separate exact integers from Python's wider numeric equality (notably
`bool` versus `int`). Reject the entire operand outside the bounded profile. -/
def Element.exactInt? : Element → Option Int
  | .int n => some n
  | _ => none

def integers? (items : List Element) : Option (List Int) :=
  if 0 < items.length ∧ items.length ≤ 3 then items.mapM Element.exactInt?
  else none

/-- The actual must carry an allocated witness in the reached heap. The
expected value is the existing nonallocating literal representation. A
constant-origin witness is not evidence of a fresh return. -/
def prepare (heap : Heap) (actual expected : Value) : Except Failure (List Int × List Int) := do
  let .tupleObject object := actual | throw .unsupportedEqualityOperands
  let .tuple literal := expected | throw .unsupportedEqualityOperands
  if heap.tupleWitness? object = some .allocated then
    let some left := integers? object.contents | throw .unsupportedEqualityOperands
    let some right := integers? literal | throw .unsupportedEqualityOperands
    return (left, right)
  else throw .unsupportedEqualityOperands

inductive Comparison where
  | equal
  | unequal (actual expected : List Int)
  | nestedUnequal (actual expected : List Element)
  deriving DecidableEq, Repr

/-- No allocations, conversions, or callbacks. On inequality retain the
ordered values of both operands, not a reconstruction of the call. -/
def compare (heap : Heap) (actual expected : Value) : Except Failure Comparison := do
  let (left, right) ← prepare heap actual expected
  return if left = right then .equal else .unequal left right

/-- The shallow child domain is shared by the return bridge and comparison.
Nonempty live children must be the original allocated flat integer tuple. -/
def childIntegers? (items : List Element) : Option (List Int) :=
  if items.length ≤ 16 then items.mapM Element.exactInt? else none

def liveChild? (heap : Heap) (address : Option Nat) (values : List Int) : Bool :=
  decide (values.length ≤ 16) && match address with
  | none => values.isEmpty
  | some address => !values.isEmpty &&
      heap.tupleWitness? ⟨some address, values.map Element.int⟩ == some .allocated

def returnElement? (heap : Heap) : Value → Option Element
  | .int n => some (.int n)
  | .tuple [] => some (.intTuple none [])
  | .tupleObject object => do
    let values ← childIntegers? object.contents
    if liveChild? heap object.address values then some (.intTuple object.address values) else none
  | _ => none

def singleChild (items : List Element) : Bool :=
  decide (items.length ≤ 3) && (items.filter fun | .intTuple .. => true | _ => false).length == 1

/-- This builder accepts just one genuine shallow tuple child and exact
integer siblings. It never packs or allocates a child. -/
def returnContents? (heap : Heap) (values : List Value) : Option (List Element) := do
  let items ← values.mapM (returnElement? heap)
  if singleChild items then some items else none

def nestedLiteralProfile (items : List Element) : Bool :=
  singleChild items && items.all (fun
    | .int _ => true
    | .intTuple none values => decide (values.length ≤ 16)
    | _ => false)

def nestedReturnProfile (heap : Heap) (object : Core.Module.TupleDispatch.Object) : Bool :=
  heap.tupleWitness? object == some .allocated && singleChild object.contents &&
    object.contents.all (fun
      | .int _ => true
      | .intTuple address values => liveChild? heap address values &&
          (address.isNone || decide (address.getD 0 < object.address.getD 0))
      | _ => false)

/-- Validate both shapes and the reached heap before comparing in list order.
On mismatch keep the genuine descriptors, not flattened or rebuilt operands. -/
def compareNested (heap : Heap) (actual expected : Value) : Except Failure Comparison := do
  let .tupleObject object := actual | throw .unsupportedEqualityOperands
  let .tuple literal := expected | throw .unsupportedEqualityOperands
  unless nestedReturnProfile heap object && nestedLiteralProfile literal do throw .unsupportedEqualityOperands
  return if Core.Module.TupleDispatch.equalContents object.contents literal then .equal
    else .nestedUnequal object.contents literal

/-- Compare reached exact flat tuples for the checked equality helper. On a
mismatch retain the actual descriptor and the two ordered sets of elements.
The canonical empty tuple carries no address. -/
def assertFlat (heap : Heap) (actual expected : Value) : Except Failure Value := do
  let some left := heap.flatTupleContents? actual | throw .unsupportedEqualityOperands
  let some right := heap.flatTupleContents? expected | throw .unsupportedEqualityOperands
  if Core.Module.TupleDispatch.equalContents left right then return .none
  let descriptor ← match actual with
    | .tuple [] => pure ⟨none, []⟩
    | .tupleObject object => pure object
    | _ => throw .unsupportedEqualityOperands
  throw (.defined (.raisedInstance (.assertionTuplePair descriptor right)))

end Silmaril.Languages.Python.Core.Closure.TupleEquality
