module

public import Silmaril.Languages.Python.Core.Closure.Defs
public import Silmaril.Languages.Python.Core.Text.Slice.Defs

/-! # Flat-list slices and ordered equality chains -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.ListSlice

open Core.Module.TupleDispatch (Element)

inductive Input where
  | global (name : String)
  | slice (name : String) (bounds : SliceBounds)
  | display (items : List Element)

def Input.isSlice : Input → Bool
  | .slice .. => true
  | _ => false

structure Chain where
  first : Input
  second : Input
  rest : List Input

/-- Keep the original elements, including any already witnessed references.
Only the caller allocates a fresh outer list. -/
def select (items : List Element) (bounds : SliceBounds) : List Element :=
  ((bounds.normalize items.length).indices items.length).map fun index => items[index.val]

/-- Check the current heap object, not the possibly stale display contents.
Nested lists and oversized flat lists are outside this comparison profile. -/
def contents (heap : Heap) (value : Value) : Except Failure (List Element) := do
  let .flatList object := value | throw .unsupportedEqualityOperands
  let some items := heap.flatListContents? object | throw .unsupportedEqualityOperands
  if items.length ≤ 128 then return items else throw .unsupportedEqualityOperands

def prepare (heap : Heap) (receiver : Value) (bounds : SliceBounds) : Except Failure (List Element) := do
  let items ← contents heap receiver
  if bounds.step.getD 1 = 0 then throw (.defined .zeroSliceStep)
  return select items bounds

def equal (heap : Heap) (left right : Value) : Except Failure Bool := do
  let first ← contents heap left
  let second ← contents heap right
  return Core.Module.TupleDispatch.equalContents first second

/-- Evaluate the next operand once. After a true comparison its exact value
becomes the next left operand. False and errors never run the remaining tests. -/
def compareFrom {H : Type} (read : Input → H → EStateM.Result Failure H Value)
    (compare : H → Value → Value → Except Failure Bool) :
    Value → List Input → H → EStateM.Result Failure H Value
  | _, [], heap => .ok (.bool true) heap
  | left, right :: rest, heap =>
    match read right heap with
    | .error failure reached => .error failure reached
    | .ok value reached =>
      match compare reached left value with
      | .error failure => .error failure reached
      | .ok false => .ok (.bool false) reached
      | .ok true => compareFrom read compare value rest reached

end Silmaril.Languages.Python.Core.Closure.ListSlice
