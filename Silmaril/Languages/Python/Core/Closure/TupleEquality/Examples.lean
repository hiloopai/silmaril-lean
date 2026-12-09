module

import Silmaril.Languages.Python.Core.Closure.TupleEquality.Thms
meta import Silmaril.Languages.Python.Core.Closure.TupleEquality.Defs
meta import Silmaril.Languages.Python.Core.Module.TupleDispatch.Defs

namespace Silmaril.Languages.Python.Core.Closure.TupleEquality

open Core.Module.TupleDispatch (Element)

private def items (values : List Int) : List Element := values.map Element.int
private def literal (values : List Int) : Value := .tuple (items values)
private def start : Heap := (Heap.empty.allocate (.int 37)).2

private def checkFresh (actual expected : List Int) : Except Failure Comparison :=
  let (value, reached) := start.materializeFreshTuple (items actual)
  compare reached value (literal expected)

#guard checkFresh [11, 2, 3] [11, 2, 3] = .ok .equal
#guard checkFresh [11, 22, 3] [11, 22, 3] = .ok .equal
#guard checkFresh [11, 22, 33] [11, 22, 33] = .ok .equal
#guard checkFresh [11, 2, 3] [11, 4, 3] = .ok (.unequal [11, 2, 3] [11, 4, 3])
#guard checkFresh [11, 2, 3] [11, 2] = .ok (.unequal [11, 2, 3] [11, 2])
#guard checkFresh [11, 2] [11, 2, 3] = .ok (.unequal [11, 2] [11, 2, 3])
#guard checkFresh [11, 2, 3] [2, 11, 3] = .ok (.unequal [11, 2, 3] [2, 11, 3])
#guard checkFresh [-18446744073709551617] [-18446744073709551617] = .ok .equal
#guard checkFresh [] [1] = .error .unsupportedEqualityOperands
#guard checkFresh [1] [] = .error .unsupportedEqualityOperands
#guard checkFresh [1, 2, 3, 4] [1] = .error .unsupportedEqualityOperands
#guard checkFresh [1] [1, 2, 3, 4] = .error .unsupportedEqualityOperands

private def first := start.materializeFreshTuple (items [11, 2, 3])
private def second := first.2.materializeFreshTuple (items [11, 2, 3])
#guard (match first.1, second.1 with
  | .tupleObject left, .tupleObject right => left.address == some 1 && right.address == some 2
  | _, _ => false)
#guard second.2.next = 3
#guard (match second.2.lookup ⟨0⟩ with
  | some (some (.int 37)) => true
  | _ => false)
#guard compare second.2 first.1 (literal [11, 2, 3]) = .ok .equal
#guard compare second.2 second.1 (literal [11, 2, 3]) = .ok .equal
#guard compare second.2 first.1 second.1 = .error .unsupportedEqualityOperands

-- No witness, wrong slot, forged payload, and constant-origin witness.
#guard compare start first.1 (literal [11, 2, 3]) = .error .unsupportedEqualityOperands
#guard compare first.2 (.tupleObject ⟨some 0, items [11, 2, 3]⟩) (literal [11, 2, 3]) =
  .error .unsupportedEqualityOperands
#guard compare first.2 (.tupleObject ⟨some 1, items [11, 3, 2]⟩) (literal [11, 2, 3]) =
  .error .unsupportedEqualityOperands
#guard compare first.2 (.tupleObject ⟨none, items [11, 2, 3]⟩) (literal [11, 2, 3]) =
  .error .unsupportedEqualityOperands
#guard compare first.2 (.tupleObject ⟨some 1, []⟩) (literal [11, 2, 3]) =
  .error .unsupportedEqualityOperands
#guard (let (origin, reached) := start.saveTupleOrigin (.int 11) (items [2, 3])
        compare reached (.tupleObject origin) (literal [11, 2, 3])) = .error .unsupportedEqualityOperands
#guard compare first.2 (literal [11, 2, 3]) (literal [11, 2, 3]) = .error .unsupportedEqualityOperands

-- A Python equality may legitimately equate bool with int; this rule must not.
#guard (let (value, reached) := start.materializeFreshTuple [.int 0, .bool true]
        compare reached value (literal [0, 1])) = .error .unsupportedEqualityOperands
#guard compare first.2 first.1 (.tuple [.int 99, .bool true]) = .error .unsupportedEqualityOperands
#guard compare first.2 first.1 (.tuple [.text (Core.Text.ofString "11")]) = .error .unsupportedEqualityOperands
#guard compare first.2 first.1 (.tuple [.none]) = .error .unsupportedEqualityOperands
#guard compare first.2 first.1 (.int 11) = .error .unsupportedEqualityOperands

end Silmaril.Languages.Python.Core.Closure.TupleEquality
