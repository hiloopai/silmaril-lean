module

public import Silmaril.Languages.Python.Core.Closure.ListSlice.Defs

public section
namespace Silmaril.Languages.Python.Core.Closure.ListSlice

open Core.Module.TupleDispatch (Element)

theorem prepare_zero (heap : Heap) (value : Value) (bounds : SliceBounds) (items : List Element)
    (current : contents heap value = .ok items) (zero : bounds.step.getD 1 = 0) :
    prepare heap value bounds = .error (.defined .zeroSliceStep) := by
  simp only [prepare, current, zero, ite_true]
  rfl

theorem prepare_selected (heap : Heap) (value : Value) (bounds : SliceBounds) (items : List Element)
    (current : contents heap value = .ok items) (nonzero : bounds.step.getD 1 ≠ 0) :
    prepare heap value bounds = .ok (select items bounds) := by
  simp [prepare, current, nonzero]

variable {H : Type} (read : Input → H → EStateM.Result Failure H Value)
  (compare : H → Value → Value → Except Failure Bool)

/-- False stops with all allocation effects of the reached right operand. -/
theorem compareFrom_false (left right : Value) (next : Input) (rest : List Input) (heap reached : H)
    (evaluated : read next heap = .ok right reached) (unequal : compare reached left right = .ok false) :
    compareFrom read compare left (next :: rest) heap = .ok (.bool false) reached := by
  simp [compareFrom, evaluated, unequal]

/-- The next pair uses the previous right value, not a second evaluation. -/
theorem compareFrom_carry (left right : Value) (next : Input) (rest : List Input) (heap reached : H)
    (evaluated : read next heap = .ok right reached) (matched : compare reached left right = .ok true) :
    compareFrom read compare left (next :: rest) heap = compareFrom read compare right rest reached := by
  simp [compareFrom, evaluated, matched]

theorem compareFrom_readError (left : Value) (next : Input) (rest : List Input) (heap reached : H)
    (failure : Failure) (evaluated : read next heap = .error failure reached) :
    compareFrom read compare left (next :: rest) heap = .error failure reached := by
  simp [compareFrom, evaluated]

end Silmaril.Languages.Python.Core.Closure.ListSlice
