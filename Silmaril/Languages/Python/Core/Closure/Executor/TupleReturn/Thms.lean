module

public import Silmaril.Languages.Python.Core.Closure.Executor.Thms

/-! # Ordered checked tuple returns -/

public section
namespace Silmaril.Languages.Python.Core.Closure.Executor

variable {layout : Layout} {globals : GlobalLookup} {heap : Heap} {frame : Frame layout}
  {items : List (TupleItem layout)}

theorem tuple_read_error {error : Failure}
    (read : items.mapM (TupleItem.evalIn globals heap frame) = .error error) :
    evalTupleIn globals heap frame items = .error error := by
  simp [evalTupleIn, read]

theorem tuple_ordered {values : List Value} {scalars : List Core.Module.TupleDispatch.Element}
    (reads : items.mapM (TupleItem.evalIn globals heap frame) = .ok values)
    (checked : values.mapM Value.tupleElement? = some scalars) :
    evalTupleIn globals heap frame items = .ok (.tuple scalars) := by
  simp [evalTupleIn, reads, checked]

theorem tuple_unsupportedElement {values : List Value}
    (reads : items.mapM (TupleItem.evalIn globals heap frame) = .ok values)
    (outside : values.mapM Value.tupleElement? = none)
    (functions : Value.functionTuple? values = none) :
    evalTupleIn globals heap frame items = .error .unsupportedTupleElement := by
  simp [evalTupleIn, reads, outside, functions]

theorem tuple_functions {values : List Value} {first : Function} {rest : List Function}
    (reads : items.mapM (TupleItem.evalIn globals heap frame) = .ok values)
    (outside : values.mapM Value.tupleElement? = none)
    (checked : Value.functionTuple? values = some (.functionTuple first rest)) :
    evalTupleIn globals heap frame items = .ok (.functionTuple first rest) := by
  simp [evalTupleIn, reads, outside, checked]

theorem unpack_functionTuple (heap : Heap) (first : Function) (rest : List Function) :
    prepareSequenceUnpack heap (rest.length + 1) (.functionTuple first rest) =
      .ok ((first :: rest).map Value.function) := by
  simp [prepareSequenceUnpack, sequenceValues?, checkUnpackArity, pure, Except.pure, bind, Except.bind]

theorem tuple_return {value : Value} (table : CodeTable) (stack : Stack)
    (evaluated : evalTupleIn globals heap frame items = .ok value) :
    advanceIn table globals (.running heap frame (.ret (.tuple items)) stack) =
      some (none, .delivering heap stack (.ok value)) := by
  simp [advanceIn, advanceWith, Operand.prepareIn, Operand.evalWith, readHeap, Preparation.ordinary, withHeap, evaluated]

end Silmaril.Languages.Python.Core.Closure.Executor
