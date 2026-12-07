module

public import Silmaril.Languages.Python.Core.Closure.Executor.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Executor.Correspondence

public section

namespace Silmaril.Languages.Python.Core.Closure.Executor

theorem readFreevars_iff {table : CodeTable} {fn : Function} {names : List String} :
    readFreevars table (.function fn) = .ok names ↔
      ∃ definition, Dispatch.Resolves table fn.code definition ∧ definition.freevars = some names :=
  Proofs.Languages.Python.Core.Closure.Executor.readFreevars_iff

theorem readCellvars_iff {table : CodeTable} {fn : Function} {names : List String} :
    readCellvars table (.function fn) = .ok names ↔
      ∃ definition, Dispatch.Resolves table fn.code definition ∧ definition.cellvars = some names :=
  Proofs.Languages.Python.Core.Closure.Executor.readCellvars_iff

theorem readCodeNames_iff {table : CodeTable} {fn : Function} {names : List String} :
    readCodeNames table (.function fn) = .ok names ↔
      ∃ definition, Dispatch.Resolves table fn.code definition ∧
        definition.codeNames = some ⟨.cpython3135ExecOptimize0, names⟩ :=
  Proofs.Languages.Python.Core.Closure.Executor.readCodeNames_iff

theorem eval_prepared_call {layout : Layout} {globals : GlobalLookup} {heap : Heap} {frame : Frame layout}
    (callee : NameRead layout) (arguments : List (PreparedArgument layout)) :
    evalPreparedCall Preparation.ordinary globals frame callee arguments heap =
      match evalCallIn globals heap frame callee.operand (arguments.map PreparedArgument.operand) with
      | .ok (saved, values) reached => invokePrepared Preparation.ordinary reached saved values globals
      | .error failure reached => .error failure reached :=
  Proofs.Languages.Python.Core.Closure.Executor.eval_prepared_call callee arguments

/-- A defined argument error follows successful callee resolution. The
call step delivers the error with the reached heap and no invocation label. -/
theorem defined_call_argument_error {table : CodeTable} {globals : GlobalLookup} {builder : Class.Builder}
    {layout : Layout} {frame : Frame layout} {before afterCallee reached : Heap}
    {callee : Operand layout} {value : Value} {arguments : List (Operand layout)}
    {error : RuntimeError} (continuation : Continuation layout) (stack : Stack)
    (resolved : EvaluatesIn globals frame before callee (.ok value afterCallee))
    (failed : ArgumentsIn globals frame afterCallee arguments (.error (.defined error) reached)) :
    StepWith table globals builder (.running before frame (.invoke callee arguments continuation) stack)
      none (.delivering reached stack (.error error)) :=
  .callError (.argumentError resolved failed)

theorem classValueIs_leftError {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    {layout : Layout} (frame : Frame layout) (left right : NameRead layout) (heap : H)
    (failure : Failure) (read : left.evalIn globals (ops.project heap) frame = .error failure) :
    (Operand.classValueIs left right).evalWith ops globals frame heap = .error failure heap := by
  simp [Operand.evalWith, readHeap, withHeap, read, Bind.bind, Except.bind]

theorem classValueIs_rightError {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    {layout : Layout} (frame : Frame layout) (left right : NameRead layout) (heap : H)
    (value : Value) (failure : Failure) (lhs : left.evalIn globals (ops.project heap) frame = .ok value)
    (rhs : right.evalIn globals (ops.project heap) frame = .error failure) :
    (Operand.classValueIs left right).evalWith ops globals frame heap = .error failure heap := by
  simp [Operand.evalWith, readHeap, withHeap, lhs, rhs, Bind.bind, Except.bind]

theorem evalTupleLen_calleeError {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    {layout : Layout} (frame : Frame layout) (callee actual : NameRead layout) (heap : H)
    (failure : Failure) (read : callee.evalIn globals (ops.project heap) frame = .error failure) :
    evalTupleLen ops globals frame callee actual heap = .error failure heap := by
  simp [evalTupleLen, evalPreparedWith, prepareCall, readHeap, withHeap, read]

theorem evalTupleLen_actualError {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    {layout : Layout} (frame : Frame layout) (callee actual : NameRead layout) (heap : H)
    (saved : Value) (failure : Failure) (read : callee.evalIn globals (ops.project heap) frame = .ok saved)
    (input : actual.evalIn globals (ops.project heap) frame = .error failure) :
    evalTupleLen ops globals frame callee actual heap = .error failure heap := by
  simp [evalTupleLen, evalPreparedWith, prepareCall, prepareArguments, PreparedArgument.evalWith,
    readHeap, withHeap, read, input]

theorem evalTupleLen_values {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    {layout : Layout} (frame : Frame layout) (callee actual : NameRead layout) (heap : H)
    (saved value : Value) (read : callee.evalIn globals (ops.project heap) frame = .ok saved)
    (input : actual.evalIn globals (ops.project heap) frame = .ok value) :
    evalTupleLen ops globals frame callee actual heap = withHeap heap (invokeTupleLen (ops.project heap) saved [value]) := by
  simp [evalTupleLen, evalPreparedWith, prepareCall, prepareArguments, PreparedArgument.evalWith,
    readHeap, withHeap, read, input]

/-- Lookup faults are delivered before the integer profile is checked. -/
theorem evalGreaterInt_readError {layout : Layout} (globals : GlobalLookup) (heap : Heap)
    (frame : Frame layout) (item : TupleItem layout) (threshold : Int) (failure : Failure)
    (read : TupleItem.evalIn globals heap frame item = .error failure) :
    evalGreaterInt globals heap frame item threshold = .error failure := by
  simp only [evalGreaterInt, read]; rfl

/-- An unbound old target wins before the right operand can be read. -/
theorem evalNameAugment_leftError {layout : Layout} (globals : GlobalLookup) (heap : Heap)
    (frame : Frame layout) (op : IntegerAugment) (left right : TupleItem layout) (failure : Failure)
    (read : TupleItem.evalIn globals heap frame left = .error failure) :
    evalNameAugmentIn globals heap frame op left right = .error failure := by
  simp only [evalNameAugmentIn, read]; rfl

/-- A reached right-hand lookup failure precedes the integer tag check. -/
theorem evalNameAugment_rightError {layout : Layout} (globals : GlobalLookup) (heap : Heap)
    (frame : Frame layout) (op : IntegerAugment) (left right : TupleItem layout)
    (saved : Value) (failure : Failure) (read : TupleItem.evalIn globals heap frame left = .ok saved)
    (input : TupleItem.evalIn globals heap frame right = .error failure) :
    evalNameAugmentIn globals heap frame op left right = .error failure := by
  simp only [evalNameAugmentIn, read, input]; rfl

theorem tupleIndex_receiverError {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    {layout : Layout} (frame : Frame layout) (receiver index : Operand layout)
    (before reached : H) (error : Failure) (left : receiver.evalWith ops globals frame before = .error error reached) :
    (Operand.tupleIndex receiver index).evalWith ops globals frame before = .error error reached := by
  simp [Operand.evalWith, bind, EStateM.bind, left]

theorem tupleIndex_indexError {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    {layout : Layout} (frame : Frame layout) (receiver index : Operand layout) (before afterReceiver reached : H)
    (target : Value) (error : Failure) (left : receiver.evalWith ops globals frame before = .ok target afterReceiver)
    (right : index.evalWith ops globals frame afterReceiver = .error error reached) :
    (Operand.tupleIndex receiver index).evalWith ops globals frame before = .error error reached := by
  simp [Operand.evalWith, bind, EStateM.bind, left, right]

theorem tupleIndex_values {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    {layout : Layout} (frame : Frame layout) (receiver index : Operand layout) (before afterReceiver reached : H)
    (target key : Value) (left : receiver.evalWith ops globals frame before = .ok target afterReceiver)
    (right : index.evalWith ops globals frame afterReceiver = .ok key reached) :
    (Operand.tupleIndex receiver index).evalWith ops globals frame before =
      withHeap reached (readTupleIndex (ops.project reached) target key) := by
  simp [Operand.evalWith, bind, EStateM.bind, left, right, readHeap]

theorem invokeStockBytes_omitted (heap : Heap) (text : Core.Text) :
    invokeImmediate Preparation.ordinary heap [.text text] (.stockBuiltin .bytes) =
      .error (.defined (Class.typeError "string argument without an encoding")) heap := rfl

theorem invokeStockBytes_utf8 {heap : Heap} {text : Core.Text} {contents : List UInt8}
    (encoded : text.utf8Bytes? = some contents) :
    invokeImmediate Preparation.ordinary heap [.text text, .text (Core.Text.ofString "utf-8")]
      (.stockBuiltin .bytes) = .ok (.bytes contents) heap := by
  simp [invokeImmediate, invokeStockBytes, stockBytesString, encodeStockBytes, encoded,
    withHeap, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A source check error leaves the exact captured reference readable
from the same target dictionary, without advancing the allocation frontier. -/
theorem invokeStockExecWith_sourceError_keepsBuiltins {heap : Heap}
    {object caller : Core.Module.Dictionary.Object} {entries callerEntries : List Core.Module.Dictionary.NamespaceEntry}
    {source : Value} {failure : Failure}
    (targetLive : heap.namespaceDictionaryEntries? object = some entries)
    (missing : Core.Module.Dictionary.namespaceLookup entries execBuiltinsKey = none)
    (callerLive : heap.namespaceDictionaryEntries? caller = some callerEntries)
    (sourceError : checkExecSource (some source) = .error failure) :
    ∃ reached, invokeStockExecWith .ordinary heap (some caller) some [source, .dictionary object] =
        .error failure reached ∧
      reached.next = heap.next ∧
      readBoundDictionary some reached object .getItem [Value.ofTupleElement execBuiltinsKey] =
        .ok (.dictionary caller) :=
  Proofs.Languages.Python.Core.Closure.Executor.invokeStockExecWith_sourceError_keepsBuiltins
    targetLive missing callerLive sourceError

theorem clearBoundDictionary_wrongArity {H : Type} (ops : Preparation H) (heap : H)
    (object : Core.Module.Dictionary.Object) {entries : List Core.Module.Dictionary.Entry} {arity : Nat}
    (live : (ops.project heap).dictionaryEntries? object = some entries) (wrong : arity ≠ 0) :
    clearBoundDictionary ops heap object arity =
      .error (.defined (Class.typeError s!"dict.clear() takes no arguments ({arity} given)")) heap := by
  simp [clearBoundDictionary, prepareBoundDictionaryClear, live, wrong]

theorem invokeStockDict_live (heap : Heap) (object : Core.Module.Dictionary.Object)
    (entries : List Core.Module.Dictionary.Entry) (live : heap.dictionaryEntries? object = some entries) :
    let copy : Core.Module.Dictionary.Object := ⟨heap.next⟩
    let reached := (heap.allocate (.dictionaryData entries)).2
    invokeStockDict Preparation.ordinary heap some [.dictionary object] = .ok (.dictionary copy) reached ∧
      copy ≠ object ∧ reached.dictionaryEntries? copy = some entries ∧
      ∀ cell : CellId, cell.address < heap.next → reached.lookup cell = heap.lookup cell :=
  Proofs.Languages.Python.Core.Closure.Executor.invokeStockDict_live heap object entries live

theorem compareDictionaryValues_live {heap : Heap} {left right : Core.Module.Dictionary.Object}
    {lhs rhs : List Core.Module.Dictionary.Entry}
    (first : heap.dictionaryEntries? left = some lhs) (second : heap.dictionaryEntries? right = some rhs) :
    compareDictionaryValues heap (.dictionary left) (.dictionary right) =
      .ok (.bool (Core.Module.Dictionary.equalContents lhs rhs)) := by
  cases equal : Core.Module.Dictionary.equalContents lhs rhs <;>
    simp [compareDictionaryValues, Heap.compareDictionaries, first, second, equal]

theorem compareStockFlatEquality_dictionary {heap : Heap} {left right : Core.Module.Dictionary.Object}
    {lhs rhs : List Core.Module.Dictionary.Entry}
    (first : heap.dictionaryEntries? left = some lhs) (second : heap.dictionaryEntries? right = some rhs) :
    compareStockFlatEquality heap (.dictionary left) (.dictionary right) =
      .ok (Core.Module.Dictionary.equalContents lhs rhs) := by
  simp [compareStockFlatEquality, first, second]
  rfl

theorem resumeIntReturn_readsRight {layout : Layout} (operator : IntegerAugment)
    (slot : Fin layout.captures) (left : Value) :
    resumeIntReturn operator (.left (.inr slot)) left = .ok (.inl
      (.callTo (.intReturn operator (.right left)) (.read (.capture slot)) [] (.ret (.literal .none)))) := rfl

theorem receive_intReturn_error (globals : GlobalLookup) (heap : Heap) (caller : Call.Saved Continuation)
    (stack : Stack) (error : RuntimeError) (operator : IntegerAugment) (stage : IntReturnStage caller.layout)
    (body : Body caller.layout) (scheduled : caller.continuation = some (.intReturn operator stage, body)) :
    receive globals heap caller stack (.error error) = (none, .delivering heap stack (.error error)) := by
  simp [receive, scheduled]

theorem stepWith_iff {table : CodeTable} {globals : GlobalLookup} {builder : Class.Builder}
    {source target : State} {label : Option Event} :
    StepWith table globals builder source label target ↔ advanceWith table globals builder source = some (label, target) :=
  ⟨Proofs.Languages.Python.Core.Closure.Executor.advance_of_step,
    Proofs.Languages.Python.Core.Closure.Executor.step_of_advance⟩

theorem stepIn_iff {table : CodeTable} {globals : GlobalLookup} {source target : State} {label : Option Event} :
    StepIn table globals source label target ↔ advanceIn table globals source = some (label, target) :=
  ⟨Proofs.Languages.Python.Core.Closure.Executor.advance_of_step,
    Proofs.Languages.Python.Core.Closure.Executor.step_of_advance⟩

theorem step_iff {table : CodeTable} {source target : State} {label : Option Event} :
    Step table source label target ↔ advance table source = some (label, target) :=
  stepIn_iff

theorem step_deterministic {table : CodeTable} {source left right : State} {a b : Option Event}
    (first : Step table source a left) (second : Step table source b right) : (a, left) = (b, right) :=
  Option.some.inj ((step_iff.mp first).symm.trans (step_iff.mp second))

theorem runWith_path (table : CodeTable) (globals : GlobalLookup) (builder : Class.Builder)
    (fuel : Nat) (source : State) :
    (labelledWith table globals builder).Path source
      (runPrefixWith table globals builder fuel source).1 (runPrefixWith table globals builder fuel source).2 :=
  Proofs.Languages.Python.Core.Closure.Executor.run_path table globals builder fuel source

theorem runIn_path (table : CodeTable) (globals : GlobalLookup) (fuel : Nat) (source : State) :
    (labelledIn table globals).Path source
      (runPrefixIn table globals fuel source).1 (runPrefixIn table globals fuel source).2 :=
  runWith_path table globals .missing fuel source

theorem run_path (table : CodeTable) (fuel : Nat) (source : State) :
    (labelled table).Path source (runPrefix table fuel source).1 (runPrefix table fuel source).2 :=
  runIn_path table emptyGlobals fuel source

/-- Return and defined-error delivery recover the exact suspended frame,
continuation and older stack with the residual heap. -/
theorem delivers_saved (table : CodeTable) (residual : Heap) (caller : Call.Saved Continuation)
    (older : Stack) (result : Result) :
    advance table (.delivering residual (caller :: older) result) =
      some (some (.resume result), .receiving residual caller older result) := rfl

theorem allocateTrackedTuple_fresh (heap : Heap) (items : List Core.Module.TupleDispatch.Element) :
    allocateTrackedTuple .ordinary heap false items =
      .ok (heap.materializeFreshTuple items).1 (heap.materializeFreshTuple items).2 := by
  cases items <;> rfl

/-- Only successful ordered reads and scalar projection reach allocation. -/
theorem evalTrackedTuple_fresh {layout : Layout} (heap : Heap) (globals : GlobalLookup)
    (frame : Frame layout) (items : List (TupleItem layout)) {contents : List Core.Module.TupleDispatch.Element}
    (evaluated : evalTupleContentsIn globals heap frame items = .ok contents) :
    evalTrackedTupleWith .ordinary heap globals frame items false =
      .ok (heap.materializeFreshTuple contents).1 (heap.materializeFreshTuple contents).2 := by
  have projected : Preparation.ordinary.project heap = heap := rfl
  have tracked : evalTrackedTupleContentsIn globals heap frame items false = .ok contents := by
    unfold evalTupleContentsIn assembleFlatTuple at evaluated
    unfold evalTrackedTupleContentsIn
    cases inputs : items.mapM (TupleItem.evalIn globals heap frame) with
    | error => simp [inputs, Except.bind] at evaluated
    | ok values =>
      cases checked : values.mapM Value.tupleElement? with
      | none => simp [inputs, checked, Except.bind] at evaluated
      | some => simpa [inputs, checked, Except.bind] using evaluated
  rw [evalTrackedTupleWith, projected, tracked]
  exact allocateTrackedTuple_fresh heap contents

end Silmaril.Languages.Python.Core.Closure.Executor
