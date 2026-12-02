module

public import Silmaril.Languages.Python.Core.Closure.Dispatch.Defs
public import Silmaril.Languages.Python.Core.Closure.Iterator.Defs
public import Silmaril.Languages.Python.Core.Closure.Try.Defs
public import Silmaril.Languages.Python.Core.Text.Slice.Defs

/-! # Stepping fixed positional Python closure bodies -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Executor

/-- The surrounding module provides a global lookup for each step. A closure
retains its code and cell identities. -/
abbrev GlobalLookup := String → Option Value

def emptyGlobals : GlobalLookup := fun _ => none

inductive NameRead (layout : Layout) where
  | slot (slot : Slot layout)
  | global (name : String)

structure FreevarsTest (layout : Layout) where
  receiver : NameRead layout
  needle : List UInt32
  expected : Bool

/-- A checked input to one prepared positional call. -/
inductive PreparedArgument (layout : Layout) where
  | name (read : NameRead layout)
  | text (value : Core.Text)
  | nullaryCall (callee : NameRead layout)

/-- Check that a literal is absent from the receiver's profiled cell tuple. -/
structure CellvarsTest (layout : Layout) where
  receiver : NameRead layout
  needle : List UInt32

/-- Check membership in the CPython 3.13.5 exec, optimize=0 name tuple. -/
structure CodeNamesTest (layout : Layout) where
  receiver : NameRead layout
  needle : List UInt32

inductive Operand (layout : Layout) where
  | literal (value : Value)
  | read (slot : Slot layout)
  | readGlobal (name : String)
  | intDivMod (op : IntDivModOp) (numerator divisor : Int)
  | dictionaryGet (test : Core.Module.Dictionary.Get)
  | readStockClass (receiver : NameRead layout)
  | instanceDictionary (receiver : NameRead layout)
  | readAttribute (receiver : NameRead layout) (field : String)
  | dictionaryDisplay (entries : List Core.Module.Dictionary.Entry)
  | stockObjectNe (left right : NameRead layout)
  | preparedCall (callee : NameRead layout) (arguments : List (PreparedArgument layout))
  | intTrueDiv (numerator divisor : Int)
  | floatDiv (operands : Core.Binary64.FloatOperands)
  | floatDivMod (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands)
  | mixedAdd (integer : Int) (floating : Silmaril.Numeric.Ieee754.F64.Finite)
  | floatAdd (left right : Silmaril.Numeric.Ieee754.F64.Finite)
  | floatSub (operands : Core.Binary64.FloatOperands)
  | floatMul (operands : Core.Binary64.FloatOperands)
  | eqInt (left : NameRead layout) (right : Int)
  | scalarEquality (left right : NameRead layout)
  | binaryInt (op : IntegerOp) (left right : Operand layout)
  | tuple (items : List (TupleItem layout))
  | textSlice (receiver : Core.Text) (bounds : Core.SliceBounds)
  | closure (code : CodeRef) (select : Fin code.layout.captures → CaptureSlot layout)

abbrev Operand.addInt {layout : Layout} := @Operand.binaryInt layout .add

inductive Destination (layout : Layout) where
  | store (slot : Slot layout)
  | discard
  | initializer (instanceValue : LinkedInstance) (destination : Option (Destination layout))

/-- A body ends in a return or a final call. Continuing calls can store
or discard their returned value. -/
inductive Body (layout : Layout) where
  | ret (value : Operand layout)
  | store (destination : Slot layout) (value : Operand layout) (next : Body layout)
  | storeDictionary (destination : Fin layout.locals) (entries : List Core.Module.Dictionary.Entry) (next : Body layout)
  | assert (test : Operand layout) (next : Body layout)
  | assertFreevars (test : FreevarsTest layout) (next : Body layout)
  | assertCellvars (test : CellvarsTest layout) (next : Body layout)
  | assertCodeNames (test : CodeNamesTest layout) (next : Body layout)
  | defineClass (destination : Slot layout) (plan : Class.Plan layout (Operand layout)) (next : Body layout)
  | mutate (mutation : Class.Mutation (Operand layout)) (next : Body layout)
  | tryExcept (plan : Try.Plan layout (Operand layout) (NameRead layout)) (next : Body layout)
  | invoke (callee : Operand layout) (arguments : List (Operand layout))
      (continuation : Option (Destination layout × Body layout))

/-- A call continues in the current body after storing or discarding its
result. A final call delivers its result to this frame's caller. -/
abbrev Continuation (layout : Layout) := Option (Destination layout × Body layout)

@[match_pattern] abbrev Body.callTo {layout : Layout} (destination : Destination layout) (callee : Operand layout)
    (arguments : List (Operand layout)) (next : Body layout) : Body layout :=
  .invoke callee arguments (some (destination, next))

abbrev Body.returnCall {layout : Layout} (callee : Operand layout) (arguments : List (Operand layout)) :
    Body layout :=
  .invoke callee arguments none

/-- Store a call's successful result in an existing slot. -/
abbrev Body.call {layout : Layout} (destination : Slot layout) (callee : Operand layout)
    (arguments : List (Operand layout)) (next : Body layout) : Body layout :=
  .callTo (.store destination) callee arguments next

/-- Keep the constructor's original continuation while the initializer
runs as an ordinary Python frame. -/
def initializerCaller (caller : Call.Saved Continuation) (instanceValue : LinkedInstance) :
    Call.Saved Continuation :=
  { caller with continuation :=
      match caller.continuation with
      | some (destination, body) => some (.initializer instanceValue (some destination), body)
      | none => some (.initializer instanceValue none, .ret (.literal .none)) }

def afterInitializerCaller (caller : Call.Saved Continuation) (destination : Option (Destination caller.layout))
    (body : Body caller.layout) : Call.Saved Continuation :=
  { caller with continuation := destination.map fun target => (target, body) }

abbrev Stack := List (Call.Saved Continuation)
abbrev CodeTable := Dispatch.CodeTable Body

inductive Fault where
  | danglingCell (identity : CellId)
  | unsupportedTupleElement
  | unsupportedFloatOperand
  | unsupportedDictionaryOperand
  | unsupportedStockClassReceiver
  | unsupportedEqualityOperands
  | unsupportedStockComparisonOperands
  | unsupportedPreparedCall
  | unsupportedExceptionContext
  | unsupportedHandlerFilter
  | unsupportedStockAttributeStore
  | unsupportedAssertionMessage
  | unsupportedCallable
  | unsupportedClass
  | missingCode (key : Nat)
  | layoutMismatch (expected actual : Layout)
  | unprofiledFreevars (ref : CodeRef)
  | unsupportedFreevarsReceiver
  | unprofiledCellvars (ref : CodeRef)
  | unsupportedCellvarsReceiver
  | unprofiledCodeNames (ref : CodeRef)
  | wrongCodeNamesProfile (ref : CodeRef) (actual : Dispatch.CodeNamesProfile)
  | unsupportedCodeNamesReceiver
  deriving DecidableEq, Repr

inductive FreevarsFailure where
  | read (failure : Failure)
  | code (failure : Dispatch.Failure)
  | unprofiled (ref : CodeRef)
  | wrongCodeNamesProfile (ref : CodeRef) (actual : Dispatch.CodeNamesProfile)
  | nonFunction
  deriving DecidableEq, Repr

/-- Tuple reads share failure categories. The selected field determines the
unsupported fault reported by the assertion. -/
abbrev MetadataFailure := FreevarsFailure

inductive MetadataField where
  | freevars
  | cellvars
  | codeNames

def MetadataField.select {layout : Layout} (field : MetadataField)
    (definition : Dispatch.Definition Body layout) : Option (List String) :=
  match field with
  | .freevars => definition.freevars
  | .cellvars => definition.cellvars
  | .codeNames =>
    match definition.codeNames with
    | some ⟨.cpython3135ExecOptimize0, names⟩ => some names
    | _ => none

def MetadataField.unavailable {layout : Layout} (field : MetadataField) (ref : CodeRef)
    (definition : Dispatch.Definition Body layout) : MetadataFailure :=
  match field, definition.codeNames with
  | .codeNames, some metadata => .wrongCodeNamesProfile ref metadata.profile
  | _, _ => .unprofiled ref

def MetadataField.unprofiledFault (field : MetadataField) (ref : CodeRef) : Fault :=
  match field with
  | .freevars => .unprofiledFreevars ref
  | .cellvars => .unprofiledCellvars ref
  | .codeNames => .unprofiledCodeNames ref

def MetadataField.nonFunctionFault : MetadataField → Fault
  | .freevars => .unsupportedFreevarsReceiver
  | .cellvars => .unsupportedCellvarsReceiver
  | .codeNames => .unsupportedCodeNamesReceiver

inductive State where
  | running (heap : Heap) {layout : Layout} (frame : Frame layout) (body : Body layout) (stack : Stack)
  | delivering (heap : Heap) (stack : Stack) (result : Result)
  | receiving (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack) (result : Result)
  | finished (heap : Heap) (result : Result)
  | faulted (heap : Heap) (stack : Stack) (fault : Fault)

inductive Event where
  | enter (callee : Value)
  | resume (result : Result)
  | complete (result : Result)
  | fault (error : Fault)

abbrev Transition := Option Event × State

variable {layout : Layout}

def NameRead.operand : NameRead layout → Operand layout
  | .slot location => .read location
  | .global name => .readGlobal name

def NameRead.evalIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout) :
    NameRead layout → Except Failure Value
  | .slot location => frame.read heap location
  | .global name =>
    match globals name with
    | some value => .ok value
    | none => .error (.defined (.nameError name))

/-- Resolve the current function's checked definition. Its captured cells
do not participate in this read. -/
def readMetadata (field : MetadataField) (table : CodeTable) : Value → Except MetadataFailure (List String)
  | .function fn =>
    match Dispatch.resolve table fn.code with
    | .error failure => .error (.code failure)
    | .ok definition =>
      match field.select definition with
      | some names => .ok names
      | none => .error (field.unavailable fn.code definition)
  | .int _ | .bool _ | .none | .float64 _ | .text _ | .exceptionClass _ | .exceptionInstance _ | .tuple _ | .tupleObject _
  | .tupleIterator _ | .tupleIteratorData _ => .error .nonFunction
  | .dictionary _ | .dictionaryData _ | .linkedInstanceData .. | .stockObjectClass | .stockTypeClass | .stockObject _
  | .linkedClass _ | .linkedInstance _ | .boundMethod _ | .assertEqualHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockStrClass | .assertInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionaryClear _ | .assertRaisesHelper _ => .error .nonFunction

abbrev readFreevars := readMetadata .freevars
abbrev readCellvars := readMetadata .cellvars
abbrev readCodeNames := readMetadata .codeNames

def MetadataField.evalIn (field : MetadataField) (receiver : NameRead layout) (needle : List UInt32)
    (expected : Bool) (table : CodeTable) (globals : GlobalLookup) (heap : Heap) (frame : Frame layout) :
    Except MetadataFailure Bool := do
  let value ← (receiver.evalIn globals heap frame).mapError FreevarsFailure.read
  let names ← readMetadata field table value
  let found := names.any fun name => name.toList.map Char.val == needle
  return found == expected

def FreevarsTest.evalIn (test : FreevarsTest layout) (table : CodeTable) (globals : GlobalLookup)
    (heap : Heap) (frame : Frame layout) : Except FreevarsFailure Bool :=
  MetadataField.freevars.evalIn test.receiver test.needle test.expected table globals heap frame

def CellvarsTest.evalIn (test : CellvarsTest layout) (table : CodeTable) (globals : GlobalLookup)
    (heap : Heap) (frame : Frame layout) : Except MetadataFailure Bool :=
  MetadataField.cellvars.evalIn test.receiver test.needle false table globals heap frame

def CodeNamesTest.evalIn (test : CodeNamesTest layout) (table : CodeTable) (globals : GlobalLookup)
    (heap : Heap) (frame : Frame layout) : Except MetadataFailure Bool :=
  MetadataField.codeNames.evalIn test.receiver test.needle true table globals heap frame

def TupleItem.evalIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout) :
    TupleItem layout → Except Failure Value
  | .literal value => .ok (Value.ofTupleElement value)
  | .read slot => frame.read heap slot
  | .global name => (NameRead.global name).evalIn globals heap frame

/-- Resolve every reached item in order. The scalar profile check follows
successful reads, so an earlier non-scalar value does not mask a later read error. -/
def evalTupleContentsIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (items : List (TupleItem layout)) : Except Failure (List Core.Module.TupleDispatch.Element) :=
  assembleFlatTuple (TupleItem.evalIn globals heap frame) Value.tupleElement? .unsupportedTupleElement items

def evalTupleIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (items : List (TupleItem layout)) : Except Failure Value :=
  (evalTupleContentsIn globals heap frame items).map .tuple

/-- The heap presentations share operand preparation and checked writes. -/
structure Preparation (H : Type) where
  project : H → Heap
  allocate : H → Value → H
  write : H → CellId → Value → Option H
  callStockObject : H → Nat → EStateM.Result Failure H Value

def Preparation.ordinary : Preparation Heap where
  project := id
  allocate heap value := (heap.allocate value).2
  write := Heap.write
  callStockObject heap arity :=
    match heap.callStockObject arity with
    | (.ok value, reached) => .ok value reached
    | (.error error, reached) => .error (.defined error) reached

def withHeap {H α : Type} (heap : H) : Except Failure α → EStateM.Result Failure H α
  | .ok value => .ok value heap
  | .error failure => .error failure heap

/-- The value or failure observed from a preparation. -/
def preparationResult {H α : Type} : EStateM.Result Failure H α → Except Failure α
  | .ok value _ => .ok value
  | .error failure _ => .error failure

def prepareLinkedClass {H : Type} (ops : Preparation H) (heap : H) (definition : LinkedClass)
    (arity : Nat) (enterInitializer : Bool) : EStateM.Result Failure H (LinkedInstance × Option Function) :=
  match Class.initializer (ops.project heap) definition with
  | .error failure => .error failure heap
  | .ok init =>
    if init.isSome && !enterInitializer then .error .unsupportedPreparedCall heap
    else if init.isNone && arity != 0 then .error (.defined (Class.typeError s!"{definition.name}() takes no arguments")) heap
    else
      let identity : CellId := ⟨(ops.project heap).next⟩
      let dictionary : Core.Module.Dictionary.Object := ⟨identity.address + 1⟩
      let instanceValue : LinkedInstance := ⟨identity, definition.identity⟩
      let reached := ops.allocate (ops.allocate heap (.linkedInstanceData instanceValue (some dictionary)))
        (.dictionaryData [])
      .ok (instanceValue, init) reached

/-- Prepared operands cannot enter an initializer frame. -/
def callLinkedClass {H : Type} (ops : Preparation H) (heap : H) (definition : LinkedClass) (arity : Nat) :
    EStateM.Result Failure H Value :=
  match prepareLinkedClass ops heap definition arity false with
  | .ok (instanceValue, _) reached => .ok (.linkedInstance instanceValue) reached
  | .error failure reached => .error failure reached

def applyHeapUpdateWith {H : Type} (ops : Preparation H) (heap : H) (update : Class.HeapUpdate) :
    EStateM.Result Failure H Unit :=
  match ops.write heap update.cell update.value with
  | some updated => .ok () (update.append.elim updated (ops.allocate updated))
  | none => .error .unsupportedDictionaryOperand heap

def dictionaryWith {H : Type} (ops : Preparation H) (heap : H) (receiver : Value) :
    EStateM.Result Failure H Value :=
  match Class.instanceDictionary (ops.project heap) receiver with
  | .error failure => .error failure heap
  | .ok (.existing object) => .ok (.dictionary object) heap
  | .ok (.materialize instanceValue) =>
    let (object, update) := Class.materializeDictionary (ops.project heap) instanceValue []
    match applyHeapUpdateWith ops heap update with
    | .ok _ reached => .ok (.dictionary object) reached
    | .error failure reached => .error failure reached

def readDictionaryWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (frame : Frame layout) (receiver : NameRead layout) (heap : H) : EStateM.Result Failure H Value :=
  match receiver.evalIn globals (ops.project heap) frame with
  | .ok value => dictionaryWith ops heap value
  | .error failure => .error failure heap

def linkedHasattrOperands? : List Value → Option (LinkedInstance × Core.Text)
  | [.linkedInstance instanceValue, .text name] => some (instanceValue, name)
  | _ => none

def linkedHasattrWith {H : Type} (ops : Preparation H) (heap : H)
    (instanceValue : LinkedInstance) (name : Core.Text) : EStateM.Result Failure H Value :=
  if name == Core.Text.ofString "__dict__" then
    match dictionaryWith ops heap (.linkedInstance instanceValue) with
    | .ok _ reached => .ok (.bool true) reached
    | .error failure reached => .error failure reached
  else if name == Core.Text.ofString "__class__" then
    withHeap heap ((Class.instanceParts (ops.project heap) instanceValue).map fun _ => .bool true)
  else withHeap heap ((Class.instanceAttribute (ops.project heap) instanceValue name).map
    fun (_, value) => .bool value.isSome)

def readValueAttribute (heap : Heap) (receiver : Value) (field : String) : Except Failure Value :=
  if field = Iterator.nextAttribute then Iterator.bindNext heap receiver
  else if field = Exception.contextAttribute then Exception.readContext heap receiver
  else
    match receiver, field == Core.Module.Dictionary.clearAttribute with
    | .dictionary object, true =>
      if (heap.dictionaryEntries? object).isSome then .ok (.boundDictionaryClear object)
      else .error .unsupportedDictionaryOperand
    | _, _ => Class.readAttribute heap receiver field

def applyIteratorAction {H : Type} (ops : Preparation H) (heap : H) :
    Except Failure Iterator.Action → EStateM.Result Failure H Value
  | .error failure => .error failure heap
  | .ok (.reuse identity) => .ok (.tupleIterator identity) heap
  | .ok (.allocate items) =>
    let identity : CellId := ⟨(ops.project heap).next⟩
    .ok (.tupleIterator identity) (ops.allocate heap (.tupleIteratorData items))
  | .ok (.advance identity first rest) =>
    match ops.write heap identity (.tupleIteratorData rest) with
    | some reached => .ok (Value.ofTupleElement first) reached
    | none => .error .unsupportedPreparedCall heap

/-- The saved receiver is checked against the reached heap. Arity is decided
after argument evaluation and before any dictionary write. -/
def prepareBoundDictionaryClear (heap : Heap) (object : Core.Module.Dictionary.Object)
    (arity : Nat) : Except Failure Class.HeapUpdate :=
  if (heap.dictionaryEntries? object).isNone then .error .unsupportedDictionaryOperand
  else if arity = 0 then .ok ⟨⟨object.address⟩, .dictionaryData [], none⟩
  else .error (.defined (Class.typeError s!"dict.clear() takes no arguments ({arity} given)"))

def clearBoundDictionary {H : Type} (ops : Preparation H) (heap : H)
    (object : Core.Module.Dictionary.Object) (arity : Nat) : EStateM.Result Failure H Value :=
  match prepareBoundDictionaryClear (ops.project heap) object arity with
  | .error failure => .error failure heap
  | .ok update =>
    match applyHeapUpdateWith ops heap update with
    | .ok _ reached => .ok .none reached
    | .error failure reached => .error failure reached

/-- A normal callback result raises the configured assertion. A matching
exception returns None. Other failures leave with their reached heap. -/
def settleDictionaryExpectation {H : Type} (expected : ExceptionClass) (onReturn : Option String) :
    EStateM.Result Failure H Value → EStateM.Result Failure H Value
  | .ok _ reached => .error (.defined (onReturn.elim .assertionError (assertFailError ∘ Core.Text.ofString))) reached
  | .error (.defined error) reached =>
    if expected.catches error.classify then .ok .none reached else .error (.defined error) reached
  | .error failure reached => .error failure reached

def expectDictionaryException {H : Type} (ops : Preparation H) (heap : H) (onReturn : Option String) :
    List Value → EStateM.Result Failure H Value
  | .exceptionClass expected :: .boundDictionaryClear object :: arguments =>
    settleDictionaryExpectation expected onReturn (clearBoundDictionary ops heap object arguments.length)
  | _ => .error .unsupportedPreparedCall heap

/-- Immediate natives can mutate the reached heap without entering a
Python frame. -/
def invokeImmediate {H : Type} (ops : Preparation H) (heap : H) (arguments : List Value) :
    NativeCallable → EStateM.Result Failure H Value
  | .stockHasattr =>
    match linkedHasattrOperands? arguments with
    | some (instanceValue, name) => linkedHasattrWith ops heap instanceValue name
    | none => withHeap heap (invokeStockHasattr (ops.project heap) arguments)
  | .stockIsinstance => withHeap heap (Class.invokeStockIsinstance (ops.project heap) arguments)
  | .stockIterator operation => applyIteratorAction ops heap (Iterator.prepare (ops.project heap) operation arguments)
  | .boundIteratorNext receiver =>
    applyIteratorAction ops heap (Iterator.prepareBoundNext (ops.project heap) receiver arguments)
  | .boundDictionaryClear object => clearBoundDictionary ops heap object arguments.length
  | .assertRaises onReturn => expectDictionaryException ops heap onReturn arguments
  | native => withHeap heap (native.invokePure (ops.project heap) arguments)

def invokePrepared {H : Type} (ops : Preparation H) (heap : H) (callee : Value)
    (arguments : List Value) : EStateM.Result Failure H Value :=
  match callee.nativeCallable? with
  | some .stockObject => ops.callStockObject heap arguments.length
  | some (.linkedClass definition) => callLinkedClass ops heap definition arguments.length
  | some (.linkedInstance instanceValue) =>
    withHeap heap ((Class.instanceCall (ops.project heap) instanceValue).bind fun _ => .error .unsupportedPreparedCall)
  | some (.boundMethod _) => .error .unsupportedPreparedCall heap
  | some native => invokeImmediate ops heap arguments native
  | none =>
    match callee with
    | .function _ | .exceptionClass _ => .error .unsupportedPreparedCall heap
    | _ => .error (.defined .notCallable) heap

def PreparedArgument.operand : PreparedArgument layout → Operand layout
  | .name read => read.operand
  | .text value => .literal (.text value)
  | .nullaryCall callee => .preparedCall callee []

/-- Resolve the callee before any arguments, and invoke it only after all
arguments have succeeded. Any error carries the heap reached at that point. -/
def prepareArguments {H α : Type} (eval : α → EStateM Failure H Value) :
    List α → EStateM Failure H (List Value)
  | [] => fun heap => .ok [] heap
  | input :: rest => fun heap =>
    match eval input heap with
    | .error failure reached => .error failure reached
    | .ok value reached =>
      match prepareArguments eval rest reached with
      | .error failure after => .error failure after
      | .ok values after => .ok (value :: values) after

def prepareCall {H : Type} (callee : EStateM Failure H Value)
    (arguments : EStateM Failure H (List Value)) : EStateM Failure H (Value × List Value) := fun heap =>
  match callee heap with
  | .error failure reached => .error failure reached
  | .ok saved reached =>
    match arguments reached with
    | .error failure after => .error failure after
    | .ok values after => .ok (saved, values) after

def readHeap {H α : Type} (ops : Preparation H) (read : Heap → Except Failure α) :
    EStateM Failure H α :=
  fun heap => withHeap heap (read (ops.project heap))

def PreparedArgument.evalWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (frame : Frame layout) : PreparedArgument layout → EStateM Failure H Value
  | .name read => fun heap => withHeap heap (read.evalIn globals (ops.project heap) frame)
  | .text value => pure (.text value)
  | .nullaryCall callee => fun heap =>
    match callee.evalIn globals (ops.project heap) frame with
    | .ok saved => invokePrepared ops heap saved []
    | .error failure => .error failure heap

def evalPreparedCall {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (callee : NameRead layout) (arguments : List (PreparedArgument layout)) : EStateM Failure H Value := fun heap =>
  match prepareCall (readHeap ops (callee.evalIn globals · frame))
      (prepareArguments (PreparedArgument.evalWith ops globals frame) arguments) heap with
  | .ok (saved, values) reached => invokePrepared ops reached saved values
  | .error failure reached => .error failure reached

def Operand.evalWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout) :
    Operand layout → EStateM Failure H Value
  | .preparedCall callee arguments => evalPreparedCall ops globals frame callee arguments
  | .binaryInt op left right => do
    let lhs ← left.evalWith ops globals frame
    let rhs ← right.evalWith ops globals frame
    fun heap => withHeap heap (Value.binaryInt op lhs rhs)
  | .literal value => pure value
  | .read slot => readHeap ops (frame.read · slot)
  | .readGlobal name => readHeap ops ((NameRead.global name).evalIn globals · frame)
  | .intDivMod op numerator divisor => fun heap =>
    withHeap heap ((op.eval numerator divisor).map Value.int |>.mapError .defined)
  | .dictionaryGet test => readHeap ops (evalDictionaryGet · globals test)
  | .instanceDictionary receiver => readDictionaryWith ops globals frame receiver
  | .readAttribute receiver field => readHeap ops fun heap =>
    (receiver.evalIn globals heap frame).bind (fun value => readValueAttribute heap value field)
  | .dictionaryDisplay entries => fun heap =>
    let value := Value.dictionary ⟨(ops.project heap).next⟩
    .ok value (ops.allocate heap (.dictionaryData (Core.Module.Dictionary.build entries)))
  | .readStockClass receiver => readHeap ops fun heap =>
    (receiver.evalIn globals heap frame).bind (Value.readStockClass heap)
  | .stockObjectNe left right => readHeap ops fun heap =>
    (left.evalIn globals heap frame).bind fun lhs =>
      (right.evalIn globals heap frame).bind (Value.stockObjectNe heap lhs)
  | .intTrueDiv numerator divisor => fun heap =>
    withHeap heap ((trueDivideInt numerator divisor).map Value.float64 |>.mapError .defined)
  | .floatDivMod op operands => fun heap =>
    withHeap heap ((Core.Closure.floatDivMod op operands).map Value.float64)
  | .floatDiv operands => fun heap => withHeap heap ((trueDivideFloat operands).map Value.float64)
  | .mixedAdd integer floating => fun heap => withHeap heap (Closure.mixedAdd integer floating)
  | .floatAdd left right => fun heap => withHeap heap (Closure.floatAdd left right)
  | .floatSub operands => fun heap => withHeap heap (Closure.floatSub operands)
  | .floatMul operands => fun heap => withHeap heap (Closure.floatMul operands)
  | .eqInt left right => readHeap ops fun heap => (left.evalIn globals heap frame).bind (·.equalInt right)
  | .scalarEquality left right => readHeap ops fun heap => do
    let first ← left.evalIn globals heap frame
    let second ← right.evalIn globals heap frame
    first.compareScalar second
  | .tuple items => readHeap ops (evalTupleIn globals · frame items)
  | .textSlice receiver bounds => fun heap =>
    withHeap heap ((receiver.slice? bounds).elim (.error (.defined .zeroSliceStep)) (fun result => .ok (.text result)))
  | .closure code select => pure (.function (frame.closure code select))

def Operand.prepareIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (operand : Operand layout) : EStateM.Result Failure Heap Value :=
  operand.evalWith Preparation.ordinary globals frame heap

/-- Inspect the completion of an operand evaluation. Execution uses
`prepareIn` to settle its reached heap. -/
def Operand.evalIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (operand : Operand layout) : Except Failure Value :=
  preparationResult (operand.prepareIn globals heap frame)

def evalArgumentsIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (arguments : List (Operand layout)) : EStateM.Result Failure Heap (List Value) :=
  prepareArguments (Operand.evalWith Preparation.ordinary globals frame) arguments heap

def evalCallWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (callee : Operand layout) (arguments : List (Operand layout)) : EStateM Failure H (Value × List Value) :=
  prepareCall (callee.evalWith ops globals frame) (prepareArguments (Operand.evalWith ops globals frame) arguments)

def evalCallIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout) (callee : Operand layout)
    (arguments : List (Operand layout)) : EStateM.Result Failure Heap (Value × List Value) :=
  evalCallWith Preparation.ordinary globals frame callee arguments heap

def evalClassBaseWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout) :
    Option (Operand layout) → EStateM Failure H (Option Value)
  | none => pure none
  | some operand => fun heap =>
    match operand.evalWith ops globals frame heap with
    | .ok value reached => .ok (some value) reached
    | .error failure reached => .error failure reached

/-- Resolve the builtin before the base expression. Validation of the
captured callable follows argument preparation, including any allocation. -/
def evalClassWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (builder : Class.Builder) (frame : Frame layout) (plan : Class.Plan layout (Operand layout)) :
    EStateM Failure H Value := fun heap =>
  if builder == .missing then .error (.defined .missingBuildClass) heap
  else
    match evalClassBaseWith ops globals frame plan.base heap with
    | .error failure reached => .error failure reached
    | .ok value reached =>
      match builder with
      | .nonCallable => .error (.defined .notCallable) reached
      | .unsupported => .error .unsupportedClass reached
      | .missing => .error (.defined .missingBuildClass) reached
      | .stock =>
        match Class.build globals (ops.project reached) frame plan.name value plan.assignments plan.method with
        | .ok definition => .ok (.linkedClass definition) (ops.allocate reached (.linkedClass definition))
        | .error failure => .error failure reached

def commitMutationWith {H : Type} (ops : Preparation H)
    (update : Heap → Except Failure Class.HeapUpdate) : EStateM Failure H Unit := fun heap =>
  match update (ops.project heap) with
  | .error failure => .error failure heap
  | .ok change => applyHeapUpdateWith ops heap change

def evalMutationWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout) :
    Class.Mutation (Operand layout) → EStateM Failure H Unit
  | .storeAttribute receiver field source => do
    let value ← source.evalWith ops globals frame
    let target ← receiver.evalWith ops globals frame
    commitMutationWith ops fun heap => Class.storeAttribute heap target field value
  | .replaceDictionary receiver source => do
    let value ← source.evalWith ops globals frame
    let target ← receiver.evalWith ops globals frame
    commitMutationWith ops fun heap => Class.changeDictionary heap target (some value)
  | .deleteDictionary receiver => do
    let target ← receiver.evalWith ops globals frame
    commitMutationWith ops fun heap => Class.changeDictionary heap target none
  | .storeItem receiver key source => do
    let value ← source.evalWith ops globals frame
    let target ← receiver.evalWith ops globals frame
    let index ← key.evalWith ops globals frame
    commitMutationWith ops fun heap => (Class.storeItem heap target index value).map Class.DictionaryUpdate.heapUpdate
  | .deleteItem receiver key => do
    let target ← receiver.evalWith ops globals frame
    let index ← key.evalWith ops globals frame
    commitMutationWith ops fun heap => (Class.deleteItem heap target index).map Class.DictionaryUpdate.heapUpdate

def fault (heap : Heap) (stack : Stack) (error : Fault) : Transition :=
  (some (.fault error), .faulted heap stack error)

def fail (heap : Heap) (stack : Stack) : Failure → Transition
  | .defined error => (none, .delivering heap stack (.error error))
  | .danglingCell identity => fault heap stack (.danglingCell identity)
  | .unsupportedTupleElement => fault heap stack .unsupportedTupleElement
  | .unsupportedFloatOperand => fault heap stack .unsupportedFloatOperand
  | .unsupportedDictionaryOperand => fault heap stack .unsupportedDictionaryOperand
  | .unsupportedStockClassReceiver => fault heap stack .unsupportedStockClassReceiver
  | .unsupportedEqualityOperands => fault heap stack .unsupportedEqualityOperands
  | .unsupportedStockComparisonOperands => fault heap stack .unsupportedStockComparisonOperands
  | .unsupportedPreparedCall => fault heap stack .unsupportedPreparedCall
  | .unsupportedExceptionContext => fault heap stack .unsupportedExceptionContext
  | .unsupportedHandlerFilter => fault heap stack .unsupportedHandlerFilter
  | .unsupportedStockAttributeStore => fault heap stack .unsupportedStockAttributeStore
  | .unsupportedAssertionMessage => fault heap stack .unsupportedAssertionMessage
  | .unsupportedCallable => fault heap stack .unsupportedCallable
  | .unsupportedClass => fault heap stack .unsupportedClass

def failDispatch (heap : Heap) (stack : Stack) : Dispatch.Failure → Transition
  | .call error => fail heap stack error
  | .missingCode key => fault heap stack (.missingCode key)
  | .layoutMismatch expected actual => fault heap stack (.layoutMismatch expected actual)

def failMetadata (field : MetadataField) (heap : Heap) (stack : Stack) : MetadataFailure → Transition
  | .read failure => fail heap stack failure
  | .code failure => failDispatch heap stack failure
  | .unprofiled ref => fault heap stack (field.unprofiledFault ref)
  | .wrongCodeNamesProfile ref actual => fault heap stack (.wrongCodeNamesProfile ref actual)
  | .nonFunction => fault heap stack field.nonFunctionFault

abbrev failFreevars := failMetadata .freevars
abbrev failCellvars := failMetadata .cellvars
abbrev failCodeNames := failMetadata .codeNames

def resumeStore (heap : Heap) (frame : Frame layout) (destination : Slot layout)
    (value : Value) (body : Body layout) (stack : Stack) : Transition :=
  match frame.write heap destination value with
  | .ok (updated, frame') => (none, .running updated frame' body stack)
  | .error error => fail heap stack error

def enter (active : Dispatch.Active Body Continuation) : State :=
  .running active.entered.environment.1 active.entered.environment.2 active.definition.body active.entered.stack

/-- The exact stock constructor returns through the saved continuation
without entering a Python function frame. -/
def callStockObject (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack) (arity : Nat) : Transition :=
  match Preparation.ordinary.callStockObject heap arity with
  | .ok value reached => (none, .receiving reached caller stack (.ok value))
  | .error error reached => fail reached stack error

def invokeNative (table : CodeTable) (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack)
    (arguments : List Value) : NativeCallable → Transition
  | .stockObject => callStockObject heap caller stack arguments.length
  | .linkedClass definition =>
    match prepareLinkedClass Preparation.ordinary heap definition arguments.length true with
    | .error failure reached => fail reached stack failure
    | .ok (instanceValue, none) reached =>
      (none, .receiving reached caller stack (.ok (.linkedInstance instanceValue)))
    | .ok (instanceValue, some fn) reached =>
      let callee := Value.function fn
      match Dispatch.dispatch table callee (.linkedInstance instanceValue :: arguments) reached
          (initializerCaller caller instanceValue) stack with
      | .ok active => (some (.enter callee), enter active)
      | .error failure => failDispatch reached stack failure
  | .linkedInstance instanceValue =>
    match Class.instanceCall heap instanceValue with
    | .error failure => fail heap stack failure
    | .ok fn =>
      let callee := Value.function fn
      match Dispatch.dispatch table callee (.linkedInstance instanceValue :: arguments) heap caller stack with
      | .ok active => (some (.enter callee), enter active)
      | .error failure => failDispatch heap stack failure
  | .boundMethod method =>
    match Class.instanceParts heap method.receiver with
    | .error failure => fail heap stack failure
    | .ok _ =>
      let callee := Value.function method.function
      match Dispatch.dispatch table callee (.linkedInstance method.receiver :: arguments) heap caller stack with
      | .ok active => (some (.enter callee), enter active)
      | .error failure => failDispatch heap stack failure
  | native =>
    match invokeImmediate Preparation.ordinary heap arguments native with
    | .ok value reached => (none, .receiving reached caller stack (.ok value))
    | .error error reached => fail reached stack error

def receiveInitializer (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack)
    (instanceValue : LinkedInstance) (destination : Option (Destination caller.layout))
    (body : Body caller.layout) (value : Value) : Transition :=
  match Class.finishInitializer heap instanceValue value with
  | .ok result => (none, .receiving heap (afterInitializerCaller caller destination body) stack (.ok result))
  | .error failure => fail heap stack failure

def tryOperations (globals : GlobalLookup) :
    Try.Operations layout (Call.Environment layout) (Operand layout) (NameRead layout) where
  eval environment operand :=
    match operand.prepareIn globals environment.1 environment.2 with
    | .ok value heap => .ok value (heap, environment.2)
    | .error failure heap => .error failure (heap, environment.2)
  readName environment name := name.evalIn globals environment.1 environment.2
  heap environment := environment.1
  write environment slot value := environment.2.write environment.1 slot value

def afterTry (outcome : Try.Outcome (Call.Environment layout)) (next : Body layout) (stack : Stack) :
    Transition :=
  match outcome.completion with
  | .ok () => (none, .running outcome.reached.1 outcome.reached.2 next stack)
  | .error failure => fail outcome.reached.1 stack failure

def afterClass (builder : Class.Builder) (globals : GlobalLookup) (heap : Heap)
    (frame : Frame layout) (destination : Slot layout) (plan : Class.Plan layout (Operand layout))
    (next : Body layout) (stack : Stack) : Transition :=
  match evalClassWith Preparation.ordinary globals builder frame plan heap with
  | .ok value reached => resumeStore reached frame destination value next stack
  | .error failure reached => fail reached stack failure

def afterMutation (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (mutation : Class.Mutation (Operand layout)) (next : Body layout) (stack : Stack) : Transition :=
  match evalMutationWith Preparation.ordinary globals frame mutation heap with
  | .ok _ reached => (none, .running reached frame next stack)
  | .error failure reached => fail reached stack failure

/-- Execute one transition, preserving the heap in terminal states. -/
def advanceWith (table : CodeTable) (globals : GlobalLookup) (builder : Class.Builder) : State → Option Transition
  | .running heap frame (.ret operand) stack =>
    some <| match operand.prepareIn globals heap frame with
    | .ok value reached => (none, .delivering reached stack (.ok value))
    | .error error reached => fail reached stack error
  | .running heap frame (.store destination operand next) stack =>
    some <| match operand.prepareIn globals heap frame with
    | .ok value reached => resumeStore reached frame destination value next stack
    | .error error reached => fail reached stack error
  | .running heap frame (.storeDictionary destination entries next) stack =>
    let (object, reached) := heap.materializeDictionary entries
    some (resumeStore reached frame (.local destination) (.dictionary object) next stack)
  | .running heap frame (.assert test next) stack =>
    some <| match test.prepareIn globals heap frame with
    | .ok value reached =>
      if value.truth reached then (none, .running reached frame next stack)
      else (none, .delivering reached stack (.error .assertionError))
    | .error error reached => fail reached stack error
  | .running heap frame (.assertFreevars test next) stack =>
    some <| match test.evalIn table globals heap frame with
    | .ok true => (none, .running heap frame next stack)
    | .ok false => (none, .delivering heap stack (.error .assertionError))
    | .error error => failFreevars heap stack error
  | .running heap frame (.assertCellvars test next) stack =>
    some <| match test.evalIn table globals heap frame with
    | .ok true => (none, .running heap frame next stack)
    | .ok false => (none, .delivering heap stack (.error .assertionError))
    | .error error => failCellvars heap stack error
  | .running heap frame (.assertCodeNames test next) stack =>
    some <| match test.evalIn table globals heap frame with
    | .ok true => (none, .running heap frame next stack)
    | .ok false => (none, .delivering heap stack (.error .assertionError))
    | .error error => failCodeNames heap stack error
  | .running heap frame (.defineClass destination plan next) stack =>
    some (afterClass builder globals heap frame destination plan next stack)
  | .running heap frame (.mutate mutation next) stack =>
    some (afterMutation globals heap frame mutation next stack)
  | .running heap frame (.tryExcept plan next) stack =>
    some (afterTry (Try.run (tryOperations globals) (heap, frame) plan) next stack)
  | .running heap frame (.invoke callee arguments continuation) stack =>
    some <| match evalCallIn globals heap frame callee arguments with
    | .error error reached => fail reached stack error
    | .ok (value, values) reached =>
      let caller := ⟨_, frame, continuation⟩
      match value.nativeCallable? with
      | some native => invokeNative table reached caller stack values native
      | none =>
        match Dispatch.dispatch table value values reached caller stack with
        | .ok active => (some (.enter value), enter active)
        | .error error => failDispatch reached stack error
  | .delivering heap stack result =>
    let exit := Call.finish heap stack result
    some <| match exit.delivery with
    | .terminal observed => (some (.complete observed), .finished exit.heap observed)
    | .resume caller observed => (some (.resume observed), .receiving exit.heap caller exit.stack observed)
  | .receiving heap caller stack (.ok value) =>
    some <| match caller.continuation with
    | some (.store slot, body) => resumeStore heap caller.frame slot value body stack
    | some (.discard, body) => (none, .running heap caller.frame body stack)
    | some (.initializer instanceValue destination, body) =>
      receiveInitializer heap caller stack instanceValue destination body value
    | none => (none, .delivering heap stack (.ok value))
  | .receiving heap _ stack (.error error) => some (none, .delivering heap stack (.error error))
  | .finished .. | .faulted .. => none

abbrev advanceIn (table : CodeTable) (globals : GlobalLookup) := advanceWith table globals .missing

/-- Execute at most the requested number of transitions and keep the residual
state. A prefix that ends in a live state makes no termination claim. -/
def runPrefixWith (table : CodeTable) (globals : GlobalLookup) (builder : Class.Builder) : Nat → State → List Event × State
  | 0, source => ([], source)
  | fuel + 1, source =>
    match advanceWith table globals builder source with
    | none => ([], source)
    | some (label, target) =>
      let (log, residual) := runPrefixWith table globals builder fuel target
      (label.toList ++ log, residual)

abbrev runPrefixIn (table : CodeTable) (globals : GlobalLookup) := runPrefixWith table globals .missing

/-- Slot reads are the primitive operations shared with the frame interface. -/
inductive EvaluatesIn (globals : GlobalLookup) (frame : Frame layout) :
    Heap → Operand layout → EStateM.Result Failure Heap Value → Prop where
  | literal (heap : Heap) (value : Value) : EvaluatesIn globals frame heap (.literal value) (.ok value heap)
  | read (heap : Heap) (slot : Slot layout) :
      EvaluatesIn globals frame heap (.read slot) (withHeap heap (frame.read heap slot))
  | globalFound {heap name value} : globals name = some value →
      EvaluatesIn globals frame heap (.readGlobal name) (.ok value heap)
  | globalMissing {heap name} : globals name = none →
      EvaluatesIn globals frame heap (.readGlobal name) (.error (.defined (.nameError name)) heap)
  | intDivMod (heap : Heap) (op : IntDivModOp) (numerator divisor : Int) :
      EvaluatesIn globals frame heap (.intDivMod op numerator divisor)
        (withHeap heap ((op.eval numerator divisor).map Value.int |>.mapError .defined))
  | dictionaryGet (heap : Heap) (test : Core.Module.Dictionary.Get) :
      EvaluatesIn globals frame heap (.dictionaryGet test) (withHeap heap (evalDictionaryGet heap globals test))
  | readStockClass (heap : Heap) (receiver : NameRead layout) :
      EvaluatesIn globals frame heap (.readStockClass receiver)
        (withHeap heap ((receiver.evalIn globals heap frame).bind (Value.readStockClass heap)))
  | instanceDictionary (heap : Heap) (receiver : NameRead layout) :
      EvaluatesIn globals frame heap (.instanceDictionary receiver)
        (readDictionaryWith Preparation.ordinary globals frame receiver heap)
  | readAttribute (heap : Heap) (receiver : NameRead layout) (field : String) :
      EvaluatesIn globals frame heap (.readAttribute receiver field)
        (withHeap heap ((receiver.evalIn globals heap frame).bind fun value => readValueAttribute heap value field))
  | dictionaryDisplay (heap : Heap) (entries : List Core.Module.Dictionary.Entry) :
      EvaluatesIn globals frame heap (.dictionaryDisplay entries)
        (.ok (.dictionary (heap.materializeDictionary entries).1) (heap.materializeDictionary entries).2)
  | stockObjectNe (heap : Heap) (left right : NameRead layout) :
      EvaluatesIn globals frame heap (.stockObjectNe left right)
        (withHeap heap ((left.evalIn globals heap frame).bind fun a =>
          (right.evalIn globals heap frame).bind (Value.stockObjectNe heap a)))
  | preparedCall (heap : Heap) (callee : NameRead layout) (arguments : List (PreparedArgument layout)) :
      EvaluatesIn globals frame heap (.preparedCall callee arguments)
        (evalPreparedCall Preparation.ordinary globals frame callee arguments heap)
  | intTrueDiv (heap : Heap) (numerator divisor : Int) :
      EvaluatesIn globals frame heap (.intTrueDiv numerator divisor)
        (withHeap heap ((trueDivideInt numerator divisor).map Value.float64 |>.mapError .defined))
  | floatDivMod (heap : Heap) (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands) :
      EvaluatesIn globals frame heap (.floatDivMod op operands)
        (withHeap heap ((Core.Closure.floatDivMod op operands).map Value.float64))
  | floatDiv (heap : Heap) (operands : Core.Binary64.FloatOperands) :
      EvaluatesIn globals frame heap (.floatDiv operands)
        (withHeap heap ((trueDivideFloat operands).map Value.float64))
  | mixedAdd (heap : Heap) (integer : Int) (floating : Silmaril.Numeric.Ieee754.F64.Finite) :
      EvaluatesIn globals frame heap (.mixedAdd integer floating) (withHeap heap (Closure.mixedAdd integer floating))
  | floatAdd (heap : Heap) (left right : Silmaril.Numeric.Ieee754.F64.Finite) :
      EvaluatesIn globals frame heap (.floatAdd left right) (withHeap heap (Closure.floatAdd left right))
  | floatSub (heap : Heap) (operands : Core.Binary64.FloatOperands) :
      EvaluatesIn globals frame heap (.floatSub operands) (withHeap heap (Closure.floatSub operands))
  | floatMul (heap : Heap) (operands : Core.Binary64.FloatOperands) :
      EvaluatesIn globals frame heap (.floatMul operands) (withHeap heap (Closure.floatMul operands))
  | eqInt (heap : Heap) (left : NameRead layout) (right : Int) :
      EvaluatesIn globals frame heap (.eqInt left right)
        (withHeap heap ((left.evalIn globals heap frame).bind (·.equalInt right)))
  | scalarEquality (heap : Heap) (left right : NameRead layout) :
      EvaluatesIn globals frame heap (.scalarEquality left right)
        (withHeap heap (do
          let first ← left.evalIn globals heap frame
          let second ← right.evalIn globals heap frame
          first.compareScalar second))
  | binaryLeftError {heap reached op left right error} :
      EvaluatesIn globals frame heap left (.error error reached) →
      EvaluatesIn globals frame heap (.binaryInt op left right) (.error error reached)
  | binaryRightError {heap afterLeft reached op left right value error} :
      EvaluatesIn globals frame heap left (.ok value afterLeft) →
      EvaluatesIn globals frame afterLeft right (.error error reached) →
      EvaluatesIn globals frame heap (.binaryInt op left right) (.error error reached)
  | binaryValues {heap afterLeft reached op left right lhs rhs} :
      EvaluatesIn globals frame heap left (.ok lhs afterLeft) →
      EvaluatesIn globals frame afterLeft right (.ok rhs reached) →
      EvaluatesIn globals frame heap (.binaryInt op left right) (withHeap reached (Value.binaryInt op lhs rhs))
  | tuple (heap : Heap) (items : List (TupleItem layout)) :
      EvaluatesIn globals frame heap (.tuple items) (withHeap heap (evalTupleIn globals heap frame items))
  | textSlice (heap : Heap) (receiver : Core.Text) (bounds : Core.SliceBounds) :
      EvaluatesIn globals frame heap (.textSlice receiver bounds)
        (withHeap heap ((receiver.slice? bounds).elim (.error (.defined .zeroSliceStep)) (fun result => .ok (.text result))))
  | closure (heap : Heap) (code : CodeRef) (select : Fin code.layout.captures → CaptureSlot layout) :
      EvaluatesIn globals frame heap (.closure code select) (.ok (.function (frame.closure code select)) heap)

inductive ArgumentsIn (globals : GlobalLookup) (frame : Frame layout) :
    Heap → List (Operand layout) → EStateM.Result Failure Heap (List Value) → Prop where
  | nil (heap : Heap) : ArgumentsIn globals frame heap [] (.ok [] heap)
  | headError {heap reached head tail error} : EvaluatesIn globals frame heap head (.error error reached) →
      ArgumentsIn globals frame heap (head :: tail) (.error error reached)
  | tailError {heap afterHead reached head tail value error} :
      EvaluatesIn globals frame heap head (.ok value afterHead) →
      ArgumentsIn globals frame afterHead tail (.error error reached) →
      ArgumentsIn globals frame heap (head :: tail) (.error error reached)
  | cons {heap afterHead reached head tail value values} :
      EvaluatesIn globals frame heap head (.ok value afterHead) →
      ArgumentsIn globals frame afterHead tail (.ok values reached) →
      ArgumentsIn globals frame heap (head :: tail) (.ok (value :: values) reached)

inductive InputsIn (globals : GlobalLookup) (frame : Frame layout) :
    Heap → Operand layout → List (Operand layout) → EStateM.Result Failure Heap (Value × List Value) → Prop where
  | calleeError {heap reached callee arguments error} : EvaluatesIn globals frame heap callee (.error error reached) →
      InputsIn globals frame heap callee arguments (.error error reached)
  | argumentError {heap afterCallee reached callee arguments value error} :
      EvaluatesIn globals frame heap callee (.ok value afterCallee) →
      ArgumentsIn globals frame afterCallee arguments (.error error reached) →
      InputsIn globals frame heap callee arguments (.error error reached)
  | ok {heap afterCallee reached callee arguments value values} :
      EvaluatesIn globals frame heap callee (.ok value afterCallee) →
      ArgumentsIn globals frame afterCallee arguments (.ok values reached) →
      InputsIn globals frame heap callee arguments (.ok (value, values) reached)

/-- Failure premises inspect the code table, captures and arity. -/
inductive Rejects (table : CodeTable) (arguments : List Value) (heap : Heap) :
    Value → Dispatch.Failure → Prop where
  | nonCallableNone : Rejects table arguments heap .none (.call (.defined .notCallable))
  | nonCallable (value : Int) : Rejects table arguments heap (.int value) (.call (.defined .notCallable))
  | nonCallableBool (value : Bool) : Rejects table arguments heap (.bool value) (.call (.defined .notCallable))
  | nonCallableFloat (value : Silmaril.Numeric.Ieee754.F64.Finite) :
      Rejects table arguments heap (.float64 value) (.call (.defined .notCallable))
  | nonCallableText (value : Core.Text) :
      Rejects table arguments heap (.text value) (.call (.defined .notCallable))
  | nonCallableTuple (items : List Core.Module.TupleDispatch.Element) :
      Rejects table arguments heap (.tuple items) (.call (.defined .notCallable))
  | nonCallableTupleObject (object : Core.Module.TupleDispatch.Object) :
      Rejects table arguments heap (.tupleObject object) (.call (.defined .notCallable))
  | nonCallableDictionary (object : Core.Module.Dictionary.Object) :
      Rejects table arguments heap (.dictionary object) (.call (.defined .notCallable))
  | nonCallableInstance (value : ExceptionInstance) :
      Rejects table arguments heap (.exceptionInstance value) (.call (.defined .notCallable))
  | nonCallableStockObject (identity : CellId) :
      Rejects table arguments heap (.stockObject identity) (.call (.defined .notCallable))
  | nonCallableIterator (identity : CellId) :
      Rejects table arguments heap (.tupleIterator identity) (.call (.defined .notCallable))
  | tupleIteratorData (items : Iterator.Elements) :
      Rejects table arguments heap (.tupleIteratorData items) (.call (.defined .notCallable))
  | dictionaryData (entries : List Core.Module.Dictionary.Entry) :
      Rejects table arguments heap (.dictionaryData entries) (.call (.defined .notCallable))
  | linkedInstanceData (instanceValue : LinkedInstance) (dictionary : Option Core.Module.Dictionary.Object) :
      Rejects table arguments heap (.linkedInstanceData instanceValue dictionary) (.call (.defined .notCallable))
  | unsupportedCallable (kind : ExceptionClass) :
      Rejects table arguments heap (.exceptionClass kind) (.call .unsupportedCallable)
  | missing (fn : Function) (absent : table fn.code.key = none) :
      Rejects table arguments heap (.function fn) (.missingCode fn.code.key)
  | mismatch (fn : Function) (entry : Dispatch.Entry Body)
      (found : table fn.code.key = some entry) (different : entry.layout ≠ fn.code.layout) :
      Rejects table arguments heap (.function fn) (.layoutMismatch fn.code.layout entry.layout)
  | dangling {fn : Function} {definition : Dispatch.Definition Body fn.code.layout} {identity : CellId}
      (found : Dispatch.Resolves table fn.code definition) (first : Call.firstDangling fn heap = some identity) :
      Rejects table arguments heap (.function fn) (.call (.danglingCell identity))
  | arity {fn : Function} {definition : Dispatch.Definition Body fn.code.layout}
      (found : Dispatch.Resolves table fn.code definition) (live : Call.firstDangling fn heap = none)
      (wrong : arguments.length ≠ definition.parameters.slots.length) :
      Rejects table arguments heap (.function fn)
        (.call (.defined (.positionalArity definition.parameters.slots.length arguments.length)))

/-- Assignment and successful return delivery use the same frame-write relation. -/
inductive Stores (heap : Heap) (frame : Frame layout) (destination : Slot layout) (value : Value)
    (body : Body layout) (stack : Stack) : Transition → Prop where
  | ok {updated frame'} : frame.write heap destination value = .ok (updated, frame') →
      Stores heap frame destination value body stack (none, .running updated frame' body stack)
  | error {failure} : frame.write heap destination value = .error failure →
      Stores heap frame destination value body stack (fail heap stack failure)

/-- The body and delivery rules do not refer to the machine's selector. -/
inductive StepWith (table : CodeTable) (globals : GlobalLookup) (builder : Class.Builder) : State → Option Event → State → Prop where
  | ret {heap reached stack layout} {frame : Frame layout} {operand value} :
      EvaluatesIn globals frame heap operand (.ok value reached) →
      StepWith table globals builder (.running heap frame (.ret operand) stack) none (.delivering reached stack (.ok value))
  | retError {heap reached stack layout} {frame : Frame layout} {operand error} :
      EvaluatesIn globals frame heap operand (.error error reached) →
      StepWith table globals builder (.running heap frame (.ret operand) stack) (fail reached stack error).1 (fail reached stack error).2
  | store {heap reached stack layout} {frame : Frame layout} {destination operand next value transition} :
      EvaluatesIn globals frame heap operand (.ok value reached) → Stores reached frame destination value next stack transition →
      StepWith table globals builder (.running heap frame (.store destination operand next) stack) transition.1 transition.2
  | storeError {heap reached stack layout} {frame : Frame layout} {destination operand next error} :
      EvaluatesIn globals frame heap operand (.error error reached) →
      StepWith table globals builder (.running heap frame (.store destination operand next) stack)
        (fail reached stack error).1 (fail reached stack error).2
  | storeDictionary {heap stack layout} {frame : Frame layout} {destination entries next transition} :
      Stores (heap.materializeDictionary entries).2 frame (.local destination)
        (.dictionary (heap.materializeDictionary entries).1) next stack transition →
      StepWith table globals builder (.running heap frame (.storeDictionary destination entries next) stack) transition.1 transition.2
  | assertTrue {heap reached stack layout} {frame : Frame layout} {test next value} :
      EvaluatesIn globals frame heap test (.ok value reached) → value.truth reached = true →
      StepWith table globals builder (.running heap frame (.assert test next) stack) none (.running reached frame next stack)
  | assertFalse {heap reached stack layout} {frame : Frame layout} {test next value} :
      EvaluatesIn globals frame heap test (.ok value reached) → value.truth reached = false →
      StepWith table globals builder (.running heap frame (.assert test next) stack) none
        (.delivering reached stack (.error .assertionError))
  | assertError {heap reached stack layout} {frame : Frame layout} {test next error} :
      EvaluatesIn globals frame heap test (.error error reached) →
      StepWith table globals builder (.running heap frame (.assert test next) stack)
        (fail reached stack error).1 (fail reached stack error).2
  | assertFreevarsTrue {heap stack layout} {frame : Frame layout} {test next} :
      test.evalIn table globals heap frame = .ok true →
      StepWith table globals builder (.running heap frame (.assertFreevars test next) stack)
        none (.running heap frame next stack)
  | assertFreevarsFalse {heap stack layout} {frame : Frame layout} {test next} :
      test.evalIn table globals heap frame = .ok false →
      StepWith table globals builder (.running heap frame (.assertFreevars test next) stack)
        none (.delivering heap stack (.error .assertionError))
  | assertFreevarsError {heap stack layout} {frame : Frame layout} {test next error} :
      test.evalIn table globals heap frame = .error error →
      StepWith table globals builder (.running heap frame (.assertFreevars test next) stack)
        (failFreevars heap stack error).1 (failFreevars heap stack error).2
  | assertCellvarsTrue {heap stack layout} {frame : Frame layout} {test next} :
      test.evalIn table globals heap frame = .ok true →
      StepWith table globals builder (.running heap frame (.assertCellvars test next) stack)
        none (.running heap frame next stack)
  | assertCellvarsFalse {heap stack layout} {frame : Frame layout} {test next} :
      test.evalIn table globals heap frame = .ok false →
      StepWith table globals builder (.running heap frame (.assertCellvars test next) stack)
        none (.delivering heap stack (.error .assertionError))
  | assertCellvarsError {heap stack layout} {frame : Frame layout} {test next error} :
      test.evalIn table globals heap frame = .error error →
      StepWith table globals builder (.running heap frame (.assertCellvars test next) stack)
        (failCellvars heap stack error).1 (failCellvars heap stack error).2
  | assertCodeNamesTrue {heap stack layout} {frame : Frame layout} {test next} :
      test.evalIn table globals heap frame = .ok true →
      StepWith table globals builder (.running heap frame (.assertCodeNames test next) stack)
        none (.running heap frame next stack)
  | assertCodeNamesFalse {heap stack layout} {frame : Frame layout} {test next} :
      test.evalIn table globals heap frame = .ok false →
      StepWith table globals builder (.running heap frame (.assertCodeNames test next) stack)
        none (.delivering heap stack (.error .assertionError))
  | assertCodeNamesError {heap stack layout} {frame : Frame layout} {test next error} :
      test.evalIn table globals heap frame = .error error →
      StepWith table globals builder (.running heap frame (.assertCodeNames test next) stack)
        (failCodeNames heap stack error).1 (failCodeNames heap stack error).2
  | defineClass {heap stack layout} {frame : Frame layout} {plan next destination} :
      StepWith table globals builder (.running heap frame (.defineClass destination plan next) stack)
        (afterClass builder globals heap frame destination plan next stack).1
        (afterClass builder globals heap frame destination plan next stack).2
  | mutate {heap stack layout} {frame : Frame layout} {mutation next} :
      StepWith table globals builder (.running heap frame (.mutate mutation next) stack)
        (afterMutation globals heap frame mutation next stack).1
        (afterMutation globals heap frame mutation next stack).2
  | tryExcept {heap stack layout} {frame : Frame layout} {plan next} :
      StepWith table globals builder (.running heap frame (.tryExcept plan next) stack)
        (afterTry (Try.run (tryOperations globals) (heap, frame) plan) next stack).1
        (afterTry (Try.run (tryOperations globals) (heap, frame) plan) next stack).2
  | call {heap reached stack layout} {frame : Frame layout} {callee arguments continuation value values active} :
      InputsIn globals frame heap callee arguments (.ok (value, values) reached) →
      Dispatch.Dispatches table values reached ⟨layout, frame, continuation⟩ stack value active →
      StepWith table globals builder (.running heap frame (.invoke callee arguments continuation) stack)
        (some (.enter value)) (enter active)
  | nativeCall {heap reached stack layout} {frame : Frame layout} {callee arguments continuation values native} :
      InputsIn globals frame heap callee arguments (.ok (NativeCallable.value native, values) reached) →
      StepWith table globals builder (.running heap frame (.invoke callee arguments continuation) stack)
        (invokeNative table reached ⟨layout, frame, continuation⟩ stack values native).1
        (invokeNative table reached ⟨layout, frame, continuation⟩ stack values native).2
  | callError {heap reached stack layout} {frame : Frame layout} {callee arguments continuation error} :
      InputsIn globals frame heap callee arguments (.error error reached) →
      StepWith table globals builder (.running heap frame (.invoke callee arguments continuation) stack)
        (fail reached stack error).1 (fail reached stack error).2
  | rejected {heap reached stack layout} {frame : Frame layout} {callee arguments continuation value values error} :
      InputsIn globals frame heap callee arguments (.ok (value, values) reached) → Rejects table values reached value error →
      StepWith table globals builder (.running heap frame (.invoke callee arguments continuation) stack)
        (failDispatch reached stack error).1 (failDispatch reached stack error).2
  | complete (heap : Heap) (result : Result) :
      StepWith table globals builder (.delivering heap [] result) (some (.complete result)) (.finished heap result)
  | resume (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack) (result : Result) :
      StepWith table globals builder (.delivering heap (caller :: stack) result) (some (.resume result))
        (.receiving heap caller stack result)
  | receive {heap caller stack value slot body transition} :
      caller.continuation = some (.store slot, body) →
      Stores heap caller.frame slot value body stack transition →
      StepWith table globals builder (.receiving heap caller stack (.ok value)) transition.1 transition.2
  | receiveDiscard {heap caller stack value body} :
      caller.continuation = some (.discard, body) →
      StepWith table globals builder (.receiving heap caller stack (.ok value)) none
        (.running heap caller.frame body stack)
  | receiveReturn {heap caller stack value} :
      caller.continuation = none →
      StepWith table globals builder (.receiving heap caller stack (.ok value)) none (.delivering heap stack (.ok value))
  | receiveInitializer {heap caller stack value instanceValue destination body} :
      caller.continuation = some (.initializer instanceValue destination, body) →
      StepWith table globals builder (.receiving heap caller stack (.ok value))
        (receiveInitializer heap caller stack instanceValue destination body value).1
        (receiveInitializer heap caller stack instanceValue destination body value).2
  | receiveError (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack) (error : RuntimeError) :
      StepWith table globals builder (.receiving heap caller stack (.error error)) none (.delivering heap stack (.error error))

abbrev StepIn (table : CodeTable) (globals : GlobalLookup) := StepWith table globals .missing

def observes : State → Result → Prop
  | .finished _ result, observed => result = observed
  | _, _ => False

def labelledWith (table : CodeTable) (globals : GlobalLookup) (builder : Class.Builder) : Semantics.Operational.Labelled State Event Result where
  step := StepWith table globals builder
  observe source outcome := ∃ result, observes source result ∧ outcome = .returned result

abbrev labelledIn (table : CodeTable) (globals : GlobalLookup) := labelledWith table globals .missing

abbrev Operand.eval := @Operand.evalIn layout emptyGlobals
abbrev evalArguments := @evalArgumentsIn layout emptyGlobals
abbrev evalCall := @evalCallIn layout emptyGlobals
abbrev Evaluates := @EvaluatesIn layout emptyGlobals
abbrev Arguments := @ArgumentsIn layout emptyGlobals
abbrev Inputs := @InputsIn layout emptyGlobals
abbrev Step (table : CodeTable) := StepIn table emptyGlobals
abbrev advance (table : CodeTable) := advanceIn table emptyGlobals
abbrev runPrefix (table : CodeTable) := runPrefixIn table emptyGlobals
abbrev labelled (table : CodeTable) := labelledIn table emptyGlobals

end Silmaril.Languages.Python.Core.Closure.Executor
