module

public import Silmaril.Languages.Python.Core.Closure.Class.Prepared.Defs
public import Silmaril.Languages.Python.Core.Closure.ClassMethod.Defs
public import Silmaril.Languages.Python.Core.Closure.ColdPackage.Defs
public import Silmaril.Languages.Python.Core.Closure.Dispatch.Defs
public import Silmaril.Languages.Python.Core.Closure.Iterator.Defs
public import Silmaril.Languages.Python.Core.Closure.Iterator.RangeCursor.Defs
public import Silmaril.Languages.Python.Core.Closure.Try.Finally.Defs
public import Silmaril.Languages.Python.Core.Closure.TupleEquality.Defs
public import Silmaril.Languages.Python.Core.ExecText.Defs
public import Silmaril.Languages.Python.Core.Text.Rsplit.Defs
public import Silmaril.Languages.Python.Core.Closure.ListSlice.Defs
public import Silmaril.Languages.Python.Core.Text.Slice.Defs
public import Silmaril.Languages.Python.Core.Bytes.Defs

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
  | atom (value : Core.Module.Dictionary.Atom)
  | nullaryCall (callee : NameRead layout)

/-- Check that a literal is absent from the receiver's profiled cell tuple. -/
structure CellvarsTest (layout : Layout) where
  receiver : NameRead layout
  needle : List UInt32

/-- Check membership in the CPython 3.13.5 exec, optimize=0 name tuple. -/
structure CodeNamesTest (layout : Layout) where
  receiver : NameRead layout
  needle : List UInt32

/-- Each field is read through the module object reached by the previous read. -/
structure LocalModulePath (layout : Layout) where
  receiver : NameRead layout
  fields : List String

/-- A linked child carries its immutable manifest payload. The reached heap
records its publication independently of consumer global bindings. -/
structure LocalModuleChild where
  parentName : String
  fullName : String
  parent : Option (LocalModule × Bool)
  child : Option LocalModule

inductive LocalModuleRead (layout : Layout) where
  | resolve (requested : String) (entry : Option LocalModule)
  | resolveChild (link : LocalModuleChild) (bindLeaf : Bool)
  | resolveCold (plan : ColdPackage.Plan)
  | member (receiver : NameRead layout) (field : String) (fromImport : Bool)
  | path (read : LocalModulePath layout)
  | identity (left right : LocalModulePath layout) (negated : Bool)

/-- The tuple display is private to this call, not a general tuple of classes.
`assertion` records the two operands preceding the constructor's three inputs
when the stock assertion helper is the outer callable. -/
structure StockTypeCall (layout : Layout) where
  callee : NameRead layout
  assertion : Option (NameRead layout × NameRead layout)
  name : TupleItem layout
  bases : Sum (List (TupleItem layout)) (TupleItem layout)
  namespaceArg : Sum (List Core.Module.Dictionary.Entry) (TupleItem layout)

structure ExplicitTypeNew (layout : Layout) where
  receiver : NameRead layout
  metaclass : NameRead layout
  name : NameRead layout
  bases : NameRead layout
  namespaceArg : NameRead layout

inductive Operand (layout : Layout) where
  | explicitRangeList (inputs : List Int)
  | explicitRangeListStop (stop : String)
  | rangeStop (stop : String)
  | identityGenerator (source : Slot layout)
  | storeDictionaryLoopItem (receiver : String) (index : Slot layout) (source : GlobalTupleItem)
  | preparedClassBody (receiver : NameRead layout) (plan : Class.Prepared.Plan)
  | explicitTypeNew (call : ExplicitTypeNew layout)
  | stockTypeCall (call : StockTypeCall layout)
  | localModuleRead (operation : LocalModuleRead layout)
  | classObservation (operation : Class.Observation)
  | literal (value : Value)
  | read (slot : Slot layout)
  | readGlobal (name : String)
  | intDivMod (op : IntDivModOp) (numerator divisor : Int)
  | dictionaryGet (test : Core.Module.Dictionary.Get)
  | sequenceIndex (receiver index : Operand layout)
  | listIntIndex (receiver : String) (index : Int)
  | tupleIndex (receiver index : Operand layout)
  | closureIndex (receiver index : Operand layout)
  | checkUnpack (source : NameRead layout) (expected : Nat)
  | textIndex (receiver : Core.Text) (index : Int)
  | textPartition (reverse : Bool) (receiver : Core.Text) (separator : Operand layout)
  | textRsplit (plan : Core.Text.Rsplit.Plan)
  | exactBytes (expression : Core.Bytes.Expr)
  | exactBytesTest (test : Core.Bytes.Test)
  | flatListSliceChain (plan : ListSlice.Chain)
  | stockEquality (negated : Bool) (left right : Operand layout)
  | shortCircuit (isOr : Bool) (left right : Operand layout)
  | listPairTuple (left right : Operand layout)
  | dictionaryTuple (members : List (Slot layout))
  | checkedTruth (negated : Bool) (operand : Operand layout)
  | dictionaryMembership (negated : Bool) (key receiver : Operand layout)
  | stockNot (operand : Operand layout)
  | readStockClass (receiver : NameRead layout)
  | classIs (receiver expected : NameRead layout)
  /-- Exact named object identity, originally limited to class values. -/
  | classValueIs (left right : NameRead layout)
  | isNone (value : NameRead layout)
  | instanceDictionary (receiver : NameRead layout)
  | readAttribute (receiver : NameRead layout) (field : String)
  | readReceiverAttribute (receiver : Operand layout) (field : String)
  | dictionaryDisplay (entries : List Core.Module.Dictionary.Entry)
  | computedDictionary (items : List (NameRead layout))
  | stockObjectNe (left right : NameRead layout)
  | stockTypeNe (callee actual expected : NameRead layout)
  | preparedCall (callee : NameRead layout) (arguments : List (PreparedArgument layout))
  | tupleLen (callee actual : NameRead layout)
  | classTest (callee : NameRead layout) (subject : PreparedArgument layout)
      (classInfo : List (PreparedArgument layout))
  | intTrueDiv (numerator divisor : Int)
  | floatDiv (operands : Core.Binary64.FloatOperands)
  | floatDivMod (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands)
  | mixedAdd (integer : Int) (floating : Silmaril.Numeric.Ieee754.F64.Finite)
  | floatAdd (left right : Silmaril.Numeric.Ieee754.F64.Finite)
  | floatSub (operands : Core.Binary64.FloatOperands)
  | floatMul (operands : Core.Binary64.FloatOperands)
  | eqInt (left : NameRead layout) (right : Int)
  | greaterInt (value : TupleItem layout) (threshold : Int)
  | eqText (left : NameRead layout) (right : Core.Text)
  | scalarEquality (left right : NameRead layout)
  | dictionaryEquality (left right : NameRead layout)
  | binaryInt (op : IntegerOp) (left right : Operand layout)
  | augmentName (op : IntegerAugment) (left right : TupleItem layout)
  | augment (op : IntegerAugment) (left right : Slot layout)
  | tuple (items : List (TupleItem layout))
  | trackedTuple (items : List (TupleItem layout)) (origin : Bool)
  | argumentTuple (items : List (TupleItem layout))
  | assertionTuple (items : List (TupleItem layout))
  | nestedListDisplay (items : List (ListDisplayItem (TupleItem layout)))
  | flatListEqual (left right : Operand layout)
  | flatListCall (method : FlatListMethod) (receiver argument : Operand layout)
  | flatListDisplay (items : List (TupleItem layout))
  | setAlgebra (operator : Core.Module.StockSet.Algebra) (left right : NameRead layout)
  | setDisplay (items : List (Core.Module.Dictionary.UpdateItem (TupleItem layout)))
  | updateSequence (value : Core.Module.Dictionary.UpdateSequence (TupleItem layout))
  | textSlice (receiver : Core.Text) (bounds : Core.SliceBounds)
  | closure (code : CodeRef) (select : Fin code.layout.captures → CaptureSlot layout)

abbrev Operand.addInt {layout : Layout} := @Operand.binaryInt layout .add

/-- Suspended operands of an exact-integer return expression. The right
call is a lexical slot, not an already selected callback. -/
inductive IntReturnStage (layout : Layout) where
  | left (right : Sum Int (Fin layout.captures))
  | right (left : Value)

inductive Destination (layout : Layout) where
  | store (slot : Slot layout)
  | discard
  /-- Check a successful call result against an already evaluated stock literal. -/
  | assertEqual (expected : Value)
  | intReturn (operator : IntegerAugment) (stage : IntReturnStage layout)
  | initializer (instanceValue : LinkedInstance) (destination : Option (Destination layout))
  | intNew (destination : Option (Destination layout))
  | protectedCall (plan : Try.Plan layout (Operand layout) (NameRead layout))

/-- A body ends in a return or a final call. Continuing calls can store
or discard their returned value. -/
inductive Body (layout : Layout) where
  | ret (value : Operand layout)
  | store (destination : Slot layout) (value : Operand layout) (next : Body layout)
  | storeGlobal (name : String) (value : Operand layout) (next : Body layout)
  | storeDictionary (destination : Fin layout.locals) (entries : List Core.Module.Dictionary.Entry) (next : Body layout)
  | assert (test : Operand layout) (next : Body layout)
  | assertFreevars (test : FreevarsTest layout) (next : Body layout)
  | assertCellvars (test : CellvarsTest layout) (next : Body layout)
  | assertCodeNames (test : CodeNamesTest layout) (next : Body layout)
  | defineClass (destination : Slot layout) (plan : Class.Plan layout (Operand layout)) (next : Body layout)
  | mutate (mutation : Class.Mutation (Operand layout)) (next : Body layout)
  | tryExcept (plan : Try.Plan layout (Operand layout) (NameRead layout)) (next : Body layout)
  /-- Shared cursor for straight-line cleanup and bare recovery; both unwind through this step. -/
  | tryFinally (cursor : Try.Finally.Cursor layout (Operand layout)) (next : Body layout)
  | tryClass (destination : Fin layout.locals) (classPlan : Class.FixedPlan layout (Operand layout))
      (plan : Try.Plan layout (Operand layout) (NameRead layout)) (next : Body layout)
  | tryCall (callee : Operand layout) (plan : Try.Plan layout (Operand layout) (NameRead layout))
      (next : Body layout)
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

/-- Resume the ordinary stock comparison without a synthetic local slot. -/
def Body.checkReturnedEquality {layout : Layout} (value expected : Value) (next : Body layout) : Body layout :=
  .assert (.stockEquality false (.literal value) (.literal expected)) next

/-- The arithmetic continuation owns the return; its ordinary body tail
is not entered. No scratch Python local or cell is needed. -/
def Body.returnCapturedInt {layout : Layout} (operator : IntegerAugment)
    (first : Fin layout.captures) (right : Sum Int (Fin layout.captures)) : Body layout :=
  .callTo (.intReturn operator (.left right)) (.read (.capture first)) [] (.ret (.literal .none))

/-- Save the actual left result until the right call completes. In
particular, a right callback fault wins over unsupported arithmetic. -/
def resumeIntReturn {layout : Layout} (operator : IntegerAugment) (stage : IntReturnStage layout)
    (value : Value) : Except Failure (Sum (Body layout) Value) :=
  match stage with
  | .left (.inl right) => (operator.eval value (.int right)).map Sum.inr
  | .left (.inr slot) => .ok (.inl
    (.callTo (.intReturn operator (.right value)) (.read (.capture slot)) [] (.ret (.literal .none))))
  | .right left => (operator.eval left value).map Sum.inr

/-- Keep the constructor's original continuation while the initializer
runs as an ordinary Python frame. -/
def initializerCaller (caller : Call.Saved Continuation) (instanceValue : LinkedInstance) :
    Call.Saved Continuation :=
  { caller with continuation :=
      match caller.continuation with
      | some (destination, body) => some (.initializer instanceValue (some destination), body)
      | none => some (.initializer instanceValue none, .ret (.literal .none)) }

def intNewCaller (caller : Call.Saved Continuation) : Call.Saved Continuation :=
  { caller with continuation :=
      match caller.continuation with
      | some (destination, body) => some (.intNew (some destination), body)
      | none => some (.intNew none, .ret (.literal .none)) }

def afterInitializerCaller (caller : Call.Saved Continuation) (destination : Option (Destination caller.layout))
    (body : Body caller.layout) : Call.Saved Continuation :=
  { caller with continuation := destination.map fun target => (target, body) }

/-- A result boundary separate from the dispatcher: pre-entry failures
and results from a callee both reach the same handlers. -/
def protectedCaller {layout : Layout} (frame : Frame layout) (plan : Try.Plan layout (Operand layout) (NameRead layout))
    (next : Body layout) : Call.Saved Continuation :=
  ⟨layout, frame, some (.protectedCall plan, next)⟩

abbrev Stack := List (Call.Saved Continuation)
abbrev CodeTable := Dispatch.CodeTable Body

inductive Fault where
  | danglingCell (identity : CellId)
  | unsupportedTupleElement
  | unsupportedFloatOperand
  | unsupportedDictionaryOperand
  | unsupportedStockClassReceiver
  | unsupportedClosureReceiver
  | invalidClosureTuple
  | unsupportedEqualityOperands
  | unsupportedStockComparisonOperands
  | unsupportedAugmentedAssignment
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
    match heap.lookupGlobal globals name with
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
  | .generatorFunction _ | .classMethod _ | .classMethodAccess _ | .closureTuple _ | .closureCell _ | .closureTupleData _
  | .localModule _ | .int _ | .bool _ | .none | .float64 _ | .text _ | .bytes _ | .exceptionClass _ | .exceptionTypeTuple _ | .updateSequence _ | .flatList _ | .flatListData .. | .nestedListData .. | .dictionaryView _ | .dictionaryViewData .. | .stockSet _ | .stockSetData _ | .exceptionInstance _ | .tuple _ | .functionTuple .. | .tupleObject _ | .collectedTuple _ | .listPairTuple _ | .assertionTuple _
  | .tupleIterator _ | .listIterator _ | .tupleIteratorData _ | .listIteratorData _
  | .rangeRef .. | .rangeState .. | .liveIterator _ | .liveIteratorData _ => .error .nonFunction
  | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObjectClass | .stockTypeClass | .stockObject _
  | .linkedClass _ | .linkedInstance _ | .boundMethod _ | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockBuiltin _ | .stockStrClass | .stockBoolClass | .stockListClass | .stockDictClass | .stockSetClass | .assertInHelper | .assertNotInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaisesHelper _ => .error .nonFunction

abbrev readFreevars := readMetadata .freevars
abbrev readCellvars := readMetadata .cellvars
abbrev readCodeNames := readMetadata .codeNames

def MetadataField.contains (field : MetadataField) (table : CodeTable) (value : Value)
    (needle : List UInt32) : Except MetadataFailure Bool := do
  let names ← readMetadata field table value
  return names.any fun name => name.toList.map Char.val == needle

def MetadataField.evalIn (field : MetadataField) (receiver : NameRead layout) (needle : List UInt32)
    (expected : Bool) (table : CodeTable) (globals : GlobalLookup) (heap : Heap) (frame : Frame layout) :
    Except MetadataFailure Bool := do
  let value ← (receiver.evalIn globals heap frame).mapError FreevarsFailure.read
  let found ← field.contains table value needle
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

/-- Read the reached operand once before comparing it with an exact integer.
A failed lookup keeps its fault; non-integer comparison is outside this profile. -/
def evalGreaterInt (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (item : TupleItem layout) (threshold : Int) : Except Failure Value := do
  let .int value ← TupleItem.evalIn globals heap frame item | throw .unsupportedPreparedCall
  return .bool (decide (threshold < value))

/-- Read the old binding first and read the right operand once. The exact
integer check follows both reads; the enclosing store commits on success. -/
def evalNameAugmentIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (op : IntegerAugment) (left right : TupleItem layout) : Except Failure Value := do
  let saved ← TupleItem.evalIn globals heap frame left
  let operand ← TupleItem.evalIn globals heap frame right
  op.eval saved operand

/-- Resolve every reached item in order. The scalar profile check follows
successful reads, so an earlier non-scalar value does not mask a later read error. -/
def evalTupleContentsIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (items : List (TupleItem layout)) : Except Failure (List Core.Module.TupleDispatch.Element) :=
  assembleFlatTuple (TupleItem.evalIn globals heap frame) Value.tupleElement? .unsupportedTupleElement items

def evalTupleIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (items : List (TupleItem layout)) : Except Failure Value :=
  match items.mapM (TupleItem.evalIn globals heap frame) with
  | .error error => .error error
  | .ok values =>
    match values.mapM Value.tupleElement? with
    | some contents => .ok (.tuple contents)
    | none => (Value.functionTuple? values).elim (.error .unsupportedTupleElement) .ok

def evalArgumentTupleIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (items : List (TupleItem layout)) : Except Failure Value := do
  let values ← items.mapM (TupleItem.evalIn globals heap frame)
  Value.preparedTuple values

def evalUpdateSequenceIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (value : Core.Module.Dictionary.UpdateSequence (TupleItem layout)) : Except Failure Value :=
  (value.prepare (TupleItem.evalIn globals heap frame) Value.tupleElement? .unsupportedTupleElement).map
    .updateSequence

/-- The heap presentations share operand preparation and checked writes. -/
structure Preparation (H : Type) where
  project : H → Heap
  allocate : H → Value → H
  reserveEmpty : H → H
  write : H → CellId → Value → Option H
  callStockObject : H → Nat → EStateM.Result Failure H Value

def Preparation.ordinary : Preparation Heap where
  project := id
  allocate heap value := (heap.allocate value).2
  reserveEmpty heap := heap.reserve 1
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
  if definition.emptyStrProfile && arity != 0 then .error .unsupportedPreparedCall heap else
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

def preparedClassBodyInputs (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (receiver : NameRead layout) : Except Failure (Core.Module.Dictionary.Object × Class.Prepared.Entries) := do
  let .dictionary object ← receiver.evalIn globals heap frame | throw .unsupportedClass
  let some entries := heap.namespaceDictionaryEntries? object | throw .unsupportedClass
  unless Class.Prepared.validSpace entries do throw .unsupportedClass
  return (object, entries)

/-- Commit completed writes even when a later body read raises. There are no
callbacks or other operations interleaving this checked scalar body. -/
def finishPreparedClassBody {H : Type} (ops : Preparation H) (heap : H)
    (object : Core.Module.Dictionary.Object) (before after : Class.Prepared.Entries)
    (result : Except Failure Unit) : EStateM.Result Failure H Value :=
  let outcome := result.map fun _ => Value.dictionary object
  if before == after then withHeap heap outcome else
    match applyHeapUpdateWith ops heap ⟨⟨object.address⟩, namespaceDictionaryData after, none⟩ with
    | .error failure reached => .error failure reached
    | .ok _ reached => withHeap reached outcome

def evalPreparedClassBody {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (heap : H) (receiver : NameRead layout) (plan : Class.Prepared.Plan) : EStateM.Result Failure H Value :=
  match preparedClassBodyInputs globals (ops.project heap) frame receiver with
  | .error failure => .error failure heap
  | .ok (object, before) =>
    match plan.run ((ops.project heap).lookupGlobal globals) before with
    | .ok _ after => finishPreparedClassBody ops heap object before after (.ok ())
    | .error failure after => finishPreparedClassBody ops heap object before after (.error failure)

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

/-- A qualified module reference can first enter the checked heap only
after a successful child import. Other references to that module, such as
captured aliases, carry the same manifest entry. -/
def loadedLocalModule? (heap : Heap) (name : String) : Option LocalModule :=
  (List.range heap.next).findSome? fun address =>
    match heap.contents address with
    | some (.localModule value) => if value.name == name then some value else none
    | _ => none

def missingLocalModule (name : String) (suffix : String := "") : Failure :=
  .defined (.raisedInstance (.message .moduleNotFoundError
    (Core.Text.ofString (s!"No module named '{name}'" ++ suffix))))

def LocalModuleChild.resolve (link : LocalModuleChild) : Except Failure (LocalModule × LocalModule) := do
  let some (parent, isPackage) := link.parent | throw (missingLocalModule link.parentName)
  if !isPackage then
    throw (missingLocalModule link.fullName s!"; '{link.parentName}' is not a package")
  let some child := link.child | throw (missingLocalModule link.fullName)
  return (parent, child)

/-- Audited class exports of the canonical, initialized CPython 3.13.5 module. -/
def stockTypesExport? : String → Option StockBuiltin
  | "GeneratorType" => some .generatorType
  | "BuiltinFunctionType" | "BuiltinMethodType" => some .builtinFunctionType
  | "TracebackType" => some .tracebackType
  | "CodeType" => some .codeType
  | "FrameType" => some .frameType
  | "FunctionType" => some .functionType
  | "MethodType" => some .methodType
  | "CellType" => some .cellType
  | _ => none

/-- The exact stock class tokens admitted by the checked qualified identity read. -/
def stockTypesClassIdentity? : Value → Option StockBuiltin
  | .stockBuiltin kind =>
    match kind with
    | .generatorType | .builtinFunctionType | .tracebackType | .codeType | .frameType
    | .functionType | .methodType | .cellType => some kind
    | _ => none
  | _ => none

def readLocalModuleMember (heap : Heap) (receiver : Value) (field : String)
    (fromImport : Bool) : Except Failure Value := do
  let .localModule value := receiver | throw .unsupportedPreparedCall
  if value.provenance == .stockTypes3135 then
    unless value == LocalModule.stockTypes3135 && !fromImport do throw .unsupportedPreparedCall
    if let some kind := stockTypesExport? field then return .stockBuiltin kind
    -- `_g` is deleted by the audited initializer; its fallback raises AttributeError.
    if field == "_g" then
      throw (.defined (.raisedInstance (.message .attributeError
        (Core.Text.ofString "module 'types' has no attribute '_g'"))))
    throw .unsupportedPreparedCall
  if let some child := loadedLocalModule? heap (value.name ++ "." ++ field) then
    return .localModule child
  match value.exports.lookup field with
  | some exported => return Value.ofTupleElement exported
  | none =>
    let (kind, message) := if fromImport then
      (ExceptionClass.importError, s!"cannot import name '{field}' from '{value.name}' ({value.origin})")
    else (ExceptionClass.attributeError, s!"module '{value.name}' has no attribute '{field}'")
    throw (.defined (.raisedInstance (.message kind (Core.Text.ofString message))))

def LocalModulePath.evalIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (read : LocalModulePath layout) : Except Failure Value := do
  let first ← read.receiver.evalIn globals heap frame
  read.fields.foldlM (fun receiver field => readLocalModuleMember heap receiver field false) first

def coldLoad (heap : Heap) (plan : ColdPackage.Plan) : Except Failure (LocalModule × Option LocalModule) :=
  if let some cached := loadedLocalModule? heap plan.parentName then return (cached, none)
  else
    match plan.initialize with
    | .error (.missingParentMember name) _ =>
      throw (.defined (.raisedInstance (.message .importError (Core.Text.ofString
        (s!"cannot import name '{name}' from partially initialized module '{plan.parentName}' " ++
          s!"(most likely due to a circular import) ({plan.parentOrigin})")))))
    | .error (.missingChildName name) _ => throw (.defined (.nameError name))
    | .error .assertion _ => throw (.defined .assertionError)
    | .error .invalidState _ => throw .unsupportedPreparedCall
    | .ok () reached =>
      let exports (bindings : Option ColdPackage.Bindings) :=
        (bindings.getD []).map fun (name, value) => (name, Core.Module.TupleDispatch.Element.int value)
      return (⟨plan.parentName, plan.parentOrigin, exports reached.parent, .local⟩,
        some ⟨plan.fullChild, plan.childOrigin, exports reached.child, .local⟩)

def LocalModuleRead.evalIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout) :
    LocalModuleRead layout → Except Failure Value
  | .resolve requested entry =>
    match entry with
    | some value => .ok (.localModule value)
    | none => .error (missingLocalModule requested)
  | .resolveChild link bindLeaf =>
    link.resolve.map fun (parent, child) => .localModule (if bindLeaf then child else parent)
  | .resolveCold plan => (coldLoad heap plan).map fun (parent, _) => .localModule parent
  | .member receiver field fromImport => do
    let value ← receiver.evalIn globals heap frame
    readLocalModuleMember heap value field fromImport
  | .path read => read.evalIn globals heap frame
  | .identity left right negated => do
    let lhs ← left.evalIn globals heap frame
    let rhs ← right.evalIn globals heap frame
    match lhs, rhs with
    | .localModule first, .localModule second => return .bool ((decide (first = second)) != negated)
    | _, _ =>
      let some first := stockTypesClassIdentity? lhs | throw .unsupportedEqualityOperands
      let some second := stockTypesClassIdentity? rhs | throw .unsupportedEqualityOperands
      return .bool ((first == second) != negated)

def LocalModuleRead.prepareWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (frame : Frame layout) (heap : H) : LocalModuleRead layout → EStateM.Result Failure H Value
  | .resolveChild link bindLeaf =>
    match link.resolve with
    | .error failure => .error failure heap
    | .ok (parent, child) =>
      let reached := if (loadedLocalModule? (ops.project heap) child.name).isSome then heap
        else ops.allocate heap (.localModule child)
      .ok (.localModule (if bindLeaf then child else parent)) reached
  | .resolveCold plan =>
    match coldLoad (ops.project heap) plan with
    | .error failure => .error failure heap
    | .ok (parent, none) => .ok (.localModule parent) heap
    | .ok (parent, some child) =>
      .ok (.localModule parent) (ops.allocate (ops.allocate heap (.localModule parent)) (.localModule child))
  | operation => withHeap heap (operation.evalIn globals (ops.project heap) frame)

/-- Read the tuple installed on this actual function, not the capture layout
or the values currently held by its cells. -/
def readFunctionClosure (heap : Heap) : Value → Except Failure Value
  | .function fn => do
    if fn.code.layout.captures = 0 then
      if fn.closureTuple.isNone then return .none else throw .invalidClosureTuple
    unless fn.code.layout.captures = 1 do throw .unsupportedClosureReceiver
    let some identity := fn.closureTuple | throw .invalidClosureTuple
    if heap.closureCells? identity = some fn.captures.toList then return .closureTuple identity
    throw .invalidClosureTuple
  | receiver =>
    let kind := match receiver with
      | .int _ => some "int"
      | .bool _ => some "bool"
      | .none => some "NoneType"
      | _ => none
    match kind with
    | some name => .error (.defined (.raisedInstance (.message .attributeError
        (Core.Text.ofString s!"'{name}' object has no attribute '__closure__'"))))
    | none => .error .unsupportedClosureReceiver

def readValueAttribute (heap : Heap) (receiver : Value) (field : String) : Except Failure Value :=
  if let .localModule _ := receiver then readLocalModuleMember heap receiver field false
  else if field = "__closure__" then readFunctionClosure heap receiver
  else if field = ClassMethod.getAttribute then ClassMethod.selectGet heap receiver
  else if field = Iterator.nextAttribute then Iterator.bindNext heap receiver
  else if field = Exception.contextAttribute then Exception.readContext heap receiver
  else
    match receiver, Core.Module.Dictionary.method? field with
    | .dictionary object, some method =>
      if (heap.dictionaryEntries? object).isSome then .ok (.boundDictionary method object)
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
  | .ok (.reuseList identity) => .ok (.listIterator identity) heap
  | .ok (.allocateList receiver) =>
    let identity : CellId := ⟨(ops.project heap).next⟩
    .ok (.listIterator identity) (ops.allocate heap (.listIteratorData (.active receiver 0)))
  | .ok (.advanceList identity cursor item) =>
    match ops.write heap identity (.listIteratorData cursor) with
    | none => .error .unsupportedPreparedCall heap
    | some reached =>
      match item with
      | some value => .ok value.value reached
      | none => .error (.defined (.raisedInstance (.empty .stopIteration))) reached
  | .ok (.allocateRange cursor) =>
    let identity : CellId := ⟨(ops.project heap).next⟩
    .ok (.rangeRef .iterator identity) (ops.allocate heap (.rangeState .iterator cursor))
  | .ok (.reuseRange identity) => .ok (.rangeRef .iterator identity) heap
  | .ok (.advanceRange identity item cursor) =>
    match ops.write heap identity (.rangeState .iterator cursor) with
    | some reached => .ok (.int item) reached
    | none => .error .unsupportedPreparedCall heap
  | .ok (.allocateLive cursor) =>
    let identity : CellId := ⟨(ops.project heap).next⟩
    .ok (.liveIterator identity) (ops.allocate heap (.liveIteratorData cursor))
  | .ok (.reuseLive identity) => .ok (.liveIterator identity) heap
  | .ok (.advanceLive identity cursor item) =>
    match ops.write heap identity (.liveIteratorData cursor) with
    | none => .error .unsupportedPreparedCall heap
    | some reached => match item with
      | some point => .ok (Value.ofTupleElement point) reached
      | none => .error (.defined (.raisedInstance (.empty .stopIteration))) reached
  | .ok (.failLive identity cursor error) =>
    match ops.write heap identity (.liveIteratorData cursor) with
    | none => .error .unsupportedPreparedCall heap
    | some reached => .error (.defined error) reached
  | .ok (.allocateRangeGenerator cursor) =>
    let iterator : CellId := ⟨(ops.project heap).next⟩
    let acquired := ops.allocate heap (.rangeState .iterator cursor)
    let generator : CellId := ⟨(ops.project acquired).next⟩
    .ok (.liveIterator generator) (ops.allocate acquired (.liveIteratorData (.rangeGenerator iterator none)))
  | .ok (.yieldRangeGenerator generator iterator next value) =>
    match ops.write heap iterator (.rangeState .iterator next) with
    | none => .error .unsupportedPreparedCall heap
    | some pulled =>
      match ops.write pulled generator (.liveIteratorData (.rangeGenerator iterator (some value))) with
      | none => .error .unsupportedPreparedCall pulled
      | some suspended => .ok (.int value) suspended

/-- The saved receiver is checked against the reached heap. Arity is decided
after argument evaluation and before any dictionary write. -/
def prepareBoundDictionaryClear (heap : Heap) (object : Core.Module.Dictionary.Object)
    (arity : Nat) : Except Failure Class.HeapUpdate :=
  if (heap.dictionaryEntries? object).isNone then .error .unsupportedDictionaryOperand
  else if arity = 0 then
    if (heap.dictionaryEntries? object).any (!·.isEmpty) && heap.hasAttachedKeyCursor object then
      .error .unsupportedDictionaryOperand
    else .ok ⟨⟨object.address⟩, .dictionaryData [], none⟩
  else .error (.defined (Class.typeError s!"dict.clear() takes no arguments ({arity} given)"))

/-- Allocate a reference and store its payload at the same fresh address. -/
def allocateReference {H : Type} (ops : Preparation H) (heap : H)
    (reference : CellId → Value) (data : Value) : EStateM.Result Failure H Value :=
  .ok (reference ⟨(ops.project heap).next⟩) (ops.allocate heap data)

/-- Allocate the checked singleton at closure creation. The transport order
of multiple captures is not an observable CPython tuple order. -/
def createClosureWith {H : Type} (ops : Preparation H) (heap : H) (fn : Function) :
    EStateM.Result Failure H Value :=
  if fn.code.layout.captures ≠ 1 then .ok (.function fn) heap
  else if fn.captures.toList.all (fun cell => ((ops.project heap).lookup cell).isSome) then
    allocateReference ops heap (fun identity => .function { fn with closureTuple := some identity })
      (.closureTupleData fn.captures.toList)
  else .error .invalidClosureTuple heap

open Core.Module.TupleDispatch (Element) in/-- Use the existing tuple witness convention. A fresh object's cell stores
its contents, while a closed constant's cell stores its origin descriptor. -/
def allocateTrackedTuple {H : Type} (ops : Preparation H) (heap : H) (origin : Bool)
    (contents : List Element) : EStateM.Result Failure H Value :=
  match contents with
  | [] => .ok (.tuple []) heap
  | _ :: _ =>
    let value := Value.tupleObject ⟨some (ops.project heap).next, contents⟩
    .ok value (ops.allocate heap (if origin then value else .tuple contents))

abbrev AugmentResult := Value ⊕ List Core.Module.TupleDispatch.Element

def augmentTupleLimit : Nat := 4096

def prepareTupleConcat (heap : Heap) (left right : Value)
    (contents : List Core.Module.TupleDispatch.Element) : Except Failure AugmentResult := do
  let some suffix := heap.flatTupleContents? right | do
    let some cls := Class.exactInstanceClass? heap right | throw .unsupportedAugmentedAssignment
    throw (.defined (Class.typeError s!"can only concatenate tuple (not \"{cls.name}\") to tuple"))
  Core.Module.TupleDispatch.concatWith contents suffix (.ok (.inl left)) (.ok (.inl right)) fun lhs rhs =>
    if lhs.length + rhs.length ≤ augmentTupleLimit then .ok (.inr (lhs ++ rhs))
    else .error .unsupportedAugmentedAssignment

def prepareTupleRepeat (heap : Heap) (tuple count : Value)
    (contents : List Core.Module.TupleDispatch.Element) : Except Failure AugmentResult := do
  let some copies := count.asInt? | do
    let some cls := Class.exactInstanceClass? heap count | throw .unsupportedAugmentedAssignment
    throw (.defined (Class.typeError s!"can't multiply sequence by non-int of type '{cls.name}'"))
  unless -(2 ^ 63 : Int) ≤ copies ∧ copies < 2 ^ 63 do
    throw (.defined (.raisedInstance (.message .overflowError
      (Core.Text.ofString "cannot fit 'int' into an index-sized integer"))))
  if contents.isEmpty || copies ≤ 0 then return .inl (.tuple [])
  if copies = 1 then return .inl tuple
  unless contents.length * copies.toNat ≤ augmentTupleLimit do throw .unsupportedAugmentedAssignment
  return .inr (List.replicate copies.toNat contents).flatten

def prepareAugment (heap : Heap) (op : IntegerAugment) (lhs rhs : Value) : Except Failure AugmentResult :=
  match op with
  | .add =>
    match heap.flatTupleContents? lhs with
    | some contents => prepareTupleConcat heap lhs rhs contents
    | none => (op.eval lhs rhs).map .inl
  | .mul =>
    match heap.flatTupleContents? lhs, lhs.asInt?.bind (fun _ => heap.flatTupleContents? rhs) with
    | some contents, _ => prepareTupleRepeat heap lhs rhs contents
    | none, some contents => prepareTupleRepeat heap rhs lhs contents
    | none, none => (op.eval lhs rhs).map .inl
  | _ => (op.eval lhs rhs).map .inl

def evalAugmentWith {H : Type} (ops : Preparation H) (heap : H) (frame : Frame layout)
    (op : IntegerAugment) (left right : Slot layout) : EStateM.Result Failure H Value :=
  let source := ops.project heap
  let checked := do
    let lhs ← frame.read source left
    let rhs ← frame.read source right
    prepareAugment source op lhs rhs
  match checked with
  | .ok (.inl value) => .ok value heap
  | .ok (.inr contents) => allocateTrackedTuple ops heap false contents
  | .error failure => .error failure heap

/-- Read the items once in source order. Only a fresh display can retain
one checked live tuple child; all pre-existing flat paths are unchanged. -/
def evalTrackedTupleContentsIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (items : List (TupleItem layout)) (origin : Bool) : Except Failure (List Core.Module.TupleDispatch.Element) :=
  (items.mapM (TupleItem.evalIn globals heap frame)).bind fun values =>
    match values.mapM Value.tupleElement? with
    | some flat => .ok flat
    | none =>
      if origin then .error .unsupportedTupleElement
      else (TupleEquality.returnContents? heap values).elim (.error .unsupportedTupleElement) .ok

def evalTrackedTupleWith {H : Type} (ops : Preparation H) (heap : H) (globals : GlobalLookup)
    (frame : Frame layout) (items : List (TupleItem layout)) (origin : Bool) : EStateM.Result Failure H Value :=
  match evalTrackedTupleContentsIn globals (ops.project heap) frame items origin with
  | .ok contents => allocateTrackedTuple ops heap origin contents
  | .error failure => .error failure heap

def allocateFlatList {H : Type} (ops : Preparation H) (heap : H)
    (contents : List Core.Module.TupleDispatch.Element) : EStateM.Result Failure H Value :=
  let value := Value.flatList ⟨(ops.project heap).next, contents⟩
  .ok value (ops.allocate heap value)

/-- The reached display is a fresh tuple with two live list identities. Check
both already evaluated operands before reserving its address. -/
def listPairTuple? (heap : Heap) (left right : Value) : Option ListPairTuple :=
  match left, right with
  | .flatList lhs, .flatList rhs =>
    if (heap.flatListContents? lhs).isSome && (heap.flatListContents? rhs).isSome then
      some ⟨⟨heap.next⟩, ⟨lhs.address⟩, ⟨rhs.address⟩⟩
    else none
  | _, _ => none

def finishListPairTuple {H : Type} (ops : Preparation H) (heap : H) (left right : Value) :
    EStateM.Result Failure H Value :=
  match listPairTuple? (ops.project heap) left right with
  | some tuple => .ok (.listPairTuple tuple) (ops.allocate heap (.listPairTuple tuple))
  | none => .error .unsupportedAssertionMessage heap

/-- Evaluate all elements in display order before allocation. Retain live
instance and class identities, not snapshots of mutable namespaces. -/
def prepareAssertionMembers (globals : GlobalLookup) (heap : Heap)
    (frame : Frame layout) (items : List (TupleItem layout)) : Except Failure (List AssertionTupleElement) := do
  let values ← items.mapM (TupleItem.evalIn globals heap frame)
  values.mapM fun
    | .linkedInstance value =>
      if (Class.instanceParts heap value).isOk then .ok (.instanceRef value)
      else .error .unsupportedAssertionMessage
    | .linkedClass value =>
      if (heap.liveClassDefinition value).isSome then .ok (.classRef value.identity)
      else .error .unsupportedAssertionMessage
    | .int value => .ok (.integer value)
    | .bool value => .ok (.boolean value)
    | _ => .error .unsupportedAssertionMessage

def evalAssertionTupleWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (frame : Frame layout) (items : List (TupleItem layout)) (before : H) :
    EStateM.Result Failure H Value :=
  let heap := ops.project before
  match prepareAssertionMembers globals heap frame items with
  | .ok (first :: rest) =>
    let actual := Value.assertionTuple ⟨⟨heap.next⟩, first :: rest⟩
    .ok actual (ops.allocate before actual)
  | .ok [] => .ok (.tuple []) before
  | .error failure => .error failure before

/-- Build a fresh return tuple from the reached locals. Retain the live
mapping reference instead of snapshotting its entries. -/
def prepareDictionaryTuple (heap : Heap) (frame : Frame layout)
    (members : List (Slot layout)) : Except Failure Value := do
  let values ← members.mapM (frame.read heap)
  let some (.dictionary object) := values.getLast? | throw .unsupportedTupleElement
  unless (heap.dictionaryEntries? object).isSome do throw .unsupportedDictionaryOperand
  let some leading := values.dropLast.mapM (fun value =>
    match value with
    | .tuple [] | .tupleObject ⟨none, []⟩ => some CollectedElement.emptyTuple
    | .tupleObject tuple => (heap.flatTupleContents? value).map fun _ => .tupleRef tuple
    | value => value.scalar?.map CollectedElement.scalar) | throw .unsupportedTupleElement
  let entries := leading ++ [.dictionaryRef object]
  let first :: rest := entries | throw .unsupportedTupleElement
  return .collectedTuple ⟨⟨heap.next⟩, first, rest⟩

def evalDictionaryTupleWith {H : Type} (ops : Preparation H) (frame : Frame layout)
    (members : List (Slot layout)) (heap : H) : EStateM.Result Failure H Value :=
  match prepareDictionaryTuple (ops.project heap) frame members with
  | .error error => .error error heap
  | .ok tuple => .ok tuple (ops.allocate heap tuple)

def applyFlatList {H : Type} (ops : Preparation H) (heap : H) :
    Except Failure (List Core.Module.TupleDispatch.Element) → EStateM.Result Failure H Value
  | .ok contents => allocateFlatList ops heap contents
  | .error failure => .error failure heap

/-- Snapshot ordered keys or flat tuple contents after call preparation.
The common allocation rule gives each successful call a fresh list. -/
def prepareStockList {Input : Type} (project : Input → Option Value) (heap : Heap)
    (arguments : List Input) : Except Failure (List Core.Module.TupleDispatch.Element) :=
  match arguments with
  | [] => .ok []
  | [input] =>
    match project input with
    | some (.dictionary receiver) =>
      match heap.dictionaryEntries? receiver with
      | some entries => .ok (entries.map Prod.fst)
      | none => .error .unsupportedDictionaryOperand
    | some (.dictionaryView id) =>
      match heap.dictionaryView? id with
      | some (.keys, receiver) =>
        match heap.dictionaryEntries? receiver with
        | some entries =>
          if entries.length ≤ 64 then .ok (entries.map Prod.fst) else .error .unsupportedPreparedCall
        | none => .error .unsupportedDictionaryOperand
      | _ => .error .unsupportedPreparedCall
    | some (value@(.int _)) | some (value@(.bool _)) | some (value@(.none)) =>
      match Class.valueTypeName heap value with
      | some name => .error (.defined (Class.typeError s!"'{name}' object is not iterable"))
      | none => .error .unsupportedPreparedCall
    | some value => (heap.flatTupleContents? value).elim (.error .unsupportedPreparedCall) .ok
    | none => .error .unsupportedPreparedCall
  | _ => .error (.defined (Class.typeError s!"list expected at most 1 argument, got {arguments.length}"))

def invokeStockList {H Input : Type} (ops : Preparation H) (heap : H)
    (project : Input → Option Value) (arguments : List Input) : EStateM.Result Failure H Value :=
  applyFlatList ops heap (prepareStockList project (ops.project heap) arguments)

/-- Copy one live exact dictionary into a fresh cell. The reached entries
are already ordered and retain their original key representatives. -/
def invokeStockDict {H Input : Type} (ops : Preparation H) (heap : H)
    (project : Input → Option Value) (arguments : List Input) : EStateM.Result Failure H Value :=
  match arguments with
  | [input] =>
    match project input with
    | some (.dictionary object) =>
      match (ops.project heap).dictionaryEntries? object with
      | some entries => allocateReference ops heap (fun cell => .dictionary ⟨cell.address⟩) (.dictionaryData entries)
      | none => .error .unsupportedDictionaryOperand heap
    | _ => .error .unsupportedDictionaryOperand heap
  | _ => .error .unsupportedPreparedCall heap

def prepareStockSet {Input : Type} (project : Input → Option Value) (heap : Heap)
    (arguments : List Input) : Except Failure (List Core.Module.StockSet.Member) :=
  match arguments with
  | [] => .ok []
  | [input] =>
    match project input with
    | some (.dictionaryView identity) =>
      (heap.dictionaryViewMembers? identity).elim (.error .unsupportedDictionaryOperand) .ok
    | some (value@(.int _)) | some (value@(.bool _)) | some (value@(.none)) =>
      match Class.valueTypeName heap value with
      | some name => .error (.defined (Class.typeError s!"'{name}' object is not iterable"))
      | none => .error .unsupportedPreparedCall
    | _ => .error .unsupportedPreparedCall
  | _ => .error (.defined (Class.typeError s!"set expected at most 1 argument, got {arguments.length}"))

def applyStockSet {H : Type} (ops : Preparation H) (heap : H) :
    Except Failure (List Core.Module.StockSet.Member) → EStateM.Result Failure H Value
  | .ok members => allocateReference ops heap .stockSet (.stockSetData (members.eraseDupsBy (·.equal ·)))
  | .error failure => .error failure heap

def invokeStockSet {H Input : Type} (ops : Preparation H) (heap : H)
    (project : Input → Option Value) (arguments : List Input) : EStateM.Result Failure H Value :=
  applyStockSet ops heap (prepareStockSet project (ops.project heap) arguments)

def setAlgebraOperand? (heap : Heap) : Value → Option Core.Module.StockSet.AlgebraOperand
  | .stockSet identity => (heap.stockSetMembers? identity).map fun members => ⟨members, false⟩
  | .dictionaryView identity =>
    (heap.dictionarySetMembers? identity).map fun members => ⟨members, true⟩
  | _ => none

def nonIterableSetOperandName? : Value → Option String
  | .bool _ => some "bool"
  | .int _ => some "int"
  | .float64 _ => some "float"
  | .none => some "NoneType"
  | _ => none

def setAlgebraTypeError (op : Core.Module.StockSet.Algebra)
    (supported : Core.Module.StockSet.AlgebraOperand) (other : Value) (swapped : Bool) : Failure :=
  match nonIterableSetOperandName? other with
  | none => .unsupportedPreparedCall
  | some name =>
    if supported.view then .defined (Class.typeError s!"'{name}' object is not iterable")
    else
      let (left, right) := if swapped then (name, "set") else ("set", name)
      .defined (Class.typeError s!"unsupported operand type(s) for {op.symbol}: '{left}' and '{right}'")

def prepareSetAlgebra (heap : Heap) (op : Core.Module.StockSet.Algebra) (left right : Value) :
    Except Failure (List Core.Module.StockSet.Member) :=
  match setAlgebraOperand? heap left, setAlgebraOperand? heap right with
  | some a, some b => .ok (op.members a b)
  | some a, none => .error (setAlgebraTypeError op a right false)
  | none, some b => .error (setAlgebraTypeError op b left true)
  | none, none => .error .unsupportedPreparedCall

def evalSetAlgebraIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (op : Core.Module.StockSet.Algebra) (left right : NameRead layout) :
    Except Failure (List Core.Module.StockSet.Member) := do
  let lhs ← left.evalIn globals heap frame
  let rhs ← right.evalIn globals heap frame
  prepareSetAlgebra heap op lhs rhs

def prepareSetDisplayAtom (heap : Heap) (value : Value) : Except Failure Core.Module.Dictionary.Atom :=
  match value.tupleElement? with
  | some atom => .ok atom
  | none =>
    let unhashable : Option String := match value with
      | .dictionary object => (heap.dictionaryEntries? object).map fun _ => "dict"
      | .flatList object => (heap.listMembers? object).map fun _ => "list"
      | .stockSet identity => (heap.stockSetMembers? identity).map fun _ => "set"
      | .dictionaryView identity =>
        (heap.dictionaryView? identity).bind fun (kind, _) =>
          match kind with
          | .keys => some "dict_keys"
          | .items => some "dict_items"
          | .values => none
      | _ => none
    match unhashable with
    | some name => .error (.defined (Class.typeError s!"unhashable type: '{name}'"))
    | none => .error .unsupportedPreparedCall

/-- Pair already evaluated keys and values in display order. Hashability is
checked during construction, after every expression has been evaluated. -/
def prepareDictionaryEntries (heap : Heap) : List Value → Except Failure (List Core.Module.Dictionary.Entry)
  | [] => .ok []
  | key :: value :: rest => do
    let atom ← prepareSetDisplayAtom heap key
    let some item := value.tupleElement? | throw .unsupportedDictionaryOperand
    return (atom, item) :: (← prepareDictionaryEntries heap rest)
  | [_] => .error .unsupportedDictionaryOperand

def applyDictionaryDisplay {H : Type} (ops : Preparation H) (heap : H) :
    Except Failure (List Core.Module.Dictionary.Entry) → EStateM.Result Failure H Value
  | .ok entries =>
    allocateReference ops heap (fun cell => .dictionary ⟨cell.address⟩)
      (.dictionaryData (Core.Module.Dictionary.build entries))
  | .error error => .error error heap

def evalComputedDictionaryIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (items : List (NameRead layout)) : Except Failure (List Core.Module.Dictionary.Entry) := do
  let values ← items.mapM (NameRead.evalIn globals heap frame)
  prepareDictionaryEntries heap values

def prepareSetMember (heap : Heap) (value : Value) : Except Failure Core.Module.StockSet.Member :=
  match heap.flatTupleContents? value with
  | some contents => .ok (.tuple contents)
  | none => (prepareSetDisplayAtom heap value).map .atom

/-- Complete all display operand reads before checking hashability in
member order. A single tuple layer accepts stock atom components. -/
def prepareSetDisplay (heap : Heap) (values : List (Core.Module.Dictionary.UpdateItem Value)) :
    Except Failure (List Core.Module.StockSet.Member) :=
  values.mapM fun
    | .element value => prepareSetMember heap value
    | .sequence .tuple contents => (contents.mapM (prepareSetDisplayAtom heap)).map .tuple
    | .sequence .list _ => .error (.defined (Class.typeError "unhashable type: 'list'"))

def evalSetDisplayIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (items : List (Core.Module.Dictionary.UpdateItem (TupleItem layout))) :
    Except Failure (List Core.Module.StockSet.Member) :=
  (items.mapM (Core.Module.Dictionary.UpdateItem.mapM (TupleItem.evalIn globals heap frame))).bind
    (prepareSetDisplay heap)

def prepareDictionaryView (heap : Heap) (kind : Core.Module.Dictionary.ViewKind)
    (object : Core.Module.Dictionary.Object) (arity : Nat) : Except Failure Unit :=
  if (heap.dictionaryEntries? object).isNone then .error .unsupportedDictionaryOperand
  else if arity = 0 then .ok ()
  else .error (.defined (Class.typeError s!"dict.{kind.name}() takes no arguments ({arity} given)"))

def invokeDictionaryView {H : Type} (ops : Preparation H) (heap : H)
    (kind : Core.Module.Dictionary.ViewKind) (object : Core.Module.Dictionary.Object)
    (arity : Nat) : EStateM.Result Failure H Value :=
  match prepareDictionaryView (ops.project heap) kind object arity with
  | .ok () => allocateReference ops heap .dictionaryView (.dictionaryViewData kind object)
  | .error failure => .error failure heap

def clearBoundDictionary {H : Type} (ops : Preparation H) (heap : H)
    (object : Core.Module.Dictionary.Object) (arity : Nat) : EStateM.Result Failure H Value :=
  match prepareBoundDictionaryClear (ops.project heap) object arity with
  | .error failure => .error failure heap
  | .ok update =>
    match applyHeapUpdateWith ops heap update with
    | .ok _ reached => .ok .none reached
    | .error failure reached => .error failure reached

inductive BoundDictionaryUpdate where
  | unchanged
  | merge (change : Class.HeapUpdate)
  | pairs (items : List (Core.Module.Dictionary.UpdateItem Core.Module.Dictionary.Atom))

/-- Resolve a prepared stock update operand. Dictionary sources use the
existing ordered merge. Pair sequences validate each item at its turn. -/
def prepareBoundDictionaryUpdate {Input : Type} (project : Input → Option Value)
    (heap : Heap) (object : Core.Module.Dictionary.Object) (arguments : List Input) :
    Except Failure BoundDictionaryUpdate := do
  let some target := heap.dictionaryEntries? object | throw .unsupportedDictionaryOperand
  match arguments with
  | [] => return .unchanged
  | [input] =>
    match project input with
    | some (.dictionary source) =>
      let some entries := heap.dictionaryEntries? source | throw .unsupportedDictionaryOperand
      let updated := entries.foldl (fun current entry => Core.Module.Dictionary.insert entry current) target
      return .merge (Class.DictionaryUpdate.heapUpdate (object, updated))
    | some (.updateSequence sequence) => return .pairs sequence.items
    | some (.tuple items) | some (.tupleObject ⟨_, items⟩) =>
      return .pairs (items.map .element)
    | some .none => throw (.defined (Class.typeError "'NoneType' object is not iterable"))
    | _ => throw .unsupportedDictionaryOperand
  | _ => throw (.defined (Class.typeError s!"update expected at most 1 argument, got {arguments.length}"))

def prepareDictionaryPair (heap : Heap) (object : Core.Module.Dictionary.Object) (index : Nat)
    (item : Core.Module.Dictionary.UpdateItem Core.Module.Dictionary.Atom) :
    Except Failure Class.HeapUpdate := do
  let fields ← match item with
    | .sequence _ items => pure items
    | .element (.text textValue) => pure (textValue.singletons.map .text)
    | .element (.intTuple ..) => throw .unsupportedDictionaryOperand
    | .element (.scalar _) =>
      throw (.defined (Class.typeError s!"cannot convert dictionary update sequence element #{index} to a sequence"))
  let [key, value] := fields |
    throw (.defined (.raisedInstance (.message .valueError
      (Core.Text.ofString s!"dictionary update sequence element #{index} has length {fields.length}; 2 is required"))))
  let some entries := heap.dictionaryEntries? object | throw .unsupportedDictionaryOperand
  return Class.DictionaryUpdate.heapUpdate (object, Core.Module.Dictionary.insert (key, value) entries)

/-- A later conversion or length failure carries the completed writes. -/
def updateDictionaryPairs {H : Type} (ops : Preparation H) (object : Core.Module.Dictionary.Object)
    (index : Nat) (items : List (Core.Module.Dictionary.UpdateItem Core.Module.Dictionary.Atom))
    (heap : H) : EStateM.Result Failure H Value :=
  match items with
  | [] => .ok .none heap
  | item :: rest =>
    match prepareDictionaryPair (ops.project heap) object index item with
    | .error failure => .error failure heap
    | .ok update =>
      match applyHeapUpdateWith ops heap update with
      | .ok _ reached => updateDictionaryPairs ops object (index + 1) rest reached
      | .error failure reached => .error failure reached

def updateBoundDictionary {H Input : Type} (ops : Preparation H) (heap : H)
    (project : Input → Option Value) (object : Core.Module.Dictionary.Object) (arguments : List Input) :
    EStateM.Result Failure H Value :=
  match prepareBoundDictionaryUpdate project (ops.project heap) object arguments with
  | .error failure => .error failure heap
  | .ok .unchanged => .ok .none heap
  | .ok (.pairs items) => updateDictionaryPairs ops object 0 items heap
  | .ok (.merge update) =>
    match applyHeapUpdateWith ops heap update with
    | .ok _ reached => .ok .none reached
    | .error failure reached => .error failure reached

/-- Read an exact dictionary after arity checking. The key and default
already reflect all reached argument effects. -/
def readBoundDictionary {Input : Type} (project : Input → Option Value)
    (heap : Heap) (object : Core.Module.Dictionary.Object)
    (method : Core.Module.Dictionary.Method) (arguments : List Input) : Except Failure Value := do
  let some entries := heap.namespaceDictionaryEntries? object | throw .unsupportedDictionaryOperand
  match method, arguments with
  | .get, [] => throw (.defined (Class.typeError "get expected at least 1 argument, got 0"))
  | .get, [key] =>
    let some needle := (project key).bind Value.tupleElement? | throw .unsupportedDictionaryOperand
    (Core.Module.Dictionary.namespaceLookup entries needle).elim (.ok .none) heap.readNamespaceValue
  | .get, [key, fallback] =>
    let some needle := (project key).bind Value.tupleElement? | throw .unsupportedDictionaryOperand
    let some defaultValue := (project fallback).bind Value.tupleElement? | throw .unsupportedDictionaryOperand
    heap.readNamespaceValue ((Core.Module.Dictionary.namespaceLookup entries needle).getD (.atom defaultValue))
  | .get, _ =>
    throw (.defined (Class.typeError s!"get expected at most 2 arguments, got {arguments.length}"))
  | .getItem, [key] =>
    let some needle := (project key).bind Value.tupleElement? | throw .unsupportedDictionaryOperand
    let some value := Core.Module.Dictionary.namespaceLookup entries needle |
      throw (.defined (.missingDictionaryKey needle))
    heap.readNamespaceValue value
  | .getItem, _ =>
    throw (.defined (Class.typeError s!"dict.__getitem__() takes exactly one argument ({arguments.length} given)"))
  | .contains, [key] =>
    let some value := project key | throw .unsupportedDictionaryOperand
    (heap.dictionaryMembership object value).map (fun result => .bool result.2)
  | .contains, _ =>
    throw (.defined (Class.typeError s!"dict.__contains__() takes exactly one argument ({arguments.length} given)"))
  | .clear, _ | .update, _ | .keys, _ | .values, _ | .items, _ => throw .unsupportedPreparedCall

def invokeBoundDictionary {H Input : Type} (ops : Preparation H) (heap : H)
    (project : Input → Option Value) (method : Core.Module.Dictionary.Method)
    (object : Core.Module.Dictionary.Object) (arguments : List Input) : EStateM.Result Failure H Value :=
  match method with
  | .clear => clearBoundDictionary ops heap object arguments.length
  | .update => updateBoundDictionary ops heap project object arguments
  | .keys => invokeDictionaryView ops heap .keys object arguments.length
  | .values => invokeDictionaryView ops heap .values object arguments.length
  | .items => invokeDictionaryView ops heap .items object arguments.length
  | .get | .getItem | .contains => withHeap heap (readBoundDictionary project (ops.project heap) object method arguments)

/-- Normalized positional inputs to the stock constructor. This profile
does not expose the Python range object. -/
structure RangeArguments where
  start : Int
  stop : Int
  step : Int
  deriving DecidableEq, Repr

/-- Inspect only exact represented types. A value that could invoke
a custom index protocol is outside the checked profile. -/
def readRangeIndex {Input : Type} (heap : Heap) (project : Input → Option Value)
    (input : Input) : Except Failure Int := do
  let some value := project input | throw .unsupportedPreparedCall
  if let some integer := value.asInt? then return integer
  let some cls := Class.exactInstanceClass? heap value | throw .unsupportedPreparedCall
  throw (.defined (Class.typeError s!"'{cls.name}' object cannot be interpreted as an integer"))

/-- Arity is checked after expression evaluation. Stock index conversion
then checks start, stop, and step in order, followed by the zero-step check. -/
def prepareStockRange {Input : Type} (heap : Heap) (project : Input → Option Value) :
    List Input → Except Failure RangeArguments
  | [] => .error (.defined (Class.typeError "range expected at least 1 argument, got 0"))
  | [stop] => do
    return ⟨0, ← readRangeIndex heap project stop, 1⟩
  | [start, stop] => do
    let first ← readRangeIndex heap project start
    return ⟨first, ← readRangeIndex heap project stop, 1⟩
  | [start, stop, step] => do
    let first ← readRangeIndex heap project start
    let last ← readRangeIndex heap project stop
    let stride ← readRangeIndex heap project step
    if stride = 0 then
      throw (.defined (.raisedInstance (.message .valueError
        (Core.Text.ofString "range() arg 3 must not be zero"))))
    return ⟨first, last, stride⟩
  | arguments =>
    .error (.defined (Class.typeError s!"range expected at most 3 arguments, got {arguments.length}"))

def allocatePreparedRange {H : Type} (ops : Preparation H) (heap : H) :
    Except Failure RangeArguments → EStateM.Result Failure H Value
  | .error failure => .error failure heap
  | .ok input => allocateReference ops heap (.rangeRef .value)
      (.rangeState .value ⟨input.start, input.stop, input.step⟩)

/-- Validate the prepared inputs before allocating one immutable range witness. -/
def invokeStockRangeWith {H Input : Type} (ops : Preparation H) (heap : H) (project : Input → Option Value)
    (arguments : List Input) : EStateM.Result Failure H Value :=
  allocatePreparedRange ops heap (prepareStockRange (ops.project heap) project arguments)

/-- Save the live constructor before reading its one argument. Validate its
identity and the prepared argument before constructing any range result. -/
def prepareRangeStop (heap : Heap) (read : String → Except Failure Value) (stop : String) :
    Except Failure RangeArguments := do
  let saved ← read "range"
  let value ← read stop
  let .stockBuiltin .range := saved | throw .unsupportedPreparedCall
  prepareStockRange heap some [value]

def generatorLocal? : Value → Option Generator.Local
  | .int value => some (.int value)
  | .none => some .none
  | _ => none

def generatorValue : Generator.Local → Value
  | .int value => .int value
  | .none => .none
  | .list address => .flatList ⟨address, []⟩
  | .text value => .text value

def generatorFault : Generator.Fault → Failure
  | .unbound slot => .defined (.unboundLocal slot)
  | _ => .unsupportedPreparedCall

/-- Bind just the reached positional arguments. The new generator owns its
frame; it has not allocated a local list or read any global in the body. -/
def createFunctionGenerator {H : Type} (ops : Preparation H) (heap : H)
    (definition : Generator.Definition) (arguments : List Value) : EStateM.Result Failure H Value :=
  if arguments.length != definition.positionalSlots.length then
    .error (.defined (.positionalArity definition.positionalSlots.length arguments.length)) heap
  else match arguments.mapM generatorLocal? with
    | none => .error .unsupportedPreparedCall heap
    | some actuals => match definition.bind actuals with
      | .error fault => .error (generatorFault fault) heap
      | .ok frame => allocateReference ops heap .liveIterator (.liveIteratorData (.functionGenerator frame))

def prepareGeneratorRange (globals : GlobalLookup) (heap : Heap) (frame : Generator.Frame)
    (args : List Generator.Read) : Except Failure RangeArguments := do
  let some target := heap.lookupGlobal globals "range" | throw (.defined (.nameError "range"))
  let actuals ← (args.mapM frame.read).mapError generatorFault
  let .stockBuiltin .range := target | throw .unsupportedPreparedCall
  prepareStockRange heap (some ∘ generatorValue) actuals

def prepareGeneratorAppend (heap : Heap) (address : Nat) (value : Generator.Local) : Except Failure Value := do
  let origin : FlatList := ⟨address, []⟩
  let some contents := heap.flatListContents? origin | throw .unsupportedPreparedCall
  let some item := (generatorValue value).tupleElement? | throw .unsupportedPreparedCall
  return .flatListData origin (contents ++ [item])

def readGeneratorGlobal (globals : GlobalLookup) (heap : Heap) (name : String) : Except Failure Value :=
  match heap.lookupGlobal globals name with
  | some value => .ok value
  | none => .error (.defined (.nameError name))

def generatorAssertEqual (globals : GlobalLookup) (heap : Heap) (frame : Generator.Frame)
    (name : String) (left right : Generator.Read) : Except Failure Generator.Reply := do
  let callee ← readGeneratorGlobal globals heap name
  let lhs ← (frame.read left).mapError generatorFault
  let rhs ← (frame.read right).mapError generatorFault
  let .assertEqualHelper := callee | throw .unsupportedPreparedCall
  match lhs, rhs with
  | .none, .none => return .unit
  | _, _ => (invokeAssertEqual heap [generatorValue lhs, generatorValue rhs]).map fun _ => .unit

/-- Resolve the live callee, evaluate the reached operands once in order, and
check a linked exact-nullary declaration before any binding or body entry.
No successful arbitrary call out of the suspended frame is supplied. -/
def generatorRejectCall (table : CodeTable) (globals : GlobalLookup) (heap : Heap) (frame : Generator.Frame)
    (name : String) (arguments : List Generator.Read) : Failure :=
  let checked : Except Failure Unit := do
    let callee ← readGeneratorGlobal globals heap name
    let actuals ← (arguments.mapM frame.read).mapError generatorFault
    let .function fn := callee | throw .unsupportedPreparedCall
    let .ok definition := Dispatch.resolve table fn.code | throw .unsupportedPreparedCall
    unless definition.exactNullary && definition.parameters.slots.isEmpty && !definition.collectPositionals &&
        definition.savedPositionals.isNone && (Call.firstDangling fn heap).isNone && !actuals.isEmpty do
      throw .unsupportedPreparedCall
    throw (.defined (.positionalArity 0 actuals.length))
  match checked with
  | .error failure => failure
  | .ok () => .unsupportedPreparedCall

/-- Each request performs at most one pull. Reads of the body constructor
are late, and neither the generator nor the range is materialized. -/
def performGenerator {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable) (heap : H) :
    Generator.Request → EStateM.Result Failure H Generator.Reply
  | .assertEqual name left right frame => withHeap heap (generatorAssertEqual globals (ops.project heap) frame name left right)
  | .rejectCall name arguments frame => .error (generatorRejectCall table globals (ops.project heap) frame name arguments) heap
  | .emptyList =>
    let address := (ops.project heap).next
    .ok (.value (.list address)) (ops.allocate heap (.flatList ⟨address, []⟩))
  | .append address value =>
    match prepareGeneratorAppend (ops.project heap) address value with
    | .error error => .error error heap
    | .ok payload => match ops.write heap ⟨address⟩ payload with
      | none => .error .unsupportedPreparedCall heap
      | some reached => .ok .unit reached
  | .acquireRange args frame =>
    match prepareGeneratorRange globals (ops.project heap) frame args with
    | .error error => .error error heap
    | .ok range =>
      let cursor : Iterator.RangeCursor := ⟨range.start, range.stop, range.step⟩
      let constructed := ops.allocate heap (.rangeState .value cursor)
      let address := (ops.project constructed).next
      .ok (.cursor address) (ops.allocate constructed (.rangeState .iterator cursor))
  | .pull address =>
    match Iterator.rangeCursor? (ops.project heap) .iterator ⟨address⟩ with
    | none => .error .unsupportedPreparedCall heap
    | some current => match current.advance with
      | none => .ok .exhausted heap
      | some (value, next) => match ops.write heap ⟨address⟩ (.rangeState .iterator next) with
        | none => .error .unsupportedPreparedCall heap
        | some reached => .ok (.value (.int value)) reached

def storeGeneratorOutcome {H : Type} (ops : Preparation H) (heap : H) (identity : CellId)
    (cursor : LiveIteratorCursor) (returned : Except Failure Value) : EStateM.Result Failure H Value :=
  match ops.write heap identity (.liveIteratorData cursor) with
  | some reached => withHeap reached returned
  | none => .error .unsupportedPreparedCall heap

def stopGenerator : Failure := .defined (.raisedInstance (.empty .stopIteration))

/-- A yielded frame is saved before returning to the caller. Delivered
exceptions close it; model failures prevent replay and do not look like
exhaustion. All requests are stock and non-reentrant; other resume methods
are not provided by the checked profile. -/
def finishFunctionGenerator {H : Type} (ops : Preparation H) (identity : CellId) :
    Generator.Outcome Failure × H → EStateM.Result Failure H Value
  | (.yielded value frame, reached) =>
    storeGeneratorOutcome ops reached identity (.functionGenerator frame) (.ok (generatorValue value))
  | (.complete, reached) => storeGeneratorOutcome ops reached identity .closedGenerator (.error stopGenerator)
  | (.failed error, reached) =>
    let cursor := match error with | .defined _ => LiveIteratorCursor.closedGenerator | _ => .blockedGenerator
    storeGeneratorOutcome ops reached identity cursor (.error error)
  | (.refused reason, reached) =>
    let error := generatorFault reason
    let cursor := match error with | .defined _ => LiveIteratorCursor.closedGenerator | _ => .blockedGenerator
    storeGeneratorOutcome ops reached identity cursor (.error error)

def resumeFunctionGenerator {H : Type} (ops : Preparation H) (globals : GlobalLookup) (heap : H)
    (identity : CellId) (frame : Generator.Frame) (table : CodeTable) : EStateM.Result Failure H Value :=
  finishFunctionGenerator ops identity (match frame.resumeNext with
    | .error fault => (.refused fault, heap)
    | .ok ready => Generator.run (performGenerator ops globals table) 128 ready heap)

def advanceIteratorWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (heap : H)
    (iterator : Value) (table : CodeTable := fun _ => none) : EStateM.Result Failure H Value :=
  match iterator with
  | .liveIterator id => match Iterator.liveCursor? (ops.project heap) id with
    | some (.functionGenerator frame) => resumeFunctionGenerator ops globals heap id frame table
    | _ => applyIteratorAction ops heap (Iterator.advance (ops.project heap) iterator)
  | _ => applyIteratorAction ops heap (Iterator.advance (ops.project heap) iterator)

/-- Only a saved stock list callee may collect the transient explicit result. -/
def consumeExplicitRangeList (outer : Value) (input : RangeArguments) :
    Except Failure (List Core.Module.TupleDispatch.Element) := do
  let .stockListClass := outer | throw .unsupportedPreparedCall
  -- Refuse an oversized result rather than returning a truncated prefix.
  let rec collect (cursor : Iterator.RangeCursor) : Nat → Option (List Int)
    | 0 => if cursor.advance.isNone then some [] else none
    | fuel + 1 => match cursor.advance with
      | none => some []
      | some (item, rest) => (collect rest fuel).map (item :: ·)
  let some items := collect ⟨input.start, input.stop, input.step⟩ 64 | throw .unsupportedPreparedCall
  return items.map Core.Module.TupleDispatch.Element.int

/-- A closed explicit range constructor followed by its saved list invocation. -/
def prepareExplicitRangeList (heap : Heap) (read : String → Except Failure Value)
    (inputs : List Int) : Except Failure (List Core.Module.TupleDispatch.Element) := do
  let outer ← read "list"
  let .stockBuiltin .range ← read "range" | throw .unsupportedPreparedCall
  let input ← prepareStockRange heap some (inputs.map Value.int)
  consumeExplicitRangeList outer input

/-- The named stop is read once, after both callees are saved. -/
def prepareExplicitRangeListStop (heap : Heap) (read : String → Except Failure Value)
    (stop : String) : Except Failure (List Core.Module.TupleDispatch.Element) := do
  let outer ← read "list"
  let input ← prepareRangeStop heap read stop
  consumeExplicitRangeList outer input

/-- A normal callback result raises the configured assertion. A matching
exception returns None. Other failures leave with their reached heap. -/
def settleNativeExpectation {H Result : Type} (expected : List ExceptionClass) (onReturn : Option String) :
    EStateM.Result Failure H Result → EStateM.Result Failure H Value
  | .ok _ reached => .error (.defined (onReturn.elim .assertionError (assertFailError ∘ Core.Text.ofString))) reached
  | .error (.defined error) reached =>
    if (matchingExceptionClass expected error.classify).isSome then .ok .none reached
    else .error (.defined error) reached
  | .error failure reached => .error failure reached

def expectNativeException {H : Type} (ops : Preparation H) (heap : H) (onReturn : Option String)
    (arguments : List Value) (globals : GlobalLookup := fun _ => none)
    (table : CodeTable := fun _ => none) : EStateM.Result Failure H Value :=
  match arguments with
  | expected :: .stockIterator .next :: actuals =>
    match actuals with
    | [iterator@(.liveIterator identity)] =>
      match expected.exceptionTargets?, Iterator.liveCursor? (ops.project heap) identity with
      | some classes, some (.functionGenerator ..) | some classes, some .closedGenerator =>
        settleNativeExpectation classes onReturn (advanceIteratorWith ops globals heap iterator table)
      | _, _ => .error .unsupportedPreparedCall heap
    | _ => .error .unsupportedPreparedCall heap
  | expected :: .boundDictionary method object :: arguments =>
    match expected.exceptionTargets? with
    | some classes =>
      settleNativeExpectation classes onReturn (invokeBoundDictionary ops heap some method object arguments)
    | none => .error .unsupportedPreparedCall heap
  | expected :: .stockBuiltin .range :: arguments =>
    match expected.exceptionTargets? with
    | some classes =>
      settleNativeExpectation classes onReturn (withHeap heap (prepareStockRange (ops.project heap) some arguments))
    | none => .error .unsupportedPreparedCall heap
  | _ => .error .unsupportedPreparedCall heap

/-- Read the contents of the reached exact tuple, including witnessed heap
objects. Check stock arity before inspecting any prepared argument. -/
def invokeStockLen {Input : Type} (heap : Heap) (project : Input → Option Value) :
    List Input → Except Failure Value
  | [input] => do
    let some value := project input | throw .unsupportedPreparedCall
    if let some items := heap.flatTupleContents? value then return .int (Int.ofNat items.length)
    match value with
    | .int _ | .bool _ | .float64 _ | .none =>
      let some name := Class.valueTypeName heap value | throw .unsupportedPreparedCall
      throw (.defined (Class.typeError s!"object of type '{name}' has no len()"))
    | _ => throw .unsupportedPreparedCall
  | arguments =>
    throw (.defined (Class.typeError s!"len() takes exactly one argument ({arguments.length} given)"))

/-- The constructor checks encoding and error-policy argument types
before selecting the source conversion. -/
def stockBytesString (heap : Heap) (field : String) : Value → Except Failure Core.Text
  | .text text => .ok text
  | value => do
    let name ← match value with
      | .none => pure "None"
      | _ =>
        let some _ := Class.exactInstanceClass? heap value | throw .unsupportedPreparedCall
        let some name := Class.valueTypeName heap value | throw .unsupportedPreparedCall
        pure name
    throw (.defined (Class.typeError s!"bytes() argument '{field}' must be str, not {name}"))

/-- Admit one explicit codec and its strict policy. A non-text exact
source fails before codec selection. -/
def encodeStockBytes (heap : Heap) (encoding : Core.Text) (errors : Option Core.Text) :
    Value → Except Failure Value
  | .text text => do
    unless encoding == Core.Text.ofString "utf-8" &&
        errors.all (· == Core.Text.ofString "strict") do
      throw .unsupportedPreparedCall
    let some contents := text.utf8Bytes? | throw .unsupportedPreparedCall
    return .bytes contents
  | source =>
    if (Class.exactInstanceClass? heap source).isSome then
      .error (.defined (Class.typeError "encoding without a string argument"))
    else .error .unsupportedPreparedCall

/-- Stock positional construction after all arguments have been reached. -/
def invokeStockBytes {Input : Type} (heap : Heap) (project : Input → Option Value)
    (arguments : List Input) : Except Failure Value :=
  let read (input : Input) := (project input).elim (.error .unsupportedPreparedCall) .ok
  match arguments with
  | [] => .ok (.bytes [])
  | [input] => do
    match ← read input with
    | value@(.bytes _) => return value
    | .text _ => throw (.defined (Class.typeError "string argument without an encoding"))
    | .none => throw (.defined (Class.typeError "cannot convert 'NoneType' object to bytes"))
    | _ => throw .unsupportedPreparedCall
  | [input, codec] => do
    let encoding ← stockBytesString heap "encoding" (← read codec)
    encodeStockBytes heap encoding none (← read input)
  | [input, codec, policy] => do
    let encoding ← stockBytesString heap "encoding" (← read codec)
    let errors ← stockBytesString heap "errors" (← read policy)
    encodeStockBytes heap encoding (some errors) (← read input)
  | _ =>
    .error (.defined (Class.typeError s!"bytes() takes at most 3 arguments ({arguments.length} given)"))

/-- Resolve the explicit globals before inspecting the source text. -/
def stockExecTarget {Input : Type} (heap : Heap) (project : Input → Option Value) :
    List Input → Except Failure (Input × Core.Module.Dictionary.Object)
  | [] => .error (.defined (Class.typeError "exec() takes at least 1 positional argument (0 given)"))
  | [input, globals] => do
    let some receiver := project globals | throw .unsupportedPreparedCall
    match receiver with
    | .dictionary object => return (input, object)
    | .none => throw .unsupportedPreparedCall
    | value => do
      let some _ := Class.exactInstanceClass? heap value | throw .unsupportedPreparedCall
      let some name := Class.valueTypeName heap value | throw .unsupportedPreparedCall
      throw (.defined (Class.typeError s!"exec() globals must be a dict, not {name}"))
  | arguments =>
    if arguments.length > 3 then
      .error (.defined (Class.typeError s!"exec() takes at most 3 positional arguments ({arguments.length} given)"))
    else .error .unsupportedPreparedCall

open Core.Module.Dictionary (NamespaceEntry Object)

structure ExecNamespace where
  builtins : Option Object
  insertion : Option Class.HeapUpdate

def execBuiltinsKey : Core.Module.Dictionary.Atom :=
  .text (Core.Text.ofString "__builtins__")

def execNamespaceUpdate (object : Object) (entries : List NamespaceEntry) : Class.HeapUpdate :=
  ⟨⟨object.address⟩, namespaceDictionaryData entries, none⟩

/-- Only absence consults the caller frame's captured builtin object. Check
both addresses in the reached heap. An existing None disables lookup. -/
def prepareExecNamespace (heap : Heap) (callerBuiltins : Option Object)
    (object : Object) : Except Failure ExecNamespace := do
  let some entries := heap.namespaceDictionaryEntries? object | throw .unsupportedDictionaryOperand
  match Core.Module.Dictionary.namespaceLookup entries execBuiltinsKey with
  | some (.atom .none) => return ⟨none, none⟩
  | some (.dictionary builtins) =>
    let some _ := heap.namespaceDictionaryEntries? builtins | throw .unsupportedPreparedCall
    return ⟨some builtins, none⟩
  | some _ => throw .unsupportedPreparedCall
  | none =>
    let some builtins := callerBuiltins | throw .unsupportedPreparedCall
    let some _ := heap.namespaceDictionaryEntries? builtins | throw .unsupportedPreparedCall
    let injected := entries ++ [(execBuiltinsKey, .dictionary builtins)]
    return ⟨some builtins, some (execNamespaceUpdate object injected)⟩

def checkExecSource : Option Value → Except Failure (List Core.ExecText.Statement)
  | some (.text text) => do
    unless text.points.all (fun point => point < 0xd800 || 0xdfff < point) do
      throw .unsupportedPreparedCall
    if text.points.contains 0 then
      throw (.defined (.raisedInstance (.message .syntaxError
        (Core.Text.ofString "source code string cannot contain null bytes"))))
    (Core.ExecText.check text).elim (.error .unsupportedPreparedCall) .ok
  | some (.int _) | some (.bool _) | some (.float64 _) | some .none =>
    .error (.defined (Class.typeError "exec() arg 1 must be a string, bytes or code object"))
  | _ => .error .unsupportedPreparedCall

/-- Each statement reads the reached target and its captured fallback.
Class construction consults the fallback's builder and uses the existing
native class definition and allocation convention. -/
def prepareExecStatement (heap : Heap) (object : Object) (builtinObject : Option Object)
    (statement : Core.ExecText.Statement) : Except Failure (Option Class.HeapUpdate) := do
  let some entries := heap.namespaceDictionaryEntries? object | throw .unsupportedDictionaryOperand
  let builtins := (builtinObject.bind heap.namespaceDictionaryEntries?).getD []
  let builtin := Core.Module.Dictionary.namespaceLookup builtins
  let lookup (key : Core.Text) :=
    (Core.Module.Dictionary.namespaceLookup entries (.text key)).orElse (fun _ => builtin (.text key))
  let readError (name : String) :=
    if builtinObject.isSome then RuntimeError.nameError name
    else Class.typeError "'NoneType' object is not subscriptable"
  let store (name : Core.Text) (value : Core.Module.Dictionary.NamespaceValue) :=
    execNamespaceUpdate object (Core.Module.Dictionary.insertEntry (.text name, value) entries)
  match statement with
  | .assign assignment =>
    let some value := assignment.read lookup
      | match assignment.source with
        | .name name => throw (.defined (readError name))
        | .integer _ => throw .unsupportedPreparedCall
    return some (store assignment.target value)
  | .emptyClass name =>
    match builtin (Class.attributeKey "__build_class__") with
    | none =>
      if builtinObject.isSome then throw (.defined .missingBuildClass)
      else throw (.defined (readError "__build_class__"))
    | some .buildClass =>
      match lookup (Core.Text.ofString "__name__") with
      | none | some (.atom (.text _)) => pure ()
      | some _ => throw .unsupportedClass
      let globals name := (lookup (Core.Text.ofString name)).bind
        (fun reference => (heap.readNamespaceValue reference).toOption)
      let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
      let definition ← Class.build globals heap frame name none []
      let update := store (Core.Text.ofString name) (.linkedClass definition.identity.address)
      return some { update with append := some (.linkedClass definition) }
    | some (.atom value) =>
      let some typeName := Class.valueTypeName heap (Value.ofTupleElement value)
        | throw .unsupportedClass
      throw (.defined (Class.typeError s!"'{typeName}' object is not callable"))
    | some (.dictionary _) => throw (.defined (Class.typeError "'dict' object is not callable"))
    | some (.linkedClass _) | some .emptyTuple => throw .unsupportedClass
  | .assertModule name expected =>
    let some reference := lookup (Core.Text.ofString name) | throw (.defined (readError name))
    let .linkedClass definition ← heap.readNamespaceValue reference | throw .unsupportedClass
    unless definition.moduleName == expected do throw (.defined .assertionError)
    return none

def runExecStatements {H : Type} (ops : Preparation H) (object : Object) (builtins : Option Object) :
    List Core.ExecText.Statement → H → EStateM.Result Failure H Value
  | [], heap => .ok .none heap
  | statement :: rest, heap =>
    match prepareExecStatement (ops.project heap) object builtins statement with
    | .error failure => .error failure heap
    | .ok none => runExecStatements ops object builtins rest heap
    | .ok (some update) =>
      match applyHeapUpdateWith ops heap update with
      | .error failure reached => .error failure reached
      | .ok _ reached => runExecStatements ops object builtins rest reached

def executeStockExecText {H : Type} (ops : Preparation H) (heap : H)
    (object : Object) (target : ExecNamespace) (source : Option Value) : EStateM.Result Failure H Value :=
  match checkExecSource source with
  | .error failure => .error failure heap
  | .ok statements => runExecStatements ops object target.builtins statements heap

/-- The frame supplies a captured builtins identity independently of its
mutable globals. Publish a required insertion before inspecting the source,
even when source checking or execution fails. -/
def invokeStockExecWith {H Input : Type} (ops : Preparation H) (heap : H)
    (callerBuiltins : Option Object) (project : Input → Option Value)
    (arguments : List Input) : EStateM.Result Failure H Value :=
  match stockExecTarget (ops.project heap) project arguments with
  | .error failure => .error failure heap
  | .ok (input, object) =>
    match prepareExecNamespace (ops.project heap) callerBuiltins object with
    | .error failure => .error failure heap
    | .ok target =>
      match target.insertion with
      | none => executeStockExecText ops heap object target (project input)
      | some update =>
        match applyHeapUpdateWith ops heap update with
        | .error failure reached => .error failure reached
        | .ok _ reached => executeStockExecText ops reached object target (project input)

/-- Module entry without a captured frame mapping can use a present
explicit builtins entry. -/
def invokeStockExec {H Input : Type} (ops : Preparation H) (heap : H)
    (project : Input → Option Value) (arguments : List Input) : EStateM.Result Failure H Value :=
  invokeStockExecWith ops heap none project arguments

/-- The exact stock cell class's nullary constructor returns a fresh live
cell with no payload. `reserveEmpty` adds a slot, not a stored Python `None`. -/
def invokeStockEmptyCell {H : Type} (ops : Preparation H) (heap : H) :
    List Value → EStateM.Result Failure H Value
  | [] => .ok (.closureCell ⟨(ops.project heap).next⟩) (ops.reserveEmpty heap)
  | _ :: _ => .error .unsupportedPreparedCall heap

def invokeClassMethodGet {H : Type} (ops : Preparation H) (heap : H) (wrapper : ClassMethod)
    (arguments : List Value) : EStateM.Result Failure H Value :=
  match ClassMethod.prepareGet (ops.project heap) wrapper arguments with
  | .error failure => .error failure heap
  | .ok method =>
    let value : Value := .classMethodAccess (.bound method)
    .ok value (ops.allocate heap value)

/-- Immediate natives can mutate the reached heap without entering a
Python frame. -/
def invokeImmediate {H : Type} (ops : Preparation H) (heap : H) (arguments : List Value)
    (native : NativeCallable) (globals : GlobalLookup := fun _ => none)
    (table : CodeTable := fun _ => none) : EStateM.Result Failure H Value :=
  match native with
  | .generatorFunction definition => createFunctionGenerator ops heap definition arguments
  | .stockHasattr =>
    match linkedHasattrOperands? arguments with
    | some (instanceValue, name) => linkedHasattrWith ops heap instanceValue name
    | none => withHeap heap (invokeStockHasattr (ops.project heap) arguments)
  | .stockIsinstance => withHeap heap (Class.invokeStockIsinstance (ops.project heap) arguments)
  | .stockBuiltin .issubclass =>
    withHeap heap (Class.ClassTest.invoke (ops.project heap) .subclassOf arguments)
  | .stockBuiltin .len => withHeap heap (invokeStockLen (ops.project heap) some arguments)
  | .stockBuiltin .range => invokeStockRangeWith ops heap some arguments
  | .stockBuiltin .super => withHeap heap (Class.invokeStockSuper (ops.project heap) some arguments)
  | .stockBuiltin .exec => invokeStockExec ops heap some arguments
  | .stockBuiltin .cellType => invokeStockEmptyCell ops heap arguments
  | .stockBuiltin .bytes => withHeap heap (invokeStockBytes (ops.project heap) some arguments)
  | .stockList => invokeStockList ops heap some arguments
  | .stockDict => invokeStockDict ops heap some arguments
  | .stockSet => invokeStockSet ops heap some arguments
  | .stockIterator operation => match operation, arguments with
    | .next, [iterator] => advanceIteratorWith ops globals heap iterator table
    | _, _ => applyIteratorAction ops heap (Iterator.prepare (ops.project heap) operation arguments)
  | .boundIteratorNext receiver =>
    match arguments, Iterator.liveCursor? (ops.project heap) receiver with
    | [], some (.functionGenerator frame) => resumeFunctionGenerator ops globals heap receiver frame table
    | _, _ => applyIteratorAction ops heap (Iterator.prepareBoundNext (ops.project heap) receiver arguments)
  | .boundDictionary method object => invokeBoundDictionary ops heap some method object arguments
  | .classMethodAccess (.getter wrapper) => invokeClassMethodGet ops heap wrapper arguments
  | .assertRaises onReturn => expectNativeException ops heap onReturn arguments globals table
  | .assertEqual => withHeap heap (Class.invokeAssertEqual (ops.project heap) arguments)
  | native => withHeap heap (native.invokePure (ops.project heap) arguments)

def invokePrepared {H : Type} (ops : Preparation H) (heap : H) (callee : Value)
    (arguments : List Value) (globals : GlobalLookup := fun _ => none) : EStateM.Result Failure H Value :=
  match callee.nativeCallable? with
  | some .stockObject => ops.callStockObject heap arguments.length
  | some (.linkedClass definition) => callLinkedClass ops heap definition arguments.length
  | some (.linkedInstance instanceValue) =>
    withHeap heap ((Class.instanceCall (ops.project heap) instanceValue).bind fun _ => .error .unsupportedPreparedCall)
  | some (.boundMethod _) => .error .unsupportedPreparedCall heap
  | some native => invokeImmediate ops heap arguments native globals
  | none =>
    match callee with
    | .function _ | .exceptionClass _ => .error .unsupportedPreparedCall heap
    | _ => .error (.defined .notCallable) heap

def PreparedArgument.operand : PreparedArgument layout → Operand layout
  | .name read => read.operand
  | .text value => .literal (.text value)
  | .atom value => .literal (Value.ofTupleElement value)
  | .nullaryCall callee => .preparedCall callee []

/-- Resolve the callee before any arguments, and invoke it only after all
arguments have succeeded. Any error carries the heap reached at that point. -/
def prepareArguments {H α β : Type} (eval : α → EStateM Failure H β) :
    List α → EStateM Failure H (List β)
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
  | .atom value => pure (Value.ofTupleElement value)
  | .nullaryCall callee => fun heap =>
    match callee.evalIn globals (ops.project heap) frame with
    | .ok saved => invokePrepared ops heap saved [] globals
    | .error failure => .error failure heap

def evalPreparedWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (callee : NameRead layout) (arguments : List (PreparedArgument layout))
    (invoke : H → Value → List Value → EStateM.Result Failure H Value) : EStateM Failure H Value := fun heap =>
  match prepareCall (readHeap ops (callee.evalIn globals · frame))
      (prepareArguments (PreparedArgument.evalWith ops globals frame) arguments) heap with
  | .ok (saved, values) reached => invoke reached saved values
  | .error failure reached => .error failure reached

def evalPreparedCall {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (callee : NameRead layout) (arguments : List (PreparedArgument layout)) : EStateM Failure H Value :=
  evalPreparedWith ops globals frame callee arguments (fun heap saved values => invokePrepared ops heap saved values globals)

/-- The linked tuple-length site checks the saved callable, not its spelling.
The stock implementation validates any heap witness and reads the length. -/
def invokeTupleLen (heap : Heap) : Value → List Value → Except Failure Value
  | .stockBuiltin .len, [value@(.tuple _)] | .stockBuiltin .len, [value@(.tupleObject _)] =>
    invokeStockLen heap some [value]
  | _, _ => .error .unsupportedPreparedCall

def evalTupleLen {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (callee actual : NameRead layout) : EStateM Failure H Value :=
  evalPreparedWith ops globals frame callee [.name actual] fun heap saved values =>
    withHeap heap (invokeTupleLen (ops.project heap) saved values)

/-- Only the two exact builtin identities consume the projected classinfo
leaves. A different callable would require the original tuple values. -/
def invokeClassTest (heap : Heap) (saved : Value) : List Value → Except Failure Value
  | subject :: expected =>
    match saved with
    | .stockIsinstance => Class.ClassTest.scan heap .instanceOf subject expected
    | .stockBuiltin .issubclass => Class.ClassTest.scan heap .subclassOf subject expected
    | other => do
      unless Class.scalarNonClass other do throw .unsupportedPreparedCall
      let some name := Class.valueTypeName heap other | throw .unsupportedPreparedCall
      throw (.defined (Class.typeError s!"'{name}' object is not callable"))
  | [] => .error .unsupportedPreparedCall

def evalClassTest {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (callee : NameRead layout) (subject : PreparedArgument layout)
    (expected : List (PreparedArgument layout)) : EStateM Failure H Value :=
  evalPreparedWith ops globals frame callee (subject :: expected) fun heap saved values =>
    withHeap heap (invokeClassTest (ops.project heap) saved values)

def sequenceIndexError (message : String) : Failure :=
  .defined (.raisedInstance (.message .indexError (Core.Text.ofString message)))

/-- The stock list and tuple subscript slots consume a signed 64-bit
index-sized integer. -/
def checkedSequenceIndex (kind : String) (index : Value) : Except Failure Int := do
  let position ← match index.asInt? with
    | some value => pure value
    | none =>
      let name := match index with
        | .none => some "NoneType"
        | .text _ => some "str"
        | .float64 _ => some "float"
        | _ => none
      match name with
      | some name => throw (.defined (Class.typeError s!"{kind} indices must be integers or slices, not {name}"))
      | none => throw .unsupportedPreparedCall
  if position < -(2 ^ 63 : Int) || position ≥ (2 ^ 63 : Int) then
    throw (sequenceIndexError "cannot fit 'int' into an index-sized integer")
  return position

def sequenceValues? (heap : Heap) : Value → Option (String × List Value)
  | .flatList object => (heap.listMembers? object).map fun items => ("list", items.map ListMember.value)
  | .functionTuple first rest => some ("tuple", (first :: rest).map Value.function)
  | value => (heap.flatTupleContents? value).map fun items => ("tuple", items.map Value.ofTupleElement)

structure StockTypeCall.Inputs where
  callee : Value
  assertion : Option (Value × Value)
  name : Value
  bases : Sum (List Value) Value
  namespaceArg : Sum (List Core.Module.Dictionary.Entry) Value

/-- Only pure reads and literals can precede the optional final dictionary
allocation. Even when the saved callable is wrong, read every reached input. -/
def StockTypeCall.inputs (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (call : StockTypeCall layout) : Except Failure StockTypeCall.Inputs := do
  let callee ← call.callee.evalIn globals heap frame
  let assertion ← call.assertion.mapM fun (expected, target) => do
    let kind ← expected.evalIn globals heap frame
    let saved ← target.evalIn globals heap frame
    return (kind, saved)
  let read := TupleItem.evalIn globals heap frame
  let name ← read call.name
  let bases ← match call.bases with
    | .inl items => (items.mapM read).map Sum.inl
    | .inr source => (read source).map Sum.inr
  let namespaceArg ← match call.namespaceArg with
    | .inl entries => pure (.inl entries)
    | .inr source => (read source).map Sum.inr
  return ⟨callee, assertion, name, bases, namespaceArg⟩

def stockTypeArgError (heap : Heap) (index : Nat) (expected : String)
    (actual : Value) : Failure :=
  if Class.scalarNonClass actual then
    match Class.valueTypeName heap actual with
    | some name => .defined (Class.typeError s!"type.__new__() argument {index} must be {expected}, not {name}")
    | none => .unsupportedPreparedCall
  else .unsupportedPreparedCall

def stockTypeWrongCallee (heap : Heap) (value : Value) : Failure :=
  if Class.scalarNonClass value then
    match Class.valueTypeName heap value with
    | some name => .defined (Class.typeError s!"'{name}' object is not callable")
    | none => .unsupportedPreparedCall
  else .unsupportedPreparedCall

/-- Bounded `type(value) != stock_class`. Do not replace the callee with an
attribute read: lookup and argument preparation still happen in call order.
A linked instance must have a reached stock-metaclass class; no custom class
comparison is inferred for values outside these profiles. -/
def evalStockTypeNeWith {Input : Type} (heap : Heap) (read : Input → Except Failure Value)
    (callee actual expected : Input) : Except Failure Value := do
  let saved ← read callee
  let value ← read actual
  let .stockTypeClass := saved | throw .unsupportedPreparedCall
  let kind ← match value with
    | .linkedInstance instanceValue => do
      let (definition, _, _) ← Class.instanceParts heap instanceValue
      unless definition.metaclass.isNone && definition.hooks.isEmpty do throw .unsupportedPreparedCall
      pure none
    | other =>
      (Class.exactInstanceClass? heap other).elim (.error .unsupportedPreparedCall) (fun cls => .ok (some cls))
  let rhs ← read expected
  let some against := Class.exactClassToken? rhs | throw .unsupportedPreparedCall
  return .bool (decide (kind ≠ some against))

def evalStockTypeNe (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (callee actual expected : NameRead layout) : Except Failure Value :=
  evalStockTypeNeWith heap (fun name => name.evalIn globals heap frame) callee actual expected

def stockTypeBases (heap : Heap) (bases : Sum (List Value) Value) : Except Failure (List Value) :=
  match bases with
    | .inl values => pure values
    | .inr source =>
      match sequenceValues? heap source with
      | some ("tuple", values) => pure values
      | some (kind, _) => throw (.defined (Class.typeError s!"type.__new__() argument 2 must be tuple, not {kind}"))
      | none => throw (stockTypeArgError heap 2 "tuple" source)

def StockTypeCall.construct (heap : Heap) (callee name : Value)
    (bases : Sum (List Value) Value) (namespaceArg : Value) : Except Failure LinkedClass := do
  let .stockTypeClass := callee | throw (stockTypeWrongCallee heap callee)
  let .text nameText := name | throw (stockTypeArgError heap 1 "str" name)
  let members ← stockTypeBases heap bases
  let .dictionary object := namespaceArg | throw (stockTypeArgError heap 3 "dict" namespaceArg)
  let moduleName ← match heap.dictionaryEntries? object with
    | some [] => pure none
    | some [(.text key, .text value)] =>
      if key == Core.Text.ofString "__module__" then pure (some value) else throw .unsupportedPreparedCall
    | _ => throw .unsupportedPreparedCall
  Class.buildStockType heap nameText members moduleName

def ExplicitTypeNew.checkedSubtype (heap : Heap) (value : Value) : Except Failure (Option CellId) := do
  match value with
  | .stockTypeClass => return none
  | .linkedClass cls =>
    if Class.directTypeNewSubtype heap cls then return some cls.identity
    else throw .unsupportedPreparedCall
  | .stockObjectClass =>
    throw (.defined (Class.typeError "type.__new__(object): object is not a subtype of type"))
  | other =>
    unless Class.scalarNonClass other do throw .unsupportedPreparedCall
    let some kind := Class.valueTypeName heap other | throw .unsupportedPreparedCall
    throw (.defined (Class.typeError s!"type.__new__(X): X is not a type object ({kind})"))

/-- The only admitted attribute lookup is on the exact immutable stock type
object, whose `__new__` is the wrapper bound to that object. This is not
`type_call`: argument zero is explicit and the result never enters init. -/
def ExplicitTypeNew.prepare (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (call : ExplicitTypeNew layout) : Except Failure LinkedClass := do
  let read := NameRead.evalIn globals heap frame
  let .stockTypeClass ← read call.receiver | throw .unsupportedPreparedCall
  let subtype ← read call.metaclass
  let name ← read call.name
  let bases ← read call.bases
  let namespaceArg ← read call.namespaceArg
  let selected ← checkedSubtype heap subtype
  let .text nameText := name | throw (stockTypeArgError heap 1 "str" name)
  let members ← stockTypeBases heap (.inr bases)
  let .dictionary object := namespaceArg | throw (stockTypeArgError heap 3 "dict" namespaceArg)
  let some entries := heap.dictionaryEntries? object |
    match heap.namespaceDictionaryEntries? object with
    | some entries => Class.Prepared.copyForNew heap nameText members selected entries
    | none => throw .unsupportedPreparedCall
  let moduleKey := Core.Text.ofString "__module__"
  let some (.text moduleName) := Core.Module.Dictionary.lookup entries (.text moduleKey) |
    throw .unsupportedPreparedCall
  let fields ← (entries.filter (fun (key, _) => key != .text moduleKey)).mapM fun (key, value) => do
    let .text text := key | throw .unsupportedPreparedCall
    let some bytes := text.utf8Bytes? | throw .unsupportedPreparedCall
    let field := String.fromUTF8Lossy ⟨bytes.toArray⟩
    return (field, value)
  Class.buildExplicitTypeNew heap nameText members selected moduleName fields

def ExplicitTypeNew.evalWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (heap : H) (call : ExplicitTypeNew layout) : EStateM.Result Failure H Value :=
  match call.prepare globals (ops.project heap) frame with
  | .error failure => .error failure heap
  | .ok cls =>
    let value := Value.linkedClass cls
    .ok value (ops.allocate heap value)

def StockTypeCall.runConstructor {H : Type} (ops : Preparation H) (heap : H)
    (callee : Value) (input : StockTypeCall.Inputs) (namespaceArg : Value) :
    EStateM.Result Failure H Value :=
  match StockTypeCall.construct (ops.project heap) callee input.name input.bases namespaceArg with
  | .error failure => .error failure heap
  | .ok definition =>
    let value := Value.linkedClass definition
    .ok value (ops.allocate heap value)

def StockTypeCall.dispatch {H : Type} (ops : Preparation H) (heap : H) (input : StockTypeCall.Inputs) (namespaceArg : Value) : EStateM.Result Failure H Value :=
  match input.assertion with
  | none => StockTypeCall.runConstructor ops heap input.callee input namespaceArg
  | some (expected, callee) =>
    match input.callee, expected.exceptionTargets? with
    | .assertRaisesHelper onReturn, some classes =>
      settleNativeExpectation classes onReturn
        (StockTypeCall.runConstructor ops heap callee input namespaceArg)
    | .assertRaisesHelper _, none => .error .unsupportedPreparedCall heap
    | other, _ => .error (stockTypeWrongCallee (ops.project heap) other) heap

def StockTypeCall.evalWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (frame : Frame layout) (call : StockTypeCall layout) (heap : H) : EStateM.Result Failure H Value :=
  match call.inputs globals (ops.project heap) frame with
  | .error failure => .error failure heap
  | .ok input =>
    match input.namespaceArg with
    | .inr value => StockTypeCall.dispatch ops heap input value
    | .inl entries =>
      let object := Value.dictionary ⟨(ops.project heap).next⟩
      StockTypeCall.dispatch ops (ops.allocate heap (.dictionaryData (Core.Module.Dictionary.build entries))) input object

/-- Exact list or tuple unpacking checks arity before any name is stored.
Fail with the stock diagnostic for supported non-iterable primitives. -/
def prepareSequenceUnpack (heap : Heap) (expected : Nat) (source : Value) :
    Except Failure (List Value) := do
  let some (_, members) := sequenceValues? heap source
    | match nonIterableSetOperandName? source with
      | some name => throw (.defined (Class.typeError s!"cannot unpack non-iterable {name} object"))
      | none => throw .unsupportedPreparedCall
  checkUnpackArity expected members.length
  return members

def checkUnpackIn (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (source : NameRead layout) (expected : Nat) : Except Failure Value := do
  let value ← source.evalIn globals heap frame
  let _ ← prepareSequenceUnpack heap expected value
  return value

def readTextIndex (receiver : Core.Text) (index : Int) : Except Failure Value := do
  let position ← checkedSequenceIndex "str" (.int index)
  let some item := Core.Module.sequenceItem? receiver.singletons position
    | throw (sequenceIndexError "string index out of range")
  return .text item

def callTextPartition (heap : Heap) (receiver : Core.Text) (reverse : Bool)
    (argument : Value) : Except Failure Value := do
  let .text separator := argument
    | match Class.valueTypeName heap argument with
      | some name => throw (.defined (Class.typeError s!"must be str, not {name}"))
      | none => throw .unsupportedPreparedCall
  let some (left, middle, right) := receiver.partition? separator reverse
    | throw (.defined (.raisedInstance (.message .valueError (Core.Text.ofString "empty separator"))))
  return .tuple [.text left, .text middle, .text right]

/-- Complete pure string preparation before reserving the returned list.
There is no allocation on the empty-separator error. -/
def prepareTextRsplit (plan : Core.Text.Rsplit.Plan) : Except Failure (List Core.Module.TupleDispatch.Element) :=
  match plan.pieces with
  | some pieces => .ok (pieces.map .text)
  | none => .error (.defined (.raisedInstance (.message .valueError (Core.Text.ofString "empty separator"))))

def compareStockFlatEquality (heap : Heap) (left right : Value) : Except Failure Bool :=
  match left, right with
  | .linkedClass first, .linkedClass second =>
    if first.metaclass.isNone && second.metaclass.isNone &&
        Class.Heap.liveClass heap first && Class.Heap.liveClass heap second then
      .ok (first.identity == second.identity)
    else .error .unsupportedEqualityOperands
  | .float64 first, .float64 second => .ok (Core.Binary64.equal first second)
  | .float64 floating, other | other, .float64 floating =>
    match other.asInt? with
    | some integer => .ok (Core.Binary64.equalInt floating integer)
    | none => .error .unsupportedEqualityOperands
  | .flatList first, .flatList second => heap.listEqual first second
  | .dictionary first, .dictionary second => do
    let some lhs := heap.dictionaryEntries? first | throw .unsupportedEqualityOperands
    let some rhs := heap.dictionaryEntries? second | throw .unsupportedEqualityOperands
    return Core.Module.Dictionary.equalContents lhs rhs
  | _, _ =>
    match heap.flatTupleContents? left, heap.flatTupleContents? right with
    | some first, some second => .ok (Core.Module.TupleDispatch.equalContents first second)
    | _, _ => do
      let some first := left.tupleElement? | throw .unsupportedEqualityOperands
      let some second := right.tupleElement? | throw .unsupportedEqualityOperands
      return first.equal second

def checkedOperandTruth (heap : Heap) (value : Value) : Except Failure Bool :=
  match sequenceValues? heap value with
  | some (_, members) => .ok (!members.isEmpty)
  | none => value.checkedStockTruth heap

def readSequenceIndex (heap : Heap) (receiver index : Value) : Except Failure Value := do
  let some (kind, values) := sequenceValues? heap receiver | throw .unsupportedPreparedCall
  let position ← checkedSequenceIndex kind index
  let some value := Core.Module.sequenceItem? values position
    | throw (sequenceIndexError s!"{kind} index out of range")
  return value

/-- The linked-body profile adds no index conversion or fallback dispatch.
The existing sequence evaluator validates any tuple object's heap witness,
then handles signed bounds and the stock index error. -/
def readTupleIndex (heap : Heap) (receiver index : Value) : Except Failure Value :=
  match receiver, index with
  | .tuple _, .int _ | .tupleObject _, .int _ => readSequenceIndex heap receiver index
  | _, _ => .error .unsupportedPreparedCall

/-- Subscribe to the reached singleton tuple, or report the capture-free
case after index evaluation. A returned cell carries only the live address. -/
def readClosureIndex (heap : Heap) (receiver index : Value) : Except Failure Value := do
  let identity ← match receiver with
    | .closureTuple identity => pure identity
    | .none => throw (.defined (Class.typeError "'NoneType' object is not subscriptable"))
    | _ => throw .unsupportedPreparedCall
  let some [cell] := heap.closureCells? identity | throw .invalidClosureTuple
  let position ← checkedSequenceIndex "tuple" index
  let some member := Core.Module.sequenceItem? [cell] position
    | throw (sequenceIndexError "tuple index out of range")
  return .closureCell member

/-- Checked subscription uses the live exact dictionary payload, or the
existing signed sequence index. Both operands have already been evaluated. -/
def readItemIndex (heap : Heap) (receiver index : Value) : Except Failure Value :=
  match receiver with
  | .dictionary object => readBoundDictionary some heap object .getItem [index]
  | .closureTuple _ => readClosureIndex heap receiver index
  | .collectedTuple tuple => do
    let some (.dictionaryRef _) := (tuple.first :: tuple.rest).getLast? | throw .unsupportedPreparedCall
    let some values := Dispatch.readCollectedTuple heap tuple | throw .unsupportedPreparedCall
    let position ← checkedSequenceIndex "tuple" index
    let some member := Core.Module.sequenceItem? values position
      | throw (sequenceIndexError "tuple index out of range")
    return member
  | _ => readSequenceIndex heap receiver index

def prepareItemStore (heap : Heap) (receiver key source : Value) : Except Failure Class.HeapUpdate :=
  match receiver with
  | .dictionary object =>
    if (heap.dictionaryEntries? object).isSome then
      (Class.storeItem heap receiver key source).map Class.DictionaryUpdate.heapUpdate
    else Class.Prepared.scalarStore heap object key source
  | .flatList object => do
    let some contents := heap.listMembers? object | throw .unsupportedPreparedCall
    let position ← checkedSequenceIndex "list" key
    let some offset := Core.Module.sequenceOffset? contents.length position
      | throw (sequenceIndexError "list assignment index out of range")
    let some item := source.tupleElement? | throw .unsupportedPreparedCall
    return ⟨⟨object.address⟩, listData object (contents.set offset (.atom item)), none⟩
  | _ => (Class.storeItem heap receiver key source).map Class.DictionaryUpdate.heapUpdate

/-- The live list witness and signed index are checked before the old member
is used. This profile does not perform overloaded or in-place element arithmetic. -/
def readListIntIndex (heap : Heap) (receiver : Value) (index : Int) : Except Failure Value := do
  let .flatList _ := receiver | throw .unsupportedAugmentedAssignment
  let value ← readSequenceIndex heap receiver (.int index)
  match value with
  | .int _ => return value
  | _ => throw .unsupportedAugmentedAssignment

/-- The RHS is a closed integer delta. Only a successful old read and sum
prepare a write back into that very same list; no allocation is needed. -/
def prepareListIntAugment (heap : Heap) (receiver : Value) (index delta : Int) : Except Failure Class.HeapUpdate := do
  let old ← readListIntIndex heap receiver index
  let value ← IntegerAugment.add.eval old (.int delta)
  prepareItemStore heap receiver (.int index) value

def readGlobalListIntIndex (globals : GlobalLookup) (heap : Heap) (receiver : String) (index : Int) :
    Except Failure Value := do
  let some value := heap.lookupGlobal globals receiver | throw (.defined (.nameError receiver))
  readListIntIndex heap value index

/-- A failed comparison of two exact dictionary contents is a Boolean.
A stale handle remains a profile fault. Scalar values can still use the
checked scalar equality when a syntactic dictionary candidate was rebound. -/
def compareDictionaryValues (heap : Heap) (left right : Value) : Except Failure Value :=
  match left, right with
  | .dictionary first, .dictionary second =>
    match heap.compareDictionaries first second with
    | .ok () => .ok (.bool true)
    | .error (.defined (.unequalDictionaries ..)) => .ok (.bool false)
    | .error failure => .error failure
  | _, _ => left.compareScalar right

def compareListValues (heap : Heap) (left right : Value) : Except Failure Value :=
  match left, right with
  | .flatList first, .flatList second => (heap.listEqual first second).map .bool
  | _, _ => .error .unsupportedEqualityOperands

def checkFlatListReceiver (heap : Heap) : Value → Except Failure FlatList
  | .flatList object =>
    if (heap.listMembers? object).isSome then .ok object else .error .unsupportedPreparedCall
  | _ => .error .unsupportedPreparedCall

def checkFlatListMethodReceiver (heap : Heap) (method : FlatListMethod) (value : Value) :
    Except Failure FlatList :=
  match value with
  | .none | .int _ | .bool _ | .float64 _ | .text _ =>
    match Class.valueTypeName heap value with
    | some name => .error (Class.missingAttribute name (match method with | .append => "append" | .extend => "extend"))
    | none => .error .unsupportedPreparedCall
  | _ => checkFlatListReceiver heap value

def prepareListMember (heap : Heap) : Value → Except Failure ListMember
  | .flatList child =>
    if (heap.flatListContents? child).isSome then .ok (.list child) else .error .unsupportedPreparedCall
  | value =>
    (value.tupleElement?).elim (.error .unsupportedPreparedCall) (fun item => .ok (.atom item))

def prepareFlatListCall (heap : Heap) (method : FlatListMethod) (object : FlatList) (argument : Value) :
    Except Failure Class.HeapUpdate := do
  let some contents := heap.listMembers? object | throw .unsupportedPreparedCall
  let more ← match method with
    | .append => do
      let item ← prepareListMember heap argument
      match item with
      | .list child =>
        if child.address = object.address then throw .unsupportedPreparedCall else pure [item]
      | .atom _ => pure [item]
    | .extend =>
      let atoms : Except Failure (List Core.Module.TupleDispatch.Element) := match argument with
        | .flatList other =>
          (heap.flatListContents? other).elim (.error .unsupportedPreparedCall) .ok
        | .int _ | .bool _ | .none | .float64 _ => do
          let some name := Class.valueTypeName heap argument | throw .unsupportedPreparedCall
          throw (.defined (Class.typeError s!"'{name}' object is not iterable"))
        | _ => (heap.flatTupleContents? argument).elim (.error .unsupportedPreparedCall) .ok
      atoms.map (List.map ListMember.atom)
  return ⟨⟨object.address⟩, listData object (contents ++ more), none⟩

def allocateListMembers {H : Type} (ops : Preparation H) (heap : H) (members : List ListMember) :
    EStateM.Result Failure H Value :=
  match members.mapM ListMember.atom? with
  | some atoms => allocateFlatList ops heap atoms
  | none =>
    let origin : FlatList := ⟨(ops.project heap).next, []⟩
    .ok (.flatList origin) (ops.allocate heap (.nestedListData origin members))

def applyListDisplay {H : Type} (ops : Preparation H) (heap : H) (values : List Value) :
    EStateM.Result Failure H Value :=
  match values.mapM (prepareListMember (ops.project heap)) with
  | .ok members => allocateListMembers ops heap members
  | .error failure => .error failure heap

def evalListDisplayItemWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (frame : Frame layout) : ListDisplayItem (TupleItem layout) → EStateM Failure H Value
  | .item item => readHeap ops (fun heap => TupleItem.evalIn globals heap frame item)
  | .child items => fun heap => applyFlatList ops heap (evalTupleContentsIn globals (ops.project heap) frame items)

def evalNestedListDisplayWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (items : List (ListDisplayItem (TupleItem layout))) : EStateM Failure H Value := fun heap =>
  match prepareArguments (evalListDisplayItemWith ops globals frame) items heap with
  | .error failure reached => .error failure reached
  | .ok values reached => applyListDisplay ops reached values

def commitFlatListCall {H : Type} (ops : Preparation H) (heap : H) (method : FlatListMethod)
    (object : FlatList) (argument : Value) : EStateM.Result Failure H Value :=
  match prepareFlatListCall (ops.project heap) method object argument with
  | .error failure => .error failure heap
  | .ok update =>
    match applyHeapUpdateWith ops heap update with
    | .ok _ reached => .ok .none reached
    | .error failure reached => .error failure reached

def readListSliceOperand {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (frame : Frame layout) (operand : ListSlice.Input) (heap : H) : EStateM.Result Failure H Value :=
  match operand with
  | .global name => readHeap ops ((NameRead.global name).evalIn globals · frame) heap
  | .display items => allocateFlatList ops heap items
  | .slice name bounds =>
    let view := ops.project heap
    let contents := ((NameRead.global name).evalIn globals view frame).bind (ListSlice.prepare view · bounds)
    applyFlatList ops heap contents

def evalListSliceChain {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (plan : ListSlice.Chain) (heap : H) : EStateM.Result Failure H Value :=
  match readListSliceOperand ops globals frame plan.first heap with
  | .error failure reached => .error failure reached
  | .ok left reached =>
    ListSlice.compareFrom (readListSliceOperand ops globals frame) (ListSlice.equal ∘ ops.project)
      left (plan.second :: plan.rest) reached

/-- A keyed store in the checked linked module-loop body. Read the RHS
before the receiver and index; keep the reached loop target on failure. -/
def prepareDictionaryLoopItem (heap : Heap) (globals : GlobalLookup) (frame : Frame layout)
    (receiver : String) (index : Slot layout) (source : GlobalTupleItem) : Except Failure Class.HeapUpdate := do
  let value ← match source with
    | .literal element => pure (Value.ofTupleElement element)
    | .global name => (NameRead.global name).evalIn globals heap frame
  let target ← (NameRead.global receiver).evalIn globals heap frame
  let key ← frame.read heap index
  return (← Class.storeItem heap target key value).heapUpdate

def applyDictionaryLoopItem {H : Type} (ops : Preparation H) (heap : H) :
    Except Failure Class.HeapUpdate → EStateM.Result Failure H Value
  | .error failure => .error failure heap
  | .ok update =>
    match applyHeapUpdateWith ops heap update with
    | .ok () reached => .ok .none reached
    | .error failure reached => .error failure reached

def Operand.evalWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout) :
    Operand layout → EStateM Failure H Value
  | .preparedCall callee arguments => evalPreparedCall ops globals frame callee arguments
  | .explicitRangeList inputs => fun heap => applyFlatList ops heap
      (prepareExplicitRangeList (ops.project heap)
        (fun name => (NameRead.global name).evalIn globals (ops.project heap) frame) inputs)
  | .explicitRangeListStop stop => fun heap => applyFlatList ops heap
      (prepareExplicitRangeListStop (ops.project heap)
        (fun name => (NameRead.global name).evalIn globals (ops.project heap) frame) stop)
  | .storeDictionaryLoopItem receiver index source => fun heap =>
    applyDictionaryLoopItem ops heap (prepareDictionaryLoopItem (ops.project heap) globals frame receiver index source)
  | .identityGenerator source => fun heap =>
    let reached := ops.project heap
    applyIteratorAction ops heap ((frame.read reached source).bind (Iterator.prepareIdentityGenerator reached))
  | .rangeStop stop => fun heap => allocatePreparedRange ops heap
      (prepareRangeStop (ops.project heap)
        (fun name => (NameRead.global name).evalIn globals (ops.project heap) frame) stop)
  | .tupleLen callee actual => evalTupleLen ops globals frame callee actual
  | .classTest callee subject expected => evalClassTest ops globals frame callee subject expected
  | .binaryInt op left right => do
    let lhs ← left.evalWith ops globals frame
    let rhs ← right.evalWith ops globals frame
    fun heap => withHeap heap (Value.binaryInt op lhs rhs)
  | .augmentName op left right => readHeap ops (fun heap => evalNameAugmentIn globals heap frame op left right)
  | .sequenceIndex receiver index => do
    let target ← receiver.evalWith ops globals frame
    let key ← index.evalWith ops globals frame
    readHeap ops (fun heap => readItemIndex heap target key)
  | .tupleIndex receiver index => do
    let target ← receiver.evalWith ops globals frame
    let key ← index.evalWith ops globals frame
    readHeap ops (fun heap => readTupleIndex heap target key)
  | .closureIndex receiver index => do
    let target ← receiver.evalWith ops globals frame
    let key ← index.evalWith ops globals frame
    readHeap ops (fun heap => readClosureIndex heap target key)
  | .checkUnpack source expected => readHeap ops (fun heap => checkUnpackIn globals heap frame source expected)
  | .textIndex receiver index => fun heap => withHeap heap (readTextIndex receiver index)
  | .textPartition reverse receiver separator => do
    let argument ← separator.evalWith ops globals frame
    readHeap ops (fun heap => callTextPartition heap receiver reverse argument)
  | .textRsplit plan => fun heap => applyFlatList ops heap (prepareTextRsplit plan)
  | .exactBytes expression => pure (.bytes expression.eval)
  | .exactBytesTest test => pure (.bool test.eval)
  | .flatListSliceChain plan => evalListSliceChain ops globals frame plan
  | .stockEquality negated left right => do
    let lhs ← left.evalWith ops globals frame
    let rhs ← right.evalWith ops globals frame
    readHeap ops (fun heap => (compareStockFlatEquality heap lhs rhs).map (fun equal => .bool (equal != negated)))
  | .shortCircuit isOr left right => do
    let value ← left.evalWith ops globals frame
    let taken ← readHeap ops (fun heap => checkedOperandTruth heap value)
    if taken = isOr then pure value else right.evalWith ops globals frame
  | .listPairTuple left right => do
    let lhs ← left.evalWith ops globals frame
    let rhs ← right.evalWith ops globals frame
    fun heap => finishListPairTuple ops heap lhs rhs
  | .dictionaryTuple members => evalDictionaryTupleWith ops frame members
  | .dictionaryMembership negated key receiver => do
    let needle ← key.evalWith ops globals frame
    let object ← receiver.evalWith ops globals frame
    readHeap ops (fun heap => evalDictionaryMembership heap negated needle object)
  | .checkedTruth negated operand => do
    let value ← operand.evalWith ops globals frame
    readHeap ops (fun heap => (checkedOperandTruth heap value).map (fun truth => .bool (truth != negated)))
  | .stockNot operand => do
    let value ← operand.evalWith ops globals frame
    readHeap ops (fun heap => (value.checkedStockTruth heap).map (fun truth => .bool (!truth)))
  | .literal value => pure value
  | .read slot => readHeap ops (frame.read · slot)
  | .readGlobal name => readHeap ops ((NameRead.global name).evalIn globals · frame)
  | .intDivMod op numerator divisor => fun heap =>
    withHeap heap ((op.eval numerator divisor).map Value.int |>.mapError .defined)
  | .augment op left right => fun heap => evalAugmentWith ops heap frame op left right
  | .dictionaryGet test => readHeap ops (fun heap => evalDictionaryGet heap (heap.lookupGlobal globals) test)
  | .listIntIndex receiver index => readHeap ops (fun heap => readGlobalListIntIndex globals heap receiver index)
  | .instanceDictionary receiver => readDictionaryWith ops globals frame receiver
  | .localModuleRead operation => fun heap => operation.prepareWith ops globals frame heap
  | .classObservation operation => readHeap ops (operation.eval globals)
  | .preparedClassBody receiver plan => fun heap => evalPreparedClassBody ops globals frame heap receiver plan
  | .explicitTypeNew call => fun heap => call.evalWith ops globals frame heap
  | .stockTypeCall call => call.evalWith ops globals frame
  | .readAttribute receiver field => readHeap ops fun heap =>
    (receiver.evalIn globals heap frame).bind (fun value => readValueAttribute heap value field)
  | .readReceiverAttribute receiver field => do
    let value ← receiver.evalWith ops globals frame
    readHeap ops (fun heap => readValueAttribute heap value field)
  | .dictionaryDisplay entries => fun heap => applyDictionaryDisplay ops heap (.ok entries)
  | .computedDictionary items => fun heap =>
    applyDictionaryDisplay ops heap (evalComputedDictionaryIn globals (ops.project heap) frame items)
  | .readStockClass receiver => readHeap ops fun heap =>
    (receiver.evalIn globals heap frame).bind (Class.readStockClass heap)
  | .classIs receiver expected => readHeap ops fun heap => do
    let value ← receiver.evalIn globals heap frame
    Class.exactClassIs heap value (fun _ => expected.evalIn globals heap frame)
  | .classValueIs left right => readHeap ops fun heap => do
    let first ← left.evalIn globals heap frame
    let second ← right.evalIn globals heap frame
    Class.exactIdentityIs heap first second
  | .isNone value => readHeap ops fun heap => do
    let reached ← value.evalIn globals heap frame
    return .bool (match reached with | .none => true | _ => false)
  | .stockObjectNe left right => readHeap ops fun heap =>
    (left.evalIn globals heap frame).bind fun lhs =>
      (right.evalIn globals heap frame).bind (Value.stockObjectNe heap lhs)
  | .stockTypeNe callee actual expected => readHeap ops (fun heap => evalStockTypeNe globals heap frame callee actual expected)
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
  | .greaterInt value threshold => readHeap ops (fun heap => evalGreaterInt globals heap frame value threshold)
  | .eqText left right => readHeap ops fun heap => (left.evalIn globals heap frame).bind (·.compareScalar (.text right))
  | .scalarEquality left right => readHeap ops fun heap => do
    let first ← left.evalIn globals heap frame
    let second ← right.evalIn globals heap frame
    first.compareScalar second
  | .dictionaryEquality left right => readHeap ops fun heap => do
    let first ← left.evalIn globals heap frame
    let second ← right.evalIn globals heap frame
    compareDictionaryValues heap first second
  | .tuple items => readHeap ops (evalTupleIn globals · frame items)
  | .trackedTuple items origin => fun heap => evalTrackedTupleWith ops heap globals frame items origin
  | .argumentTuple items => readHeap ops (evalArgumentTupleIn globals · frame items)
  | .assertionTuple items => evalAssertionTupleWith ops globals frame items
  | .nestedListDisplay items => evalNestedListDisplayWith ops globals frame items
  | .flatListEqual left right => do
    let lhs ← left.evalWith ops globals frame
    let rhs ← right.evalWith ops globals frame
    readHeap ops (fun heap => compareListValues heap lhs rhs)
  | .flatListCall method receiver argument => do
    let value ← receiver.evalWith ops globals frame
    let saved ← readHeap ops (fun heap => checkFlatListMethodReceiver heap method value)
    let argument ← argument.evalWith ops globals frame
    fun heap => commitFlatListCall ops heap method saved argument
  | .flatListDisplay items => fun heap =>
    applyFlatList ops heap (evalTupleContentsIn globals (ops.project heap) frame items)
  | .setAlgebra op left right => fun heap =>
    applyStockSet ops heap (evalSetAlgebraIn globals (ops.project heap) frame op left right)
  | .setDisplay items => fun heap => applyStockSet ops heap (evalSetDisplayIn globals (ops.project heap) frame items)
  | .updateSequence value => readHeap ops (evalUpdateSequenceIn globals · frame value)
  | .textSlice receiver bounds => fun heap =>
    withHeap heap ((receiver.slice? bounds).elim (.error (.defined .zeroSliceStep)) (fun result => .ok (.text result)))
  | .closure code select => fun heap => createClosureWith ops heap (frame.closure code select)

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

def expandClassStar (heap : Heap) (value : Value) : Except Failure (List Value) := do
  if let .collectedTuple tuple := value then
    return ← (Dispatch.readCollectedTuple heap tuple).elim (.error .unsupportedClass) .ok
  if let some ("tuple", items) := sequenceValues? heap value then return items
  if let some name := nonIterableSetOperandName? value then
    throw (.defined (Class.typeError s!"Value after * must be an iterable, not {name}"))
  throw .unsupportedClass

/-- A tuple display exposed only to this `*` is an exact, private sequence.
Evaluate all its items before continuing, without publishing a general tuple
of class values. Expansion does not inspect a member's metaclass. -/
def evalClassPartWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout) :
    Class.BasePart (Operand layout) → EStateM Failure H (List Value)
  | .single value => fun heap =>
    match value.evalWith ops globals frame heap with
    | .ok item reached => .ok [item] reached
    | .error failure reached => .error failure reached
  | .starred value => fun heap =>
    match value.evalWith ops globals frame heap with
    | .ok item reached => withHeap reached (expandClassStar (ops.project reached) item)
    | .error failure reached => .error failure reached
  | .tupleDisplay items => prepareArguments (Operand.evalWith ops globals frame) items

/-- Resolve the builtin before evaluating the ordered base operands. Validation
of the captured callable follows base preparation, including any allocation. -/
def evalClassWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (builder : Class.Builder) (frame : Frame layout) (plan : Class.Plan layout (Operand layout)) :
    EStateM Failure H Value := fun heap =>
  if builder == .missing then .error (.defined .missingBuildClass) heap
  else
    match prepareArguments (evalClassPartWith ops globals frame) plan.bases heap with
    | .error failure reached => .error failure reached
    | .ok bases reached =>
      match prepareArguments (Operand.evalWith ops globals frame) plan.metaclass.toList reached with
      | .error failure after => .error failure after
      | .ok metaclass after =>
        match builder with
        | .nonCallable => .error (.defined .notCallable) after
        | .unsupported => .error .unsupportedClass after
        | .missing => .error (.defined .missingBuildClass) after
        | .stock =>
          let heap := ops.project after
          match Class.buildFromBases (heap.lookupGlobal globals) heap frame plan bases.flatten metaclass.head? with
          | .ok definition => .ok (.linkedClass definition) (ops.allocate after (.linkedClass definition))
          | .error failure => .error failure after

/-- Evaluate and expand the sole header operand before testing the captured
builder's callability. The stock route runs only the checked single-base
builder or the bounded native layout failure path. -/
def evalFixedClassWith {H : Type} (ops : Preparation H) (globals : GlobalLookup)
    (builder : Class.Builder) (frame : Frame layout) (plan : Class.FixedPlan layout (Operand layout)) :
    EStateM Failure H Value := fun heap =>
  if builder == .missing then .error (.defined .missingBuildClass) heap
  else
    match prepareArguments (evalClassPartWith ops globals frame) plan.parts heap with
    | .error failure reached => .error failure reached
    | .ok bases reached =>
      match builder with
      | .nonCallable => .error (.defined .notCallable) reached
      | .unsupported => .error .unsupportedClass reached
      | .missing => .error (.defined .missingBuildClass) reached
      | .stock =>
        let heap := ops.project reached
        match Class.buildFixed (heap.lookupGlobal globals) heap frame plan.name bases.flatten plan.assignments with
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
    commitMutationWith ops fun heap => prepareItemStore heap target index value
  | .deleteItem receiver key => do
    let target ← receiver.evalWith ops globals frame
    let index ← key.evalWith ops globals frame
    commitMutationWith ops fun heap => (Class.deleteItem heap target index).map Class.DictionaryUpdate.heapUpdate
  | .augmentListInt receiver index delta => do
    let target ← receiver.evalWith ops globals frame
    commitMutationWith ops fun heap => prepareListIntAugment heap target index delta

def fault (heap : Heap) (stack : Stack) (error : Fault) : Transition :=
  (some (.fault error), .faulted heap stack error)

def fail (heap : Heap) (stack : Stack) : Failure → Transition
  | .defined error => (none, .delivering heap stack (.error error))
  | .danglingCell identity => fault heap stack (.danglingCell identity)
  | .unsupportedTupleElement => fault heap stack .unsupportedTupleElement
  | .unsupportedFloatOperand => fault heap stack .unsupportedFloatOperand
  | .unsupportedDictionaryOperand => fault heap stack .unsupportedDictionaryOperand
  | .unsupportedStockClassReceiver => fault heap stack .unsupportedStockClassReceiver
  | .unsupportedClosureReceiver => fault heap stack .unsupportedClosureReceiver
  | .invalidClosureTuple => fault heap stack .invalidClosureTuple
  | .unsupportedEqualityOperands => fault heap stack .unsupportedEqualityOperands
  | .unsupportedStockComparisonOperands => fault heap stack .unsupportedStockComparisonOperands
  | .unsupportedAugmentedAssignment => fault heap stack .unsupportedAugmentedAssignment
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

/-- Positional calls must match the retained row. Other binding routes
are outside this profile, rather than approximated by an arity exception. -/
def prepareIntNew (table : CodeTable) (heap : Heap) (cls : LinkedClass)
    (arity : Nat) : Except Failure (Option Function) := do
  let some fn ← Class.intAllocator? heap cls | return none
  let .ok row := Dispatch.resolve table fn.code | throw .unsupportedClass
  unless arity < 5 && row.parameters.slots.length == arity + 1 do throw .unsupportedClass
  return some fn

/-- Neither an exact builtin `int` nor an exact builtin `float` can be
an instance of the checked proper `int` subclass. No init lookup is
performed; a return outside this numeric domain is refused. -/
def finishIntNew : Value → Except Failure Value
  | value@(.int _) | value@(.float64 _) => .ok value
  | _ => .error .unsupportedClass

def invokeNative (table : CodeTable) (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack)
    (arguments : List Value) (native : NativeCallable) (globals : GlobalLookup := fun _ => none) : Transition :=
  match native with
  | .stockObject => callStockObject heap caller stack arguments.length
  | .linkedClass definition =>
    match prepareIntNew table heap definition arguments.length with
    | .error failure => fail heap stack failure
    | .ok (some fn) =>
      let callee := Value.function fn
      match Dispatch.dispatch table callee (.linkedClass definition :: arguments) heap (intNewCaller caller) stack with
      | .ok active => (some (.enter callee), enter active)
      | .error failure => failDispatch heap stack failure
    | .ok none =>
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
  | .classMethodAccess (.bound method) =>
    match ClassMethod.prepareBound heap method arguments with
    | .error failure => fail heap stack failure
    | .ok (fn, owner) =>
      let callee := Value.function fn
      match Dispatch.dispatch table callee [owner] heap caller stack with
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
    match invokeImmediate Preparation.ordinary heap arguments native globals table with
    | .ok value reached => (none, .receiving reached caller stack (.ok value))
    | .error error reached => fail reached stack error

def receiveIntNew (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack)
    (destination : Option (Destination caller.layout)) (body : Body caller.layout) (value : Value) : Transition :=
  match finishIntNew value with
  | .ok result => (none, .receiving heap (afterInitializerCaller caller destination body) stack (.ok result))
  | .error failure => fail heap stack failure

def receiveInitializer (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack)
    (instanceValue : LinkedInstance) (destination : Option (Destination caller.layout))
    (body : Body caller.layout) (value : Value) : Transition :=
  match Class.finishInitializer heap instanceValue value with
  | .ok result => (none, .receiving heap (afterInitializerCaller caller destination body) stack (.ok result))
  | .error failure => fail heap stack failure

/-- Use stock cursors for ranges, text, shared lists and dictionaries,
and preserve the identity of already-live handles. -/
def prepareLinkedIteration (heap : Heap) (value : Value) : Except Failure Iterator.Action :=
  match value with
  | .flatList _ | .listIterator _ | .tupleIterator _ | .rangeRef .. | .liveIterator _
  | .dictionary _ | .dictionaryView _ | .text _ => Iterator.acquire heap value
  | _ =>
    if (Iterator.nonIterableType? heap value).isSome then Iterator.acquire heap value
    else .error .unsupportedPreparedCall

def finishIterationStep {H : Type} : EStateM.Result Failure H Value → EStateM.Result Failure H (Option Value)
  | .ok value heap => .ok (some value) heap
  | .error (.defined (.raisedInstance (.empty .stopIteration))) heap => .ok none heap
  | .error failure heap => .error failure heap

def tryOperations (globals : GlobalLookup) :
    Try.Operations layout (Call.Environment layout) (Operand layout) (NameRead layout) where
  eval environment operand :=
    match operand.prepareIn globals environment.1 environment.2 with
    | .ok value heap => .ok value (heap, environment.2)
    | .error failure heap => .error failure (heap, environment.2)
  readName environment name := name.evalIn globals environment.1 environment.2
  heap environment := environment.1
  write environment slot value := environment.2.write environment.1 slot value
  acquireIteration environment input :=
    Try.mapReached (·, environment.2)
      (applyIteratorAction .ordinary environment.1 (prepareLinkedIteration environment.1 input))
  nextIteration environment iterator :=
    Try.mapReached (·, environment.2) (finishIterationStep
      (advanceIteratorWith .ordinary globals environment.1 iterator))

def afterTry (outcome : Try.Outcome (Call.Environment layout)) (next : Body layout) (stack : Stack) :
    Transition :=
  match outcome.completion with
  | .ok () => (none, .running outcome.reached.1 outcome.reached.2 next stack)
  | .error failure => fail outcome.reached.1 stack failure

def finallyStep (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (cursor : Try.Finally.Cursor layout (Operand layout)) (next : Body layout) (stack : Stack) : Transition :=
  let write := fun (environment : Call.Environment layout) name value =>
    (environment.1.writeGlobal name value, environment.2)
  match Try.Finally.advance (tryOperations globals) write (heap, frame) cursor with
  | .ok (.inr progress) reached => (none, .running reached.1 reached.2 (.tryFinally progress next) stack)
  | .ok (.inl none) reached => (none, .running reached.1 reached.2 next stack)
  | .ok (.inl (some value)) reached => (none, .delivering reached.1 stack (.ok value))
  | .error failure reached => fail reached.1 stack failure

def afterFixedClass (builder : Class.Builder) (globals : GlobalLookup) (heap : Heap)
    (frame : Frame layout) (destination : Fin layout.locals) (classPlan : Class.FixedPlan layout (Operand layout))
    (plan : Try.Plan layout (Operand layout) (NameRead layout)) (next : Body layout) (stack : Stack) : Transition :=
  let result := Try.mapReached (fun reached => (reached, frame))
    (evalFixedClassWith Preparation.ordinary globals builder frame classPlan heap)
  afterTry (Try.afterStore (tryOperations globals) (.local destination) plan result) next stack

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

def invoke (table : CodeTable) (globals : GlobalLookup) (heap : Heap) (frame : Frame layout)
    (callee : Operand layout) (arguments : List (Operand layout)) (continuation : Continuation layout)
    (stack : Stack) : Transition :=
  match evalCallIn globals heap frame callee arguments with
  | .error error reached => fail reached stack error
  | .ok (value, values) reached =>
    let caller := ⟨_, frame, continuation⟩
    match value.nativeCallable? with
    | some native => invokeNative table reached caller stack values native globals
    | none =>
      match Dispatch.dispatch table value values reached caller stack with
      | .ok active => (some (.enter value), enter active)
      | .error error => failDispatch reached stack error

def receive (globals : GlobalLookup) (heap : Heap) (caller : Call.Saved Continuation)
    (stack : Stack) (result : Except RuntimeError Value) : Transition :=
  match caller.continuation with
  | some (.protectedCall plan, next) =>
    afterTry (Try.afterCall (tryOperations globals) (heap, caller.frame) plan result) next stack
  | continuation =>
    match result with
    | .error error => (none, .delivering heap stack (.error error))
    | .ok value =>
      match continuation with
      | some (.store slot, body) => resumeStore heap caller.frame slot value body stack
      | some (.discard, body) => (none, .running heap caller.frame body stack)
      | some (.assertEqual expected, body) =>
        (none, .running heap caller.frame (body.checkReturnedEquality value expected) stack)
      | some (.intReturn operator stage, _) =>
        match resumeIntReturn operator stage value with
        | .ok (.inl next) => (none, .running heap caller.frame next stack)
        | .ok (.inr returned) => (none, .delivering heap stack (.ok returned))
        | .error failure => fail heap stack failure
      | some (.initializer instanceValue destination, body) =>
        receiveInitializer heap caller stack instanceValue destination body value
      | some (.intNew destination, body) => receiveIntNew heap caller stack destination body value
      | some (.protectedCall _, _) | none => (none, .delivering heap stack (.ok value))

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
  | .running heap frame (.storeGlobal name operand next) stack =>
    some <| match operand.prepareIn globals heap frame with
    | .ok value reached => (none, .running (reached.writeGlobal name value) frame next stack)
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
  | .running heap frame (.tryFinally cursor next) stack =>
    some (finallyStep globals heap frame cursor next stack)
  | .running heap frame (.tryClass destination classPlan plan next) stack =>
    some (afterFixedClass builder globals heap frame destination classPlan plan next stack)
  | .running heap frame (.tryCall callee plan next) stack =>
    some (invoke table globals heap frame callee [] none (protectedCaller frame plan next :: stack))
  | .running heap frame (.invoke callee arguments continuation) stack =>
    some (invoke table globals heap frame callee arguments continuation stack)
  | .delivering heap stack result =>
    let exit := Call.finish heap stack result
    some <| match exit.delivery with
    | .terminal observed => (some (.complete observed), .finished exit.heap observed)
    | .resume caller observed => (some (.resume observed), .receiving exit.heap caller exit.stack observed)
  | .receiving heap caller stack result => some (receive globals heap caller stack result)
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
  | globalFound {heap name value} : heap.lookupGlobal globals name = some value →
      EvaluatesIn globals frame heap (.readGlobal name) (.ok value heap)
  | globalMissing {heap name} : heap.lookupGlobal globals name = none →
      EvaluatesIn globals frame heap (.readGlobal name) (.error (.defined (.nameError name)) heap)
  | intDivMod (heap : Heap) (op : IntDivModOp) (numerator divisor : Int) :
      EvaluatesIn globals frame heap (.intDivMod op numerator divisor)
        (withHeap heap ((op.eval numerator divisor).map Value.int |>.mapError .defined))
  | augment (heap : Heap) (op : IntegerAugment) (left right : Slot layout) :
      EvaluatesIn globals frame heap (.augment op left right)
        (evalAugmentWith Preparation.ordinary heap frame op left right)
  | trackedTuple (heap : Heap) (items : List (TupleItem layout)) (origin : Bool) :
      EvaluatesIn globals frame heap (.trackedTuple items origin)
        (evalTrackedTupleWith Preparation.ordinary heap globals frame items origin)
  | dictionaryGet (heap : Heap) (test : Core.Module.Dictionary.Get) :
      EvaluatesIn globals frame heap (.dictionaryGet test) (withHeap heap (evalDictionaryGet heap (heap.lookupGlobal globals) test))
  | listIntIndex (heap : Heap) (receiver : String) (index : Int) :
      EvaluatesIn globals frame heap (.listIntIndex receiver index) (withHeap heap (readGlobalListIntIndex globals heap receiver index))
  | checkUnpack (heap : Heap) (source : NameRead layout) (expected : Nat) :
      EvaluatesIn globals frame heap (.checkUnpack source expected)
        (withHeap heap (checkUnpackIn globals heap frame source expected))
  | textIndex (heap : Heap) (receiver : Core.Text) (index : Int) :
      EvaluatesIn globals frame heap (.textIndex receiver index)
        (withHeap heap (readTextIndex receiver index))
  | textPartition (heap : Heap) (reverse : Bool) (receiver : Core.Text) (separator : Operand layout) :
      EvaluatesIn globals frame heap (.textPartition reverse receiver separator)
        ((do
          let argument ← separator.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached => callTextPartition reached receiver reverse argument) :
            EStateM Failure Heap Value) heap)
  | textRsplit (heap : Heap) (plan : Core.Text.Rsplit.Plan) :
      EvaluatesIn globals frame heap (.textRsplit plan)
        (applyFlatList Preparation.ordinary heap (prepareTextRsplit plan))
  | exactBytes (heap : Heap) (expression : Core.Bytes.Expr) :
      EvaluatesIn globals frame heap (.exactBytes expression) (.ok (.bytes expression.eval) heap)
  | exactBytesTest (heap : Heap) (test : Core.Bytes.Test) :
      EvaluatesIn globals frame heap (.exactBytesTest test) (.ok (.bool test.eval) heap)
  | flatListSliceChain (heap : Heap) (plan : ListSlice.Chain) :
      EvaluatesIn globals frame heap (.flatListSliceChain plan)
        (evalListSliceChain Preparation.ordinary globals frame plan heap)
  | stockEquality (heap : Heap) (negated : Bool) (left right : Operand layout) :
      EvaluatesIn globals frame heap (.stockEquality negated left right)
        ((do
          let lhs ← left.evalWith Preparation.ordinary globals frame
          let rhs ← right.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached =>
            (compareStockFlatEquality reached lhs rhs).map (fun equal => .bool (equal != negated))) :
            EStateM Failure Heap Value) heap)
  | shortCircuit (heap : Heap) (isOr : Bool) (left right : Operand layout) :
      EvaluatesIn globals frame heap (.shortCircuit isOr left right)
        ((do
          let value ← left.evalWith Preparation.ordinary globals frame
          let taken ← readHeap Preparation.ordinary (fun reached => checkedOperandTruth reached value)
          if taken = isOr then pure value else right.evalWith Preparation.ordinary globals frame :
            EStateM Failure Heap Value) heap)
  | dictionaryTuple (heap : Heap) (members : List (Slot layout)) :
      EvaluatesIn globals frame heap (.dictionaryTuple members)
        (evalDictionaryTupleWith .ordinary frame members heap)
  | listPairTuple (heap : Heap) (left right : Operand layout) :
      EvaluatesIn globals frame heap (.listPairTuple left right)
        ((do
          let lhs ← left.evalWith Preparation.ordinary globals frame
          let rhs ← right.evalWith Preparation.ordinary globals frame
          (fun h => finishListPairTuple Preparation.ordinary h lhs rhs) : EStateM Failure Heap Value) heap)
  | dictionaryMembership (heap : Heap) (negated : Bool) (key receiver : Operand layout) :
      EvaluatesIn globals frame heap (.dictionaryMembership negated key receiver)
        ((do
          let needle ← key.evalWith Preparation.ordinary globals frame
          let object ← receiver.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached => evalDictionaryMembership reached negated needle object) :
            EStateM Failure Heap Value) heap)
  | checkedTruth (heap : Heap) (negated : Bool) (operand : Operand layout) :
      EvaluatesIn globals frame heap (.checkedTruth negated operand)
        ((do
          let value ← operand.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached =>
            (checkedOperandTruth reached value).map (fun truth => .bool (truth != negated))) :
            EStateM Failure Heap Value) heap)
  | stockNot (heap : Heap) (operand : Operand layout) :
      EvaluatesIn globals frame heap (.stockNot operand)
        ((do
          let value ← operand.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached =>
            (value.checkedStockTruth reached).map (fun truth => .bool (!truth))) :
            EStateM Failure Heap Value) heap)
  | readStockClass (heap : Heap) (receiver : NameRead layout) :
      EvaluatesIn globals frame heap (.readStockClass receiver)
        (withHeap heap ((receiver.evalIn globals heap frame).bind (Class.readStockClass heap)))
  | classValueIs (heap : Heap) (left right : NameRead layout) :
      EvaluatesIn globals frame heap (.classValueIs left right)
        (withHeap heap (do
          let first ← left.evalIn globals heap frame
          let second ← right.evalIn globals heap frame
          Class.exactIdentityIs heap first second))
  | isNone (heap : Heap) (value : NameRead layout) :
      EvaluatesIn globals frame heap (.isNone value)
        (withHeap heap (do
          let reached ← value.evalIn globals heap frame
          return .bool (match reached with | .none => true | _ => false)))
  | classIs (heap : Heap) (receiver expected : NameRead layout) :
      EvaluatesIn globals frame heap (.classIs receiver expected)
        (withHeap heap ((receiver.evalIn globals heap frame).bind fun value =>
          Class.exactClassIs heap value (fun _ => expected.evalIn globals heap frame)))
  | instanceDictionary (heap : Heap) (receiver : NameRead layout) :
      EvaluatesIn globals frame heap (.instanceDictionary receiver)
        (readDictionaryWith Preparation.ordinary globals frame receiver heap)
  | localModuleRead (heap : Heap) (operation : LocalModuleRead layout) :
      EvaluatesIn globals frame heap (.localModuleRead operation)
        (operation.prepareWith Preparation.ordinary globals frame heap)
  | classObservation (heap : Heap) (operation : Class.Observation) :
      EvaluatesIn globals frame heap (.classObservation operation)
        (withHeap heap (operation.eval globals heap))
  | preparedClassBody (heap : Heap) (receiver : NameRead layout) (plan : Class.Prepared.Plan) :
      EvaluatesIn globals frame heap (.preparedClassBody receiver plan)
        (evalPreparedClassBody Preparation.ordinary globals frame heap receiver plan)
  | explicitTypeNew (heap : Heap) (call : ExplicitTypeNew layout) :
      EvaluatesIn globals frame heap (.explicitTypeNew call)
        (call.evalWith Preparation.ordinary globals frame heap)
  | stockTypeCall (heap : Heap) (call : StockTypeCall layout) :
      EvaluatesIn globals frame heap (.stockTypeCall call)
        (call.evalWith Preparation.ordinary globals frame heap)
  | readAttribute (heap : Heap) (receiver : NameRead layout) (field : String) :
      EvaluatesIn globals frame heap (.readAttribute receiver field)
        (withHeap heap ((receiver.evalIn globals heap frame).bind fun value => readValueAttribute heap value field))
  | readReceiverAttribute (heap : Heap) (receiver : Operand layout) (field : String) :
      EvaluatesIn globals frame heap (.readReceiverAttribute receiver field)
        ((do
          let value ← receiver.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached => readValueAttribute reached value field) :
            EStateM Failure Heap Value) heap)
  | dictionaryDisplay (heap : Heap) (entries : List Core.Module.Dictionary.Entry) :
      EvaluatesIn globals frame heap (.dictionaryDisplay entries)
        (.ok (.dictionary (heap.materializeDictionary entries).1) (heap.materializeDictionary entries).2)
  | computedDictionary (heap : Heap) (items : List (NameRead layout)) :
      EvaluatesIn globals frame heap (.computedDictionary items)
        (applyDictionaryDisplay Preparation.ordinary heap (evalComputedDictionaryIn globals heap frame items))
  | stockObjectNe (heap : Heap) (left right : NameRead layout) :
      EvaluatesIn globals frame heap (.stockObjectNe left right)
        (withHeap heap ((left.evalIn globals heap frame).bind fun a =>
          (right.evalIn globals heap frame).bind (Value.stockObjectNe heap a)))
  | stockTypeNe (heap : Heap) (callee actual expected : NameRead layout) :
      EvaluatesIn globals frame heap (.stockTypeNe callee actual expected)
        (withHeap heap (evalStockTypeNe globals heap frame callee actual expected))
  | tupleLen (heap : Heap) (callee actual : NameRead layout) :
      EvaluatesIn globals frame heap (.tupleLen callee actual)
        (evalTupleLen Preparation.ordinary globals frame callee actual heap)
  | classTest (heap : Heap) (callee : NameRead layout) (subject : PreparedArgument layout)
      (expected : List (PreparedArgument layout)) :
      EvaluatesIn globals frame heap (.classTest callee subject expected)
        (evalClassTest Preparation.ordinary globals frame callee subject expected heap)
  | explicitRangeList (heap : Heap) (inputs : List Int) :
      EvaluatesIn globals frame heap (.explicitRangeList inputs) (applyFlatList .ordinary heap
        (prepareExplicitRangeList heap (fun name => (NameRead.global name).evalIn globals heap frame) inputs))
  | explicitRangeListStop (heap : Heap) (stop : String) :
      EvaluatesIn globals frame heap (.explicitRangeListStop stop) (applyFlatList .ordinary heap
        (prepareExplicitRangeListStop heap (fun name => (NameRead.global name).evalIn globals heap frame) stop))
  | storeDictionaryLoopItem (heap : Heap) (receiver : String) (index : Slot layout) (source : GlobalTupleItem) :
      EvaluatesIn globals frame heap (.storeDictionaryLoopItem receiver index source)
        (applyDictionaryLoopItem .ordinary heap (prepareDictionaryLoopItem heap globals frame receiver index source))
  | identityGenerator (heap : Heap) (source : Slot layout) :
      EvaluatesIn globals frame heap (.identityGenerator source)
        (applyIteratorAction .ordinary heap ((frame.read heap source).bind (Iterator.prepareIdentityGenerator heap)))
  | rangeStop (heap : Heap) (stop : String) :
      EvaluatesIn globals frame heap (.rangeStop stop) (allocatePreparedRange .ordinary heap
        (prepareRangeStop heap (fun name => (NameRead.global name).evalIn globals heap frame) stop))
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
  | greaterInt (heap : Heap) (value : TupleItem layout) (threshold : Int) :
      EvaluatesIn globals frame heap (.greaterInt value threshold)
        (withHeap heap (evalGreaterInt globals heap frame value threshold))
  | eqInt (heap : Heap) (left : NameRead layout) (right : Int) :
      EvaluatesIn globals frame heap (.eqInt left right)
        (withHeap heap ((left.evalIn globals heap frame).bind (·.equalInt right)))
  | eqText (heap : Heap) (left : NameRead layout) (right : Core.Text) :
      EvaluatesIn globals frame heap (.eqText left right)
        (withHeap heap ((left.evalIn globals heap frame).bind (·.compareScalar (.text right))))
  | scalarEquality (heap : Heap) (left right : NameRead layout) :
      EvaluatesIn globals frame heap (.scalarEquality left right)
        (withHeap heap (do
          let first ← left.evalIn globals heap frame
          let second ← right.evalIn globals heap frame
          first.compareScalar second))
  | dictionaryEquality (heap : Heap) (left right : NameRead layout) :
      EvaluatesIn globals frame heap (.dictionaryEquality left right)
        (withHeap heap (do
          let first ← left.evalIn globals heap frame
          let second ← right.evalIn globals heap frame
          compareDictionaryValues heap first second))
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
  | augmentName (heap : Heap) (op : IntegerAugment) (left right : TupleItem layout) :
      EvaluatesIn globals frame heap (.augmentName op left right)
        (withHeap heap (evalNameAugmentIn globals heap frame op left right))
  | updateSequence (heap : Heap) (value : Core.Module.Dictionary.UpdateSequence (TupleItem layout)) :
      EvaluatesIn globals frame heap (.updateSequence value)
        (withHeap heap (evalUpdateSequenceIn globals heap frame value))
  | sequenceIndex (heap : Heap) (receiver index : Operand layout) :
      EvaluatesIn globals frame heap (.sequenceIndex receiver index)
        ((do
          let target ← receiver.evalWith Preparation.ordinary globals frame
          let key ← index.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached => readItemIndex reached target key) :
            EStateM Failure Heap Value) heap)
  | tupleIndex (heap : Heap) (receiver index : Operand layout) :
      EvaluatesIn globals frame heap (.tupleIndex receiver index)
        ((do
          let target ← receiver.evalWith Preparation.ordinary globals frame
          let key ← index.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached => readTupleIndex reached target key) :
            EStateM Failure Heap Value) heap)
  | closureIndex (heap : Heap) (receiver index : Operand layout) :
      EvaluatesIn globals frame heap (.closureIndex receiver index)
        ((do
          let target ← receiver.evalWith Preparation.ordinary globals frame
          let key ← index.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached => readClosureIndex reached target key) :
            EStateM Failure Heap Value) heap)
  | setAlgebra (heap : Heap) (op : Core.Module.StockSet.Algebra) (left right : NameRead layout) :
      EvaluatesIn globals frame heap (.setAlgebra op left right)
        (applyStockSet .ordinary heap (evalSetAlgebraIn globals heap frame op left right))
  | setDisplay (heap : Heap) (items : List (Core.Module.Dictionary.UpdateItem (TupleItem layout))) :
      EvaluatesIn globals frame heap (.setDisplay items)
        (applyStockSet .ordinary heap (evalSetDisplayIn globals heap frame items))
  | nestedListDisplay (heap : Heap) (items : List (ListDisplayItem (TupleItem layout))) :
      EvaluatesIn globals frame heap (.nestedListDisplay items)
        (evalNestedListDisplayWith .ordinary globals frame items heap)
  | flatListEqual (heap : Heap) (left right : Operand layout) :
      EvaluatesIn globals frame heap (.flatListEqual left right)
        ((do
          let lhs ← left.evalWith Preparation.ordinary globals frame
          let rhs ← right.evalWith Preparation.ordinary globals frame
          readHeap Preparation.ordinary (fun reached => compareListValues reached lhs rhs) :
            EStateM Failure Heap Value) heap)
  | flatListCall (heap : Heap) (method : FlatListMethod) (receiver argument : Operand layout) :
      EvaluatesIn globals frame heap (.flatListCall method receiver argument)
        ((do
          let value ← receiver.evalWith Preparation.ordinary globals frame
          let saved ← readHeap Preparation.ordinary (fun reached => checkFlatListMethodReceiver reached method value)
          let argument ← argument.evalWith Preparation.ordinary globals frame
          fun reached => commitFlatListCall Preparation.ordinary reached method saved argument :
            EStateM Failure Heap Value) heap)
  | flatListDisplay (heap : Heap) (items : List (TupleItem layout)) :
      EvaluatesIn globals frame heap (.flatListDisplay items)
        (applyFlatList Preparation.ordinary heap (evalTupleContentsIn globals heap frame items))
  | assertionTuple (heap : Heap) (items : List (TupleItem layout)) :
      EvaluatesIn globals frame heap (.assertionTuple items)
        (evalAssertionTupleWith .ordinary globals frame items heap)
  | argumentTuple (heap : Heap) (items : List (TupleItem layout)) :
      EvaluatesIn globals frame heap (.argumentTuple items)
        (withHeap heap (evalArgumentTupleIn globals heap frame items))
  | tuple (heap : Heap) (items : List (TupleItem layout)) :
      EvaluatesIn globals frame heap (.tuple items) (withHeap heap (evalTupleIn globals heap frame items))
  | textSlice (heap : Heap) (receiver : Core.Text) (bounds : Core.SliceBounds) :
      EvaluatesIn globals frame heap (.textSlice receiver bounds)
        (withHeap heap ((receiver.slice? bounds).elim (.error (.defined .zeroSliceStep)) (fun result => .ok (.text result))))
  | closure (heap : Heap) (code : CodeRef) (select : Fin code.layout.captures → CaptureSlot layout) :
      EvaluatesIn globals frame heap (.closure code select)
        (createClosureWith Preparation.ordinary heap (frame.closure code select))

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
  | nonCallableBytes (value : List UInt8) :
      Rejects table arguments heap (.bytes value) (.call (.defined .notCallable))
  | nonCallableClassMethod (value : ClassMethod) :
      Rejects table arguments heap (.classMethod value) (.call (.defined .notCallable))
  | nonCallableLocalModule (value : LocalModule) :
      Rejects table arguments heap (.localModule value) (.call (.defined .notCallable))
  | nonCallableText (value : Core.Text) :
      Rejects table arguments heap (.text value) (.call (.defined .notCallable))
  | nonCallableDictionaryView (identity : CellId) :
      Rejects table arguments heap (.dictionaryView identity) (.call (.defined .notCallable))
  | nonCallableStockSet (identity : CellId) :
      Rejects table arguments heap (.stockSet identity) (.call (.defined .notCallable))
  | dictionaryViewData (kind : Core.Module.Dictionary.ViewKind) (receiver : Core.Module.Dictionary.Object) :
      Rejects table arguments heap (.dictionaryViewData kind receiver) (.call (.defined .notCallable))
  | stockSetData (members : List Core.Module.StockSet.Member) :
      Rejects table arguments heap (.stockSetData members) (.call (.defined .notCallable))
  | nonCallableFlatList (object : FlatList) :
      Rejects table arguments heap (.flatList object) (.call (.defined .notCallable))
  | nonCallableFlatListData (object : FlatList) (contents : List Core.Module.TupleDispatch.Element) :
      Rejects table arguments heap (.flatListData object contents) (.call (.defined .notCallable))
  | nonCallableNestedListData (object : FlatList) (contents : List ListMember) :
      Rejects table arguments heap (.nestedListData object contents) (.call (.defined .notCallable))
  | nonCallableUpdateSequence (value : Core.Module.Dictionary.UpdateSequence Core.Module.Dictionary.Atom) :
      Rejects table arguments heap (.updateSequence value) (.call (.defined .notCallable))
  | nonCallableExceptionTuple (classes : List ExceptionClass) :
      Rejects table arguments heap (.exceptionTypeTuple classes) (.call (.defined .notCallable))
  | nonCallableTuple (items : List Core.Module.TupleDispatch.Element) :
      Rejects table arguments heap (.tuple items) (.call (.defined .notCallable))
  | nonCallableFunctionTuple (first : Function) (rest : List Function) :
      Rejects table arguments heap (.functionTuple first rest) (.call (.defined .notCallable))
  | nonCallableTupleObject (object : Core.Module.TupleDispatch.Object) :
      Rejects table arguments heap (.tupleObject object) (.call (.defined .notCallable))
  | collectedTuple {object} :
      Rejects table arguments heap (.collectedTuple object) (.call (.defined .notCallable))
  | listPairTuple {object} :
      Rejects table arguments heap (.listPairTuple object) (.call (.defined .notCallable))
  | assertionTuple {object} :
      Rejects table arguments heap (.assertionTuple object) (.call (.defined .notCallable))
  | closureTuple (identity : CellId) :
      Rejects table arguments heap (.closureTuple identity) (.call (.defined .notCallable))
  | closureCell (identity : CellId) :
      Rejects table arguments heap (.closureCell identity) (.call (.defined .notCallable))
  | closureTupleData (cells : List CellId) :
      Rejects table arguments heap (.closureTupleData cells) (.call (.defined .notCallable))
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
  | nonCallableListIterator (identity : CellId) :
      Rejects table arguments heap (.listIterator identity) (.call (.defined .notCallable))
  | listIteratorData (cursor : ListIteratorCursor) :
      Rejects table arguments heap (.listIteratorData cursor) (.call (.defined .notCallable))
  | rangeRef (kind : Iterator.RangeKind) (identity : CellId) :
      Rejects table arguments heap (.rangeRef kind identity) (.call (.defined .notCallable))
  | liveIterator (identity : CellId) :
      Rejects table arguments heap (.liveIterator identity) (.call (.defined .notCallable))
  | liveIteratorData (cursor : LiveIteratorCursor) :
      Rejects table arguments heap (.liveIteratorData cursor) (.call (.defined .notCallable))
  | rangeState (kind : Iterator.RangeKind) (cursor : Iterator.RangeCursor) :
      Rejects table arguments heap (.rangeState kind cursor) (.call (.defined .notCallable))
  | dictionaryData (entries : List Core.Module.Dictionary.Entry) :
      Rejects table arguments heap (.dictionaryData entries) (.call (.defined .notCallable))
  | namespaceDictionaryData (entries : List Core.Module.Dictionary.NamespaceEntry) :
      Rejects table arguments heap (.namespaceDictionaryData entries) (.call (.defined .notCallable))
  | linkedInstanceData (instanceValue : LinkedInstance) (dictionary : Option Core.Module.Dictionary.Object) :
      Rejects table arguments heap (.linkedInstanceData instanceValue dictionary) (.call (.defined .notCallable))
  | unsupportedCallable (kind : ExceptionClass) :
      Rejects table arguments heap (.exceptionClass kind) (.call .unsupportedCallable)
  | missing (fn : Function) (absent : table fn.code.key = none) :
      Rejects table arguments heap (.function fn) (.missingCode fn.code.key)
  | mismatch (fn : Function) (entry : Dispatch.Entry Body)
      (found : table fn.code.key = some entry) (different : entry.layout ≠ fn.code.layout) :
      Rejects table arguments heap (.function fn) (.layoutMismatch fn.code.layout entry.layout)
  | binding {fn : Function} {definition : Dispatch.Definition Body fn.code.layout} {failure : Failure}
      (found : Dispatch.Resolves table fn.code definition)
      (refused : Dispatch.bindDefinition fn definition arguments heap = .error failure) :
      Rejects table arguments heap (.function fn) (.call failure)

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
  | storeGlobal {heap reached stack layout} {frame : Frame layout} {name operand next value} :
      EvaluatesIn globals frame heap operand (.ok value reached) →
      StepWith table globals builder (.running heap frame (.storeGlobal name operand next) stack) none
        (.running (reached.writeGlobal name value) frame next stack)
  | storeGlobalError {heap reached stack layout} {frame : Frame layout} {name operand next error} :
      EvaluatesIn globals frame heap operand (.error error reached) →
      StepWith table globals builder (.running heap frame (.storeGlobal name operand next) stack)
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
  | tryFinally {heap frame cursor next stack} :
      StepWith table globals builder (.running heap frame (.tryFinally cursor next) stack)
        (finallyStep globals heap frame cursor next stack).1
        (finallyStep globals heap frame cursor next stack).2
  | tryClass {heap stack layout} {frame : Frame layout} {destination classPlan plan next} :
      StepWith table globals builder (.running heap frame (.tryClass destination classPlan plan next) stack)
        (afterFixedClass builder globals heap frame destination classPlan plan next stack).1
        (afterFixedClass builder globals heap frame destination classPlan plan next stack).2
  | tryCall {heap stack layout} {frame : Frame layout} {callee plan next} :
      StepWith table globals builder (.running heap frame (.tryCall callee plan next) stack)
        (invoke table globals heap frame callee [] none (protectedCaller frame plan next :: stack)).1
        (invoke table globals heap frame callee [] none (protectedCaller frame plan next :: stack)).2
  | call {heap reached stack layout} {frame : Frame layout} {callee arguments continuation value values active} :
      InputsIn globals frame heap callee arguments (.ok (value, values) reached) →
      Dispatch.Dispatches table values reached ⟨layout, frame, continuation⟩ stack value active →
      StepWith table globals builder (.running heap frame (.invoke callee arguments continuation) stack)
        (some (.enter value)) (enter active)
  | nativeCall {heap reached stack layout} {frame : Frame layout} {callee arguments continuation values native} :
      InputsIn globals frame heap callee arguments (.ok (NativeCallable.value native, values) reached) →
      StepWith table globals builder (.running heap frame (.invoke callee arguments continuation) stack)
        (invokeNative table reached ⟨layout, frame, continuation⟩ stack values native globals).1
        (invokeNative table reached ⟨layout, frame, continuation⟩ stack values native globals).2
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
  | receiveAssertEqual {heap caller stack value expected body} :
      caller.continuation = some (.assertEqual expected, body) →
      StepWith table globals builder (.receiving heap caller stack (.ok value)) none
        (.running heap caller.frame (body.checkReturnedEquality value expected) stack)
  | receiveIntReturn {heap caller stack value operator stage body} :
      caller.continuation = some (.intReturn operator stage, body) →
      StepWith table globals builder (.receiving heap caller stack (.ok value))
        (Executor.receive globals heap caller stack (.ok value)).1
        (Executor.receive globals heap caller stack (.ok value)).2
  | receiveReturn {heap caller stack value} :
      caller.continuation = none →
      StepWith table globals builder (.receiving heap caller stack (.ok value)) none (.delivering heap stack (.ok value))
  | receiveInitializer {heap caller stack value instanceValue destination body} :
      caller.continuation = some (.initializer instanceValue destination, body) →
      StepWith table globals builder (.receiving heap caller stack (.ok value))
        (receiveInitializer heap caller stack instanceValue destination body value).1
        (receiveInitializer heap caller stack instanceValue destination body value).2
  | receiveIntNew {heap caller stack value destination body} :
      caller.continuation = some (.intNew destination, body) →
      StepWith table globals builder (.receiving heap caller stack (.ok value))
        (receiveIntNew heap caller stack destination body value).1
        (receiveIntNew heap caller stack destination body value).2
  | receiveProtected {heap caller stack value plan next} :
      caller.continuation = some (.protectedCall plan, next) →
      StepWith table globals builder (.receiving heap caller stack (.ok value))
        (afterTry (Try.afterCall (tryOperations globals) (heap, caller.frame) plan (.ok value)) next stack).1
        (afterTry (Try.afterCall (tryOperations globals) (heap, caller.frame) plan (.ok value)) next stack).2
  | receiveError (heap : Heap) (caller : Call.Saved Continuation) (stack : Stack) (error : RuntimeError) :
      StepWith table globals builder (.receiving heap caller stack (.error error))
        (Executor.receive globals heap caller stack (.error error)).1
        (Executor.receive globals heap caller stack (.error error)).2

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
