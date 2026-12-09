module

public import Silmaril.Languages.Python.Core.Closure.Call.FixedKeywordCollector.Defs

/-! # Checked dispatch of a resolved positional call -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Dispatch

inductive CodeNamesProfile where
  | cpython3135ExecOptimize0
  | cpython373ExecOptimize0
  deriving DecidableEq, Repr

structure ProfiledCodeNames where
  profile : CodeNamesProfile
  names : List String
  deriving DecidableEq, Repr

/-- The compiler supplies a body and positional layout for the same frame. -/
structure Definition (Body : Layout → Type) (layout : Layout) where
  parameters : Parameters layout
  body : Body layout
  /-- Exact profiled `co_freevars` tuple for this checked definition. -/
  freevars : Option (List String) := none
  /-- Exact profiled `co_cellvars` tuple for this checked definition. -/
  cellvars : Option (List String) := none
  /-- Exact `co_names` tuple for the code's stated compiler profile. -/
  codeNames : Option ProfiledCodeNames := none
  /-- Exact profiled CPython 3.13.5 fast-local tuple for a module code read. -/
  varnames : Option (List String) := none
  /-- Checked names for the fixed slots, in the binder's declaration order.
  Independent of the CPython fast-local introspection profile. -/
  fixedNames : Option (List String) := none
  /-- A sole collector uses one slot. A collector alongside saved fixed
  defaults must pass the linked fixed-prefix check. -/
  collectPositionals : Bool := false
  /-- Immutable saved defaults for this linked definition. The source checker
  admits only literals, so no repeated evaluation or default mutation is modeled. -/
  savedPositionals : Option (Call.PositionalDefaults parameters) := none
  /-- The source checker linked a declaration with no parameters at all.
  Empty positional slots alone are not this witness (e.g. keyword-only defaults). -/
  exactNullary : Bool := false
  /-- These rows require checked named binding before the frame is entered.
  The trailing dictionary slot is not a public positional argument. -/
  keywordCollector : Option Call.FixedKeywordCollector.Signature := none

structure Entry (Body : Layout → Type) where
  layout : Layout
  definition : Definition Body layout

abbrev CodeTable (Body : Layout → Type) := Nat → Option (Entry Body)

inductive Failure where
  | missingCode (key : Nat)
  | layoutMismatch (expected actual : Layout)
  | call (error : Closure.Failure)
  deriving DecidableEq, Repr

variable {Body Continuation : Layout → Type}

/-- Recover a body and parameter layout only when the table agrees with the
layout carried by the closure. -/
def resolve (table : CodeTable Body) (ref : CodeRef) :
    Except Failure (Definition Body ref.layout) :=
  match table ref.key with
  | none => .error (.missingCode ref.key)
  | some entry =>
    if same : entry.layout = ref.layout then .ok (same ▸ entry.definition)
    else .error (.layoutMismatch ref.layout entry.layout)

def Resolves (table : CodeTable Body) (ref : CodeRef) (definition : Definition Body ref.layout) : Prop :=
  table ref.key = some ⟨ref.layout, definition⟩

structure Active (Body Continuation : Layout → Type) where
  layout : Layout
  definition : Definition Body layout
  entered : Call.Entered Continuation layout

def classReference? (heap : Heap) : Value → Option ClassReference
  | .linkedClass definition => (heap.liveClassDefinition definition).map fun _ => .linked definition.identity
  | .stockObjectClass => some .object
  | .stockTypeClass => some .type
  | .stockBuiltin .int => some .int
  | .stockBuiltin .float => some .float
  | .stockStrClass => some .str
  | .stockBoolClass => some .bool
  | .stockListClass => some .list
  | .stockDictClass => some .dict
  | .stockSetClass => some .set
  | .stockBuiltin .tuple => some .tuple
  | .stockBuiltin .bytes => some .bytes
  | .stockBuiltin .range => some .range
  | .stockBuiltin .super => some .super
  | .stockBuiltin .generatorType => some .generator
  | .stockBuiltin .builtinFunctionType => some .builtinFunction
  | .stockBuiltin .tracebackType => some .traceback
  | .stockBuiltin .codeType => some .code
  | .stockBuiltin .frameType => some .frame
  | .stockBuiltin .methodType => some .method
  | .stockBuiltin .slice => some .slice
  | .stockBuiltin .cellType => some .cell
  | .exceptionClass kind => some (.exception kind)
  | _ => none

def readClassReference (heap : Heap) : ClassReference → Option Value
  | .linked identity =>
    match heap.lookup identity with
    | some (some (.linkedClass live)) => if live.identity == identity then some (.linkedClass live) else none
    | _ => none
  | .object => some .stockObjectClass
  | .type => some .stockTypeClass
  | .int => some (.stockBuiltin .int)
  | .float => some (.stockBuiltin .float)
  | .str => some .stockStrClass
  | .bool => some .stockBoolClass
  | .list => some .stockListClass
  | .dict => some .stockDictClass
  | .set => some .stockSetClass
  | .tuple => some (.stockBuiltin .tuple)
  | .bytes => some (.stockBuiltin .bytes)
  | .range => some (.stockBuiltin .range)
  | .super => some (.stockBuiltin .super)
  | .generator => some (.stockBuiltin .generatorType)
  | .builtinFunction => some (.stockBuiltin .builtinFunctionType)
  | .traceback => some (.stockBuiltin .tracebackType)
  | .code => some (.stockBuiltin .codeType)
  | .frame => some (.stockBuiltin .frameType)
  | .method => some (.stockBuiltin .methodType)
  | .slice => some (.stockBuiltin .slice)
  | .cell => some (.stockBuiltin .cellType)
  | .exception kind => some (.exceptionClass kind)

def readCollectedTuple (heap : Heap) (tuple : CollectedTuple) : Option (List Value) :=
  if heap.hasCollectedTuple tuple then
    (tuple.first :: tuple.rest).mapM fun
      | .scalar scalar => some (Value.ofScalar scalar)
      | .classRef reference => readClassReference heap reference
      | .emptyTuple => some (.tuple [])
      | .tupleRef object => (heap.tupleWitness? object).map fun _ => .tupleObject object
      | .dictionaryRef object => (heap.dictionaryEntries? object).map fun _ => .dictionary object
  else none

inductive Positionals where
  | flat (contents : List Core.Module.TupleDispatch.Element)
  | mixed (first : CollectedElement) (rest : List CollectedElement)

/-- Keep the flat path (including the canonical empty tuple) unchanged.
Validate all other leaves in the reached heap before packing once. -/
def Positionals.check? (heap : Heap) (arguments : List Value) : Option Positionals :=
  match arguments.mapM Value.scalar? with
  | some scalars => some (.flat (scalars.map .scalar))
  | none => do
    let first :: rest ← arguments.mapM (fun value =>
      (value.scalar?.map CollectedElement.scalar).orElse fun _ =>
        (classReference? heap value).map CollectedElement.classRef) | none
    return .mixed first rest

/-- The returned value and the single heap payload, if any. -/
def Positionals.pack (next : Nat) : Positionals → Value × Option Value
  | .flat [] => (.tuple [], none)
  | .flat (first :: rest) => (.tupleObject ⟨some next, first :: rest⟩, some (.tuple (first :: rest)))
  | .mixed first rest =>
    let value := Value.collectedTuple ⟨⟨next⟩, first, rest⟩
    (value, some value)

def packPositionals (heap : Heap) (items : Positionals) : Value × Heap :=
  let (tuple, payload) := items.pack heap.next
  (tuple, payload.elim heap fun value => (heap.allocate value).2)

/-- Check and allocate only the overflow tuple after the fixed prefix has
passed the same arity/default completion used by a non-collector call. -/
def prepareSavedCollector {layout : Layout} {parameters : Parameters layout} {H : Type}
    (project : H → Heap) (pack : H → Positionals → Value × H)
    (defaults : Call.PositionalDefaults parameters) (arguments : List Value) (heap : H) :
    Except Closure.Failure (List Value × H) :=
  match defaults.splitCollector arguments with
  | .error error => .error error
  | .ok (fixed, excess) =>
    if excess.length ≤ 16 then
      match Positionals.check? (project heap) excess with
      | none => .error .unsupportedTupleElement
      | some items =>
        let (tuple, reached) := pack heap items
        .ok (fixed ++ [tuple], reached)
    else .error .unsupportedPreparedCall

/-- No tuple or frame is allocated until the reached, already evaluated
arguments pass the checked profile. -/
def prepareInputs {H : Type} (project : H → Heap)
    (pack : H → Positionals → Value × H)
    (fn : Function) (definition : Definition Body fn.code.layout) (arguments : List Value)
    (heap : H) : Except Closure.Failure (List Value × H) :=
  match Call.firstDangling fn (project heap) with
  | some identity => .error (.danglingCell identity)
  | none =>
    if definition.collectPositionals then
      if definition.parameters.slots.length == 1 && decide (arguments.length ≤ 16) then
        match Positionals.check? (project heap) arguments with
        | none => .error .unsupportedTupleElement
        | some items =>
          let (tuple, reached) := pack heap items
          .ok ([tuple], reached)
      else
        match definition.savedPositionals.bind Call.PositionalDefaults.collectorFixed? with
        | some defaults => prepareSavedCollector project pack defaults arguments heap
        | none => .error .unsupportedPreparedCall
    else if definition.keywordCollector.isSome then .error .unsupportedPreparedCall
    else match definition.savedPositionals with
      | none => .ok (arguments, heap)
      | some saved => (saved.complete arguments).map fun supplied => (supplied, heap)

def bindDefinition (fn : Function) (definition : Definition Body fn.code.layout)
    (arguments : List Value) (heap : Heap) : Except Closure.Failure (Call.Environment fn.code.layout) :=
  match prepareInputs id packPositionals fn definition arguments heap with
  | .error failure => .error failure
  | .ok (supplied, reached) => Call.bindPositional definition.parameters supplied (fn.freshFrame reached)

/-- Dispatch takes evaluated values. Body execution starts in the returned
callee environment, with the typed caller on its stack. -/
def dispatch (table : CodeTable Body) (callee : Value) (arguments : List Value)
    (heap : Heap) (caller : Call.Saved Continuation) (stack : List (Call.Saved Continuation)) :
    Except Failure (Active Body Continuation) :=
  match callee with
  | .closureTuple _ | .closureCell _ | .closureTupleData _ | .listPairTuple _ | .assertionTuple _ | .classMethod _
  | .localModule _ | .none | .int _ | .bool _ | .float64 _ | .text _ | .bytes _ | .exceptionInstance _ | .exceptionTypeTuple _ | .updateSequence _ | .flatList _ | .flatListData .. | .nestedListData .. | .dictionaryView _ | .dictionaryViewData .. | .stockSet _ | .stockSetData _ | .tuple _ | .functionTuple .. | .tupleObject _ | .collectedTuple _
  | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObject _ | .linkedInstance _ | .tupleIterator _ | .listIterator _ | .tupleIteratorData _ | .listIteratorData _ | .rangeRef .. | .rangeState .. | .liveIterator _ | .liveIteratorData _ => .error (.call (.defined .notCallable))
  | .generatorFunction _ | .classMethodAccess _
  | .exceptionClass _ | .linkedClass _ | .boundMethod _ | .stockObjectClass | .stockTypeClass | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockBuiltin _ | .stockStrClass | .stockBoolClass | .stockListClass | .stockDictClass | .stockSetClass | .assertInHelper | .assertNotInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaisesHelper _ => .error (.call .unsupportedCallable)
  | .function fn =>
    match resolve table fn.code with
    | .error error => .error error
    | .ok definition =>
      match bindDefinition fn definition arguments heap with
      | .error error => .error (.call error)
      | .ok environment => .ok ⟨fn.code.layout, definition, ⟨environment, caller :: stack⟩⟩

/-- A successful dispatch reads a well-typed code entry and binds the
positional arguments by the ordered write relation. -/
inductive Dispatches (table : CodeTable Body) (arguments : List Value) (heap : Heap)
    (caller : Call.Saved Continuation) (stack : List (Call.Saved Continuation)) :
    Value → Active Body Continuation → Prop where
  | function {fn : Function} {definition : Definition Body fn.code.layout}
      {environment : Call.Environment fn.code.layout} {supplied : List Value} {reached : Heap}
      (code : Resolves table fn.code definition)
      (prepared : prepareInputs id packPositionals fn definition arguments heap = .ok (supplied, reached))
      (arity : supplied.length = definition.parameters.slots.length)
      (writes : Call.Writes (definition.parameters.slots.zip supplied) (fn.freshFrame reached) environment) :
      Dispatches table arguments heap caller stack (.function fn)
        ⟨fn.code.layout, definition, ⟨environment, caller :: stack⟩⟩

end Silmaril.Languages.Python.Core.Closure.Dispatch
