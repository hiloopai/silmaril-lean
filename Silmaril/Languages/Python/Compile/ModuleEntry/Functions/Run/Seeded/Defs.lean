module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair.Defs
public import Silmaril.Languages.Python.Core.Module.SeededCall.Observation.Defs

/-! # Run checked module-call instructions with an explicit closed seed -/

@[expose] public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded

open Source (Scope)
open Core.Closure (CodeRef Function Heap)
open Core.Closure.Executor (CodeTable Fault)
open Core.Module (ListHeap ListObject)
open Core.Module.SeededCall (AssertionArgument Bindings CallObservation Expectation Failure Namespace Raised Result Value)

inductive SeedPlacement where
  | builtin
  | preamble

/-- The exception-helper projection uses the selected namespace for harness
entries and builtin fallback for the class token. -/
def legacySeed (placement : SeedPlacement) : Namespace :=
  let classes : Bindings := [("AssertionError", .exceptionClass .assertionError)]
  let helpers (diagnostic : AssertionArgument) : Bindings :=
    [("___assertEqual", .helper .assertEqual), ("___assertRaises", .helper (.assertRaises diagnostic))]
  match placement with
  | .builtin => ⟨[], classes ++ helpers .empty⟩
  | .preamble => ⟨helpers (.text "did not raise exception"), classes⟩

/-- Extend the legacy projection with the typed Boolean-to-integer call
and the mixed integer/Boolean identity assertion. The stock builtin uses
builtin fallback in either harness placement. -/
def legacyBoolIntSeed (placement : SeedPlacement) : Namespace :=
  let seed := legacySeed placement
  let comparison := ("___assertIsNot", Value.helper .assertIsNot)
  let builtins := ("int", Value.builtin .int) :: seed.builtins
  match placement with
  | .builtin => { seed with builtins := comparison :: builtins }
  | .preamble => { seed with moduleGlobals := comparison :: seed.moduleGlobals, builtins := builtins }

/-- Opt into the Boolean identity helper and the restricted `callable`
probe. Stock builtins use fallback in both harness placements. -/
def legacyBoolCallableSeed (placement : SeedPlacement) : Namespace :=
  let seed := legacySeed placement
  let identity := ("___assertIs", Value.helper .assertIs)
  let builtins := [("callable", Value.builtin .callable), ("len", Value.builtin .len)] ++ seed.builtins
  match placement with
  | .builtin => { seed with builtins := identity :: builtins }
  | .preamble => { seed with moduleGlobals := identity :: seed.moduleGlobals, builtins := builtins }

/-- Opt into the Boolean identity helper and the checked stock
`isinstance` cases. The existing `int` descriptor also names the type. -/
def legacyBoolIsinstanceSeed (placement : SeedPlacement) : Namespace :=
  let seed := legacySeed placement
  let identity := ("___assertIs", Value.helper .assertIs)
  let stock : Bindings := [("isinstance", .builtin .isinstance), ("bool", .builtin .bool), ("int", .builtin .int)]
  let builtins := stock ++ seed.builtins
  match placement with
  | .builtin => { seed with builtins := identity :: builtins }
  | .preamble => { seed with moduleGlobals := identity :: seed.moduleGlobals, builtins := builtins }

/-- Supply the stock float class in the builtin table and the Boolean
assertion helper in the selected harness placement. -/
def legacyNumericIsinstanceSeed (placement : SeedPlacement) : Namespace :=
  let seed := legacyBoolIsinstanceSeed placement
  let truth := ("___assertTrue", Value.helper .assertTrue)
  let builtins := ("float", Value.builtin .float) :: seed.builtins
  match placement with
  | .builtin => { seed with builtins := truth :: builtins }
  | .preamble => { seed with moduleGlobals := truth :: seed.moduleGlobals, builtins := builtins }

/-- Stock list construction is a separate opt-in profile. -/
def legacyListSeed (placement : SeedPlacement) : Namespace :=
  let seed := legacySeed placement
  { seed with builtins := ("list", .builtin .list) :: seed.builtins }

/-- Stock tuple methods use an independent opt-in type binding. -/
def legacyTupleSeed (placement : SeedPlacement) : Namespace :=
  let seed := legacySeed placement
  { seed with builtins := ("tuple", .builtin .tuple) :: seed.builtins }

/-- Supply the stock truth assertion helper in the selected harness placement. -/
def legacyTupleIdentitySeed (placement : SeedPlacement) : Namespace :=
  let space := legacyTupleSeed placement
  let truthHelper := ("___assertTrue", Value.helper .assertTrue)
  match placement with
  | .builtin => { space with builtins := truthHelper :: space.builtins }
  | .preamble => { space with moduleGlobals := truthHelper :: space.moduleGlobals }

/-- The ordinal profile opts into the stock descriptor in either placement. -/
def legacyOrdSeed (placement : SeedPlacement) : Namespace :=
  let seed := legacySeed placement
  { seed with builtins := ("ord", .builtin .ord) :: seed.builtins }

/-- Opt into stock text conversion alongside the Boolean identity helper. -/
def legacyTextSeed (placement : SeedPlacement) : Namespace :=
  let seed := legacyBoolIsinstanceSeed placement
  { seed with builtins := ("str", .builtin .str) :: seed.builtins }

/-- Supply the exact stock class without changing either fixed seed projection. -/
def stockObjectSeed (space : Namespace) : Namespace :=
  { space with builtins := ("object", .stockObjectClass) :: space.builtins }

/-- Supply the exact stock type descriptor separately from the fixed seeds. -/
def stockTypeSeed (space : Namespace) : Namespace :=
  { space with builtins := ("type", .stockTypeClass) :: space.builtins }

/-- Opt into the exact class through the builtin table. A reached module
binding still shadows it. Neither the fixed seeds nor native calls change. -/
def stockSliceSeed (space : Namespace) : Namespace :=
  { space with builtins := ("slice", .builtin .slice) :: space.builtins }

def lowerCallOperand : Core.Module.Functions.Operand → Core.Module.SeededCall.Operand 0
  | .readGlobal name => .global name
  | .intDivMod op numerator divisor => .intDivMod op numerator divisor
  | .intTrueDiv numerator divisor => .intTrueDiv numerator divisor
  | .floatDivMod op operands => .floatDivMod op operands
  | .floatDiv operands => .floatDiv operands
  | .mixedAdd integer floating => .mixedAdd integer floating
  | .floatAdd left right => .floatAdd left right
  | .floatSub operands => .floatSub operands
  | .floatMul operands => .floatMul operands
  | .tuple items => .tuple items
  | .textSlice receiver bounds => .textSlice receiver bounds
  | .literal (.int value) => .literal (.int value)
  | .literal (.bool value) => .literal (.bool value)
  | .literal .none => .literal .none
  | .literal (.float64 value) => .literal (.float64 value)
  | .literal (.text value) => .literal (.text value)
  | .literal _ => .unsupported

def lowerScalarOperand {scope : Scope} : ModuleEntry.Operand scope → Core.Module.SeededCall.Operand 0
  | .read name _ => .global name
  | .integer value => .literal (.int value)
  | .none_ => .literal .none
  | .boolean _ | .binary .. | .identityChain .. => .unsupported

abbrev scalar? := Value.scalar?

/-- Observation map for the shared scalar comparison profile. -/
def scalarFailure : Completion → Failure
  | .raised error => .raised (.runtime error)
  | _ => .unsupported

/-- Boolean literals are admitted inside equality and inequality. The resulting Boolean
can be bound as a value. Other compound operands use the existing boundary. -/
def evaluateScalar {scope : Scope} (space : Namespace) (equalityOperand : Bool) :
    ModuleEntry.Operand scope → Result
  | .binary operator left right =>
    match operator with
    | .equal | .notEqual => do
      let first ← evaluateScalar space true left
      let second ← evaluateScalar space true right
      let some first := scalar? first | throw .unsupported
      let some second := scalar? second | throw .unsupported
      let same := first.equal second
      return .bool (match operator with | .notEqual => !same | _ => same)
    | _ => .error .unsupported
  | .identityChain left links =>
    let singleton value := (scalar? value).bind Core.Module.Value.singleton?
    (Core.Module.Identity.project singleton .unsupported (evaluateScalar space true left)).bind fun first =>
      (Core.Module.Identity.scan first (links.attach.map fun link =>
        (link.val.1, fun _ => Core.Module.Identity.project singleton .unsupported (evaluateScalar space true link.val.2)))).map .bool
  | .boolean value =>
    if equalityOperand then .ok (.bool value) else .error .unsupported
  | operand => (lowerScalarOperand operand).eval space #v[]
termination_by operand => sizeOf operand
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have smaller := Core.Module.Identity.sizeOf_operand_lt link.property
      omega

def truth (value : Value) (heap : Heap := .empty) : Bool :=
  match value with
  | .int value => decide (value ≠ 0)
  | .bool value => value
  | .float64 value => (Core.Closure.Value.float64 value).truth heap
  | .text value => value.truth
  | .bytes contents => !contents.isEmpty
  | .none => false
  | .listObject object => !object.contents.isEmpty
  | .flatList object => (Core.Closure.Value.flatList object).truth heap
  | .dictionaryView identity => (Core.Closure.Value.dictionaryView identity).truth heap
  | .stockSet identity => (Core.Closure.Value.stockSet identity).truth heap
  | .localModule _ | .exceptionClass _ | .exceptionInstance _ | .helper _ | .builtin _ | .stockObjectClass | .stockTypeClass | .stockObject _ | .linkedClass _ | .linkedInstance _ => true
  | .function closure => (Core.Closure.Value.function closure).truth heap
  | .generatorFunction _ | .classMethod _ | .classMethodAccess _ => true
  | .boundMethod _ | .tupleIterator _ | .listIterator _ | .boundIteratorNext _ | .boundDictionary ..
  | .rangeRef .. | .liveIterator _ => true
  | .returnedTuple items => !items.isEmpty
  | .functionTuple .. => true
  | .exceptionTypeTuple classes => !classes.isEmpty
  | .updateSequence value => !value.items.isEmpty
  | .tupleObject object => !object.contents.isEmpty
  | .collectedTuple _ | .listPairTuple _ => true
  | .assertionTuple actual => !actual.members.isEmpty
  | .closureTuple identity => (heap.closureCells? identity).isSome
  | .closureCell identity => decide (identity.address < heap.next)
  | .closureTupleData _ => false
  | .dictionary object => (Core.Closure.Value.dictionary object).truth heap
  | .dictionaryViewData .. | .stockSetData _ | .nestedListData .. | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .tupleIteratorData _ | .listIteratorData _ | .rangeState .. | .liveIteratorData _ => false

def assertTruthAs (expected : Bool) (value : Value) (heap : Heap := .empty) : Except Failure Unit :=
  if truth value heap = expected then .ok () else .error (.raised (.assertionError .empty))

def assertTruth : Value → Except Failure Unit := assertTruthAs true

def acceptCall (destination : Core.Module.Functions.Destination) (value : Value) (heap : Heap := .empty) :
    Except Failure (Option (String × Value)) :=
  match destination with
  | .discard => .ok none
  | .bindGlobal name => .ok (some (name, value))
  | .assert => (assertTruthAs true value heap).map fun _ => none

structure CallEvent where
  callee : String
  observation : CallObservation

/-- Executor faults and live prefixes are outside Python exception delivery. -/
inductive ModuleFailure where
  | raised (error : Raised)
  | unsupported
  | publicationFault (error : Core.Closure.Dispatch.Failure)
  | varNamesFault (error : Core.Closure.Dispatch.Failure)
  | codeMetadataFault (error : Core.Closure.Executor.MetadataFailure)
  | callbackFault (fault : Fault)
  | callbackFuelExhausted
  | directCallFault (fault : Fault)
  | directCallFuelExhausted
  | tupleForFuelExhausted
  deriving DecidableEq, Repr

def ModuleFailure.ofCall : Failure → ModuleFailure
  | .raised error => .raised error
  | .unsupported => .unsupported

structure Effect where
  binding : Except ModuleFailure (Option (String × Value))
  calls : List CallEvent
  reachedGlobals : Option Bindings := none

/-- Only a reached successful call can publish the descriptors returned
inside a tuple. A tuple supplied directly by the namespace has no receipt. -/
def Effect.returnedFunctions (effect : Effect) : List Function :=
  match effect.calls.getLast? with
  | some ⟨_, ⟨.ok (.functionTuple first rest), _⟩⟩ => first :: rest
  | _ => []

@[simp] def Effect.reachedNamespace (effect : Effect) (space : Namespace) : Namespace :=
  match effect.reachedGlobals with
  | none => space
  | some globals => { space with moduleGlobals := globals }

def ordinaryValue? : Value → Option Core.Closure.Value
  | .localModule value => some (.localModule value)
  | .int value => some (.int value)
  | .bool value => some (.bool value)
  | .float64 value => some (.float64 value)
  | .text value => some (.text value)
  | .bytes contents => some (.bytes contents)
  | .none => some .none
  | .function closure => some (.function closure)
  | .generatorFunction definition => some (.generatorFunction definition)
  | .returnedTuple items => some (.tuple items)
  | .functionTuple first rest => some (.functionTuple first rest)
  | .tupleObject object => some (.tupleObject object)
  | .collectedTuple object => some (.collectedTuple object)
  | .listPairTuple object => some (.listPairTuple object)
  | .assertionTuple object => some (.assertionTuple object)
  | .closureTuple identity => some (.closureTuple identity)
  | .closureCell identity => some (.closureCell identity)
  | .closureTupleData cells => some (.closureTupleData cells)
  | .dictionary object => some (.dictionary object)
  | .dictionaryData entries => some (.dictionaryData entries)
  | .namespaceDictionaryData entries => some (.namespaceDictionaryData entries)
  | .linkedInstanceData .. | .tupleIteratorData _ | .listIteratorData _ | .rangeState .. | .liveIteratorData _ => none
  | .liveIterator id => some (.liveIterator id)
  | .rangeRef kind identity => some (.rangeRef kind identity)
  | .tupleIterator identity => some (.tupleIterator identity)
  | .listIterator identity => some (.listIterator identity)
  | .boundIteratorNext receiver => some (.boundIteratorNext receiver)
  | .boundDictionary method receiver => some (.boundDictionary method receiver)
  | .stockObjectClass => some .stockObjectClass
  | .stockTypeClass => some .stockTypeClass
  | .stockObject identity => some (.stockObject identity)
  | .linkedClass value => some (.linkedClass value)
  | .linkedInstance value => some (.linkedInstance value)
  | .boundMethod value => some (.boundMethod value)
  | .classMethod value => some (.classMethod value)
  | .classMethodAccess value => some (.classMethodAccess value)
  | .exceptionClass kind => some (.exceptionClass kind)
  | .exceptionTypeTuple classes => some (.exceptionTypeTuple classes)
  | .flatList object => some (.flatList object)
  | .nestedListData .. => none
  | .dictionaryView identity => some (.dictionaryView identity)
  | .dictionaryViewData kind object => some (.dictionaryViewData kind object)
  | .stockSet identity => some (.stockSet identity)
  | .stockSetData keys => some (.stockSetData keys)
  | .updateSequence value => some (.updateSequence value)
  | .exceptionInstance value => some (.exceptionInstance value)
  | .helper .assertEqual => some .assertEqualHelper
  | .helper .assertIs => some .assertIsHelper
  | .helper .assertIsNot => some .assertIsNotHelper
  | .helper (.assertRaises .empty) => some (.assertRaisesHelper none)
  | .helper (.assertRaises (.text message)) => some (.assertRaisesHelper (some message))
  | .helper .assertTrue => some .assertTrueHelper
  | .helper .assertFalse => some .assertFalseHelper
  | .helper .assertFail => some .assertFailHelper
  | .helper .assertIn => some .assertInHelper
  | .helper .assertNotIn => some .assertNotInHelper
  | .builtin .hasattr => some .stockHasattr
  | .builtin .isinstance => some .stockIsinstance
  | .builtin .issubclass => some (.stockBuiltin .issubclass)
  | .builtin .len => some (.stockBuiltin .len)
  | .builtin .eval => some (.stockBuiltin .eval)
  | .builtin .range => some (.stockBuiltin .range)
  | .builtin .print => some (.stockBuiltin .print)
  | .builtin .super => some (.stockBuiltin .super)
  | .builtin .exec => some (.stockBuiltin .exec)
  | .builtin .bytes => some (.stockBuiltin .bytes)
  | .builtin .generatorType => some (.stockBuiltin .generatorType)
  | .builtin .builtinFunctionType => some (.stockBuiltin .builtinFunctionType)
  | .builtin .tracebackType => some (.stockBuiltin .tracebackType)
  | .builtin .codeType => some (.stockBuiltin .codeType)
  | .builtin .frameType => some (.stockBuiltin .frameType)
  | .builtin .functionType => some (.stockBuiltin .functionType)
  | .builtin .methodType => some (.stockBuiltin .methodType)
  | .builtin .slice => some (.stockBuiltin .slice)
  | .builtin .cellType => some (.stockBuiltin .cellType)
  | .builtin .classMethod => some (.stockBuiltin .classMethod)
  | .builtin .int => some (.stockBuiltin .int)
  | .builtin .float => some (.stockBuiltin .float)
  | .builtin .tuple => some (.stockBuiltin .tuple)
  | .builtin .str => some .stockStrClass
  | .builtin .bool => some .stockBoolClass
  | .builtin .list => some .stockListClass
  | .builtin .dict => some .stockDictClass
  | .builtin .set => some .stockSetClass
  | .builtin (.iterator operation) => some (.stockIterator operation)
  | .helper _ | .builtin _ | .listObject _ => none

def seededStockBuiltin : Core.Closure.StockBuiltin → Core.Module.SeededCall.Builtin
  | .int => .int
  | .float => .float
  | .tuple => .tuple
  | .issubclass => .issubclass
  | .len => .len
  | .eval => .eval
  | .super => .super
  | .range => .range
  | .print => .print
  | .exec => .exec
  | .bytes => .bytes
  | .generatorType => .generatorType
  | .builtinFunctionType => .builtinFunctionType
  | .tracebackType => .tracebackType
  | .codeType => .codeType
  | .frameType => .frameType
  | .functionType => .functionType
  | .methodType => .methodType
  | .slice => .slice
  | .cellType => .cellType
  | .classMethod => .classMethod

def seededValue : Core.Closure.Value → Value
  | .localModule value => .localModule value
  | .int value => .int value
  | .bool value => .bool value
  | .float64 value => .float64 value
  | .text value => .text value
  | .bytes contents => .bytes contents
  | .exceptionClass kind => .exceptionClass kind
  | .exceptionTypeTuple classes => .exceptionTypeTuple classes
  | .flatList object => .flatList object
  | .flatListData origin contents => .flatList ⟨origin.address, contents⟩
  | .nestedListData origin contents => .nestedListData origin contents
  | .stockListClass => .builtin .list
  | .stockDictClass => .builtin .dict
  | .stockSetClass => .builtin .set
  | .dictionaryView identity => .dictionaryView identity
  | .dictionaryViewData kind object => .dictionaryViewData kind object
  | .stockSet identity => .stockSet identity
  | .stockSetData keys => .stockSetData keys
  | .updateSequence value => .updateSequence value
  | .exceptionInstance value => .exceptionInstance value
  | .none => .none
  | .function closure => .function closure
  | .generatorFunction definition => .generatorFunction definition
  | .tuple items => .returnedTuple items
  | .functionTuple first rest => .functionTuple first rest
  | .tupleObject object => .tupleObject object
  | .collectedTuple object => .collectedTuple object
  | .listPairTuple object => .listPairTuple object
  | .assertionTuple object => .assertionTuple object
  | .closureTuple identity => .closureTuple identity
  | .closureCell identity => .closureCell identity
  | .closureTupleData cells => .closureTupleData cells
  | .dictionary object => .dictionary object
  | .dictionaryData entries => .dictionaryData entries
  | .namespaceDictionaryData entries => .namespaceDictionaryData entries
  | .linkedInstanceData instanceValue dictionary => .linkedInstanceData instanceValue dictionary
  | .stockObjectClass => .stockObjectClass
  | .stockTypeClass => .stockTypeClass
  | .stockObject identity => .stockObject identity
  | .linkedClass value => .linkedClass value
  | .linkedInstance value => .linkedInstance value
  | .boundMethod value => .boundMethod value
  | .classMethod value => .classMethod value
  | .classMethodAccess value => .classMethodAccess value
  | .assertEqualHelper => .helper .assertEqual
  | .assertIsHelper => .helper .assertIs
  | .assertIsNotHelper => .helper .assertIsNot
  | .assertRaisesHelper onReturn => .helper (.assertRaises (onReturn.elim .empty .text))
  | .assertTrueHelper => .helper .assertTrue
  | .assertFalseHelper => .helper .assertFalse
  | .assertFailHelper => .helper .assertFail
  | .assertInHelper => .helper .assertIn
  | .assertNotInHelper => .helper .assertNotIn
  | .stockHasattr => .builtin .hasattr
  | .stockIsinstance => .builtin .isinstance
  | .stockBuiltin builtin => .builtin (seededStockBuiltin builtin)
  | .stockStrClass => .builtin .str
  | .stockBoolClass => .builtin .bool
  | .stockIterator operation => .builtin (.iterator operation)
  | .tupleIterator identity => .tupleIterator identity
  | .listIterator identity => .listIterator identity
  | .rangeRef kind identity => .rangeRef kind identity
  | .rangeState kind cursor => .rangeState kind cursor
  | .liveIterator id => .liveIterator id
  | .liveIteratorData cursor => .liveIteratorData cursor
  | .listIteratorData cursor => .listIteratorData cursor
  | .boundIteratorNext receiver => .boundIteratorNext receiver
  | .boundDictionary method receiver => .boundDictionary method receiver
  | .tupleIteratorData remaining => .tupleIteratorData remaining

/-- Project only the builtin table entry used by LOAD_BUILD_CLASS. -/
def classBuilder (space : Namespace) : Core.Closure.Class.Builder :=
  match Core.Module.SeededCall.lookupBinding space.builtins "__build_class__" with
  | none => .missing
  | some (.builtin .buildClass) => .stock
  | some (.int _) | some (.bool _) | some .none | some (.text _) => .nonCallable
  | some _ => .unsupported

def linkedClassSeed (space : Namespace) (moduleName : Core.Text) : Namespace :=
  { (space.bindGlobal "__name__" (.text moduleName)) with
    builtins := ("__build_class__", .builtin .buildClass) ::
      space.builtins.filter (fun entry => entry.1 != "__build_class__") }

/-- Replay the invocation's writes in their original order in the module
namespace. Builtins are only the fallback and are never written by a function. -/
def applyGlobalWrites (space : Namespace) (heap : Heap) : Namespace :=
  let reached := heap.globalWrites.foldr (fun (name, value) reached => reached.bindGlobal name (seededValue value)) space
  { space with moduleGlobals := reached.moduleGlobals }

def finishGlobalWrites (space : Namespace) (outcome : Effect × Heap) : Effect × Heap :=
  let (effect, heap) := outcome
  let reached := applyGlobalWrites (effect.reachedNamespace space) heap
  ({ effect with reachedGlobals := some reached.moduleGlobals }, heap.clearGlobalWrites)

/-- Dropped or lossy Seeded values are a refusal, not an absent key. -/
def exactModuleValue (value : Value) : Except Core.Closure.Failure Core.Closure.Value := do
  let some exact := ordinaryValue? value | throw .unsupportedPreparedCall
  if seededValue exact = value then return exact else throw .unsupportedPreparedCall

def checkedNames (bindings : List (String × Value)) : Core.Module.Functions.ModuleLookup := fun name =>
  (Core.Module.SeededCall.lookupBinding bindings name).mapM exactModuleValue

/-- Globals-only lookup for definition metadata. -/
def moduleGlobals (space : Namespace) : Core.Module.Functions.ModuleLookup := checkedNames space.moduleGlobals

def moduleNamespace (space : Namespace) (fallback : Heap → Core.Module.Functions.ModuleLookup) :
    Core.Module.Functions.ModuleNamespace :=
  ⟨fun name => (Core.Module.SeededCall.lookupBinding space.moduleGlobals name).isSome, moduleGlobals space, fallback⟩

def callbackSession (space : Namespace) (heap : Heap) : Core.Module.Functions.Session :=
  ⟨fun name => (space.lookupGlobal name).bind ordinaryValue?, heap, .empty, classBuilder space,
    some (moduleNamespace space fun _ => checkedNames space.builtins)⟩

def callbackInvocation (space : Namespace) (heap : Heap) (closure : Function) :
    Core.Module.Functions.Invocation :=
  (callbackSession space heap).prepareCall .discard (.literal (.function closure)) []

/-- The ordinary executor delivers an ambient lookup miss as a terminal
`nameError name`. Check the same namespace when observing the error,
since projection also drops seed-only values. -/
def callbackError (space : Namespace) (error : Core.Closure.RuntimeError) : Failure :=
  match error with
  | .nameError name =>
    match space.lookupGlobal name with
    | none => .raised (.runtime error)
    | some value =>
      if (ordinaryValue? value).isNone then .unsupported else .raised (.runtime error)
  | .assertionError => .raised (.assertionError .empty)
  | .assertionBoolean value => .raised (.assertionError (.boolean value))
  | .raisedInstance (.assertionNumericPair left right) => .raised (.assertionError (.numericPair left right))
  | .raisedInstance (.assertionBooleanPair left right) => .raised (.assertionError (.booleanPair left right))
  | .unequalIntegers left right => .raised (.assertionError (.integerPair left right))
  | .unequalDictionaries left right => .raised (.assertionError (.dictionaryPair left right))
  | _ => .raised (.runtime error)

/-- Deliver only a completed ordinary callback to the existing expectation.
All ordinary states carry the exact heap at that point in execution. -/
def observeCallbackWith (classify : Heap → Core.Closure.RuntimeError → Failure) (expectation : Expectation) :
    Core.Closure.Executor.State → Except ModuleFailure CallObservation × Heap
  | .finished heap result =>
    let inner := (result.map seededValue).mapError (classify heap)
    (.ok ⟨expectation.deliver inner, expectation.caught? inner⟩, heap)
  | .faulted heap _ fault => (.error (.callbackFault fault), heap)
  | .running heap .. | .delivering heap .. | .receiving heap .. =>
    (.error .callbackFuelExhausted, heap)

def observeCallback (space : Namespace) (expectation : Expectation) :
    Core.Closure.Executor.State → Except ModuleFailure CallObservation × Heap :=
  observeCallbackWith (fun heap => callbackError (applyGlobalWrites space heap)) expectation

structure CallContext where
  table : CodeTable
  heap : Heap
  fuel : Nat
  published : List Function := []
  escaped : List Function := []
  /-- The frame-owned builtins object used by explicit-globals exec. -/
  frameBuiltins : Option Core.Module.Dictionary.Object := none
  /-- Saved-default publication is separate from fixed/escaped publication.
  Only the flat discard and the checked module equality actual consult it. -/
  savedPublished : List Function := []
  /-- Only a reached final decoration result enters this ledger. -/
  decorated : List Function := []

/-- Check the saved suffix on the resolved definition, not on a name or
on the count of values at a particular call site. -/
abbrev savedDiscardProfile {layout : Core.Closure.Layout}
    (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body layout) : Bool :=
  SelectedTupleEquality.savedDiscardProfile definition

def savedCollectorProfile {layout : Core.Closure.Layout}
    (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body layout) : Bool :=
  definition.collectPositionals &&
    (definition.savedPositionals.bind Core.Closure.Call.PositionalDefaults.collectorFixed?).isSome

def CallContext.recordPublication (context : CallContext) (function : Core.Module.Functions.TopFunction)
    (closure : Function := function.closure) : CallContext :=
  match Core.Closure.Dispatch.resolve context.table function.ref with
  | .error _ => context
  | .ok definition =>
    if definition.savedPositionals.isSome then
      { context with savedPublished := closure :: context.savedPublished }
    else { context with published := closure :: context.published }

def acceptObservation (destination : Core.Module.Functions.Destination)
    (name : String) (observed : CallObservation) (heap : Heap := .empty) : Effect :=
  ⟨(observed.result.bind fun value => acceptCall destination value heap).mapError ModuleFailure.ofCall, [⟨name, observed⟩], none⟩

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Core.Closure (Heap Value)
open Core.Module.SeededCall (Namespace)
open Core.Module.TupleDispatch (Element)

/-- Missing and unprojectable are different, and a selected shadow never
falls back to the explicit builtin entry. -/
def seededLookup (space : Namespace) (name : String) : Except Stop Value :=
  match space.lookupGlobal name with
  | none => .error (.raised (.nameError name))
  | some value => (Seeded.ordinaryValue? value).elim (.error .unsupported) .ok

def HelperObservation.seededResult (observed : HelperObservation) : Core.Module.SeededCall.Result :=
  match observed.comparison with
  | .equal => .ok .none
  | .unequal left right => .error (.raised (.assertionError (.tuplePair (left.map Element.int) (right.map Element.int))))
  | .nestedUnequal left right => .error (.raised (.assertionError (.tuplePair left right)))

def Stop.seededFailure (space : Namespace) (heap : Heap) : Stop → Seeded.ModuleFailure
  | .raised error => .ofCall (Seeded.callbackError (Seeded.applyGlobalWrites space heap) error)
  | .unsupported => .unsupported
  | .publicationFault error => .publicationFault error
  | .executorFault fault => .directCallFault fault
  | .cutoff => .directCallFuelExhausted

def settleSeeded (space : Namespace) (site : Site) (observed : Observation) : Seeded.Effect × Heap :=
  let inner := observed.inner.toList.map fun result =>
    (⟨site.inner, ⟨(result.map Seeded.seededValue).mapError
      (Seeded.callbackError (Seeded.applyGlobalWrites space observed.heap)), none⟩⟩ : Seeded.CallEvent)
  -- The runtime instance drives handler delivery; the helper receipt still
  -- records the genuine legacy tuple-pair result independently.
  let binding := (observed.completion.map fun _ => none).mapError (Stop.seededFailure space observed.heap)
  let effect : Seeded.Effect := match observed.helper with
    | some helper =>
      let settled := Seeded.acceptObservation .discard site.outer ⟨helper.seededResult, none⟩ observed.heap
      { settled with binding, calls := inner ++ settled.calls }
    | none => ⟨binding, inner, none⟩
  Seeded.finishGlobalWrites space (effect, observed.heap)

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded

open Source (Scope)
open Core.Closure (CodeRef Function Heap)
open Core.Closure.Executor (CodeTable Fault)
open Core.Module (ListHeap ListObject)
open Core.Module.SeededCall (AssertionArgument Bindings CallObservation Expectation Failure Namespace Raised Result Value)

/-- Witness of the actual binding returned by a successful publication.
Historical ledger membership alone does not authorize a call. -/
structure AdjacentPublication where
  name : String
  closure : Function

def selectAdjacentTuple? (space : Namespace) (context : CallContext) (publication : AdjacentPublication)
    (site : SelectedTupleEquality.Site) : Option SelectedTupleEquality.Selected := do
  if context.frameBuiltins.isSome then none else
    if publication.closure ∈ context.savedPublished ∧ publication.closure ∉ context.published then
      (SelectedTupleEquality.select (SelectedTupleEquality.seededLookup (applyGlobalWrites space context.heap))
        context.table [publication.closure] site).toOption
    else none

structure AdjacentCallResult where
  outcome : Effect × Heap
  retained : Option AdjacentPublication

/-- Shape, adjacency and descriptor checks are pure. Retention reads the
original reached write overlay, before Seeded settlement clears it. -/
def observeAdjacentTupleResult? {scope : Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (instruction : Instruction scope) : Option AdjacentCallResult := do
  let candidate ← AdjacentTupleSite.check? publication.name instruction
  let selected ← selectAdjacentTuple? space context publication candidate.site
  let observed := SelectedTupleEquality.runSelected (callbackSession space context.heap) context.table context.fuel selected
  let retained := match candidate.target with
    | .direct => if observed.retainsPublication then some publication else none
    | .protectedBody .. => none
  return ⟨SelectedTupleEquality.settleSeeded space candidate.site observed, retained⟩

def observeAdjacentTuple? {scope : Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (instruction : Instruction scope) : Option (Effect × Heap) :=
  (observeAdjacentTupleResult? space context publication instruction).map (·.outcome)

/-- As in Ordinary, only a following direct candidate can inherit the
witness. Its live selection is still performed by the next transition. -/
def carriedAdjacent? {scope : Scope} (pending : Option AdjacentCallResult) (rest : List (Instruction scope)) :
    Option AdjacentPublication := do
  let observed ← pending
  let witness ← observed.retained
  let head :: _ := rest | none
  if (AdjacentTupleSite.nextDirect? witness.name rest).isSome || (SelectedCallback.Site.check? witness.name head).isSome then
    some witness
  else none

@[simp] theorem carriedAdjacent_none {scope : Scope} (rest : List (Instruction scope)) :
    carriedAdjacent? none rest = none := rfl

/-- A bad reference is left to the ordinary executor after the descriptor
has passed the same-run ledger check. -/
def CallContext.acceptsCallFrom (context : CallContext) (ledger : List Function)
    (closure : Function) (arity : Nat) : Bool :=
  if closure ∈ ledger then
    match Core.Closure.Dispatch.resolve context.table closure.code with
    | .ok definition => definition.parameters.slots.length == arity
    | .error _ => true
  else false

def CallContext.acceptsPublishedCall (context : CallContext) (closure : Function) (arity : Nat := 0) : Bool :=
  context.acceptsCallFrom context.published closure arity

/-- Recognize returned closures and follow final calls to lexical children.
Track child code references through private locals assigned fresh closures. -/
def returnsClosure {layout : Core.Closure.Layout} (forwards : CodeRef → Bool) :
    Core.Closure.Executor.Body layout → (Fin layout.locals → Option CodeRef) → Bool
  | .ret (.closure ..), _ => true
  | .ret (.read (.local slot)), locals => (locals slot).isSome
  | .store (.local slot) value rest, locals =>
    let ref := match value with
      | .closure ref _ => some ref
      | _ => none
    returnsClosure forwards rest (fun key => if key = slot then ref else locals key)
  | .store _ _ rest, locals | .storeGlobal _ _ rest, locals
  | .assert _ rest, locals | .callTo .discard _ _ rest, locals =>
    returnsClosure forwards rest locals
  | .callTo (.assertEqual expected) (.read (.local callee)) [] rest, locals =>
    -- The reached call and comparison run in Ordinary. Their continuation
    -- does not replace a private fast local in this frame.
    (locals callee).isSome && expected.asInt?.isSome && returnsClosure forwards rest locals
  | .callTo (.store (.local destination)) (.read (.local callee)) arguments (.ret (.read (.local result))), locals =>
    decide (destination = result ∧ arguments.length ≤ 1) && (locals callee).any forwards
  | .invoke (.closure ref _) arguments none, _ =>
    decide (arguments.length ≤ 1) && forwards ref
  | _, _ => false

/-- The pinned factory profile forwards through at most two lexical
wrappers. Dispatch faults on this path belong to ordinary execution. -/
def factoryCode (table : CodeTable) (ref : CodeRef) : Nat → Bool
  | 0 =>
    match Core.Closure.Dispatch.resolve table ref with
    | .ok definition => returnsClosure (fun _ => false) definition.body (fun _ => none)
    | .error _ => true
  | depth + 1 =>
    match Core.Closure.Dispatch.resolve table ref with
    | .ok definition => returnsClosure (fun child => factoryCode table child depth) definition.body (fun _ => none)
    | .error _ => true

/-- Both a successful entry publication and a stored factory result can
supply the live factory descriptor. The returned function must still
pass the same independent factory-body check. -/
def CallContext.acceptsFactory (context : CallContext) (closure : Function) (arity : Nat) : Bool :=
  context.acceptsCallFrom (context.published ++ context.escaped) closure arity &&
    factoryCode context.table closure.code 2

def CallContext.acceptsEscapedArgument (context : CallContext) (closure : Function) (arity : Nat := 1) : Bool :=
  context.acceptsCallFrom context.escaped closure arity

def functionGeneratorHandle (heap : Heap) : Value → Bool
  | .liveIterator id => match Core.Closure.Iterator.liveCursor? heap id with
    | some (.functionGenerator _) | some .closedGenerator | some .blockedGenerator => true
    | _ => false
  | _ => false

def invokeIterator (heap : Heap) (native : Core.Closure.NativeCallable)
    (arguments : List Value) (globals : Core.Closure.Executor.GlobalLookup := fun _ => none)
    (table : Core.Closure.Executor.CodeTable := fun _ => none) : CallObservation × Heap :=
  match arguments.mapM ordinaryValue? with
  | none => (⟨.error .unsupported, none⟩, heap)
  | some values =>
    match Core.Closure.Executor.invokeImmediate .ordinary heap values native globals table with
    | .ok value reached => (⟨.ok (seededValue value), none⟩, reached)
    | .error (.defined error) reached => (⟨.error (.raised (.runtime error)), none⟩, reached)
    | .error _ reached => (⟨.error .unsupported, none⟩, reached)

/-- A bound stock call does not enter a Python frame. Use the same
checked arity and heap update as the ordinary executor. -/
def observeBoundDictionary (heap : Heap) (method : Core.Module.Dictionary.Method)
    (object : Core.Module.Dictionary.Object) (arguments : List Value) : Result × Heap :=
  match Core.Closure.Executor.invokeBoundDictionary .ordinary heap ordinaryValue? method object arguments with
  | .ok value reached => (.ok (seededValue value), reached)
  | .error (.defined error) reached => (.error (.raised (.runtime error)), reached)
  | .error _ reached => (.error .unsupported, reached)

def observeNativeValue (checked : Except Core.Closure.Failure Core.Closure.Value) : Result :=
  checked.map seededValue |>.mapError fun
    | .defined error => .raised (.runtime error)
    | _ => .unsupported

def assertDictionaryMembership (heap : Heap) (expected : Bool) (key : Value)
    (object : Core.Module.Dictionary.Object) : CallObservation :=
  let result := match ordinaryValue? key with
    | some value => observeNativeValue (Core.Closure.assertDictionaryMembership heap expected value object)
    | none => .error .unsupported
  ⟨result, none⟩

/-- A matching callback error carries its payload in the receipt.
The helper only needs completion and discards the successful value. -/
def observeNativeExpectation {α : Type} (classes : List Core.Closure.ExceptionClass)
    (onReturn : AssertionArgument) : Except Failure α → CallObservation
  | .ok _ => ⟨.error (.raised (.assertionError onReturn)), none⟩
  | .error (.raised error) =>
    if (Core.Closure.matchingExceptionClass classes error.classify).isSome then
      ⟨.ok .none, some error⟩
    else ⟨.error (.raised error), none⟩
  | .error .unsupported => ⟨.error .unsupported, none⟩

/-- A stock text conversion materializes one tuple element per stored
Python code point. Scalar helper dispatch keeps its existing receipts. -/
def invokeDescriptor (heap : Heap) (callee : Value) (arguments : List Value)
    (frameBuiltins : Option Core.Module.Dictionary.Object := none)
    (globals : Core.Closure.Executor.GlobalLookup := fun _ => none)
    (table : Core.Closure.Executor.CodeTable := fun _ => none) : CallObservation × Heap :=
  match callee, arguments with
  | .generatorFunction definition, values => invokeIterator heap (.generatorFunction definition) values globals table
  | .builtin (.iterator operation), values => invokeIterator heap (.stockIterator operation) values globals table
  | .boundIteratorNext receiver, values => invokeIterator heap (.boundIteratorNext receiver) values globals table
  | .helper (.assertRaises onReturn), [expected, .builtin (.iterator .next), iterator] =>
    if functionGeneratorHandle heap iterator then
      match (ordinaryValue? expected).bind Core.Closure.Value.exceptionTargets? with
      | none => (⟨.error .unsupported, none⟩, heap)
      | some classes =>
        let (observed, reached) := invokeIterator heap (.stockIterator .next) [iterator] globals table
        (observeNativeExpectation classes onReturn observed.result, reached)
    else (Core.Module.SeededCall.invokeObserved callee arguments, heap)
  | .boundDictionary method receiver, values =>
    let (result, reached) := observeBoundDictionary heap method receiver values
    (⟨result, none⟩, reached)
  | .helper (.assertRaises onReturn), expected :: .boundDictionary method receiver :: values =>
    match (ordinaryValue? expected).bind Core.Closure.Value.exceptionTargets? with
    | none => (⟨.error .unsupported, none⟩, heap)
    | some classes =>
      let (result, reached) := observeBoundDictionary heap method receiver values
      (observeNativeExpectation classes onReturn result, reached)
  | .helper (.assertRaises onReturn), expected :: .builtin .range :: values =>
    match (ordinaryValue? expected).bind Core.Closure.Value.exceptionTargets? with
    | none => (⟨.error .unsupported, none⟩, heap)
    | some classes =>
      let result := (Core.Closure.Executor.prepareStockRange heap ordinaryValue? values).mapError fun
        | .defined error => Failure.raised (.runtime error)
        | _ => .unsupported
      (observeNativeExpectation classes onReturn result, heap)
  | .builtin .tuple, [.text text] =>
    let (value, reached) := heap.materializeFreshTuple (text.singletons.map .text)
    (⟨.ok (seededValue value), none⟩, reached)
  | .stockObjectClass, values =>
    let (result, reached) := heap.callStockObject values.length
    (⟨(result.map seededValue).mapError (.raised ∘ .runtime), none⟩, reached)
  | .stockTypeClass, values =>
    (⟨observeNativeValue (Core.Closure.invokeStockType heap ordinaryValue? values), none⟩, heap)
  | .builtin .isinstance, [_, .builtin _] =>
    (Core.Module.SeededCall.invokeObserved callee arguments, heap)
  | .builtin .isinstance, .linkedInstance _ :: _
  | .builtin .isinstance, .exceptionInstance _ :: _ =>
    let result : Result :=
      match arguments.mapM ordinaryValue? with
      | none => .error .unsupported
      | some values =>
        ((Core.Closure.Class.invokeStockIsinstance heap values).map seededValue).mapError fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported
    (⟨result, none⟩, heap)
  | .helper .assertIn, [key, .dictionary object] => (assertDictionaryMembership heap true key object, heap)
  | .helper .assertNotIn, [key, .dictionary object] => (assertDictionaryMembership heap false key object, heap)
  | .builtin .list, values =>
    match Core.Closure.Executor.invokeStockList .ordinary heap ordinaryValue? values with
    | .ok value reached => (⟨.ok (seededValue value), none⟩, reached)
    | .error (.defined error) reached => (⟨.error (.raised (.runtime error)), none⟩, reached)
    | .error _ reached => (⟨.error .unsupported, none⟩, reached)
  | .builtin .dict, values =>
    match Core.Closure.Executor.invokeStockDict .ordinary heap ordinaryValue? values with
    | .ok value reached => (⟨.ok (seededValue value), none⟩, reached)
    | .error _ reached => (⟨.error .unsupported, none⟩, reached)
  | .builtin .set, values =>
    match Core.Closure.Executor.invokeStockSet .ordinary heap ordinaryValue? values with
    | .ok value reached => (⟨.ok (seededValue value), none⟩, reached)
    | .error (.defined error) reached => (⟨.error (.raised (.runtime error)), none⟩, reached)
    | .error _ reached => (⟨.error .unsupported, none⟩, reached)
  | .helper .assertEqual, [.stockSet left, .stockSet right] =>
    (⟨observeNativeValue (Core.Closure.invokeAssertEqual heap [.stockSet left, .stockSet right]), none⟩, heap)
  | .helper .assertEqual, [.dictionaryView left, .stockSet right] =>
    (⟨observeNativeValue (Core.Closure.invokeAssertEqual heap [.dictionaryView left, .stockSet right]), none⟩, heap)
  | .helper .assertEqual, [.stockSet left, .dictionaryView right] =>
    (⟨observeNativeValue (Core.Closure.invokeAssertEqual heap [.stockSet left, .dictionaryView right]), none⟩, heap)
  | .helper .assertEqual, [.flatList left, .flatList right] =>
    (⟨observeNativeValue (Core.Closure.invokeAssertEqual heap [.flatList left, .flatList right]), none⟩, heap)
  | .builtin .float, values =>
    (⟨observeNativeValue (Core.Closure.invokeStockFloat ordinaryValue? values), none⟩, heap)
  | .helper .assertIsNot, values =>
    let result := match values.mapM ordinaryValue? with
      | some operands => observeNativeValue (Core.Closure.invokeAssertIsNot operands)
      | none => .error .unsupported
    (⟨result, none⟩, heap)
  | .builtin .range, values =>
    match Core.Closure.Executor.invokeStockRangeWith .ordinary heap ordinaryValue? values with
    | .ok value reached => (⟨.ok (seededValue value), none⟩, reached)
    | .error failure reached => (⟨observeNativeValue (.error failure), none⟩, reached)
  | .builtin .super, values =>
    (⟨observeNativeValue (Core.Closure.Class.invokeStockSuper heap ordinaryValue? values), none⟩, heap)
  | .builtin .exec, values =>
    match Core.Closure.Executor.invokeStockExecWith .ordinary heap frameBuiltins ordinaryValue? values with
    | .ok value reached => (⟨.ok (seededValue value), none⟩, reached)
    | .error (.defined error) reached => (⟨.error (.raised (.runtime error)), none⟩, reached)
    | .error _ reached => (⟨.error .unsupported, none⟩, reached)
  | .builtin .bytes, values =>
    (⟨observeNativeValue (Core.Closure.Executor.invokeStockBytes heap ordinaryValue? values), none⟩, heap)
  | .builtin .eval, values =>
    (⟨observeNativeValue (Core.Closure.invokeStockEval ordinaryValue? values), none⟩, heap)
  | .builtin .len, values =>
    (⟨observeNativeValue (Core.Closure.Executor.invokeStockLen heap ordinaryValue? values), none⟩, heap)
  | .builtin .bool, values =>
    (⟨observeNativeValue (Core.Closure.invokeStockBool heap ordinaryValue? values), none⟩, heap)
  | .helper .assertTrue, [.dictionary object] =>
    (⟨observeNativeValue (Core.Closure.invokeAssertBoolean heap true [.dictionary object]), none⟩, heap)
  | .helper .assertFalse, [.dictionary object] =>
    (⟨observeNativeValue (Core.Closure.invokeAssertBoolean heap false [.dictionary object]), none⟩, heap)
  | .helper .assertEqual, [.dictionary left, .dictionary right] =>
    (⟨Core.Module.SeededCall.assertDictionaryEqual heap left right, none⟩, heap)
  | .helper .assertEqual, [left, right] =>
    let stockClass value := (ordinaryValue? value).bind Core.Closure.Value.stockClass?
    match stockClass left, stockClass right with
    | some lhs, some rhs =>
      (⟨observeNativeValue (Core.Closure.assertEqualStockClasses lhs rhs), none⟩, heap)
    | _, _ => (Core.Module.SeededCall.invokeObserved callee arguments, heap)
  | _, _ => (Core.Module.SeededCall.invokeObserved callee arguments, heap)

/-- No ambient fallback: resolve a module binding first, then read the
live captured dictionary. Missing keys and unprojectable values differ. -/
def capturedNativeReadWith (space : Namespace) (heap : Heap) (object : Core.Module.Dictionary.Object)
    (name : String) (opaqueValue : Except ModuleFailure Value) : Except ModuleFailure Value := do
  if let some value := Core.Module.SeededCall.lookupBinding space.moduleGlobals name then return value
  let some entries := heap.namespaceDictionaryEntries? object | throw .unsupported
  let some entry := Core.Module.Dictionary.namespaceLookup entries (Core.Closure.Class.attributeKey name)
    | throw (.raised (.runtime (.nameError name)))
  match entry with
  | .atom _ | .dictionary _ | .emptyTuple =>
    let .ok value := heap.readNamespaceValue entry | throw .unsupported
    return seededValue value
  | .buildClass | .linkedClass _ => opaqueValue

def capturedNativeRead (space : Namespace) (heap : Heap) (object : Core.Module.Dictionary.Object)
    (name : String) : Except ModuleFailure Value :=
  capturedNativeReadWith space heap object name (.error .unsupported)

/-- A non-projectable but present binding must refuse a stock-only body
request; only absence delivers a `NameError`. -/
def generatorGlobals (space : Namespace) (context : CallContext) : Core.Closure.Executor.GlobalLookup :=
  match context.frameBuiltins with
  | none => (callbackSession space context.heap).globals
  | some object => fun key =>
    match capturedNativeRead space context.heap object key with
    | .ok bound => (ordinaryValue? bound).orElse (fun _ => some .none)
    | .error .unsupported => some .none
    | .error _ => none

/-- Look only in the actual captured builtin dictionary when there is one.
The heap is supplied by the reached state, not saved at projection time. -/
def builtinNames (space : Namespace) (owner : Option Core.Module.Dictionary.Object)
    (heap : Heap) : Core.Module.Functions.ModuleLookup :=
  match owner with
  | none => checkedNames space.builtins
  | some object => fun name =>
    match capturedNativeRead { space with moduleGlobals := [] } heap object name with
    | .ok value => (exactModuleValue value).map some
    | .error (.raised (.runtime (.nameError _))) => .ok none
    | .error _ => .error .unsupportedPreparedCall

/-- Ordinary projection with a separate, exact resolver for checked live
namespace reads; the other linked profiles keep their existing projection. -/
def moduleSession (space : Namespace) (context : CallContext) : Core.Module.Functions.Session :=
  { callbackSession space context.heap with
    globals := generatorGlobals space context
    moduleGlobals := some (moduleNamespace space (builtinNames space context.frameBuiltins)) }

/-- Only a finished invocation issues a receipt. Faults and live prefixes
carry the exact heap reached by ordinary execution. -/
def capturedCallbackError (space : Namespace) (object : Core.Module.Dictionary.Object)
    (heap : Heap) (error : Core.Closure.RuntimeError) : Failure :=
  match error with
  | .nameError name =>
    match capturedNativeRead (applyGlobalWrites space heap) heap object name with
    | .error .unsupported => .unsupported
    | .ok binding => if (ordinaryValue? binding).isNone then .unsupported else .raised (.runtime error)
    | _ => .raised (.runtime error)
  | _ => callbackError space error

def capturedFrameBuilder (heap : Heap) (object : Core.Module.Dictionary.Object) : Core.Closure.Class.Builder :=
  match heap.namespaceDictionaryEntries? object with
  | none => .unsupported
  | some entries =>
    match Core.Module.Dictionary.namespaceLookup entries (Core.Closure.Class.attributeKey "__build_class__") with
    | none => .missing
    | some .buildClass => .stock
    | some (.atom _) => .nonCallable
    | some _ => .unsupported

/-- Enter the already selected nullary publication with the function frame's
provider, not the provider used to prepare the module call. Non-projectable
names are rejected by the terminal classifier rather than passed as `None`. -/
def nullaryInvocation (space : Namespace) (context : CallContext) (closure : Function) :
    Core.Module.Functions.Invocation :=
  match context.frameBuiltins with
  | none => callbackInvocation space context.heap closure
  | some object =>
    let session := { moduleSession space context with
      globals := fun name => (capturedNativeRead space context.heap object name).toOption.bind ordinaryValue?
      classBuilder := capturedFrameBuilder context.heap object }
    session.prepareCall .discard (.literal (.function closure)) []

def nullaryError (space : Namespace) (context : CallContext) (heap : Heap)
    (error : Core.Closure.RuntimeError) : Failure :=
  match context.frameBuiltins with
  | none => callbackError (applyGlobalWrites space heap) error
  | some object => capturedCallbackError space object heap error

def invokeCallback (space : Namespace) (context : CallContext)
    (expectation : Expectation) (closure : Function) : Except ModuleFailure CallObservation × Heap :=
  let state := ((nullaryInvocation space context closure).runPrefix context.table context.fuel).2.state
  observeCallbackWith (nullaryError space context) expectation state

def invokeCall (space : Namespace) (context : CallContext) (callee : Value) (arguments : List Value) :
    Except ModuleFailure CallObservation × Heap :=
  match Core.Module.SeededCall.Request.decode callee arguments with
  | .expect expectation (.function closure) [] _ =>
    if context.acceptsPublishedCall closure then invokeCallback space context expectation closure
    else (.ok ⟨.error .unsupported, none⟩, context.heap)
  | _ => let (result, heap) := invokeDescriptor context.heap callee arguments context.frameBuiltins
          (generatorGlobals space context) context.table
         (.ok result, heap)

def observeDirectCallWith (classify : Heap → Core.Closure.RuntimeError → Failure) :
    Core.Closure.Executor.State → Except ModuleFailure CallObservation × Heap
  | .finished heap result =>
    (.ok ⟨(result.map seededValue).mapError (classify heap), none⟩, heap)
  | .faulted heap _ fault => (.error (.directCallFault fault), heap)
  | .running heap .. | .delivering heap .. | .receiving heap .. =>
    (.error .directCallFuelExhausted, heap)

def observeDirectCall (space : Namespace) : Core.Closure.Executor.State → Except ModuleFailure CallObservation × Heap :=
  observeDirectCallWith (fun heap => callbackError (applyGlobalWrites space heap))

def membershipFailure : Core.Closure.Failure → ModuleFailure
  | .defined .assertionError => .raised (.assertionError .empty)
  | .defined error => .raised (.runtime error)
  | _ => .unsupported

/-- This receipt is from the constructor's actual terminal state, before
its returned instance undergoes membership. A failed prepare has no
receipt, and an initializer failure cannot reach the membership test. -/
def observeConstructMembership {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (plan : ProxyMembership.OwnTest scope) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  let session := moduleSession live context
  match (session.readLiveName plan.receiver).bind (ProxyMembership.constructor context.heap) with
  | .error failure => (⟨.error (membershipFailure failure), [], none⟩, context.heap)
  | .ok callee =>
    let invocation := session.prepareCall .discard (.literal callee) []
    let (events, residual) := invocation.runPrefix context.table context.fuel
    let classify := match context.frameBuiltins with
      | some owner => capturedCallbackError live owner
      | none => fun heap => callbackError (applyGlobalWrites live heap)
    let (observed, heap) := observeDirectCallWith classify residual.state
    match observed with
    | .error failure => finishGlobalWrites live (⟨.error failure, [], none⟩, heap)
    | .ok receipt =>
      let entered := events.any fun | .enter _ => true | _ => false
      let calls := if receipt.result.isOk || entered then [⟨plan.receiver, receipt⟩] else []
      let result := receipt.result.mapError ModuleFailure.ofCall >>= fun value => do
        let exact ← (exactModuleValue value).mapError membershipFailure
        (ProxyMembership.runInstance heap exact plan.key plan.negated plan.message).mapError membershipFailure
      finishGlobalWrites live (⟨result.map (fun _ => none), calls, none⟩, heap)

/-- Receipt only an entered method and settle against its reached heap.
Module assertions and frame-free operand allocations have no receipt. -/
def observeLinkedAssertion (live : Namespace) (context : CallContext) (method : String)
    (invocation : Core.Module.Functions.Invocation) (settle : Heap → Value → Except ModuleFailure Unit) : Effect × Heap :=
    let (events, residual) := invocation.runPrefix context.table context.fuel
    let classify := match context.frameBuiltins with
      | some owner => capturedCallbackError live owner
      | none => fun heap => callbackError (applyGlobalWrites live heap)
    let (observed, heap) := observeDirectCallWith classify residual.state
    match observed with
    | .error failure => finishGlobalWrites live (⟨.error failure, [], none⟩, heap)
    | .ok receipt =>
      let calls := if events.any (fun | .enter _ => true | _ => false) then [⟨method, receipt⟩] else []
      let result := receipt.result.mapError ModuleFailure.ofCall >>= fun value => (settle heap value).map fun _ => none
      finishGlobalWrites live (⟨result, calls, none⟩, heap)

def observeLinkedOrder {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (plan : LinkedOrder.Plan scope) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  let session := moduleSession live context
  match prepareLinkedOrder session plan with
  | .error failure heap => finishGlobalWrites live (⟨.error (membershipFailure failure), [], none⟩, heap)
  | .ok (method, invocation) _ => observeLinkedAssertion live context method invocation fun _ => fun
    | .bool true => .ok ()
    | .bool false => .error (.raised (.assertionError .empty))
    | _ => .error .unsupported

def observeLinkedIndex {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (plan : LinkedIndex.Plan scope) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  let session := moduleSession live context
  match prepareLinkedIndex session plan with
  | .error failure heap => finishGlobalWrites live (⟨.error (membershipFailure failure), [], none⟩, heap)
  | .ok (saved, invocation) _ => observeLinkedAssertion live context "__index__" invocation fun heap value => do
    let index ← (exactModuleValue value).mapError membershipFailure
    (LinkedIndex.settle heap saved index).mapError membershipFailure

def observeClassCellCall {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (site : ClassCell.Site scope) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  match prepareClassCellCall (moduleSession live context) site with
  | .error failure heap => finishGlobalWrites live (⟨.error (membershipFailure failure), [], none⟩, heap)
  | .ok invocation _ =>
    let (events, residual) := invocation.runPrefix context.table context.fuel
    let classify := match context.frameBuiltins with
      | some owner => capturedCallbackError live owner
      | none => fun heap => callbackError (applyGlobalWrites live heap)
    let (observed, heap) := observeDirectCallWith classify residual.state
    match observed with
    | .error failure => finishGlobalWrites live (⟨.error failure, [], none⟩, heap)
    | .ok receipt =>
      let calls := if events.any (fun | .enter _ => true | _ => false) then [⟨site.method, receipt⟩] else []
      let result := (receipt.result.map fun _ => none).mapError ModuleFailure.ofCall
      finishGlobalWrites live (⟨result, calls, none⟩, heap)

def ordinaryValueCall (space : Namespace) (context : CallContext) (callee : Core.Closure.Value)
    (arguments : List Core.Module.Functions.Operand) : Core.Closure.Executor.State :=
  let invocation := (callbackSession space context.heap).prepareCall .discard (.literal callee) arguments
  (invocation.runPrefix context.table context.fuel).2.state

def ordinaryCall (space : Namespace) (context : CallContext) (closure : Function)
    (arguments : List Core.Module.Functions.Operand) : Core.Closure.Executor.State :=
  ordinaryValueCall space context (.function closure) arguments

/-- Enter a published function with one finite float through the ordinary
binder. Integer-only operations remain checked by the executor. -/
def invokePublishedFloat (space : Namespace) (context : CallContext) (closure : Function)
    (arguments : List Value) : Except ModuleFailure CallObservation × Heap :=
  if closure ∈ context.published then
    match arguments with
    | [.float64 value] => observeDirectCall space (ordinaryCall space context closure [.literal (.float64 value)])
    | _ => (.ok ⟨.error .unsupported, none⟩, context.heap)
  else (.ok ⟨.error .unsupported, none⟩, context.heap)

def factoryOperand : Value → Option Core.Module.Functions.Operand
  | .int value => some (.literal (.int value))
  | _ => none

/-- Use the live, resolved saved descriptor from this run, and pass only
checked integer actuals unchanged to the ordinary binder. -/
def prepareSavedPositionals? (context : CallContext) (closure : Function) (values : List Value) :
    Option (List Core.Module.Functions.Operand) := do
  unless closure ∈ context.savedPublished ∧ closure ∉ context.published do none
  let .ok definition := Core.Closure.Dispatch.resolve context.table closure.code | none
  if savedDiscardProfile definition && decide (values.length ≤ 9) then values.mapM factoryOperand else none

/-- Mixed defaults/collector support is only a flat discard route. The
ordinary binder retains sole responsibility for filling and packing. -/
def prepareSavedCollector? (context : CallContext) (closure : Function) (values : List Value) :
    Option (List Core.Module.Functions.Operand) := do
  unless closure ∈ context.savedPublished ∧ closure ∉ context.published do none
  unless context.frameBuiltins.isNone && decide (values.length ≤ 9) do none
  let .ok definition := Core.Closure.Dispatch.resolve context.table closure.code | none
  unless savedCollectorProfile definition && closure.closureTuple.isNone do none
  values.mapM factoryOperand

/-- The fixed factory slice supplies at most three exact integers. The
ordinary binder checks the slot count and initializes destinations in order. -/
def factoryOperands (values : List Value) : Option (List Core.Module.Functions.Operand) :=
  if values.length ≤ 3 then values.mapM factoryOperand else none

/-- Only a successful closure result can write the factory destination. -/
def observeFactory (space : Namespace) (state : Core.Closure.Executor.State) :
    Except ModuleFailure CallObservation × Heap :=
  match state with
  | .finished heap (.ok (.int _)) | .finished heap (.ok (.bool _)) | .finished heap (.ok .none)
  | .finished heap (.ok (.float64 _)) | .finished heap (.ok (.exceptionClass _))
  | .finished heap (.ok (.exceptionInstance _)) | .finished heap (.ok (.exceptionTypeTuple _)) | .finished heap (.ok (.updateSequence _))
  | .finished heap (.ok (.functionTuple ..)) | .finished heap (.ok (.generatorFunction _))
  | .finished heap (.ok (.closureTuple _)) | .finished heap (.ok (.closureCell _))
  | .finished heap (.ok (.closureTupleData _)) | .finished heap (.ok (.listPairTuple _)) | .finished heap (.ok (.assertionTuple _))
  | .finished heap (.ok (.localModule _)) | .finished heap (.ok (.bytes _))
  | .finished heap (.ok (.text _)) | .finished heap (.ok (.tuple _)) | .finished heap (.ok (.tupleObject _)) | .finished heap (.ok (.collectedTuple _))
  | .finished heap (.ok (.flatListData ..)) | .finished heap (.ok (.nestedListData ..))
  | .finished heap (.ok (.flatList _)) | .finished heap (.ok .stockListClass)
  | .finished heap (.ok .stockDictClass) | .finished heap (.ok .stockSetClass)
  | .finished heap (.ok (.dictionaryView _)) | .finished heap (.ok (.dictionaryViewData ..))
  | .finished heap (.ok (.stockSet _)) | .finished heap (.ok (.stockSetData _))
  | .finished heap (.ok (.dictionary _)) | .finished heap (.ok (.dictionaryData _)) | .finished heap (.ok (.namespaceDictionaryData _)) | .finished heap (.ok (.linkedInstanceData ..))
  | .finished heap (.ok .stockObjectClass) | .finished heap (.ok (.stockObject _))
  | .finished heap (.ok .assertEqualHelper) | .finished heap (.ok .assertIsHelper) | .finished heap (.ok .assertTrueHelper)
  | .finished heap (.ok .stockTypeClass) | .finished heap (.ok .stockHasattr) | .finished heap (.ok .stockIsinstance)
  | .finished heap (.ok .assertIsNotHelper) | .finished heap (.ok .assertFalseHelper) | .finished heap (.ok .assertFailHelper)
  | .finished heap (.ok (.linkedClass _)) | .finished heap (.ok (.linkedInstance _))
  | .finished heap (.ok (.stockBuiltin _))
  | .finished heap (.ok (.stockIterator _)) | .finished heap (.ok (.tupleIterator _))
  | .finished heap (.ok (.listIterator _)) | .finished heap (.ok (.listIteratorData _))
  | .finished heap (.ok (.tupleIteratorData _)) | .finished heap (.ok (.boundIteratorNext _))
  | .finished heap (.ok (.rangeRef ..)) | .finished heap (.ok (.rangeState ..))
  | .finished heap (.ok (.liveIterator _)) | .finished heap (.ok (.liveIteratorData _))
  | .finished heap (.ok (.boundDictionary ..)) | .finished heap (.ok (.assertRaisesHelper _))
  | .finished heap (.ok .stockStrClass) | .finished heap (.ok .stockBoolClass) | .finished heap (.ok .assertInHelper)
  | .finished heap (.ok .assertNotInHelper)
  | .finished heap (.ok (.boundMethod _)) | .finished heap (.ok (.classMethod _))
  | .finished heap (.ok (.classMethodAccess _)) =>
    (.ok ⟨.error .unsupported, none⟩, heap)
  | _ => observeDirectCall space state

/-- This result-binding profile recognizes an explicit flat tuple return
through checked stores and assertions. Generic result dispatch stays separate. -/
def returnsTuple {layout : Core.Closure.Layout} : Core.Closure.Executor.Body layout → Bool
  | .ret (.tuple _) => true
  | .store _ _ tail | .assert _ tail | .storeGlobal _ _ tail => returnsTuple tail
  | _ => false

def CallContext.acceptsTupleResult (context : CallContext) (closure : Function) (arity : Nat) : Bool :=
  context.acceptsPublishedCall closure arity &&
    match Core.Closure.Dispatch.resolve context.table closure.code with
    | .ok definition => returnsTuple definition.body
    | .error _ => false

def observeTupleResult (space : Namespace) (state : Core.Closure.Executor.State) :
    Except ModuleFailure CallObservation × Heap :=
  match state with
  | .finished _ (.ok (.tuple _)) | .finished _ (.ok (.functionTuple ..)) => observeDirectCall space state
  | .finished heap (.ok _) => (.ok ⟨.error .unsupported, none⟩, heap)
  | _ => observeDirectCall space state

namespace ClassFactory

inductive Origin where
  | other
  | classValue
  | instanceValue
  deriving DecidableEq

def Origin.bind {layout : Core.Closure.Layout}
    (known : Core.Closure.Slot layout → Origin) (slot : Core.Closure.Slot layout)
    (kind : Origin) : Core.Closure.Slot layout → Origin :=
  fun query => if query = slot then kind else known query

/-- Track local class definitions, their constructor results and aliases
through a straight-line factory body. -/
def resultOrigin {layout : Core.Closure.Layout} :
    Core.Closure.Executor.Body layout → (Core.Closure.Slot layout → Origin) → Origin
  | .ret (.read slot), known => known slot
  | .defineClass slot _ next, known => resultOrigin next (Origin.bind known slot .classValue)
  | .store slot value next, known =>
    let kind := match value with
      | .read source => known source
      | _ => .other
    resultOrigin next (Origin.bind known slot kind)
  | .assert _ next, known | .mutate _ next, known | .storeGlobal _ _ next, known => resultOrigin next known
  | .invoke (.read callee) _ none, known =>
    if known callee == .classValue then .instanceValue else .other
  | .invoke (.read callee) _ (some (.store destination, next)), known =>
    if known callee == .classValue then resultOrigin next (Origin.bind known destination .instanceValue)
    else .other
  | _, _ => .other

end ClassFactory

def CallContext.classFactoryOrigin (context : CallContext) (closure : Function) : ClassFactory.Origin :=
  if closure ∈ context.published then
    match Core.Closure.Dispatch.resolve context.table closure.code with
    | .ok definition => ClassFactory.resultOrigin definition.body (fun _ => .other)
    | .error _ => .other
  else .other

/-- Only a settled result with the expected live witness can publish a
module binding. Earlier failures keep their ordinary result and heap. -/
def observeClassFactory (space : Namespace) (expected : ClassFactory.Origin)
    (state : Core.Closure.Executor.State) : Except ModuleFailure CallObservation × Heap :=
  match state with
  | .finished heap (.ok value) =>
    let live := match expected, value with
      | .classValue, .linkedClass definition => (Core.Closure.Class.checkedLineage heap definition).isOk
      | .instanceValue, .linkedInstance instanceValue => (Core.Closure.Class.instanceParts heap instanceValue).isOk
      | _, _ => false
    if live then observeDirectCall space state else (.ok ⟨.error .unsupported, none⟩, heap)
  | _ => observeDirectCall space state

/-- Pass the seeded runner’s already evaluated operands to ordinary dispatch. -/
def invokeOrdinaryValue (space : Namespace) (context : CallContext)
    (callee : Core.Closure.Value) (values : List Value) : Except ModuleFailure CallObservation × Heap :=
  match values.mapM ordinaryValue? with
  | some operands => observeDirectCall space
      (ordinaryValueCall space context callee (operands.map .literal))
  | none => (.ok ⟨.error .unsupported, none⟩, context.heap)

def invokeLinkedInstance (space : Namespace) (context : CallContext)
    (instanceValue : Core.Closure.LinkedInstance) (values : List Value) :
    Except ModuleFailure CallObservation × Heap :=
  invokeOrdinaryValue space context (.linkedInstance instanceValue) values

/-- A one-argument discarded call may enter a live published function
whose code begins at a protected call. Do not admit arbitrary one-argument
callbacks, external functions, or an unchecked code row. -/
def CallContext.acceptsProtectedDiscard (context : CallContext) (closure : Function) : Bool :=
  context.acceptsPublishedCall closure 1 &&
    match Core.Closure.Dispatch.resolve context.table closure.code with
    | .ok definition => match definition.body with | .tryCall .. => true | _ => false
    | .error _ => false

/-- Dispatch an already resolved flat call. Factory binding uses the current
run's recorded descriptors, with bounded integers or a single exact `None`.
The latter does not enter tuple, class or float result adapters. -/
def invokeFlatCall (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (callee : Value) (arguments : List Value) :
    Except ModuleFailure CallObservation × Heap :=
  match destination, callee, arguments with
  | .discard, .function closure, [] =>
    if context.acceptsPublishedCall closure then
      let invocation := nullaryInvocation space context closure
      observeDirectCallWith (nullaryError space context) (invocation.runPrefix context.table context.fuel).2.state
    else (.ok ⟨.error .unsupported, none⟩, context.heap)
  | .bindGlobal _, .function closure, values =>
    match factoryOperands values with
    | some operands =>
      if context.acceptsFactory closure operands.length then
        observeFactory space (ordinaryCall space context closure operands)
      else if context.acceptsTupleResult closure operands.length then
        observeTupleResult space (ordinaryCall space context closure operands)
      else
        match context.classFactoryOrigin closure with
        | .other => (.ok ⟨.error .unsupported, none⟩, context.heap)
        | .classValue => observeClassFactory space .classValue (ordinaryCall space context closure operands)
        | .instanceValue =>
          if context.acceptsPublishedCall closure operands.length then
            observeClassFactory space .instanceValue (ordinaryCall space context closure operands)
          else (.ok ⟨.error .unsupported, none⟩, context.heap)
    | none =>
      if context.acceptsFactory closure 1 then
        match values with
        | [.none] => observeFactory space (ordinaryCall space context closure [.literal .none])
        | _ => invokePublishedFloat space context closure values
      else invokePublishedFloat space context closure values
  | _, .linkedClass definition, values => invokeOrdinaryValue space context (.linkedClass definition) values
  | _, .linkedInstance instanceValue, values => invokeLinkedInstance space context instanceValue values
  | _, .boundMethod method, values => invokeOrdinaryValue space context (.boundMethod method) values
  | .discard, .function closure, [value] =>
    if context.acceptsProtectedDiscard closure then
      invokeOrdinaryValue space context (.function closure) [value]
    else if let .float64 number := value then invokePublishedFloat space context closure [.float64 number]
    else invokeCall space context (.function closure) [value]
  | .assert, .function closure, [.float64 value] => invokePublishedFloat space context closure [.float64 value]
  | _, _, _ => invokeCall space context callee arguments

/-- The adjacent source guard establishes the name-to-slot mapping. Read the
live module-first binding once and enter only a published one-slot function. -/
def invokeAdjacentKeywordDiscard (space : Namespace) (context : CallContext)
    (name : String) (value : Int) : Except ModuleFailure CallObservation × Heap :=
  match space.lookupGlobal name with
  | none => (.ok ⟨.error (.raised (.runtime (.nameError name))), none⟩, context.heap)
  | some (.function closure) =>
    if context.acceptsPublishedCall closure 1 then
      let invocation := (callbackSession space context.heap).prepareCall .discard
        (.literal (.function closure)) [.literal (.int value)]
      observeDirectCall space (invocation.runPrefix context.table context.fuel).2.state
    else (.ok ⟨.error .unsupported, none⟩, context.heap)
  | some _ => (.ok ⟨.error .unsupported, none⟩, context.heap)

def observeNamedCall (space : Namespace) (name : String)
    (arguments : List Core.Module.Functions.Operand) : CallEvent :=
  ⟨name, Core.Module.SeededCall.runObserved space #v[] (.global name) (arguments.map lowerCallOperand)⟩

def dictionaryFailure : Core.Module.Dictionary.Failure → Failure
  | .missingName name => .raised (.runtime (.nameError name))
  | .clearArity actual => .raised (.runtime (.positionalArity 0 actual))
  | .unsupported => .unsupported

def evalDictionaryGet (space : Namespace) (heap : Heap) (test : Core.Module.Dictionary.Get) : Result :=
  (test.eval (fun name => (space.lookupGlobal name).map Value.dictionaryRead) heap.dictionaryEntries?).map
    Value.ofTupleElement |>.mapError dictionaryFailure

def evalDictionaryMembership (space : Namespace) (heap : Heap) (negated : Bool)
    (key receiver : Core.Module.Functions.Operand) : Result := do
  let needle ← (lowerCallOperand key).eval space #v[]
  let object ← (lowerCallOperand receiver).eval space #v[]
  let some first := ordinaryValue? needle | throw .unsupported
  let some second := ordinaryValue? object | throw .unsupported
  observeNativeValue (Core.Closure.evalDictionaryMembership heap negated first second)

def observeDictionaryGet (space : Namespace) (heap : Heap) (test : Core.Module.Dictionary.Get) : CallEvent :=
  ⟨test.receiver ++ ".get", ⟨evalDictionaryGet space heap test, none⟩⟩

def observeArgumentTuple (space : Namespace) (items : List Core.Closure.GlobalTupleItem) : Result := do
  let values ← items.mapM (Core.Module.SeededCall.readTupleItem space)
  let some ordinary := values.mapM ordinaryValue? | throw .unsupported
  observeNativeValue (Core.Closure.Value.preparedTuple ordinary)

def observeUpdateSequence (space : Namespace)
    (value : Core.Module.Dictionary.UpdateSequence Core.Closure.GlobalTupleItem) : Result :=
  (value.prepare (Core.Module.SeededCall.readTupleItem space) Value.tupleElement? .unsupported).map .updateSequence

def observeArgument (space : Namespace) : Argument → Result × List CallEvent
  | .explicitRangeList _ | .explicitRangeListStop _ | .callRangeStop .. | .iterRange _ | .iterListDisplay _ | .iterTuple _ | .iterText _ | .dictionaryKeysList _ =>
    (.error .unsupported, [])
  | .setAlgebra .. | .setDisplay _ | .flatListDisplay _ | .dictionaryDisplay _ | .dictionaryNot _ | .callDictionary .. | .callIndex .. =>
    (.error .unsupported, [])
  | .argumentTuple items => (observeArgumentTuple space items, [])
  | .updateSequence value => (observeUpdateSequence space value, [])
  | .dictionaryMembership negated key receiver => (evalDictionaryMembership space .empty negated key receiver, [])
  | .dictionaryGet test =>
    let event := observeDictionaryGet space .empty test
    (event.observation.result, [event])
  | .scalar operand => ((lowerCallOperand operand).eval space #v[], [])
  | .reciprocalDyadic value => (.ok (.float64 value), [])
  | .nullaryInteger _ | .chainedNullary _ | .attribute _ | .attributeCall .. | .callAttribute .. | .listIntIndex .. =>
    (.error .unsupported, [])
  | .call name arguments =>
    let event := observeNamedCall space name arguments
    (event.observation.result, [event])

def observeArguments (space : Namespace) :
    List Argument → Except Failure (List Value) × List CallEvent
  | [] => (.ok [], [])
  | argument :: rest =>
    let (result, calls) := observeArgument space argument
    match result with
    | .error error => (.error error, calls)
    | .ok value =>
      let (values, later) := observeArguments space rest
      (values.map (value :: ·), calls ++ later)

/-- A nested call resolves the outer name before visiting its arguments.
Only after those arguments return does it invoke the saved value. -/
def observeNestedCall (space : Namespace) (destination : Core.Module.Functions.Destination)
    (name : String) (arguments : List Argument) : Effect :=
  match space.lookupGlobal name with
  | none => ⟨.error (.raised (.runtime (.nameError name))), [], none⟩
  | some callee =>
    let (values, calls) := observeArguments space arguments
    match values with
    | .error error => ⟨.error (.ofCall error), calls, none⟩
    | .ok values =>
      let observed := Core.Module.SeededCall.invokeObserved callee values
      ⟨(observed.result.bind (acceptCall destination)).mapError ModuleFailure.ofCall,
        calls ++ [⟨name, observed⟩], none⟩

/-- Invoke a resolved same-run publication with checked integer operands.
The authorization of the call site belongs to the caller. Ordinary entry
checks arity or prepares the linked signature. -/
def invokePublishedArgument (space : Namespace) (context : CallContext) (closure : Function)
    (values : List Value) : Except ModuleFailure CallObservation × Heap :=
  if closure ∈ context.published then
    match factoryOperands values with
    | some operands => observeDirectCall space (ordinaryCall space context closure operands)
    | none => (.ok ⟨.error .unsupported, none⟩, context.heap)
  else (.ok ⟨.error .unsupported, none⟩, context.heap)

def invokeArgumentIn (space : Namespace) (context : CallContext) (allowEscaped : Bool)
    (callee : Value) (values : List Value) : Except ModuleFailure CallObservation × Heap :=
  match callee, values with
  | .function closure, [] =>
    if allowEscaped && context.acceptsEscapedArgument closure 0 then
      observeDirectCall space (ordinaryCall space context closure [])
    else if context.acceptsPublishedCall closure then
      invokePublishedArgument space context closure []
    else (.ok ⟨.error .unsupported, none⟩, context.heap)
  | .function closure, [.int value] =>
    if allowEscaped && context.acceptsEscapedArgument closure then
      observeDirectCall space (ordinaryCall space context closure [.literal (.int value)])
    else (.ok ⟨.error .unsupported, none⟩, context.heap)
  | .function closure, [.liveIterator id, .int count] =>
    if allowEscaped && context.frameBuiltins.isNone && context.acceptsPublishedCall closure 2 then
      match Core.Closure.Iterator.liveCursor? context.heap id with
      | some (.rangeGenerator ..) | some .closedGenerator =>
        observeDirectCall space (ordinaryCall space context closure [.literal (.liveIterator id), .literal (.int count)])
      | _ => (.ok ⟨.error .unsupported, none⟩, context.heap)
    else (.ok ⟨.error .unsupported, none⟩, context.heap)
  | .function closure, [.float64 value] => invokePublishedFloat space context closure [.float64 value]
  | .linkedClass definition, _ => invokeOrdinaryValue space context (.linkedClass definition) values
  | .linkedInstance instanceValue, _ => invokeLinkedInstance space context instanceValue values
  | .boundMethod method, _ => invokeOrdinaryValue space context (.boundMethod method) values
  | _, _ => let (result, heap) := invokeDescriptor context.heap callee values context.frameBuiltins
             (generatorGlobals space context) context.table
            (.ok result, heap)

def resolveAttribute (space : Namespace) (heap : Heap) (read : Attribute) :
    Except ModuleFailure Value × Heap :=
  let globals name := (space.lookupGlobal name).bind ordinaryValue?
  match read.prepareIn heap globals with
  | .ok value reached => (.ok (seededValue value), reached)
  | .error (.defined error) reached => (.error (.ofCall (callbackError space error)), reached)
  | .error _ reached => (.error .unsupported, reached)

def observeDictionaryNot (space : Namespace) (heap : Heap) (operand : DictionaryInput) :
    Except ModuleFailure Value × Heap :=
  let negate (value : Core.Closure.Value) (reached : Heap) :=
    (observeNativeValue ((value.checkedStockTruth reached).map (fun truth => .bool (!truth))), reached)
  let (result, reached) := match operand with
    | .display entries =>
      let (object, reached) := heap.materializeDictionary entries
      negate (.dictionary object) reached
    | .global name =>
      match space.lookupGlobal name with
      | none => (.error (.raised (.runtime (.nameError name))), heap)
      | some value =>
        match ordinaryValue? value with
        | some ordinary => negate ordinary heap
        | none => (.error .unsupported, heap)
  (result.mapError .ofCall, reached)

/-- Attribute a settled argument call to the inner name. A fault or live
prefix carries its reached heap without a settled receipt. -/
def argumentObservation (name : String) :
    Except ModuleFailure CallObservation × Heap → Except ModuleFailure Value × List CallEvent × Heap
  | (.ok observed, heap) => (observed.result.mapError .ofCall, [⟨name, observed⟩], heap)
  | (.error error, heap) => (.error error, [], heap)

def observeAttributeArgument (space : Namespace) (context : CallContext) (allowEscaped : Bool)
    (read : Attribute) (arguments : List Core.Module.Functions.Operand) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  match resolveAttribute space context.heap read with
  | (.error error, heap) => (.error error, [], heap)
  | (.ok callee, heap) =>
    match Core.Module.SeededCall.Operand.evalList space #v[] (arguments.map lowerCallOperand) with
    | .error error => (.error (.ofCall error), [], heap)
    | .ok values =>
      argumentObservation read.name (invokeArgumentIn space { context with heap } allowEscaped callee values)

def observeSetDisplay (space : Namespace) (heap : Heap)
    (items : List (Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem)) : Result × Heap :=
  let read := Core.Module.Dictionary.UpdateItem.mapM (Core.Module.SeededCall.readTupleItem space)
  match items.mapM read with
  | .error error => (.error error, heap)
  | .ok values =>
    match values.mapM (Core.Module.Dictionary.UpdateItem.mapM ordinaryValue?) with
    | none => (.error .unsupported, heap)
    | some operands =>
      let prepared := Core.Closure.Executor.prepareSetDisplay heap operands
      match Core.Closure.Executor.applyStockSet .ordinary heap prepared with
      | .ok value reached => (.ok (seededValue value), reached)
      | .error (.defined error) reached => (.error (.raised (.runtime error)), reached)
      | .error _ reached => (.error .unsupported, reached)

def observeNamedArgument (space : Namespace) (context : CallContext) (allowEscaped : Bool)
    (name : String) (arguments : List Core.Module.Functions.Operand) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  argumentObservation name <|
    match Core.Module.SeededCall.resolveCall space #v[] (.global name) (arguments.map lowerCallOperand) with
    | .error error => (.ok ⟨.error error, none⟩, context.heap)
    | .ok (callee, values) => invokeArgumentIn space context allowEscaped callee values

def observeSetSide (space : Namespace) (context : CallContext) :
    SetSide → Except ModuleFailure Value × List CallEvent × Heap
  | .display items =>
    let (result, reached) := observeSetDisplay space context.heap items
    (result.mapError .ofCall, [], reached)
  | .scalar operand =>
    (((lowerCallOperand operand).eval space #v[]).mapError .ofCall, [], context.heap)
  | .call name arguments => observeNamedArgument space context false name arguments
  | .attributeCall read arguments => observeAttributeArgument space context false read arguments

def observeSetAlgebra (space : Namespace) (context : CallContext) (op : SetOperator)
    (left right : SetSide) : Except ModuleFailure Value × List CallEvent × Heap :=
  match observeSetSide space context left with
  | (.error error, calls, heap) => (.error error, calls, heap)
  | (.ok lhs, leftCalls, heap) =>
    let (result, rightCalls, reached) := observeSetSide (applyGlobalWrites space heap) { context with heap } right
    let calls := leftCalls ++ rightCalls
    match result with
    | .error error => (.error error, calls, reached)
    | .ok rhs =>
      match ordinaryValue? lhs, ordinaryValue? rhs with
      | some first, some second =>
        let prepared := Core.Closure.Executor.prepareSetAlgebra reached op first second
        match Core.Closure.Executor.applyStockSet .ordinary reached prepared with
        | .ok value heap => (.ok (seededValue value), calls, heap)
        | .error (.defined error) heap => (.error (.ofCall (callbackError space error)), calls, heap)
        | .error _ heap => (.error .unsupported, calls, heap)
      | _, _ => (.error .unsupported, calls, reached)

def readIndexIn (space : Namespace) (heap : Heap) (receiver : Core.Closure.Value)
    (index : Core.Module.Functions.Operand) : Result := do
  let value ← (lowerCallOperand index).eval space #v[]
  let some key := ordinaryValue? value | throw .unsupported
  match Core.Closure.Executor.readItemIndex heap receiver key with
  | .ok value => return seededValue value
  | .error (.defined error) => throw (callbackError space error)
  | .error _ => throw .unsupported

/-- Tuple routes read the frame's namespace, not the ambient stock table
used by other staged adapters. No projection of a present but unsupported
binding is allowed to fall through to that table. -/
def readTupleCallName (space : Namespace) (context : CallContext) (name : String) : Except ModuleFailure Value :=
  match context.frameBuiltins with
  | none => ((Core.Module.SeededCall.Operand.global name).eval space #v[]).mapError .ofCall
  | some object => capturedNativeRead (applyGlobalWrites space context.heap) context.heap object name

def readIndexedReceiver (space : Namespace) (context : CallContext) (name : String) :
    Except ModuleFailure Value :=
  match context.frameBuiltins with
  | some object => capturedNativeRead space context.heap object name
  | none => ((lowerCallOperand (.readGlobal name)).eval space #v[]).mapError .ofCall

/-- Read through the reached frame, without an ambient fallback. -/
def readRangeArgument (space : Namespace) (context : CallContext) (name : String) :
    Except Core.Closure.Failure Core.Closure.Value :=
  match readIndexedReceiver (applyGlobalWrites space context.heap) context name with
  | .ok value => (ordinaryValue? value).elim (.error .unsupportedPreparedCall) .ok
  | .error (.raised (.runtime error)) => .error (.defined error)
  | .error _ => .error .unsupportedPreparedCall

/-- The truth/raise profile refuses opaque values at the truth test or at
constructor settlement, not at lookup. In particular, a present opaque
callee must not mask a later argument lookup failure. The ordinary lookup
bridge uses the same placeholder, which the profile never tests for truth. -/
def readTruthRaiseName (space : Namespace) (context : CallContext) (name : String) :
    Except Core.Closure.Failure Core.Closure.Value :=
  let live := applyGlobalWrites space context.heap
  let selected := match context.frameBuiltins with
    | some object => capturedNativeReadWith live context.heap object name (.ok .none)
    | none => readIndexedReceiver live context name
  match selected with
  | .ok value => .ok ((ordinaryValue? value).getD .none)
  | .error (.raised (.runtime error)) => .error (.defined error)
  | .error _ => .error .unsupportedPreparedCall

/-- Save both callees before their operands. Range constructor settlement
precedes the following actual and the checked published function entry.
The callee decides the meaning of that later value after entry. -/
def observeRangeActual (space : Namespace) (context : CallContext) (name stop following : String) :
    Except ModuleFailure Value × List CallEvent × Heap := Id.run do
  let read := readIndexedReceiver (applyGlobalWrites space context.heap) context
  let target := read name
  let .ok callee := target | return (target, [], context.heap)
  let rangeTarget := read "range"
  let .ok constructor := rangeTarget | return (rangeTarget, [], context.heap)
  let arg := read stop
  let .ok endpoint := arg | return (arg, [], context.heap)
  let .builtin .range := constructor | return (.error .unsupported, [], context.heap)
  let (observed, afterRange) := invokeDescriptor context.heap constructor [endpoint] context.frameBuiltins
  let (range, calls, reached) := argumentObservation "range" (.ok observed, afterRange)
  let .ok (.rangeRef .value identity) := range | return (range, calls, reached)
  let next := { context with heap := reached }
  let current := applyGlobalWrites space reached
  let tail := readIndexedReceiver current next following
  let .ok value := tail | return (tail, calls, reached)
  let some actual := ordinaryValue? value | return (.error .unsupported, calls, reached)
  let .function closure := callee | return (.error .unsupported, calls, reached)
  unless context.frameBuiltins.isNone && next.acceptsPublishedCall closure 2 do
    return (.error .unsupported, calls, reached)
  let inputs : List Core.Module.Functions.Operand := [.literal (.rangeRef .value identity), .literal actual]
  let (value, entered, heap) := argumentObservation name (observeDirectCall current (ordinaryCall current next closure inputs))
  return (value, calls ++ entered, heap)

/-- Settle the explicit range call before the implicit iterator acquisition.
Only the real constructor call contributes a Seeded receipt. -/
def observeIdentityGeneratorBinding (space : Namespace) (context : CallContext) (name stop : String) :
    Effect × Heap := Id.run do
  let read := readIndexedReceiver (applyGlobalWrites space context.heap) context
  let saved := read "range"
  let .ok constructor := saved | return (⟨saved.map (fun _ => none), [], none⟩, context.heap)
  let argument := read stop
  let .ok endpoint := argument | return (⟨argument.map (fun _ => none), [], none⟩, context.heap)
  let .builtin .range := constructor | return (⟨.error .unsupported, [], none⟩, context.heap)
  let (called, heap) := invokeDescriptor context.heap constructor [endpoint] context.frameBuiltins
  let (range, receipts, heap) := argumentObservation "range" (.ok called, heap)
  match range with
  | .error error => return (⟨.error error, receipts, none⟩, heap)
  | .ok value =>
    let some source := ordinaryValue? value | return (⟨.error .unsupported, receipts, none⟩, heap)
    let action := Core.Closure.Iterator.prepareIdentityGenerator heap source
    match Core.Closure.Executor.applyIteratorAction .ordinary heap action with
    | .ok value reached => return (⟨.ok (some (name, seededValue value)), receipts, none⟩, reached)
    | .error (.defined error) reached => return (⟨.error (.ofCall (callbackError space error)), receipts, none⟩, reached)
    | .error _ reached => return (⟨.error .unsupported, receipts, none⟩, reached)

def observeRangeList (space : Namespace) (heap : Heap)
    (checked : Except Core.Closure.Failure (List Core.Module.TupleDispatch.Element)) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  match Core.Closure.Executor.applyFlatList .ordinary heap checked with
  | .ok value heap => (.ok (seededValue value), [], heap)
  | .error (.defined error) heap => (.error (.ofCall (callbackError space error)), [], heap)
  | .error _ heap => (.error .unsupported, [], heap)

/-- Finish a saved iterator acquisition only after its sole operand settles. -/
def finishIteratorActual (context : CallContext) (saved : Value) :
    Except ModuleFailure Value × List CallEvent × Heap → Except ModuleFailure Value × List CallEvent × Heap
  | (.error error, calls, heap) => (.error error, calls, heap)
  | (.ok input, calls, heap) =>
    match saved with
    | .builtin (.iterator .iter) =>
      let (observed, reached) := invokeDescriptor heap saved [input] context.frameBuiltins
      let (result, entered, reached) := argumentObservation "iter" (.ok observed, reached)
      (result, calls ++ entered, reached)
    | _ => (.error .unsupported, calls, heap)

/-- Save `iter` before the constructor, and pass a real range witness. -/
def observeIterRange (space : Namespace) (context : CallContext) (inputs : List Int) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  let read := readIndexedReceiver (applyGlobalWrites space context.heap) context
  match read "iter" with
  | .error failure => (.error failure, [], context.heap)
  | .ok saved =>
    match read "range" with
    | .error failure => (.error failure, [], context.heap)
    | .ok (constructor@(.builtin .range)) =>
      let (result, reached) := invokeDescriptor context.heap constructor (inputs.map Value.int) context.frameBuiltins
      finishIteratorActual context saved (argumentObservation "range" (.ok result, reached))
    | .ok _ => (.error .unsupported, [], context.heap)

def observeIterListDisplay (space : Namespace) (context : CallContext) (items : List Core.Closure.GlobalTupleItem) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  match readIndexedReceiver (applyGlobalWrites space context.heap) context "iter" with
  | .error failure => (.error failure, [], context.heap)
  | .ok saved =>
    match Core.Module.SeededCall.evalTupleContents space items with
    | .error error => (.error (.ofCall error), [], context.heap)
    | .ok contents =>
      match Core.Closure.Executor.allocateFlatList .ordinary context.heap contents with
      | .ok value reached => finishIteratorActual context saved (.ok (seededValue value), [], reached)
      | .error _ reached => (.error .unsupported, [], reached)

/-- Save `list` first, then settle the real stock keys method. Only the
explicit stock list consumer materializes the reached view. -/
def observeDictionaryKeysList (space : Namespace) (context : CallContext) (receiver : String) :
    Except ModuleFailure Value × List CallEvent × Heap := Id.run do
  let read := readIndexedReceiver (applyGlobalWrites space context.heap) context
  let target := read "list"
  let .ok saved := target | return (target, [], context.heap)
  let reached := read receiver
  let .ok binding := reached | return (reached, [], context.heap)
  let .dictionary object := binding | return (.error .unsupported, [], context.heap)
  let (called, heap) := invokeDescriptor context.heap (.boundDictionary .keys object) [] context.frameBuiltins
  let (view, calls, heap) := argumentObservation (receiver ++ ".keys") (.ok called, heap)
  let .ok input := view | return (view, calls, heap)
  let .builtin .list := saved | return (.error .unsupported, calls, heap)
  let (result, after) := invokeDescriptor heap saved [input] context.frameBuiltins
  let (value, receipts, after) := argumentObservation "list" (.ok result, after)
  return (value, calls ++ receipts, after)

def observeListIntIndex (space : Namespace) (context : CallContext) (name : String) (index : Int) :
    Except ModuleFailure Value := do
  let value ← readIndexedReceiver space context name
  let some receiver := ordinaryValue? value | throw .unsupported
  match Core.Closure.Executor.readListIntIndex context.heap receiver index with
  | .ok item => return seededValue item
  | .error (.defined error) => throw (.ofCall (callbackError space error))
  | .error _ => throw .unsupported

def bindsFunctionGenerator (space : Namespace) (context : CallContext) (name : String) : Bool :=
  let reached := applyGlobalWrites space context.heap
  match Core.Module.SeededCall.lookupBinding reached.moduleGlobals name with
  | some value => functionGeneratorHandle context.heap value
  | none => false

def generatorArgument (space : Namespace) (context : CallContext) : Argument → Bool
  | .call _ [.readGlobal name] => bindsFunctionGenerator space context name
  | _ => false

/-- The saved callee is read before the actual. Only a checked native call
resumes the frame; the live captured lookup is never replaced by ambient
helpers or builtins. -/
def observeGeneratorArgument (space : Namespace) (context : CallContext) (name input : String) :
    Except ModuleFailure Value × List CallEvent × Heap := Id.run do
  let live := applyGlobalWrites space context.heap
  let read := readIndexedReceiver live context
  let callee := read name
  let .ok saved := callee | return (callee, [], context.heap)
  let argument := read input
  let .ok value := argument | return (argument, [], context.heap)
  let (result, reached) := invokeDescriptor context.heap saved [value] context.frameBuiltins
    (generatorGlobals live context) context.table
  return argumentObservation name (.ok result, reached)

def settleNullaryInteger (plan : NullaryIntegerActual.Plan) :
    Except ModuleFailure Value × List CallEvent × Heap → Except ModuleFailure Value × List CallEvent × Heap
  | (.error error, calls, heap) => (.error error, calls, heap)
  | (.ok value, calls, heap) =>
    let result : Except ModuleFailure Value := do
      let some exact := ordinaryValue? value | throw .unsupported
      let converted ← (plan.settle exact).mapError fun _ =>
        .directCallFault .unsupportedAugmentedAssignment
      return seededValue converted
    (result, calls, heap)

/-- Save the live callee, entry-check its real linked invocation, then give
only its settled value to the arithmetic continuation. -/
def observeNullaryInteger (space : Namespace) (context : CallContext) (plan : NullaryIntegerActual.Plan) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  let live := applyGlobalWrites space context.heap
  match readIndexedReceiver live context plan.callee with
  | .error error => (.error error, [], context.heap)
  | .ok (.function closure) =>
    if closure ∈ context.published then
      let session := { callbackSession live context.heap with globals := generatorGlobals live context }
      let invocation := session.prepareCall .discard (.literal (.function closure)) []
      let (events, reached) := invocation.runPrefix context.table context.fuel
      let observation := match context.frameBuiltins with
        | some object => observeDirectCallWith (capturedCallbackError live object) reached.state
        | none => observeDirectCall live reached.state
      let (result, calls, heap) := argumentObservation plan.callee observation
      let receipts := if events.any (fun | .enter _ => true | _ => false) then calls else []
      settleNullaryInteger plan (result, receipts, heap)
    else (.error .unsupported, [], context.heap)
  | .ok value =>
    let error := if ((ordinaryValue? value).bind Core.Closure.Value.scalar?).isSome then
      ModuleFailure.ofCall (.raised (.runtime .notCallable)) else .unsupported
    (.error error, [], context.heap)

def observeArgumentIn (space : Namespace) (context : CallContext) (argument : Argument)
    (allowEscaped : Bool := false) : Except ModuleFailure Value × List CallEvent × Heap :=
  match argument with
  | .scalar operand =>
    (((lowerCallOperand operand).eval space #v[]).mapError .ofCall, [], context.heap)
  | .reciprocalDyadic value => (.ok (.float64 value), [], context.heap)
  | .iterRange inputs => observeIterRange space context inputs
  | .iterListDisplay items => observeIterListDisplay space context items
  | .iterTuple items =>
    match readIndexedReceiver (applyGlobalWrites space context.heap) context "iter" with
    | .ok saved => finishIteratorActual context saved (.ok (seededValue (.tuple items)), [], context.heap)
    | .error failure => (.error failure, [], context.heap)
  | .iterText value =>
    match readIndexedReceiver (applyGlobalWrites space context.heap) context "iter" with
    | .ok saved => finishIteratorActual context saved (.ok (.text value), [], context.heap)
    | .error failure => (.error failure, [], context.heap)
  | .dictionaryKeysList receiver => observeDictionaryKeysList space context receiver
  | .explicitRangeList inputs => observeRangeList space context.heap
      (Core.Closure.Executor.prepareExplicitRangeList context.heap (readRangeArgument space context) inputs)
  | .explicitRangeListStop stop => observeRangeList space context.heap
      (Core.Closure.Executor.prepareExplicitRangeListStop context.heap (readRangeArgument space context) stop)
  | .callRangeStop callee stop following => observeRangeActual space context callee stop following
  | .dictionaryDisplay entries =>
    let (object, heap) := context.heap.materializeDictionary entries
    (.ok (.dictionary object), [], heap)
  | .flatListDisplay items =>
    match Core.Module.SeededCall.evalTupleContents space items with
    | .error error => (.error (.ofCall error), [], context.heap)
    | .ok contents =>
      match Core.Closure.Executor.allocateFlatList .ordinary context.heap contents with
      | .ok value reached => (.ok (seededValue value), [], reached)
      | .error _ reached => (.error (.ofCall .unsupported), [], reached)
  | .setAlgebra op left right => observeSetAlgebra space context op left right
  | .setDisplay items =>
    let (result, reached) := observeSetDisplay space context.heap items
    (result.mapError .ofCall, [], reached)
  | .argumentTuple items => ((observeArgumentTuple space items).mapError .ofCall, [], context.heap)
  | .updateSequence value => ((observeUpdateSequence space value).mapError .ofCall, [], context.heap)
  | .dictionaryNot operand =>
    let (result, heap) := observeDictionaryNot space context.heap operand
    (result, [], heap)
  | .callDictionary name entries =>
    argumentObservation name <|
      match space.lookupGlobal name with
      | none => (.ok ⟨.error (.raised (.runtime (.nameError name))), none⟩, context.heap)
      | some callee =>
        let (object, heap) := context.heap.materializeDictionary entries
        invokeArgumentIn space { context with heap } allowEscaped callee [.dictionary object]
  | .dictionaryMembership negated key receiver =>
    ((evalDictionaryMembership space context.heap negated key receiver).mapError .ofCall, [], context.heap)
  | .dictionaryGet test =>
    let event := observeDictionaryGet space context.heap test
    (event.observation.result.mapError .ofCall, [event], context.heap)
  | .listIntIndex name index => (observeListIntIndex space context name index, [], context.heap)
  | .attribute read =>
    let (value, heap) := resolveAttribute space context.heap read
    (value, [], heap)
  | .attributeCall read arguments => observeAttributeArgument space context allowEscaped read arguments
  | .callAttribute name read arguments =>
    match space.lookupGlobal name with
    | none => (.error (.ofCall (.raised (.runtime (.nameError name)))), [], context.heap)
    | some callee =>
      let (result, calls, heap) := observeAttributeArgument space context allowEscaped read arguments
      match result with
      | .error error => (.error error, calls, heap)
      | .ok value =>
        let (outcome, finalCalls, reached) := argumentObservation name
          (invokeArgumentIn space { context with heap } allowEscaped callee [value])
        (outcome, calls ++ finalCalls, reached)
  | .call name arguments =>
    if context.frameBuiltins.isSome && (generatorArgument space context (.call name arguments)) then
      match arguments with
      | [.readGlobal input] => observeGeneratorArgument space context name input
      | _ => observeNamedArgument space context allowEscaped name arguments
    else observeNamedArgument space context allowEscaped name arguments
  | .nullaryInteger plan => observeNullaryInteger space context plan
  -- This assertion operand has no checked Seeded returned-callee bridge.
  | .chainedNullary _ => (.error .unsupported, [], context.heap)
  | .callIndex name argument index =>
    let (result, calls, reached) := observeNamedArgument space context allowEscaped name [argument]
    let checked : Except ModuleFailure Value := do
      let value ← result
      let some receiver := ordinaryValue? value | throw .unsupported
      (readIndexIn (applyGlobalWrites space reached) reached receiver index).mapError .ofCall
    (checked, calls, reached)

def observeReturnedClassIs (space : Namespace) (heap : Heap) (receiver : Value) (name : String) :
    Except ModuleFailure Value := do
  let some value := ordinaryValue? receiver | throw .unsupported
  let reached := applyGlobalWrites space heap
  let checked := Core.Closure.Class.exactClassIs heap value fun _ => do
    let some target := reached.lookupGlobal name | throw (.defined (.nameError name))
    let some exact := ordinaryValue? target | throw .unsupportedStockClassReceiver
    return exact
  checked.map seededValue |>.mapError fun
    | .defined error => .ofCall (callbackError reached error)
    | _ => .directCallFault .unsupportedStockClassReceiver

/-- Only flat nullary calls followed by one stock numeric literal equality
may use the escaped operand route at a module assertion boundary. -/
def escapedNumericAssertion (plan : CallAssertionPlan) : Bool :=
  match plan.call, plan.test with
  | .call _ [], .equal (.literal expected) => expected.asInt?.isSome
  | _, _ => false

def settleCallAssertion (space : Namespace) (context : CallContext) (plan : CallAssertionPlan)
    (observed : Except ModuleFailure Value × List CallEvent × Heap) : Effect × Heap :=
  let (result, calls, heap) := observed
  let equal (compare : Core.Closure.Value → Core.Closure.Value → Except Core.Closure.Failure Core.Closure.Value)
      (left right : Value) : Except ModuleFailure Value := do
    let some first := ordinaryValue? left | throw .unsupported
    let some second := ordinaryValue? right | throw .unsupported
    (compare first second).map seededValue |>.mapError fun _ => .unsupported
  let observation : Except ModuleFailure Value × List CallEvent × Heap :=
    match result, plan.test with
      | .error failure, _ => (.error failure, calls, heap)
      | .ok lhs, .equal operand =>
        let right := ((lowerCallOperand operand).eval (applyGlobalWrites space heap) #v[]).mapError ModuleFailure.ofCall
        (right.bind (equal Core.Closure.Value.compareScalar lhs), calls, heap)
      | .ok lhs, .classIs name => (observeReturnedClassIs space heap lhs name, calls, heap)
      | .ok lhs, .dictionaryEqual operand =>
        let (right, events, reached) := observeArgumentIn (applyGlobalWrites space heap) { context with heap } operand
        let compared := right.bind (equal (Core.Closure.Executor.compareDictionaryValues reached) lhs)
        (compared, calls ++ events, reached)
      | .ok value, .andBoolean right => (.ok (if right then value else .bool false), calls, heap)
  let (test, receipts, reached) := observation
  let checked := test.bind fun value => (assertTruthAs true value reached).mapError ModuleFailure.ofCall
  (⟨checked.map (fun _ => none), receipts, none⟩, reached)

def observeCallAssertionIn (space : Namespace) (context : CallContext)
    (plan : CallAssertionPlan) (moduleBoundary : Bool := false) : Effect × Heap :=
  settleCallAssertion space context plan
    (observeArgumentIn space context plan.call (moduleBoundary && escapedNumericAssertion plan))

def observeArgumentsIn (space : Namespace) (context : CallContext) (arguments : List Argument)
    (allowEscaped : Bool := false) : Except ModuleFailure (List Value) × List CallEvent × Heap :=
  match arguments with
  | [] => (.ok [], [], context.heap)
  | argument :: rest =>
    let (result, calls, heap) := observeArgumentIn space context argument allowEscaped
    match result with
    | .error error => (.error error, calls, heap)
    | .ok value =>
      let (values, later, residual) := observeArgumentsIn (applyGlobalWrites space heap) { context with heap } rest allowEscaped
      (values.map (value :: ·), calls ++ later, residual)

def observeComputedDictionary (space : Namespace) (context : CallContext) (name : String)
    (items : List Argument) : Effect × Heap :=
  let (observed, calls, reached) := observeArgumentsIn space context items
  let entries : Except ModuleFailure (List Core.Module.Dictionary.Entry) := do
    let values ← observed
    let some native := values.mapM ordinaryValue? | throw .unsupported
    (Core.Closure.Executor.prepareDictionaryEntries reached native).mapError (.ofCall ∘
      fun error => match error with
      | .defined failure => callbackError (applyGlobalWrites space reached) failure
      | _ => .unsupported)
  let result := match entries with
    | .ok display =>
      let (object, heap) := reached.materializeDictionary display
      (⟨.ok (some (name, .dictionary object)), calls, none⟩, heap)
    | .error error => (⟨.error error, calls, none⟩, reached)
  finishGlobalWrites space result

def observeAugmentedAssignment (space : Namespace) (context : CallContext) (name : String)
    (op : Core.Closure.IntegerAugment) (right : Argument) (trackTuple : Bool) : Effect × Heap :=
  let invocation := prepareAugmentedAssignment (callbackSession space context.heap) name op right trackTuple
  let (observed, reached) := observeDirectCall space (invocation.runPrefix context.table context.fuel).2.state
  let binding := do
    let observation ← observed
    let value ← observation.result.mapError .ofCall
    return some (name, value)
  finishGlobalWrites space (⟨binding, [], none⟩, reached)

def settleUnpack (space : Namespace) (plan : SequenceUnpack Argument)
    (source : Except ModuleFailure Value × List CallEvent × Heap) : Effect × Heap :=
  let (observed, calls, reached) := source
  let values : Except ModuleFailure (List Core.Closure.Value) := do
    let source ← observed
    let some native := ordinaryValue? source | throw .unsupported
    (Core.Closure.Executor.prepareSequenceUnpack reached plan.names.length native).mapError (.ofCall ∘
      fun error => match error with
      | .defined failure => callbackError (applyGlobalWrites space reached) failure
      | _ => .unsupported)
  match values with
  | .error error => (⟨.error error, calls, none⟩, reached)
  | .ok members =>
    let heap := (plan.names.zip members).foldl (fun heap (name, member) => heap.writeGlobal name member) reached
    (⟨.ok none, calls, none⟩, heap)

def observeUnpack (space : Namespace) (context : CallContext) (plan : SequenceUnpack Argument) :
    Effect × Heap :=
  settleUnpack space plan (observeArgumentIn space context plan.source)

/-- A one-integer call directly on the right of a top-level unpack can
enter a live same-run publication certified to return a fresh closure pair.
Other argument sites and the protected-suite unpack route are unchanged. -/
def observeClosurePairArgument? (space : Namespace) (context : CallContext) (source : Argument) :
    Option (Except ModuleFailure Value × List CallEvent × Heap) := do
  let .call name [.literal (.int input)] := source | none
  let live := applyGlobalWrites space context.heap
  let .ok (.function closure) := readTupleCallName live context name | none
  unless closure ∈ context.published ∧ closure.closureTuple.isNone do none
  let .ok definition := Core.Closure.Dispatch.resolve context.table closure.code | none
  unless definition.parameters.slots.length == 1 do none
  let some _ := ClosurePair.check definition.body (fun _ => false) | none
  match context.frameBuiltins with
  | none =>
    let state := ordinaryCall space context closure [.literal (.int input)]
    return argumentObservation name (match state with
      | .finished _ (.ok (.functionTuple _ [_])) => observeDirectCall space state
      | .finished heap (.ok _) => (.ok ⟨.error .unsupported, none⟩, heap)
      | _ => observeDirectCall space state)
  | some owner =>
    unless ClosurePair.capturedBody definition.body do none
    let invocation := (moduleSession live context).prepareCall .discard (.literal (.function closure))
      [.literal (.int input)]
    let (events, reached) := invocation.runPrefix context.table context.fuel
    let observed := match reached.state with
      | .finished _ (.ok (.functionTuple _ [_])) =>
        observeDirectCallWith (capturedCallbackError live owner) reached.state
      | .finished heap (.ok _) => (.error .unsupported, heap)
      | _ => observeDirectCallWith (capturedCallbackError live owner) reached.state
    let (result, calls, heap) := argumentObservation name observed
    return (result, if events.any (fun | .enter _ => true | _ => false) then calls else [], heap)

def observeTopLevelUnpack (space : Namespace) (context : CallContext) (plan : SequenceUnpack Argument) :
    Effect × Heap :=
  match observeClosurePairArgument? space context plan.source with
  | some observed => settleUnpack space plan observed
  | none => observeUnpack space context plan

def decorationError (space : Namespace) (context : CallContext) (heap : Heap)
    (error : Core.Closure.RuntimeError) : Failure :=
  match context.frameBuiltins with
  | some object => capturedCallbackError space object heap error
  | none => callbackError (applyGlobalWrites space heap) error

def decorationReadback (space : Namespace) (context : CallContext) :
    EStateM.Result DecoratedDefinition.Stop DecoratedDefinition.Reached Core.Closure.Value →
    Except ModuleFailure Value × List CallEvent × Heap := fun outcome =>
  let failed heap : DecoratedDefinition.Stop → ModuleFailure
    | .preparation (.defined error) | .raised error => .ofCall (decorationError space context heap error)
    | .preparation _ => .unsupported
    | .construction fault => .publicationFault fault
    | .fault fault => .directCallFault fault
    | .fuel => .directCallFuelExhausted
  let readback : Except ModuleFailure Value × DecoratedDefinition.Reached := match outcome with
    | .ok value reached => (.ok (seededValue value), reached)
    | .error error reached => (.error (failed reached.heap error), reached)
  let (result, reached) := readback
  let calls : List CallEvent := reached.calls.map fun (name, result) =>
    ⟨name, ⟨(result.map seededValue).mapError (decorationError space context reached.heap), none⟩⟩
  (result, calls, reached.heap)

/-- Only the new computed store consumes arbitrary *live* flat values on a
same-run linked call. No ambient stock fallback, re-read of the selected
callee, or receipt before actual linked entry. -/
def observeReturnedStoreArgument (space : Namespace) (context : CallContext) (argument : Argument) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  let live := applyGlobalWrites space context.heap
  let read := readIndexedReceiver live context
  let operand : Core.Module.Functions.Operand → Except ModuleFailure Value
    | .readGlobal name => read name
    | .literal value => .ok (seededValue value)
    | _ => .error .unsupported
  match argument with
  | .scalar value => (operand value, [], context.heap)
  | .call name inputs =>
    let prepared : Except ModuleFailure (Core.Closure.Value × List Core.Closure.Value) := do
      let callee ← read name
      let values ← inputs.mapM operand
      let some selected := ordinaryValue? callee | throw .unsupported
      let some actuals := values.mapM ordinaryValue? | throw .unsupported
      match selected with
      | .function closure =>
        unless closure ∈ context.published do throw .unsupported
        return (selected, actuals)
      | .int _ | .bool _ | .text _ => throw (.raised (.runtime .notCallable))
      | _ => throw .unsupported
    match prepared with
    | .error error => (.error error, [], context.heap)
    | .ok (callee, actuals) =>
      let session := { callbackSession live context.heap with globals := generatorGlobals live context }
      let outcome := DecoratedDefinition.invokeLinked (DecoratedDefinition.ordinaryRunner context.table)
        session context.fuel name callee actuals ⟨context.heap, [], []⟩
      decorationReadback live context outcome
  | _ => (.error .unsupported, [], context.heap)

/-- Use the existing reached argument observations and retain their receipts
before applying the same native mutation as ordinary execution. -/
def observeItemMutation (space : Namespace) (context : CallContext) (operation : ItemMutation Argument) :
    Effect × Heap :=
  let prepare (argument : Argument) : EStateM ModuleFailure (Heap × List CallEvent) Value :=
    fun (heap, calls) =>
      let (result, events, reached) := match operation with
        | .storeAttribute .. => observeReturnedStoreArgument space { context with heap } argument
        | _ => observeArgumentIn (applyGlobalWrites space heap) { context with heap } argument
      match result with
      | .ok value => .ok value (reached, calls ++ events)
      | .error error => .error error (reached, calls ++ events)
  let values : EStateM.Result ModuleFailure (Heap × List CallEvent) (ItemMutation Value) := match operation with
    | .augmentListInt _ (.scalar (.readGlobal name)) index delta =>
      let heap := context.heap
      match readIndexedReceiver (applyGlobalWrites space heap) context name with
      | .ok value => .ok (.augmentListInt name value index delta) (heap, [])
      | .error error => .error error (heap, [])
    | .augmentListInt .. => .error .unsupported (context.heap, [])
    | _ => operation.mapM prepare (context.heap, [])
  match values with
  | .error error (heap, calls) => (⟨.error error, calls, none⟩, heap)
  | .ok values (heap, calls) =>
    let layout : Core.Closure.Layout := ⟨0, 0, 0⟩
    let frame : Core.Closure.Frame layout := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let operand (value : Value) : Option (Core.Closure.Executor.Operand layout) :=
      (ordinaryValue? value).map .literal
    match values.mapM operand with
    | none => (⟨.error .unsupported, calls, none⟩, heap)
    | some prepared =>
      match Core.Closure.Executor.evalMutationWith .ordinary (fun _ => none) frame prepared.native heap with
      | .ok () reached => (⟨.ok none, calls, none⟩, reached)
      | .error (.defined error) reached => (⟨.error (.ofCall (callbackError space error)), calls, none⟩, reached)
      | .error _ reached => (⟨.error .unsupported, calls, none⟩, reached)

def allowsEscapedArgument : Core.Module.Functions.Destination → Value → Bool
  | .discard, .helper .assertEqual => true
  | _, _ => false

/-- Dispatch a saved outer target after preparing its nested arguments. -/
def invokeNestedTarget (space : Namespace) (context : CallContext)
    (callee : Value) (values : List Value) : Except ModuleFailure CallObservation × Heap :=
  match callee, values with
  | .function closure, [.float64 value] => invokePublishedFloat space context closure [.float64 value]
  | .linkedClass definition, _ => invokeOrdinaryValue space context (.linkedClass definition) values
  | .linkedInstance instanceValue, _ => invokeLinkedInstance space context instanceValue values
  | .boundMethod method, _ => invokeOrdinaryValue space context (.boundMethod method) values
  | _, _ => let (result, heap) := invokeDescriptor context.heap callee values context.frameBuiltins
              (generatorGlobals space context) context.table
            (.ok result, heap)

/-- The callee and any earlier argument values have already been resolved.
Later arguments retain the closure heap reached by the existing executor. -/
def observeRemainingCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (callee : Value)
    (initial : List Value) (arguments : List Argument) : Effect × Heap :=
  let (values, calls, heap) := observeArgumentsIn space context arguments (allowsEscapedArgument destination callee)
  match values with
  | .error error => (⟨.error error, calls, none⟩, heap)
  | .ok values =>
    let next := { context with heap }
    let current := applyGlobalWrites space heap
    let fallback := fun _ : Unit => invokeNestedTarget current next callee (initial ++ values)
    let invocation := if arguments.any Argument.isIteratorArgument then
      match callee, initial ++ values with
      | .function closure, [iterator, list@(.flatList _)] =>
        if next.frameBuiltins.isNone && next.acceptsPublishedCall closure 2 &&
            (match iterator with
              | .rangeRef .iterator _ | .listIterator _ | .tupleIterator _ | .liveIterator _ => true
              | .dictionary _ => arguments.any (fun | .dictionaryKeysList _ => true | _ => false)
              | _ => false) then
          match ordinaryValue? iterator, ordinaryValue? list with
          | some first, some second => observeDirectCall current
              (ordinaryCall current next closure [.literal first, .literal second])
          | _, _ => (.error .unsupported, heap)
        else (.error .unsupported, heap)
      | _, _ => fallback ()
    else fallback ()
    match invocation with
    | (.ok result, residual) =>
      let observed := acceptObservation destination name result residual
      ({ observed with calls := calls ++ observed.calls }, residual)
    | (.error error, residual) => (⟨.error error, calls, none⟩, residual)

/-- Read the outer callee before the arguments and retain the heap reached
even when an ordinary argument faults or has yet to settle. -/
def observeNestedCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String)
    (arguments : List Argument) : Effect × Heap :=
  match space.lookupGlobal name with
  | none => (⟨.error (.raised (.runtime (.nameError name))), [], none⟩, context.heap)
  | some callee => observeRemainingCallIn space context destination name callee [] arguments

/-- Only the reached nullary/default and single exact-integer override
shapes of the first actual are part of this module helper adapter. -/
def savedHelperInputs : List Core.Module.Functions.Operand → Bool
  | [] | [.literal (.int _)] => true
  | _ => false

def observeSavedHelperArgument (space : Namespace) (context : CallContext) (name : String)
    (arguments : List Core.Module.Functions.Operand) : Except ModuleFailure Value × List CallEvent × Heap :=
  argumentObservation name <|
    match Core.Module.SeededCall.resolveCall space #v[] (.global name) (arguments.map lowerCallOperand) with
    | .error error => (.ok ⟨.error error, none⟩, context.heap)
    | .ok (callee, values) =>
      match callee with
      | .function closure =>
        match prepareSavedPositionals? context closure values with
        | some actuals => observeDirectCall space (ordinaryCall space context closure actuals)
        | none => invokeArgumentIn space context true callee values
      | _ => invokeArgumentIn space context true callee values

/-- Keep the already selected descriptor across the inner execution. Use
its actual result as the first actual, preserving effects and prior receipts
on failure without evaluating or dispatching the outer tail. -/
def settleSavedHelperArgument (space : Namespace) (context : CallContext) (name : String) (callee : Value)
    (expected : Core.Module.Functions.Operand) : Except ModuleFailure Value × List CallEvent × Heap → Effect × Heap
  | (.error error, calls, heap) => (⟨.error error, calls, none⟩, heap)
  | (.ok value, calls, heap) =>
    let (effect, reached) := observeRemainingCallIn (applyGlobalWrites space heap) { context with heap }
      .discard name callee [value] [.scalar expected]
    ({ effect with calls := calls ++ effect.calls }, reached)

inductive CapturedNativeOperand where
  | literal (value : Core.Closure.Value)
  | readGlobal (name : String)

def CapturedNativeOperand.fromReciprocalArgument? : Argument → Option CapturedNativeOperand
  | .reciprocalDyadic value => some (.literal (.float64 value))
  | .scalar (.literal value) => some (.literal value)
  | .scalar (.readGlobal name) => some (.readGlobal name)
  | _ => none

/-- A flat legacy equality site may transport an integer literal and either
another integer literal or one live name read. The source name is a site
selector, not proof that the reached binding is a helper. -/
def capturedIntegerEquality? : List Core.Module.Functions.Operand → Option (List CapturedNativeOperand)
  | [.literal (.int left), .literal (.int right)] => some [.literal (.int left), .literal (.int right)]
  | [.literal (.int left), .readGlobal right] => some [.literal (.int left), .readGlobal right]
  | [.readGlobal left, .literal (.int right)] => some [.readGlobal left, .literal (.int right)]
  | _ => none

def observeCapturedNativeCall (space : Namespace) (context : CallContext)
    (object : Core.Module.Dictionary.Object) (destination : Core.Module.Functions.Destination)
    (name : String) (arguments : List CapturedNativeOperand) : Effect × Heap :=
  let read := capturedNativeRead (applyGlobalWrites space context.heap) context.heap object
  let prepared : Except ModuleFailure (Value × List Value) := do
    let callee ← read name
    let values ← arguments.mapM fun
      | .literal value => pure (seededValue value)
      | .readGlobal name => read name
    return (callee, values)
  match prepared with
  | .error error => (⟨.error error, [], none⟩, context.heap)
  | .ok (callee, values) =>
    -- The native descriptor path does not enter an ordinary frame using
    -- the ambient resolver. Linked targets remain outside this adapter.
    let result := Core.Module.SeededCall.invokeObserved callee values
    (acceptObservation destination name result context.heap, context.heap)

def boundedLinkedTextActuals? : List Core.Module.Functions.Operand → Bool
  | [.literal (.text first), .literal (.text second)] =>
    decide (first.points.length ≤ 128 ∧ second.points.length ≤ 128)
  | _ => false

def linkedTextEquality? : String → List Argument → Bool
  | "___assertEqual", [.call _ inputs, .scalar (.literal (.int _))]
  | "___assertEqual", [.call _ inputs, .scalar (.literal .none)] => boundedLinkedTextActuals? inputs
  | _, _ => false

/-- Select discarded equality with a nullary named or checked list item
actual and an integer literal, or a `keys()` actual and a bounded text set. -/
def capturedNestedEquality? : Core.Module.Functions.Destination → String → List Argument → Bool
  | .discard, "___assertEqual", [.call _ [], .scalar (.literal (.int _))] => true
  | .discard, "___assertEqual", [.listIntIndex .., .scalar (.literal (.int _))] => true
  | .discard, "___assertEqual", [.attributeCall ⟨.global _, "keys"⟩ [], .setDisplay items] =>
    decide (items.length ≤ 8) && items.all fun
      | .element (.literal (.text value)) => decide (value.points.length ≤ 128)
      | _ => false
  | _, _, _ => false

/-- A single integer override is admitted only for the live same-run saved
binding. This classification reads the write overlay and publication ledger,
without evaluating an operand, delivering a lookup miss, or entering a call. -/
def capturedSavedOverride? (space : Namespace) (context : CallContext) :
    Core.Module.Functions.Destination → String → List Argument → Bool
  | .discard, "___assertEqual", [.call inner [.literal (.int input)], .scalar (.literal (.int _))] =>
    match Core.Module.SeededCall.lookupBinding (applyGlobalWrites space context.heap).moduleGlobals inner with
    | some (.function closure) => (prepareSavedPositionals? context closure [.int input]).isSome
    | _ => false
  | _, _, _ => false

/-- A comparison after a checked write can observe a stock module list at
its original address. A saved constructor result or an ambient binding
is not evidence for this path; this check evaluates neither operand. -/
def capturedMutatedListEquality? (space : Namespace) (context : CallContext) :
    Core.Module.Functions.Destination → String → List Argument → Bool
  | .discard, "___assertEqual", [.scalar (.readGlobal receiver), .flatListDisplay items] => Id.run do
    let some (.flatList object) := Core.Module.SeededCall.lookupBinding
      (applyGlobalWrites space context.heap).moduleGlobals receiver | return false
    let some (.flatListData _ _) := context.heap.contents object.address | return false
    return decide (items.length ≤ 8) && items.all fun
      | .literal (.scalar (.int _)) => true
      | _ => false
  | _, _, _ => false

def capturedFunctionAttributeActual? (space : Namespace) (context : CallContext) :
    Core.Module.Functions.Destination → String → List Argument → Bool
  | .discard, "___assertEqual", [.call inner [], .scalar (.literal (.int _))] => Id.run do
    let some (.function closure) := Core.Module.SeededCall.lookupBinding
      (applyGlobalWrites space context.heap).moduleGlobals inner | return false
    unless closure.attributeSlot.isSome && context.acceptsPublishedCall closure do return false
    match Core.Closure.Dispatch.resolve context.table closure.code with
    | .ok definition =>
      match definition.body with
      | .ret (.readAttribute (.global _) field) => return Core.Closure.FunctionAttributes.plain field
      | _ => return false
    | .error _ => return false
  | _, _, _ => false

def capturedNestedRoute? (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (arguments : List Argument) : Bool :=
  capturedNestedEquality? destination name arguments || capturedSavedOverride? space context destination name arguments ||
    capturedMutatedListEquality? space context destination name arguments ||
    capturedFunctionAttributeActual? space context destination name arguments ||
    (destination matches .discard) && linkedTextEquality? name arguments

/-- This callback bridge permits only direct linked calls, simple operand
reads, closure construction and ordered stores. No admitted step changes
namespace dictionary contents. The existing executor still owns frames,
returns, faults and fuel. -/
def capturedCallbackOperand {layout : Core.Closure.Layout} : Core.Closure.Executor.Operand layout → Bool
  | .literal _ | .read _ | .readGlobal _ | .closure .. | .augment .. | .augmentName .. => true
  | .binaryInt _ left right => capturedCallbackOperand left && capturedCallbackOperand right
  | _ => false

def linkedCursorOperand {layout : Core.Closure.Layout} : Core.Closure.Executor.Operand layout → Bool
  | .literal _ | .read _ | .readGlobal _ | .augmentName .. => true
  | .stockEquality _ (.read _) (.read _) => true
  | _ => false

mutual
  def linkedCursorSteps {layout : Core.Closure.Layout} :
      List (Core.Closure.Try.Finally.Step layout (Core.Closure.Executor.Operand layout)) → Bool
    | [] => true
    | step :: rest => linkedCursorAtom step && linkedCursorSteps rest
  termination_by source => sizeOf source

  def linkedCursorAtom {layout : Core.Closure.Layout} :
      Core.Closure.Try.Finally.Step layout (Core.Closure.Executor.Operand layout) → Bool
    | .action (.store _ value) | .ret value => linkedCursorOperand value
    | .branch value yes no => linkedCursorOperand value && linkedCursorSteps yes && linkedCursorSteps no
    | .each _ value false body otherwise => linkedCursorOperand value && linkedCursorSteps body && linkedCursorSteps otherwise
    | .protect body cleanup => linkedCursorSteps body && linkedCursorSteps cleanup
    | .break_ | .continue_ => true
    | _ => false
  termination_by source => sizeOf source
end

def linkedTextCursor {layout : Core.Closure.Layout} :
    Core.Closure.Try.Finally.Cursor layout (Core.Closure.Executor.Operand layout) → Bool
  | .inBody body cleanup => linkedCursorSteps body && linkedCursorSteps cleanup
  | .inCleanup _ body => linkedCursorSteps body
  | .forBody _ _ body otherwise actions outer =>
    linkedCursorSteps body && linkedCursorSteps otherwise && linkedCursorSteps actions && linkedTextCursor outer
  | .forNext _ _ body otherwise outer => linkedCursorSteps body && linkedCursorSteps otherwise && linkedTextCursor outer
  | .protectedBody body cleanup outer => linkedCursorSteps body && linkedCursorSteps cleanup && linkedTextCursor outer
  | .protectedCleanup _ body outer => linkedCursorSteps body && linkedTextCursor outer
  | .unwind _ outer => linkedTextCursor outer
  | _ => false

def linkedTextCode {layout : Core.Closure.Layout} : Core.Closure.Executor.Body layout → Bool
  | .store _ value rest => linkedCursorOperand value && linkedTextCode rest
  | .tryFinally cursor (.ret result) =>
    linkedCursorOperand result && linkedTextCursor cursor &&
      (cursor.actions.any fun | .each .. => true | _ => false)
  | _ => false

def CallContext.acceptsLinkedText (context : CallContext) (closure : Function)
    (inputs : List Core.Module.Functions.Operand) : Bool :=
  boundedLinkedTextActuals? inputs && context.acceptsPublishedCall closure 2 &&
    (match Core.Closure.Dispatch.resolve context.table closure.code with
    | .ok definition => linkedTextCode definition.body
    | .error _ => false)

def capturedCallbackStep (globals : Core.Closure.Executor.GlobalLookup) (linkedText : Bool)
    (ownAttributes : Bool) :
    Core.Closure.Executor.State → Bool
  | .running heap frame body _ =>
    match body with
    | .ret (.readAttribute (.global _) field) => ownAttributes && Core.Closure.FunctionAttributes.plain field
    | .ret operand | .store _ operand _ | .storeGlobal _ operand _ => capturedCallbackOperand operand
    | .tryFinally cursor (.ret value) => linkedText && linkedCursorOperand value && linkedTextCursor cursor
    | .invoke callee arguments continuation =>
      let linked := match callee with
        | .literal (.function _) => true
        | .read slot => match frame.read heap slot with | .ok (.function _) => true | _ => false
        | .readGlobal name => match heap.lookupGlobal globals name with | some (.function _) => true | _ => false
        | _ => false
      linked && arguments.all capturedCallbackOperand && (match continuation with
        | none | some (.store _, _) | some (.discard, _) => true
        | _ => false)
    | _ => false
  | _ => true

/-- The live heap at each step supplies the captured reads. An unsupported
step is stopped before execution, keeping the reached heap and withholding a
settled receipt. The overlay is applied by the ordinary global reader. -/
def runCapturedCallback (space : Namespace) (object : Core.Module.Dictionary.Object)
    (table : Core.Closure.Executor.CodeTable) (linkedText : Bool) (ownAttributes : Bool) :
    Nat → Core.Closure.Executor.State → Except ModuleFailure CallObservation × Heap
  | 0, state => observeDirectCallWith (capturedCallbackError space object) state
  | fuel + 1, state =>
    let heap := match state with
      | .running heap .. | .delivering heap .. | .receiving heap .. | .finished heap .. | .faulted heap .. => heap
    let read := capturedNativeRead space heap object
    let globals name := (read name).toOption.bind ordinaryValue?
    if !capturedCallbackStep globals linkedText ownAttributes state then (.error .unsupported, heap)
    else match Core.Closure.Executor.advanceIn table globals state with
      | some (_, next) => runCapturedCallback space object table linkedText ownAttributes fuel next
      | none => observeDirectCallWith (capturedCallbackError space object) state

def observeCapturedNamedActual (space : Namespace) (context : CallContext)
    (object : Core.Module.Dictionary.Object) (name : String) (inputs : List Core.Module.Functions.Operand)
    (allowEscaped : Bool) (ownAttributes : Bool) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  match capturedNativeRead (applyGlobalWrites space context.heap) context.heap object name with
  | .error error => (.error error, [], context.heap)
  | .ok callee =>
    let values := inputs.mapM fun
      | .literal (.int value) => some (.int value : Value)
      | .literal (.text value) => if boundedLinkedTextActuals? inputs then some (.text value) else none
      | _ => none
    match values with
    | none => (.error .unsupported, [], context.heap)
    | some values => argumentObservation name <| match callee with
      | .function closure =>
        let ordinary :=
          (inputs.isEmpty && context.acceptsPublishedCall closure) ||
            (allowEscaped && context.acceptsLinkedText closure inputs) ||
            (allowEscaped && !boundedLinkedTextActuals? inputs && context.acceptsEscapedArgument closure inputs.length)
        let operands := if ordinary then some inputs else prepareSavedPositionals? context closure values
        match operands with
        | none => (.error .unsupported, context.heap)
        | some operands =>
          let invocation := (callbackSession space context.heap).prepareCall .discard (.literal (.function closure)) operands
          runCapturedCallback space object context.table (boundedLinkedTextActuals? inputs) ownAttributes context.fuel invocation.state
      | .int _ | .bool _ | .text _ | .none =>
        (.ok (Core.Module.SeededCall.invokeObserved callee values), context.heap)
      | _ => (.error .unsupported, context.heap)

/-- Use the value selected before either operand. A first-operand error
keeps its effects but never prepares the second operand or calls the outer target. -/
def settleCapturedNested (context : CallContext) (name : String) (callee : Value) (second : Argument)
    (first : Except ModuleFailure Value × List CallEvent × Heap) : Effect × Heap :=
  match first with
  | (.error error, calls, heap) => (⟨.error error, calls, none⟩, heap)
  | (.ok value, calls, heap) =>
    let (right, later, reached) := observeArgumentIn .empty { context with heap } second
    match right with
    | .error error => (⟨.error error, calls ++ later, none⟩, reached)
    | .ok other =>
      let (result, residual) := invokeDescriptor reached callee [value, other] context.frameBuiltins
      let effect := acceptObservation .discard name result residual
      ({ effect with calls := calls ++ later ++ effect.calls }, residual)

/-- Resolve the helper through the active provider before allocating the
inline argument. Read back from the actual linked return and reached heap. -/
def observeInlineFunctionActual (space : Namespace) (context : CallContext)
    (site : InlineFunctionActual.Site) (fn : Core.Module.Functions.TopFunction) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  let session := moduleSession live context
  match readTupleCallName live context site.outer with
  | .error error => (⟨.error error, [], none⟩, context.heap)
  | .ok outer =>
    match InlineFunctionActual.prepare context.heap session.readLiveName site fn.closure with
    | .error failure => (⟨.error (membershipFailure failure), [], none⟩, context.heap)
    | .ok (inner, actual, prepared) =>
      let outcome := DecoratedDefinition.invokeLinked (DecoratedDefinition.ordinaryRunner context.table)
        session context.fuel site.inner inner [.function actual] ⟨prepared, [], []⟩
      let (returned, calls, reached) := decorationReadback live context outcome
      let selectedAttribute : Except ModuleFailure Value := do
        let returned ← returned
        let some receiver := ordinaryValue? returned | throw .unsupported
        let selected ← (Core.Closure.Class.readAttribute reached receiver site.field).mapError membershipFailure
        return seededValue selected
      settleCapturedNested context site.outer outer (.scalar (.literal (.int site.expected)))
        (selectedAttribute, calls, reached)

/-- Exhaustion can produce the exact `None` singleton. Only this selected
linked-call bridge compares that returned singleton with a literal `None`;
other value pairs and live non-helper descriptors retain normal dispatch. -/
def settleLinkedText (context : CallContext) (name : String) (callee : Value) (second : Argument)
    (first : Except ModuleFailure Value × List CallEvent × Heap) : Effect × Heap :=
  match callee, second, first with
  | .helper .assertEqual, .scalar (.literal .none), (.ok .none, calls, heap) =>
    let effect := acceptObservation .discard name ⟨.ok .none, none⟩ heap
    ({ effect with calls := calls ++ effect.calls }, heap)
  | _, _, _ => settleCapturedNested context name callee second first

/-- The outer lookup precedes even preparation of the nested arguments. -/
def observeCapturedNestedEquality (space : Namespace) (context : CallContext)
    (object : Core.Module.Dictionary.Object) (name : String) (arguments : List Argument) : Effect × Heap :=
  let read := capturedNativeRead (applyGlobalWrites space context.heap) context.heap object
  match read name with
  | .error error => (⟨.error error, [], none⟩, context.heap)
  | .ok callee =>
    if !capturedNestedRoute? space context .discard name arguments then (⟨.error .unsupported, [], none⟩, context.heap)
    else match arguments with
    | [.call inner inputs, second] =>
      let ownAttributes := capturedFunctionAttributeActual? space context .discard name arguments
      let first := observeCapturedNamedActual space context object inner inputs (allowsEscapedArgument .discard callee) ownAttributes
      if boundedLinkedTextActuals? inputs then settleLinkedText context name callee second first
      else settleCapturedNested context name callee second first
    | [.listIntIndex receiver index, second] =>
      let checked := observeListIntIndex (applyGlobalWrites space context.heap) context receiver index
      settleCapturedNested context name callee second (checked, [], context.heap)
    | [.scalar (.readGlobal receiver), second@(.flatListDisplay _)] =>
      let first : Except ModuleFailure Value := do
        let .flatList list ← read receiver | throw .unsupported
        let some _ := context.heap.flatListContents? list | throw .unsupported
        return .flatList list
      settleCapturedNested context name callee second (first, [], context.heap)
    | [.attributeCall (read := attr@⟨.global receiver, _⟩) [], second] =>
      match read receiver with
      | .error error => (⟨.error error, [], none⟩, context.heap)
      | .ok value => settleCapturedNested context name callee second
        (observeAttributeArgument ⟨[(receiver, value)], []⟩ context false attr [])
    | _ => (⟨.error .unsupported, [], none⟩, context.heap)

def observeLinkedTextActual (space : Namespace) (context : CallContext) (name : String)
    (inputs : List Core.Module.Functions.Operand) : Except ModuleFailure Value × List CallEvent × Heap :=
  match (applyGlobalWrites space context.heap).lookupGlobal name with
  | none => (.error (.raised (.runtime (.nameError name))), [], context.heap)
  | some (.function closure) =>
    if context.acceptsLinkedText closure inputs then
      argumentObservation name (observeDirectCall space (ordinaryCall space context closure inputs))
    else (.error .unsupported, [], context.heap)
  | _ => (.error .unsupported, [], context.heap)

def tupleBindingOf : Value → Core.Module.TupleDispatch.TypeBinding
  | .builtin .tuple => .stockTuple
  | .none => .noneValue
  | .localModule _ | .int _ | .bool _ | .float64 _ | .text _ | .bytes _ | .returnedTuple _ | .functionTuple .. | .listObject _ | .flatList _ | .nestedListData ..
  | .closureTuple _ | .closureCell _ | .closureTupleData _ | .classMethod _
  | .tupleObject _ | .collectedTuple _ | .listPairTuple _ | .assertionTuple _ | .exceptionInstance _ | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObject _ | .linkedInstance _
  | .tupleIterator _ | .listIterator _ | .tupleIteratorData _ | .listIteratorData _ | .exceptionTypeTuple _ | .updateSequence _ | .dictionaryView _ | .dictionaryViewData .. | .stockSet _ | .stockSetData _
  | .rangeRef .. | .rangeState .. | .liveIterator _ | .liveIteratorData _ => .nonCallable
  | .generatorFunction _ | .classMethodAccess _
  | .exceptionClass _ | .helper _ | .builtin _ | .function _ | .boundMethod _ | .boundIteratorNext _ | .boundDictionary .. | .stockObjectClass | .stockTypeClass | .linkedClass _ => .outsideProfile

def readCapturedTupleOperand (space : Namespace) (context : CallContext) :
    Core.Module.Functions.Operand → Except ModuleFailure Value
  | .literal value => .ok (seededValue value)
  | .readGlobal name => readTupleCallName space context name
  | _ => .error .unsupported

def readCapturedTupleItem (space : Namespace) (context : CallContext) :
    Core.Closure.GlobalTupleItem → Except ModuleFailure Value
  | .literal value => .ok (Value.ofTupleElement value)
  | .global name => readTupleCallName space context name
  | .read (.local slot) | .read (.owned slot) | .read (.capture slot) => Fin.elim0 slot

def readCapturedTupleTail (space : Namespace) (context : CallContext) : Argument → Except ModuleFailure Value
  | .scalar operand => readCapturedTupleOperand space context operand
  | .argumentTuple items => do
    let values ← items.mapM (readCapturedTupleItem space context)
    let some ordinary := values.mapM ordinaryValue? | throw .unsupported
    (observeNativeValue (Core.Closure.Value.preparedTuple ordinary)).mapError .ofCall
  | _ => .error .unsupported

/-- Read the named tuple constructor before reading its actuals. Only the
stock implementation is invoked; a reached override never becomes an
ambient stock call or an unchecked callback. -/
def observeCapturedTupleConstructor (space : Namespace) (context : CallContext)
    (inputs : List Core.Module.Functions.Operand) : Except ModuleFailure CallObservation × Heap :=
  let prepared := do
    let callee ← readTupleCallName space context "tuple"
    let values ← inputs.mapM (readCapturedTupleOperand space context)
    pure (callee, values)
  match prepared with
  | .error error => (.error error, context.heap)
  | .ok (callee, values) =>
    match tupleBindingOf callee with
    | .stockTuple =>
      let (result, heap) := invokeDescriptor context.heap callee values
      (.ok result, heap)
    | .noneValue | .nonCallable => (.ok ⟨.error (.raised (.runtime .notCallable)), none⟩, context.heap)
    | .outsideProfile => (.ok ⟨.error .unsupported, none⟩, context.heap)

def finishCapturedTupleOuter (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (callee : Value)
    (converted : CallObservation) (remaining : List Argument) : Effect × Heap :=
  let receipt : CallEvent := ⟨"tuple", converted⟩
  let prepared : Except ModuleFailure (List Value) := do
    let value ← converted.result.mapError ModuleFailure.ofCall
    let later ← remaining.mapM (readCapturedTupleTail space context)
    pure (value :: later)
  match prepared with
  | .error error => (⟨.error error, [receipt], none⟩, context.heap)
  | .ok values =>
    let (result, heap) := invokeDescriptor context.heap callee values context.frameBuiltins
      (generatorGlobals (applyGlobalWrites space context.heap) context) context.table
    let observed := acceptObservation destination name result heap
    ({ observed with calls := receipt :: observed.calls }, heap)

def observeCapturedTupleNested (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String)
    (inputs : List Core.Module.Functions.Operand) (remaining : List Argument) : Effect × Heap :=
  match readTupleCallName space context name with
  | .error error => (⟨.error error, [], none⟩, context.heap)
  | .ok callee =>
    match observeCapturedTupleConstructor space context inputs with
    | (.error error, heap) => (⟨.error error, [], none⟩, heap)
    | (.ok converted, heap) =>
      finishCapturedTupleOuter space { context with heap } destination name callee converted remaining

def capturedTupleInputs? : List Argument → Option (List Core.Module.Functions.Operand × List Argument)
  | .call "tuple" inputs :: remaining => some (inputs, remaining)
  | _ => none

/-- A value-required call can enter a same-run, capture-free single
collector whose checked linked body returns an exact integer literal. -/
def integerCollector (context : CallContext) (closure : Function) : Bool :=
  decide (closure ∈ context.published) && closure.closureTuple.isNone &&
    closure.code.layout.owned == 0 && closure.code.layout.captures == 0 &&
    match Core.Closure.Dispatch.resolve context.table closure.code with
    | .ok definition =>
      definition.collectPositionals && definition.savedPositionals.isNone &&
        (match definition.parameters.slots with | [.local _] => true | _ => false) &&
        (match definition.body with | .ret (.literal (.int _)) => true | _ => false)
    | .error _ => false

/-- The guard is a side-effect-free classification of a live module
publication, not an operand evaluation. In the selected route the actual
outer and inner lookups are ordered and owned by the captured frame. -/
def observeIntegerCollectorEquality? (space : Namespace) (context : CallContext) :
    Core.Module.Functions.Destination → String → List Argument → Option (Effect × Heap)
  | .discard, "___assertEqual", [.call inner inputs, second@(.scalar (.literal (.int _)))] => do
    let live := applyGlobalWrites space context.heap
    let some (.function selected) := Core.Module.SeededCall.lookupBinding live.moduleGlobals inner | none
    unless integerCollector context selected && decide (inputs.length ≤ 3) &&
        inputs.all (fun | .literal (.int _) => true | _ => false) do none
    let name := "___assertEqual"
    let read := readIndexedReceiver live context
    let target := read name
    let .ok callee := target | return (⟨target.map (fun _ => none), [], none⟩, context.heap)
    let prepared := match read inner with
      | .error error => (.error error, [], context.heap)
      | .ok (.function closure) =>
        let session := { callbackSession live context.heap with globals := generatorGlobals live context }
        let invocation := session.prepareCall .discard (.literal (.function closure)) inputs
        let state := (invocation.runPrefix context.table context.fuel).2.state
        argumentObservation inner (match context.frameBuiltins with
          | none => observeDirectCall live state
          | some object => observeDirectCallWith (capturedCallbackError live object) state)
      | .ok _ => (.error .unsupported, [], context.heap)
    return settleCapturedNested context name callee second prepared
  | _, _, _ => none

/-- A live field readback for the integer equality helper. Both name reads
use the captured frame, and the helper is selected before reading the field. -/
def observeCapturedFieldEquality? (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (arguments : List Argument) :
    Option (Effect × Heap) := do
  let .discard := destination | none
  let [.attribute readback@⟨.global receiver, field⟩, .scalar (.literal (.int expected))] := arguments | none
  if name != "___assertEqual" || Core.Closure.Class.reserved field then none else
  let object ← context.frameBuiltins
  let live := applyGlobalWrites space context.heap
  let read := capturedNativeRead live context.heap object
  let prepared : Except ModuleFailure (Value × Core.Closure.Value) := do
    let callee ← read name
    let owner ← read receiver
    let some value := ordinaryValue? owner | throw .unsupported
    return (callee, value)
  return match prepared with
  | .error failure => (⟨.error failure, [], none⟩, context.heap)
  | .ok (callee, owner) =>
    match readback.prepareIn context.heap (fun key => if key == receiver then some owner else none) with
    | .ok value reached =>
      observeRemainingCallIn live { context with heap := reached } .discard name callee
        [seededValue value, .int expected] []
    | .error (.defined error) reached => (⟨.error (.ofCall (decorationError live context reached error)), [], none⟩, reached)
    | .error _ reached => (⟨.error .unsupported, [], none⟩, reached)

/-- The captured adapters run only at checked sites. The noncaptured saved
helper bridge and other nested shapes retain their original routes. -/
def observeModuleNestedCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (arguments : List Argument) : Effect × Heap :=
  if let some observed := observeIntegerCollectorEquality? space context destination name arguments then observed
  else if arguments.any Argument.isNullaryInteger then
    let live := applyGlobalWrites space context.heap
    match readIndexedReceiver live context name with
    | .error failure => (⟨.error failure, [], none⟩, context.heap)
    | .ok callee => observeRemainingCallIn live context destination name callee [] arguments
  else if let some (inputs, remaining) := context.frameBuiltins.bind (fun _ => capturedTupleInputs? arguments) then
    observeCapturedTupleNested space context destination name inputs remaining
  else if let some object := context.frameBuiltins.filter (fun _ => arguments.any (generatorArgument space context)) then
    match capturedNativeRead (applyGlobalWrites space context.heap) context.heap object name with
    | .error failure => (⟨.error failure, [], none⟩, context.heap)
    | .ok callee => observeRemainingCallIn space context destination name callee [] arguments
  else if let some object := context.frameBuiltins.filter (fun _ => arguments.any Argument.isRangeArgument) then
    match capturedNativeRead (applyGlobalWrites space context.heap) context.heap object name with
    | .error failure => (⟨.error failure, [], none⟩, context.heap)
    | .ok callee =>
      match arguments with
      | [.scalar (.readGlobal receiver), keys@(.dictionaryKeysList _)] =>
        match capturedNativeRead (applyGlobalWrites space context.heap) context.heap object receiver with
        | .error failure => (⟨.error failure, [], none⟩, context.heap)
        | .ok first => observeRemainingCallIn space context destination name callee [first] [keys]
      | _ =>
        if arguments.all (fun
            | .explicitRangeList _ | .explicitRangeListStop _ | .callRangeStop .. | .iterRange _ | .iterTuple _
            | .iterText _ | .dictionaryKeysList _ => true
            | .flatListDisplay items | .iterListDisplay items => items.all (fun | .literal _ => true | _ => false)
            | _ => false) then
          observeRemainingCallIn space context destination name callee [] arguments
        else (⟨.error .unsupported, [], none⟩, context.heap)
  else if let some object := context.frameBuiltins.filter (fun _ => arguments.any Argument.isReciprocal) then
    match arguments.mapM CapturedNativeOperand.fromReciprocalArgument? with
    | some operands => observeCapturedNativeCall space context object destination name operands
    | none => (⟨.error .unsupported, [], none⟩, context.heap)
  else if let some object := context.frameBuiltins.filter (fun _ => capturedNestedRoute? space context destination name arguments) then
    observeCapturedNestedEquality space context object name arguments
  else if let some observed := observeCapturedFieldEquality? space context destination name arguments then observed
  else match space.lookupGlobal name with
  | none => (⟨.error (.raised (.runtime (.nameError name))), [], none⟩, context.heap)
  | some callee =>
    let fallback := fun _ : Unit => observeRemainingCallIn space context destination name callee [] arguments
    if context.frameBuiltins = none ∧ (destination matches .discard) = true ∧
        callee = .helper .assertEqual ∧ linkedTextEquality? name arguments = true then
      match arguments with
      | [.call inner inputs, second] =>
        settleLinkedText context name callee second (observeLinkedTextActual space context inner inputs)
      | _ => fallback ()
    else match destination, arguments with
    | .discard, [.call inner inputs, .scalar (.literal (.int expected))] =>
      if callee = .helper .assertEqual ∧ context.frameBuiltins = none ∧ savedHelperInputs inputs = true then
        settleSavedHelperArgument space context name callee (.literal (.int expected))
          (observeSavedHelperArgument space context inner inputs)
      else fallback ()
    | _, _ => fallback ()

/-- Plain chained operands use reached names, not the ambient stock seed. -/
def chainedClosureOperand? : Core.Module.Functions.Operand → Bool
  | .literal (.int _) | .readGlobal _ => true
  | _ => false

def readChainedClosureOperand (space : Namespace) (context : CallContext) :
    Core.Module.Functions.Operand → Except ModuleFailure Core.Closure.Value
  | .literal (.int value) => .ok (.int value)
  | .readGlobal name => do
    let value ← readTupleCallName space context name
    (ordinaryValue? value).elim (.error .unsupported) .ok
  | _ => .error .unsupported

/-- Each saved descriptor gets its own ordinary invocation. Readback issues
receipts for entered calls only, and uses the reached provider on a fault. -/
def observeChainedClosureStage (space : Namespace) (context : CallContext) (name : String)
    (closure : Function) (operand : Core.Module.Functions.Operand) :
    Except ModuleFailure Value × List CallEvent × Heap :=
  match readChainedClosureOperand space context operand with
  | .error error => (.error error, [], context.heap)
  | .ok input =>
    let session := moduleSession space context
    decorationReadback space context (DecoratedDefinition.invokeLinked
      (DecoratedDefinition.ordinaryRunner context.table) session context.fuel name
      (.function closure) [input] ⟨context.heap, [], []⟩)

/-- The outer operand is read only after the factory returns a real function
and the caller has recovered its namespace with the factory's writes. -/
def settleChainedClosure (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (factory : String)
    (operand : Core.Module.Functions.Operand) : Except ModuleFailure Value × List CallEvent × Heap → Effect × Heap
  | (.error error, calls, heap) => (⟨.error error, calls, none⟩, heap)
  | (.ok (.function closure), calls, heap) =>
    let (result, later, reached) := observeChainedClosureStage (applyGlobalWrites space heap) { context with heap }
      (factory ++ "()") closure operand
    let binding := result.bind fun value => (acceptCall destination value reached).mapError .ofCall
    (⟨binding, calls ++ later, none⟩, reached)
  | (.ok _, calls, heap) => (⟨.error .unsupported, calls, none⟩, heap)

/-- A checked same-run closure factory with one plain operand per stage.
Other chained calls retain the established descriptor route. -/
def observeChainedClosure? (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (factory : String)
    (inputs : List Core.Module.Functions.Operand) (arguments : List Argument) : Option (Effect × Heap) := do
  let .bindGlobal _ := destination | none
  let [first] := inputs | none
  let [.scalar second] := arguments | none
  unless chainedClosureOperand? first && chainedClosureOperand? second do none
  let live := applyGlobalWrites space context.heap
  match readTupleCallName live context factory with
  | .error error => return (⟨.error error, [], none⟩, context.heap)
  | .ok (.function closure) =>
    unless context.acceptsFactory closure 1 do none
    return settleChainedClosure live context destination factory second
      (observeChainedClosureStage live context factory closure first)
  | .ok _ => none

/-- Settle the factory once, then use the returned value as the saved outer callee. -/
def observeChainedCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (factory : String)
    (inputs : List Core.Module.Functions.Operand) (arguments : List Argument) : Effect × Heap :=
  if let some observed := observeChainedClosure? space context destination factory inputs arguments then observed
  else
    let observed :=
      match Core.Module.SeededCall.resolveCall space #v[] (.global factory) (inputs.map lowerCallOperand) with
      | .error error => (.ok ⟨.error error, none⟩, context.heap)
      | .ok (.function closure, values) => invokePublishedArgument space context closure values
      | .ok (callee, values) => invokeNestedTarget space context callee values
    match argumentObservation factory observed with
    | (.error error, calls, heap) => (⟨.error error, calls, none⟩, heap)
    | (.ok callee, calls, heap) =>
      let (effect, reached) := observeRemainingCallIn (applyGlobalWrites space heap) { context with heap }
        destination (factory ++ "()") callee [] arguments
      ({ effect with calls := calls ++ effect.calls }, reached)

/-- Look through the current invocation's exact writes before projecting the
original Seeded namespace. A seed-only binding is not a missing Python name. -/
def invokeChainedFactory (space : Namespace) (context : CallContext) (name : String) :
    Except ModuleFailure CallObservation × Heap :=
  let refused := (.ok ⟨.error .unsupported, none⟩, context.heap)
  let base := (callbackSession space context.heap).globals
  match context.heap.lookupGlobal base name with
  | none =>
    let error := callbackError space (.nameError name)
    (.ok ⟨.error error, none⟩, context.heap)
  | some (.function factory) =>
    if context.acceptsFactory factory 0 then observeFactory space (ordinaryCall space context factory [])
    else refused
  | some value =>
    if value.scalar?.isSome || (match value with | .text _ | .float64 _ => true | _ => false) then
      observeDirectCall space (ordinaryValueCall space context value [])
    else refused

abbrev ReachedArgument := Except ModuleFailure Core.Closure.Value × List CallEvent × Heap

/-- Receipts use the existing observation. The comparison and payload rules
get the actual executor value, not a value reconstructed from its receipt. -/
def reachedArgumentWith (name : String) (classify : Heap → Core.Closure.RuntimeError → Failure)
    (state : Core.Closure.Executor.State) : ReachedArgument :=
  let (result, calls, heap) := argumentObservation name (observeDirectCallWith classify state)
  let actual := result.bind fun _ => match state with
    | .finished _ (.ok value) => .ok value
    | _ => .error .unsupported
  (actual, calls, heap)

def reachedArgument (name : String) (space : Namespace) (state : Core.Closure.Executor.State) : ReachedArgument :=
  reachedArgumentWith name (fun heap => callbackError (applyGlobalWrites space heap)) state

/-- A present seed-only value is not a missing name. Keep that distinction
until both required reads have been reached. An existing native write wins. -/
def readStarredName (space : Namespace) (heap : Heap) (name : String) :
    Except ModuleFailure (Option Core.Closure.Value) :=
  let session := callbackSession space heap
  match heap.lookupGlobal session.globals name with
  | some value => .ok (some value)
  | none => match space.lookupGlobal name with
    | some _ => .ok none
    | none => .error (.raised (.runtime (.nameError name)))

/-- This entry does not admit a nested or protected call body. Keep the
ordinary return, simple stores and assertions, including reached failures. -/
def starredListBody {layout : Core.Closure.Layout} : Core.Closure.Executor.Body layout → Bool
  | .ret _ => true
  | .store _ _ next | .storeGlobal _ _ next | .assert _ next => starredListBody next
  | _ => false

/-- Reuse the fixed publication/arity and small integer operand checks.
Collectors and saved suffixes are not enabled by this assertion. -/
def CallContext.acceptsStarredList (context : CallContext) (closure : Function)
    (contents : List Core.Module.TupleDispatch.Element) : Bool :=
  context.acceptsPublishedCall closure contents.length &&
    (factoryOperands (contents.map Value.ofTupleElement)).isSome &&
    match Core.Closure.Dispatch.resolve context.table closure.code with
    | .ok definition => !definition.collectPositionals && definition.savedPositionals.isNone &&
      starredListBody definition.body
    | .error _ => true

def prepareSeededStarredList (space : Namespace) (context : CallContext) (callee spread : String) :
    Except ModuleFailure Core.Module.Functions.Invocation := do
  let selected ← readStarredName space context.heap callee
  let actual ← readStarredName space context.heap spread
  let some (.function closure) := selected | throw .unsupported
  let some (.flatList object) := actual | throw .unsupported
  let some contents := expandStarredList context.heap object | throw .unsupported
  unless context.acceptsStarredList closure contents do throw .unsupported
  return prepareExpandedStarredCall (callbackSession space context.heap) (.function closure) contents

def settleStarredListIn (observation : ReachedArgument) : Effect × Heap :=
  let (returned, calls, heap) := observation
  let checked := returned.bind fun value =>
    if isStarredListNone value then .ok none else .error (.raised (.assertionError .empty))
  (⟨checked, calls, none⟩, heap)

def observeStarredListIn (space : Namespace) (context : CallContext) (callee spread : String) : Effect × Heap :=
  match prepareSeededStarredList space context callee spread with
  | .error error => (⟨.error error, [], none⟩, context.heap)
  | .ok invocation => settleStarredListIn (reachedArgument callee space (invocation.runPrefix context.table context.fuel).2.state)

/-- Borrow only the function from the checked factory's successful receipt
for this immediate call. Ordinary dispatch checks the reached signature.
No binding or persistent escaped entry is created. -/
def observeChainedNullaryIn (space : Namespace) (context : CallContext) (name : String) : ReachedArgument :=
  let (result, first, heap) := argumentObservation name (invokeChainedFactory space context name)
  match result with
  | .error error => (.error error, first, heap)
  | .ok (.function callee) =>
    let (actual, second, reached) := reachedArgument (name ++ "()") space
      (ordinaryCall space { context with heap } callee [])
    (actual, first ++ second, reached)
  | .ok _ => (.error .unsupported, first, heap)

/-- One actual argument, not the output of Python string conversion. -/
def reachedMessageFailure (value : Core.Closure.Value) (heap : Heap) : ModuleFailure :=
  match value.assertionArgument? heap with
  | some instanceValue => .raised (.runtime (.raisedInstance instanceValue))
  | none => .directCallFault .unsupportedAssertionMessage

def settleReachedMessage (prior : List CallEvent) (message : ReachedArgument) : Effect × Heap :=
  let (argument, calls, heap) := message
  let failure := match argument with
    | .error error => error
    | .ok value => reachedMessageFailure value heap
  (⟨.error failure, prior ++ calls, none⟩, heap)

/-- On success the message is not even resolved. On false, both calls use the
same write overlay, including all effects reached by the test chain. -/
def settleChainedMessageIn (space : Namespace) (context : CallContext) (expected : Core.Closure.Value)
    (message : String) (condition : ReachedArgument) : Effect × Heap :=
  let (result, calls, heap) := condition
  match result with
  | .error error => (⟨.error error, calls, none⟩, heap)
  | .ok value =>
    match value.compareScalar expected with
    | .ok (.bool true) => (⟨.ok none, calls, none⟩, heap)
    | .ok (.bool false) => settleReachedMessage calls (observeChainedNullaryIn space { context with heap } message)
    | .error (.defined error) => (⟨.error (.ofCall (callbackError (applyGlobalWrites space heap) error)), calls, none⟩, heap)
    | _ => (⟨.error (.directCallFault .unsupportedEqualityOperands), calls, none⟩, heap)

def observeChainedMessageIn (space : Namespace) (context : CallContext)
    (test : CallAssertionPlan) (message : String) : Effect × Heap :=
  match test.call, test.test with
  | .chainedNullary name, .equal (.literal expected) =>
    if expected.asInt?.isSome then
      settleChainedMessageIn space context expected message (observeChainedNullaryIn space context name)
    else (⟨.error .unsupported, [], none⟩, context.heap)
  | _, _ => (⟨.error .unsupported, [], none⟩, context.heap)

inductive EvaluatesArguments (space : Namespace) :
    List Argument → Except Failure (List Value) → List CallEvent → Prop where
  | nil : EvaluatesArguments space [] (.ok []) []
  | stop {argument rest error calls}
      (failed : observeArgument space argument = (.error error, calls)) :
      EvaluatesArguments space (argument :: rest) (.error error) calls
  | next {argument rest value calls values later}
      (evaluated : observeArgument space argument = (.ok value, calls))
      (tail : EvaluatesArguments space rest values later) :
      EvaluatesArguments space (argument :: rest) (values.map (value :: ·)) (calls ++ later)

def assertOperand {scope : Scope} (space : Namespace) (operand : ModuleEntry.Operand scope)
    (expected : Bool) (heap : Heap := .empty) : Effect :=
  let checked := (evaluateScalar space false operand).bind fun value => assertTruthAs expected value heap
  ⟨(checked.map fun _ => none).mapError ModuleFailure.ofCall, [], none⟩

/-- The checked argument cannot escape this call. Only the exact stock
descriptor consumes its certified length. -/
def readSequenceLength (space : Namespace) (length : Nat) : Except Failure Int :=
  match space.lookupGlobal "len" with
  | none => .error (.raised (.runtime (.nameError "len")))
  | some (.builtin .len) => .ok (Int.ofNat length)
  | some (.int _) | some (.bool _) | some (.float64 _) | some (.text _) | some .none | some (.returnedTuple _)
  | some (.closureTuple _) | some (.closureCell _) | some (.closureTupleData _)
  | some (.tupleObject _) | some (.collectedTuple _) | some (.exceptionInstance _) | some (.dictionary _) | some (.dictionaryData _) | some (.namespaceDictionaryData _) | some (.linkedInstanceData ..)
  | some (.stockObject _) =>
    .error (.raised (.runtime .notCallable))
  | some _ => .error .unsupported

def readIntegerBuiltin (space : Namespace) : IntegerBuiltinArgument → Except Failure Int
  | .sequenceLength length => readSequenceLength space length
  | .ordinal point _ =>
    match space.lookupGlobal "ord" with
    | none => .error (.raised (.runtime (.nameError "ord")))
    | some (.builtin .ord) => .ok (Int.ofNat point.toNat)
    | some other =>
      match Core.Module.SeededCall.Request.decode other [] with
      | .nonCallable => .error (.raised (.runtime .notCallable))
      | _ => .error .unsupported

def checkIntegerBuiltinResult {scope : Scope} (space : Namespace) (test : IntegerBuiltinTest scope)
    (value : Int) : Except Failure Unit := do
  let actual ← evaluateScalar space true test.right
  let some right := scalar? actual | throw .unsupported
  assertTruthAs test.expectedEqual (.bool ((.int value : Core.Module.Value).equal right))

def assertIntegerBuiltin {scope : Scope} (space : Namespace) (test : IntegerBuiltinTest scope) : Effect :=
  let result := readIntegerBuiltin space test.argument
  let checked := result.bind (checkIntegerBuiltinResult space test)
  ⟨(checked.map fun _ => none).mapError ModuleFailure.ofCall,
    [⟨test.argument.name, ⟨result.map .int, none⟩⟩], none⟩

abbrev checkSequenceLengthResult {scope : Scope} (space : Namespace) (test : SequenceLengthTest scope) :=
  checkIntegerBuiltinResult space test.toIntegerBuiltin

abbrev assertSequenceLength {scope : Scope} (space : Namespace) (test : SequenceLengthTest scope) : Effect :=
  assertIntegerBuiltin space test.toIntegerBuiltin

def readBoolCall {scope : Scope} (space : Namespace) (argument : Option (ModuleEntry.Operand scope)) :
    Except Failure Bool :=
  match space.lookupGlobal "bool" with
  | none => .error (.raised (.runtime (.nameError "bool")))
  | some callee =>
    (argument.mapM (evaluateScalar space true)).bind fun value =>
      match callee with
      | .builtin .bool =>
        match scalar? (value.getD .none) with
        | some scalar => .ok scalar.truth
        | none => .error .unsupported
      | other =>
        match Core.Module.SeededCall.Request.decode other value.toList with
        | .nonCallable => .error (.raised (.runtime .notCallable))
        | _ => .error .unsupported

def checkBoolIdentityResult {scope : Scope} (space : Namespace) (test : BoolIdentityTest scope)
    (value : Bool) : Except Failure Unit := do
  let right ← Core.Module.Identity.project (fun item => (scalar? item).bind Core.Module.Value.singleton?)
    .unsupported (evaluateScalar space true test.right)
  assertTruth (.bool (test.operator.test (.boolean value) right))

def assertBoolIdentity {scope : Scope} (space : Namespace) (test : BoolIdentityTest scope) : Effect :=
  let result := readBoolCall space test.argument
  let checked := result.bind (checkBoolIdentityResult space test)
  ⟨(checked.map fun _ => none).mapError ModuleFailure.ofCall, [⟨"bool", ⟨result.map .bool, none⟩⟩], none⟩

/-- Only a checked list argument allocates a list before constructor dispatch. -/
def prepareListArgument (heap : ListHeap) : ListConstructorArgument → List Core.Module.Value × ListHeap
  | .omitted => ([], heap)
  | .literal sequence =>
    match sequence.kind with
    | .tuple => (sequence.values, heap)
    | .list => (sequence.values, (heap.allocate sequence.values).2)

def constructList (space : Namespace) (heap : ListHeap) (argument : ListConstructorArgument) :
    Except Failure ListObject × ListHeap :=
  match space.lookupGlobal "list" with
  | none => (.error (.raised (.runtime (.nameError "list"))), heap)
  | some callee =>
    let (contents, reached) := prepareListArgument heap argument
    match callee with
    | .builtin .list =>
      let (object, updated) := reached.allocate contents
      (.ok object, updated)
    | .int _ | .bool _ | .float64 _ | .text _ | .none | .listObject _ | .returnedTuple _
    | .closureTuple _ | .closureCell _ | .closureTupleData _
    | .tupleObject _ | .exceptionInstance _ | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObject _ | .collectedTuple _ | .listPairTuple _ | .assertionTuple _ =>
      (.error (.raised (.runtime .notCallable)), reached)
    | _ => (.error .unsupported, reached)

def listEquality (left right : ListObject) : Bool :=
  ClosedSequence.equal ⟨.list, left.contents⟩ ⟨.list, right.contents⟩

structure ListConstructionOutcome where
  result : Except Failure ListObject
  comparison : Except Failure Bool
  lists : ListHeap

def evaluateListConstruction {scope : Scope} (space : Namespace) (heap : ListHeap)
    (test : ListConstructionTest scope) : ListConstructionOutcome :=
  match test.order with
  | .constructorFirst =>
    let (result, reached) := constructList space heap test.argument
    match result with
    | .error error => ⟨result, .error error, reached⟩
    | .ok left =>
      let (right, updated) := reached.allocate test.literal
      ⟨result, .ok (listEquality left right), updated⟩
  | .literalFirst =>
    let (left, updated) := heap.allocate test.literal
    let (result, reached) := constructList space updated test.argument
    ⟨result, result.map (listEquality left), reached⟩

def ListConstructionOutcome.checked (outcome : ListConstructionOutcome) : Except Failure Unit :=
  outcome.comparison.bind fun value => assertTruth (.bool value)

def ListConstructionOutcome.receipt (outcome : ListConstructionOutcome) : CallEvent :=
  ⟨"list", ⟨outcome.result.map .listObject, none⟩⟩

def ListConstructionOutcome.effect (outcome : ListConstructionOutcome) : Effect :=
  ⟨(outcome.checked.map fun _ => none).mapError ModuleFailure.ofCall, [outcome.receipt], none⟩

def tupleBinding (space : Namespace) : Option Core.Module.TupleDispatch.TypeBinding :=
  (space.lookupGlobal "tuple").map tupleBindingOf

def tupleLookup (space : Namespace) : TupleChain.Lookup :=
  ⟨fun _ => tupleBinding space, fun name =>
    (space.lookupGlobal name).map fun value =>
      (ordinaryValue? value).elim .outsideProfile TupleChain.Compared.ofClosure⟩

def observeTupleFromListDisplayBound (binding : Option Core.Module.TupleDispatch.TypeBinding)
    (heap : Heap) (lists : ListHeap) (contents : List Core.Module.Value) : (CallObservation × Heap) × ListHeap :=
  let (result, reachedLists) := Core.Module.TupleDispatch.constructFromListDisplay lists binding contents
  match result with
  | .ok snapshot =>
    let (value, reached) := heap.materializeFreshTuple (snapshot.map .scalar)
    ((⟨.ok (seededValue value), none⟩, reached), reachedLists)
  | .error error =>
    let failure := (TupleChain.runtimeError? error).elim Failure.unsupported (Failure.raised ∘ .runtime)
    ((⟨.error failure, none⟩, heap), reachedLists)

def observeTupleFromListDisplay (space : Namespace) (heap : Heap) (lists : ListHeap)
    (contents : List Core.Module.Value) : (CallObservation × Heap) × ListHeap :=
  observeTupleFromListDisplayBound (tupleBinding space) heap lists contents

def observeCapturedTupleFromListDisplay (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (contents : List Core.Module.Value)
    (outer : Option (String × List Argument)) (lists : ListHeap) : (Effect × Heap) × ListHeap :=
  let readOuter := outer.mapM (fun (name, rest) => (readTupleCallName space context name).map (name, ·, rest))
  match readOuter with
  | .error error => ((⟨.error error, [], none⟩, context.heap), lists)
  | .ok saved =>
    match readTupleCallName space context "tuple" with
    | .error error => ((⟨.error error, [], none⟩, context.heap), lists)
    | .ok callee =>
      let ((converted, heap), reached) := observeTupleFromListDisplayBound (some (tupleBindingOf callee))
        context.heap lists contents
      match saved with
      | none => ((acceptObservation destination "tuple" converted, heap), reached)
      | some (name, outerCallee, remaining) =>
        (finishCapturedTupleOuter space { context with heap } destination name outerCallee converted remaining, reached)

def observeTupleFromListDisplayCall (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (contents : List Core.Module.Value)
    (outer : Option (String × List Argument)) (lists : ListHeap) : (Effect × Heap) × ListHeap :=
  if context.frameBuiltins.isSome then observeCapturedTupleFromListDisplay space context destination contents outer lists
  else match outer with
  | none =>
    let ((converted, heap), reached) := observeTupleFromListDisplay space context.heap lists contents
    ((acceptObservation destination "tuple" converted, heap), reached)
  | some (name, remaining) =>
    match space.lookupGlobal name with
    | none => ((⟨.error (.raised (.runtime (.nameError name))), [], none⟩, context.heap), lists)
    | some callee =>
      let ((converted, heap), reached) := observeTupleFromListDisplay space context.heap lists contents
      let receipt : CallEvent := ⟨"tuple", converted⟩
      match converted.result with
      | .error error => ((⟨.error (.ofCall error), [receipt], none⟩, heap), reached)
      | .ok value =>
        let (later, residual) := observeRemainingCallIn space { context with heap } destination name callee [value] remaining
        (({ later with calls := receipt :: later.calls }, residual), reached)

def readListItem (space : Namespace) (name : String) : Except Failure Core.Module.Value := do
  let some value := space.lookupGlobal name | throw (.raised (.runtime (.nameError name)))
  let some scalar := value.scalar? | throw .unsupported
  return scalar

def listDisplayArgument (display : ListDisplay.Display) (object : ListObject) : Value :=
  if display.negated then .bool object.contents.isEmpty else .listObject object

def observeListDisplayCall (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (display : ListDisplay.Display)
    (lists : ListHeap) : (Effect × Heap) × ListHeap :=
  match space.lookupGlobal name with
  | none => ((acceptObservation destination name ⟨.error (.raised (.runtime (.nameError name))), none⟩,
      context.heap), lists)
  | some callee =>
    if (ordinaryValue? callee).any (Run.usesLiveList display) then
      (observeRemainingCallIn space context destination name callee [] [.flatListDisplay display.liveItems], lists)
    else
      let (result, reached) := display.prepare (readListItem space) lists
      let observed := match result with
        | .error error => (acceptObservation destination name ⟨.error error, none⟩, context.heap)
        | .ok object => observeRemainingCallIn space context destination name callee
            [listDisplayArgument display object] []
      (observed, reached)

def checkTupleChain {scope : Scope} (space : Namespace) (test : TupleChainTest scope) : Except Failure Unit :=
  let compared := (TupleChain.evaluate (tupleLookup space) test).result
  let checked := compared.mapError fun error =>
    (TupleChain.runtimeError? error).elim Failure.unsupported (Failure.raised ∘ .runtime)
  checked.bind fun value => assertTruth (.bool value)

/-- Resolve once in the live seeded namespace. A masking module value
remains the receiver even when its type is outside the ordinary profile. -/
def checkVarNames (space : Namespace) (table : CodeTable) (receiver : String)
    (needle : List UInt32) : Except ModuleFailure Unit := do
  let some value := space.lookupGlobal receiver | throw (.raised (.runtime (.nameError receiver)))
  let some ordinary := ordinaryValue? value | throw .unsupported
  let member ← (Run.varNamesMembership table ordinary needle).mapError fun
    | .unsupportedReceiver | .unprofiled _ => .unsupported
    | .code error => .varNamesFault error
  (assertTruth (.bool member)).mapError ModuleFailure.ofCall

def checkCodeMetadata (space : Namespace) (table : CodeTable) (field : CodeMetadata)
    (receiver : String) (needle : List UInt32) : Except ModuleFailure Unit := do
  let some value := space.lookupGlobal receiver | throw (.raised (.runtime (.nameError receiver)))
  let some ordinary := ordinaryValue? value | throw .unsupported
  let member ← (field.field.contains table ordinary needle).mapError .codeMetadataFault
  (assertTruth (.bool member)).mapError ModuleFailure.ofCall

def observeTupleIdentityCall (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (test : TupleIdentity.Test)
    (allowIterator : Bool := true) : Effect × Heap :=
  let read := readTupleCallName space context
  let project : Value → Option Core.Closure.Value := match allowIterator with
    | true => ordinaryValue?
    | false => fun
      | .tupleIterator _ | .listIterator _ | .rangeRef .iterator _ | .liveIterator _ => none
      | other => ordinaryValue? other
  let checked : Except ModuleFailure (Value × Bool) := do
    let callee ← read name
    let answer ← test.evaluate context.heap (fun name => (read name).map project) .unsupported
    return (callee, answer)
  match checked with
  | .error error => (⟨.error error, [], none⟩, context.heap)
  | .ok (callee, answer) =>
    let (observed, heap) := invokeFlatCall space context destination callee [.bool answer]
    match observed with
    | .ok result => (acceptObservation destination name result heap, heap)
    | .error error => (⟨.error error, [], none⟩, heap)

def checkTextSliceGuard (space : Namespace) (test : TextSlice.Guard) : Except Failure Unit :=
  (test.eval space.lookupGlobal (fun
    | .text value => some value
    | _ => none)).mapError fun
      | .missingName name => .raised (.runtime (.nameError name))
      | .zeroStep => .raised (.runtime .zeroSliceStep)
      | .outsideTextProfile | .reachedRaise => .unsupported

def scalarBinding {scope : Scope} (space : Namespace) (heap : Heap := .empty) :
    ModuleEntry.Action scope → Except ModuleFailure (Option (String × Value))
  | .assign name _ operand =>
    ((evaluateScalar space false operand).map fun value => some (name, value)).mapError ModuleFailure.ofCall
  | .assertion operand => (assertOperand space operand true heap).binding

@[simp] def applyBinding (space : Namespace) (binding : Option (String × Value)) : Namespace :=
  binding.elim space fun (name, value) => space.bindGlobal name value

def scalarStep {scope : Scope} (space : Namespace) (action : ModuleEntry.Action scope) (heap : Heap := .empty) :
    Except ModuleFailure Namespace :=
  (scalarBinding space heap action).map (applyBinding space)

def ModuleFailure.isPythonError : ModuleFailure → Bool
  | .raised _ => true
  | _ => false

def raiseValue : Value → ExceptionalTry.RaiseValue
  | .exceptionClass kind => .stockClass kind
  | .exceptionInstance value => .exceptionInstance value
  | .helper _ | .builtin _ | .function _ | .boundMethod _ | .boundDictionary .. | .stockObjectClass | .stockTypeClass | .linkedClass _ => .otherCallable
  | _ => .nonCallable

def raiseText? : Value → Option Core.Text
  | .text text => some text
  | _ => none

/-- Delete a module binding without consulting the builtin provider. -/
def deleteModuleName (space : Namespace) (name : String) : Except ModuleFailure Namespace :=
  if (Core.Module.SeededCall.lookupBinding space.moduleGlobals name).isSome then
    .ok (space.unbindGlobal name)
  else .error (.raised (.runtime (.nameError name)))

def exceptionalStep {scope : Scope} (heap : Heap) (space : Namespace) : ExceptionalTry.Step scope → Except ModuleFailure Namespace
  | .scalar action => scalarStep space action heap
  | .raiseName operand => .error ((operand.checkedError space.lookupGlobal raiseValue).elim .unsupported (.raised ∘ .runtime))
  | .raiseCall call =>
    .error ((call.error space.lookupGlobal raiseValue raiseText?).elim .unsupported (.raised ∘ .runtime))
  | .raiseInactive => .error (.raised (.runtime .noActiveException))
  | .deleteName name _ => deleteModuleName space name
  | .assertExceptionClass test =>
    let read name := (space.lookupGlobal name).elim
      (.error (ModuleFailure.raised (.runtime (.nameError name)))) Except.ok
    match test.evaluate read
        (fun | .exceptionInstance value => some value.classify | _ => none)
        (fun | .exceptionClass kind => some kind | _ => none) .unsupported with
    | .ok true => .ok space
    | .ok false => .error (.raised (.assertionError .empty))
    | .error error => .error error

def handlerClass : Value → ExceptionalTry.HandlerClass
  | .exceptionClass kind => .stock kind
  | .returnedTuple _ | .functionTuple .. | .tupleObject _ | .collectedTuple _ | .listPairTuple _ | .assertionTuple _
  | .closureTuple _ | .closureCell _ | .closureTupleData _ => .outsideProfile
  | _ => .invalid

def matchHandler (space : Namespace) (error : ModuleFailure) (name : String) : Except ModuleFailure Bool :=
  match error with
  | .raised raised =>
    (ExceptionalTry.matchClass space.lookupGlobal handlerClass raised.classify name).mapError
      (fun failure => failure.elim .unsupported (.raised ∘ .runtime))
  | _ => .error .unsupported

/-- Test a named filter in the reached frame. A module binding, even an
invalid filter, shadows the captured dictionary; the ambient seeds do not. -/
def matchCapturedHandler (space : Namespace) (heap : Heap) (object : Core.Module.Dictionary.Object)
    (error : ModuleFailure) (name : String) : Except ModuleFailure Bool := do
  let .raised raised := error | throw .unsupported
  let value ← capturedNativeRead (applyGlobalWrites space heap) heap object name
  (ExceptionalTry.matchClass (fun _ => some value) handlerClass raised.classify name).mapError
    (fun failure => failure.elim .unsupported (.raised ∘ .runtime))

def ModuleFailure.handlerInstance? : ModuleFailure → Option Core.Closure.ExceptionInstance
  | .raised error => error.handlerInstance?
  | _ => none

def bindCaught (space : Namespace) (name : String) (pending : ModuleFailure) : Except ModuleFailure Namespace :=
  pending.handlerInstance?.elim (.error .unsupported) fun value =>
    .ok (space.bindGlobal name (.exceptionInstance value))

def handlerOperations : ExceptionalTry.HandlerOperations Namespace ModuleFailure :=
  ⟨matchHandler, bindCaught, Namespace.unbindGlobal⟩

def runExceptionalTry {scope : Scope} (space : Namespace) (plan : ExceptionalTry.Plan (ExceptionalTry.Step scope))
    (heap : Heap := .empty) :
    ExceptionalTry.Outcome Namespace ModuleFailure :=
  ExceptionalTry.run (ExceptionalTry.runSuite (exceptionalStep heap)) ModuleFailure.isPythonError handlerOperations space plan

/-- The flat discarded-call entry keeps its refusal for a selected but
unprepared saved descriptor. Arity errors belong to the shared binder. -/
def invokeSavedDiscard? (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (callee : Value) (values : List Value) :
    Option (Except ModuleFailure CallObservation × Heap) := do
  let .discard := destination | none
  let .function closure := callee | none
  if closure ∈ context.savedPublished ∧ closure ∉ context.published then
    match (prepareSavedPositionals? context closure values).orElse fun _ => prepareSavedCollector? context closure values with
    | some actuals => some (observeDirectCall space (ordinaryCall space context closure actuals))
    | none => some (.ok ⟨.error .unsupported, none⟩, context.heap)
  else none

/-- A named bound method uses the saved owner as a real positional actual.
Reuse the entry-gated invocation observer, not an immediate native receipt. -/
def observeBoundClassMethod (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String)
    (method : Core.Closure.BoundClassMethod) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  let session := { callbackSession live context.heap with globals := generatorGlobals live context }
  let outcome := DecoratedDefinition.invokeLinked (DecoratedDefinition.ordinaryRunner context.table)
    session context.fuel name (.classMethodAccess (.bound method)) [] ⟨context.heap, [], []⟩
  let (value, calls, reached) := decorationReadback live context outcome
  (⟨value.bind (fun value => (acceptCall destination value reached).mapError .ofCall), calls, none⟩, reached)

def observeFlatCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String)
    (arguments : List Core.Module.Functions.Operand) (allowSavedDiscard : Bool := false) : Effect × Heap :=
  match Core.Module.SeededCall.resolveCall space #v[] (.global name) (arguments.map lowerCallOperand) with
  | .error error => (acceptObservation destination name ⟨.error error, none⟩, context.heap)
  | .ok (.classMethodAccess (.bound method), []) => observeBoundClassMethod space context destination name method
  | .ok (callee, values) =>
    let fallback := fun _ : Unit => invokeFlatCall space context destination callee values
    let (observed, heap) := if allowSavedDiscard then
        match invokeSavedDiscard? space context destination callee values with
        | some result => result
        | none => fallback ()
      else fallback ()
    match observed with
    | .ok result => (acceptObservation destination name result heap, heap)
    | .error error => (⟨.error error, [], none⟩, heap)

def capturedFlatOperands? (context : CallContext) (destination : Core.Module.Functions.Destination)
    (name : String) (arguments : List Core.Module.Functions.Operand) :
    Option (Core.Module.Dictionary.Object × List CapturedNativeOperand) := do
  let .discard := destination | none
  let operands ← capturedIntegerEquality? arguments
  unless name == "___assertEqual" do none
  return (← context.frameBuiltins, operands)

def capturedTupleFlat (context : CallContext) (name : String) : Bool :=
  context.frameBuiltins.isSome && name == "tuple"

/-- A tracked nullary publication can return one live global. Preserve the
actual callee, reached heap and returned function; no code-row reconstruction. -/
def observeModuleFunctionReturn? (space : Namespace) (context : CallContext)
    (target name : String) : Option (Effect × Heap) := do
  let some (.function closure) := Core.Module.SeededCall.lookupBinding space.moduleGlobals name | none
  unless closure.moduleSlot.isSome && context.published.contains closure do none
  let .ok code := Core.Closure.Dispatch.resolve context.table closure.code | none
  let .ret (.readGlobal _) := code.body | none
  let session := { callbackSession space context.heap with globals := generatorGlobals space context }
  let outcome := DecoratedDefinition.invokeLinked (DecoratedDefinition.ordinaryRunner context.table)
    session context.fuel name (.function closure) [] ⟨context.heap, [], []⟩
  let (returned, calls, heap) := decorationReadback space context outcome
  return (⟨returned.bind (fun value => match value with
    | .function result => if result.moduleSlot.isSome then .ok (some (target, value)) else .error .unsupported
    | _ => .error .unsupported), calls, none⟩, heap)

def observeModuleFlatCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String)
    (arguments : List Core.Module.Functions.Operand) : Effect × Heap :=
  if capturedTupleFlat context name then
    match observeCapturedTupleConstructor space context arguments with
    | (.ok result, heap) => (acceptObservation destination name result heap, heap)
    | (.error error, heap) => (⟨.error error, [], none⟩, heap)
  else match capturedFlatOperands? context destination name arguments with
  | some (object, operands) => observeCapturedNativeCall space context object destination name operands
  | none => observeFlatCallIn space context destination name arguments true

def positionalNoneCollector (table : CodeTable) : Value → Bool
  | .function closure =>
    match Core.Closure.Dispatch.resolve table closure.code with
    | .ok definition => definition.collectPositionals
    | .error _ => false
  | _ => false

def collectorOperand {layout : Core.Closure.Layout} : Core.Closure.Executor.Operand layout → Bool
  | .literal (.int _) | .literal (.bool _) | .literal .none | .read _ | .readGlobal _ | .eqInt ..
  | .tupleLen .. => true
  | .tupleIndex left right | .stockEquality _ left right | .binaryInt .add left right =>
    collectorOperand left && collectorOperand right
  | _ => false

/-- Only straight-line checked operands, writes and assertions. The single
handler-free plan is the lowering of a lazy integer assertion message. -/
def collectorBody {layout : Core.Closure.Layout} : Core.Closure.Executor.Body layout → Bool
  | .ret value => collectorOperand value
  | .store (.local _) value next | .storeGlobal _ value next | .assert value next =>
    collectorOperand value && collectorBody next
  | .tryExcept plan next => collectorBody next &&
    (match plan with
    | ⟨[.assertIntegerMessage tests message], [], []⟩ => tests.all collectorOperand && collectorOperand message
    | _ => false)
  | _ => false

def linkedCollectorProfile {layout : Core.Closure.Layout}
    (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body layout) : Bool :=
  definition.collectPositionals && definition.savedPositionals.isNone && !definition.exactNullary &&
    (match definition.parameters.slots with | [.local _] => true | _ => false) && collectorBody definition.body

/-- A present unprojectable key is distinct from a missing key. Use the
checked dictionary lookup, never the independent ambient Seeded fallback.
The approved body cannot mutate this captured dictionary. -/
def collectorFrameRead (space : Namespace) (heap : Heap) (entries : List Core.Module.Dictionary.NamespaceEntry)
    (name : String) : Option (Except Core.Closure.Failure Core.Closure.Value) :=
  match Core.Module.SeededCall.lookupBinding space.moduleGlobals name with
  | some value => some (match ordinaryValue? value with
      | some projected => .ok projected
      | none => .error .unsupportedPreparedCall)
  | none => (Core.Module.Dictionary.namespaceLookup entries (Core.Closure.Class.attributeKey name)).map fun value =>
      match value with
      | .atom _ | .dictionary _ | .emptyTuple => heap.readNamespaceValue value
      | .buildClass | .linkedClass _ => .error .unsupportedPreparedCall

/-- Read the live module overlay and the actual captured dictionary. The
ambient Seeded builtin table is not a fallback for missing captured keys. -/
def capturedKeywordLookup (space : Namespace) (heap : Heap) (entries : List Core.Module.Dictionary.NamespaceEntry)
    (name : String) : Except SelectedTupleEquality.Stop Core.Closure.Value :=
  match collectorFrameRead (applyGlobalWrites space heap) heap entries name with
  | none => .error (.raised (.nameError name))
  | some (.error _) => .error .unsupported
  | some (.ok value) => .ok value

/-- Lookup has already distinguished a real miss from an unprojectable key.
Do not re-classify it through the independent ambient builtin table. -/
def capturedKeywordStop (space : Namespace) (heap : Heap) : SelectedTupleEquality.Stop → ModuleFailure
  | .raised (.nameError name) => .raised (.runtime (.nameError name))
  | stop => stop.seededFailure space heap

def capturedKeywordRefusal (space : Namespace) (context : CallContext)
    (stop : SelectedTupleEquality.Stop) : Effect × Heap :=
  finishGlobalWrites space (⟨.error (capturedKeywordStop space context.heap stop), [], none⟩, context.heap)

def observeCapturedTupleResult (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (site : SelectedTupleEquality.Site)
    (entries : List Core.Module.Dictionary.NamespaceEntry) : AdjacentCallResult :=
  let lookup := capturedKeywordLookup space context.heap entries
  match SelectedTupleEquality.select lookup context.table [publication.closure] site with
  | .error stop => ⟨capturedKeywordRefusal space context stop, none⟩
  | .ok selected =>
    let session := { callbackSession space context.heap with
      globals := fun name => (lookup name).toOption, classBuilder := .missing }
    let observed := SelectedTupleEquality.runSelected session context.table context.fuel selected
    let retained := if observed.retainsPublication then some publication else none
    ⟨SelectedTupleEquality.settleSeeded space site observed, retained⟩

/-- Positional sites use the same selected local tuple return, restricted
here to direct flat comparisons (no new protected or collector path). -/
def observeCapturedPositionalTuple? {scope : Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (instruction : Instruction scope) : Option AdjacentCallResult := do
  let .nestedCall destination outer arguments := instruction | none
  let object ← context.frameBuiltins
  let site ← SelectedTupleEquality.Site.check? destination outer arguments
  unless site.outer == "___assertEqual" && site.nestedExpected.isNone && site.inner == publication.name &&
      decide (publication.closure ∈ context.savedPublished ∧ publication.closure ∉ context.published) do none
  match context.heap.namespaceDictionaryEntries? object with
  | some entries => return observeCapturedTupleResult space context publication site entries
  | none => return ⟨capturedKeywordRefusal space context .unsupported, none⟩

/-- Selection resolves the live published descriptor and checks the
capture-free saved-default local tuple body, not an arbitrary callable. -/
def observeCapturedKeyword? {scope : Scope} (space : Namespace) (context : CallContext)
    (publication : AdjacentPublication) (instruction : Instruction scope) : Option AdjacentCallResult := do
  let .keywordTuple site := instruction | none
  let object ← context.frameBuiltins
  unless site.keywordActuals.isSome && site.inner == publication.name &&
      decide (publication.closure ∈ context.savedPublished ∧ publication.closure ∉ context.published) do none
  let entries ← context.heap.namespaceDictionaryEntries? object
  return observeCapturedTupleResult space context publication site entries

def unselectedKeywordEffect (space : Namespace) (context : CallContext)
    (site : SelectedTupleEquality.Site) : Effect × Heap :=
  match context.frameBuiltins with
  | none =>
    let current := applyGlobalWrites space context.heap
    let stop := site.unselectedKeyword (SelectedTupleEquality.seededLookup current)
    (⟨.error (stop.seededFailure current context.heap), [], none⟩, context.heap)
  | some object =>
    let stop := match context.heap.namespaceDictionaryEntries? object with
      | some entries => site.unselectedKeyword (capturedKeywordLookup space context.heap entries)
      | none => .unsupported
    capturedKeywordRefusal space context stop

def collectorSession? (space : Namespace) (context : CallContext) : Option Core.Module.Functions.Session :=
  match context.frameBuiltins with
  | none => some (callbackSession space context.heap)
  | some object => do
    let entries ← context.heap.namespaceDictionaryEntries? object
    return { callbackSession space context.heap with
      globals := fun name => (collectorFrameRead space context.heap entries name).bind Except.toOption }

/-- Use the same captured object to distinguish a real miss from an
unprojectable selected key. The reached global-write overlay still wins. -/
def collectorError (space : Namespace) (context : CallContext) (heap : Heap)
    (error : Core.Closure.RuntimeError) : Failure :=
  match context.frameBuiltins, error with
  | some object, .nameError name =>
    match heap.namespaceDictionaryEntries? object with
    | none => .unsupported
    | some entries =>
      if (heap.lookupGlobal (fun _ => none) name).isNone &&
          (collectorFrameRead space heap entries name).isNone then .raised (.runtime error)
      else .unsupported
  | _, _ => callbackError (applyGlobalWrites space heap) error

/-- Positive same-run publication, resolved collector mark and a capture-free
layout are required. The accepted actuals are sent unchanged to the ordinary
collector binder, which alone packs the witnessed tuple. -/
def prepareDirectCollector? (space : Namespace) (context : CallContext) (closure : Function)
    (values : List Value) : Option Core.Module.Functions.Invocation := do
  unless closure ∈ context.published ∧ closure ∉ context.savedPublished do none
  unless closure.code.layout.owned == 0 && closure.code.layout.captures == 0 && closure.closureTuple.isNone do none
  let .ok definition := Core.Closure.Dispatch.resolve context.table closure.code | none
  unless linkedCollectorProfile definition do none
  let actuals ← factoryOperands values
  let session ← collectorSession? space context
  return session.prepareCall .discard (.literal (.function closure)) actuals

def settlePositionalNoneObservation (name : String)
    (observed : Except ModuleFailure CallObservation × Heap) : Effect × Heap :=
  let (result, calls, heap) := argumentObservation name observed
  let checked := result.bind fun
    | .none => .ok none
    | _ => .error (.raised (.assertionError .empty))
  (⟨checked, calls, none⟩, heap)

/-- Resolve the live name before evaluating the actuals. Only this checked
assertion site may use the collector entry. Identity consumes the ordinary
return, while the existing observer independently issues its receipt. -/
def observePositionalNoneIn (space : Namespace) (context : CallContext) (name : String)
    (actuals : List Int) : Effect × Heap :=
  let arguments := (positionalIntOperands actuals).map lowerCallOperand
  match Core.Module.SeededCall.resolveCall (applyGlobalWrites space context.heap) #v[] (.global name) arguments with
  | .ok (callee, values) =>
    if positionalNoneCollector context.table callee then
      match callee with
      | .function closure =>
        match prepareDirectCollector? space context closure values with
        | some invocation =>
          settleStarredListIn (reachedArgumentWith name (collectorError space context)
            (invocation.runPrefix context.table context.fuel).2.state)
        | none => settlePositionalNoneObservation name (.ok ⟨.error .unsupported, none⟩, context.heap)
      | _ => settlePositionalNoneObservation name (.ok ⟨.error .unsupported, none⟩, context.heap)
    else settlePositionalNoneObservation name (invokeFlatCall space context .discard callee values)
  | .error error => settlePositionalNoneObservation name (.ok ⟨.error error, none⟩, context.heap)

structure TryReached where
  globals : Bindings
  heap : Heap
  escaped : List Function
  calls : List CallEvent

def TryReached.namespaceIn (before : TryReached) (space : Namespace) : Namespace :=
  { space with moduleGlobals := before.globals }

def prepareSequenceInput (space : Namespace) (heap : Heap) :
    SequenceInput → EStateM.Result Failure Heap Core.Closure.Value
  | .global name =>
    match space.lookupGlobal name with
    | none => .error (.raised (.runtime (.nameError name))) heap
    | some value =>
      match ordinaryValue? value with
      | none => .error .unsupported heap
      | some native => .ok native heap
  | .nestedList items =>
    let globals name := (space.lookupGlobal name).bind ordinaryValue?
    let frame : Core.Closure.Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    match (SequenceInput.nestedList items).lower.prepareIn globals heap frame with
    | .ok value reached => .ok value reached
    | .error (.defined error) reached => .error (callbackError space error) reached
    | .error _ reached => .error .unsupported reached
  | .tuple items =>
    match Core.Module.SeededCall.evalTupleContents space items with
    | .ok contents => .ok (.tuple contents) heap
    | .error error => .error error heap
  | .list items =>
    match Core.Module.SeededCall.evalTupleContents space items with
    | .error error => .error error heap
    | .ok contents =>
      match Core.Closure.Executor.allocateFlatList .ordinary heap contents with
      | .ok value reached => .ok value reached
      | .error _ reached => .error .unsupported reached

def observeSequenceRead (space : Namespace) (heap : Heap)
    (destination : Core.Module.Functions.Destination) (read : SequenceIndex) : Effect × Heap :=
  match prepareSequenceInput space heap read.receiver with
  | .error error reached => (⟨.error (.ofCall error), [], none⟩, reached)
  | .ok receiver reached =>
    let checked := (readIndexIn space reached receiver read.index).bind fun value =>
      acceptCall destination value reached
    (⟨checked.mapError .ofCall, [], none⟩, reached)

def observeNativeModuleBodyWith (space : Namespace) (context : CallContext)
    (session : Core.Module.Functions.Session) (body : Core.Closure.Executor.Body ⟨1, 0, 0⟩) : Effect × Heap :=
  let invocation := prepareNativeModuleBody session body
  let (observed, reached) := observeDirectCall space (invocation.runPrefix context.table context.fuel).2.state
  let completion := observed.bind fun receipt => receipt.result.mapError .ofCall
  (⟨completion.map (fun _ => none), [], none⟩, reached)

def observeNativeModuleBody (space : Namespace) (context : CallContext)
    (body : Core.Closure.Executor.Body ⟨1, 0, 0⟩) : Effect × Heap :=
  observeNativeModuleBodyWith space context (callbackSession space context.heap) body

abbrev observeLocalImport := observeNativeModuleBody

/-- A checked module loop mutates an ordinary dictionary or list, never
its captured builtins dictionary. Module writes still shadow the base
lookup on every linked step. -/
def observeLiveModuleLoop (space : Namespace) (context : CallContext)
    (body : Core.Closure.Executor.Body ⟨1, 0, 0⟩) : Effect × Heap :=
  let session := callbackSession space context.heap
  let (live, observe) := match context.frameBuiltins with
    | none => (session, observeDirectCall space)
    | some object =>
      let globals name := (capturedNativeRead space context.heap object name).toOption.bind ordinaryValue?
      ({ session with globals }, observeDirectCallWith (capturedCallbackError space object))
  let invocation := prepareNativeModuleBody live body
  let (result, heap) := observe (invocation.runPrefix context.table context.fuel).2.state
  let completion := (result.bind fun observation => observation.result.mapError .ofCall).map fun _ => none
  finishGlobalWrites space (⟨completion, [], none⟩, heap)

def classStatementBuilder (space : Namespace) (context : CallContext) : Core.Closure.Class.Builder :=
  match context.frameBuiltins with
  | none => classBuilder space
  | some object =>
    match context.heap.namespaceDictionaryEntries? object with
    | none => .unsupported
    | some entries =>
      match Core.Module.Dictionary.namespaceLookup entries (Core.Closure.Class.attributeKey "__build_class__") with
      | none => .missing
      | some .buildClass => .stock
      | some (.atom _) => .nonCallable
      | some _ => .unsupported

def observeClassSuiteInstance (space : Namespace) (context : CallContext)
    (plan : ClassSuiteInstance.Plan) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  let session := { moduleSession live context with classBuilder := classStatementBuilder live context }
  let outcome := ClassSuiteInstance.run (DecoratedDefinition.ordinaryRunner context.table) session context.fuel
    (fun heap => ({ session with heap }).readLiveName) plan
  let (value, calls, reached) := decorationReadback live context outcome
  finishGlobalWrites live (⟨value.map (fun cls => some (plan.name, cls)), calls, none⟩, reached)

def observeDescriptor (space : Namespace) (context : CallContext)
    (run : DecoratedDefinition.Runner → Core.Module.Functions.Session → Nat →
      EStateM.Result DecoratedDefinition.Stop DecoratedDefinition.Reached Unit) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  let session := moduleSession live context
  let outcome := run (DecoratedDefinition.ordinaryRunner context.table) session context.fuel
  let projected : EStateM.Result DecoratedDefinition.Stop DecoratedDefinition.Reached Core.Closure.Value :=
    match outcome with
    | .ok _ reached => .ok .none reached
    | .error failure reached => .error failure reached
  let (value, calls, reached) := decorationReadback live context projected
  finishGlobalWrites live (⟨value.map (fun _ => none), calls, none⟩, reached)

def observeClassCellBody (space : Namespace) (context : CallContext) (plan : ClassCell.Build) : Effect × Heap :=
  if context.fuel == 0 then (⟨.error .directCallFuelExhausted, [], none⟩, context.heap)
  else
    let live := applyGlobalWrites space context.heap
    let session := moduleSession live context
    match ClassCell.install (classStatementBuilder live context) session.globals context.heap plan with
    | .error failure heap => (⟨.error (membershipFailure failure), [], none⟩, heap)
    | .ok cls heap => (⟨.ok (some (plan.name, seededValue cls)), [], none⟩, heap)

/-- A linked method with one explicit named base resolves that base in the
captured frame, not the separately supplied stock namespace. The builder
still precedes the base lookup; a class with no explicit base does not read
`object`. The unary stock type assertion uses the same checked evaluator as
Ordinary, with reached captured reads. -/
def observeClassBody (space : Namespace) (context : CallContext)
    (body : Core.Closure.Executor.Body ⟨1, 0, 0⟩) : Effect × Heap :=
  let fallback := fun _ : Unit => observeNativeModuleBody space context body
  let heap := context.heap
  let cutoff := (⟨.error .directCallFuelExhausted, [], none⟩, heap)
  if context.fuel == 0 then cutoff else
  match context.frameBuiltins, body with
  | some object, .defineClass _ plan _ =>
    match plan.bases, plan.method with
    | [.single (.readGlobal base)], some _ =>
      let builder := classStatementBuilder space context
      let session := { callbackSession space heap with classBuilder := builder }
      if builder == .missing then observeNativeModuleBodyWith space context session body else
        match capturedNativeRead space heap object base with
        | .error (.raised error) =>
          if context.fuel < 2 then cutoff else (⟨.error (.raised error), [], none⟩, heap)
        | .error failure => (⟨.error failure, [], none⟩, heap)
        | .ok value =>
          match ordinaryValue? value with
          | none => (⟨.error .unsupported, [], none⟩, heap)
          | some saved =>
            let resolved := { session with globals := fun name => if name == base then some saved else session.globals name }
            observeNativeModuleBodyWith space context resolved body
    | _, _ => fallback ()
  | some object, .assert (.stockTypeNe (.global callee) (.global actual) (.global expected)) (.ret (.literal .none)) =>
    let native (name : String) : Except Core.Closure.Failure Core.Closure.Value := do
      match capturedNativeRead space heap object name with
      | .ok value => (ordinaryValue? value).elim (.error .unsupportedPreparedCall) .ok
      | .error (.raised (.runtime error)) => throw (.defined error)
      | .error _ => throw .unsupportedPreparedCall
    let checked := Core.Closure.Executor.evalStockTypeNeWith heap native callee actual expected
    let completion := match checked with
      | .ok (.bool true) => if context.fuel < 3 then .error .directCallFuelExhausted else .ok none
      | .ok (.bool false) =>
        if context.fuel < 2 then .error .directCallFuelExhausted
        else .error (.ofCall (callbackError space .assertionError))
      | .error (.defined error) =>
        if context.fuel < 2 then .error .directCallFuelExhausted else .error (.ofCall (callbackError space error))
      | _ => .error (.directCallFault .unsupportedPreparedCall)
    (⟨completion, [], none⟩, heap)
  | _, _ => fallback ()

/-- Keep the statement's header and prepared namespace path unchanged.
Each entered hook uses the reached heap and the captured lookup, if present,
rather than the stock projection used by the module statement. -/
def runPreparedClass (space : Namespace) (context : CallContext)
    (plan : Core.Closure.Executor.ClassStatement.Plan) :
    Core.Closure.Executor.ClassStatement.Reached Heap Core.Closure.Value :=
  let moduleLookup := (callbackSession space context.heap).globals
  let builder := classStatementBuilder space context
  let fuel := Core.Closure.Executor.ClassStatement.hookFuel
  match context.frameBuiltins with
  | none => Core.Closure.Executor.ClassStatement.run context.table moduleLookup builder plan fuel context.heap
  | some _ =>
    let invoke : Core.Closure.Executor.ClassStatement.Invoke Heap := fun phase budget heap body =>
      Core.Closure.Executor.ClassStatement.invokeOrdinary context.table
        (generatorGlobals space { context with heap }) phase budget heap body
    Core.Closure.Executor.ClassStatement.runWith .ordinary invoke context.table moduleLookup builder plan fuel context.heap

def observeClassStatement (space : Namespace) (context : CallContext)
    (plan : Core.Closure.Executor.ClassStatement.Plan) : Effect × Heap :=
  let (events, result) := runPreparedClass space context plan
  match result with
  | .ok value heap => (⟨.ok (some (plan.destination, seededValue value)), [], none⟩, heap)
  | .error (.rejected phase (.defined error)) heap =>
    let live := applyGlobalWrites space heap
    -- Header rejection has no invocation events. The prepared body also
    -- retains its old lookup; only hook failures use captured readback.
    let failure := match context.frameBuiltins with
      | some object =>
        if !events.isEmpty && phase != .body then capturedCallbackError live object heap error
        else callbackError live error
      | none => callbackError live error
    (⟨.error (.ofCall failure), [], none⟩, heap)
  | .error _ heap => (⟨.error .unsupported, [], none⟩, heap)

def observeModuleEvaluation (space : Namespace) (heap : Heap) (action : ModuleEvaluation) :
    Effect × Heap :=
  let globals name := (space.lookupGlobal name).bind ordinaryValue?
  let frame : Core.Closure.Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  match action.operand.prepareIn globals heap frame with
  | .ok value reached =>
    (⟨(acceptCall action.destination (seededValue value) reached).mapError .ofCall, [], none⟩, reached)
  | .error (.defined error) reached => (⟨.error (.ofCall (callbackError space error)), [], none⟩, reached)
  | .error _ reached => (⟨.error .unsupported, [], none⟩, reached)

def observeFlatListAction (space : Namespace) (context : CallContext) (action : ModuleEvaluation) : Effect × Heap :=
  match action.operand with
  | .explicitRangeList inputs =>
    let (result, calls, reached) := observeRangeList space context.heap
      (Core.Closure.Executor.prepareExplicitRangeList context.heap (readRangeArgument space context) inputs)
    (⟨result.bind (fun value => (acceptCall action.destination value reached).mapError .ofCall), calls, none⟩, reached)
  | _ => observeModuleEvaluation space context.heap action

/-- In this single-call body, the first resume carries the actual lambda
result, independently of whether the following comparison succeeds. An
argument or binding failure has no entry/resume pair and no receipt. -/
def immediateLambdaReceipt (classify : Core.Closure.RuntimeError → Failure) :
    List Core.Closure.Executor.Event → List CallEvent
  | .enter (.function _) :: .resume returned :: _ =>
    [⟨"<lambda>", ⟨(returned.map seededValue).mapError classify, none⟩⟩]
  | _ => []

def observeImmediateLambdaAssertion (space : Namespace) (context : CallContext)
    (fn : Core.Module.Functions.TopFunction) (arguments : List Core.Module.Functions.Operand)
    (expected : Core.Module.Functions.Operand) : Effect × Heap :=
  let live := applyGlobalWrites space context.heap
  match collectorSession? live context with
  | none => (⟨.error .unsupported, [], none⟩, context.heap)
  | some session =>
    let invocation := prepareImmediateLambdaAssertion session fn arguments expected
    let (events, ended) := invocation.runPrefix context.table context.fuel
    let classify := collectorError live context
    let (outcome, heap) := observeDirectCallWith classify ended.state
    let completion := do
      let observed ← outcome
      let test ← observed.result.mapError ModuleFailure.ofCall
      (assertTruthAs true test heap).mapError ModuleFailure.ofCall
      return none
    (⟨completion, immediateLambdaReceipt (classify heap) events, none⟩, heap)

def observeTextAssertion (space : Namespace) (heap : Heap) :
    TextAssertion.Plan → Effect × Heap
  | .discard call => observeModuleEvaluation space heap ⟨.discard, call⟩
  | .assertion test message =>
    let globals name := (space.lookupGlobal name).bind ordinaryValue?
    let frame : Core.Closure.Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let ops := Core.Closure.Executor.tryOperations globals
    match Core.Closure.Try.step ops none (heap, frame) (.assert (TextAssertion.checkedTruth test) message) with
    | .ok () reached => (⟨.ok none, [], none⟩, reached.1)
    | .error (.defined error) reached =>
      (⟨.error (.ofCall (callbackError space error)), [], none⟩, reached.1)
    | .error _ reached => (⟨.error .unsupported, [], none⟩, reached.1)

/-- The newly checked message site uses the actual frame lookup and the same
assertion step as the ordinary invocation. There is no call or receipt. -/
def observeListTupleAssertion (space : Namespace) (context : CallContext)
    (test left right : TextAssertion.Input) : Effect × Heap :=
  match collectorSession? space context with
  | none => (⟨.error .unsupported, [], none⟩, context.heap)
  | some session =>
    let frame : Core.Closure.Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let ops := Core.Closure.Executor.tryOperations session.globals
    let action := Core.Closure.Try.Action.assert (TextAssertion.checkedTruth test) (some (.listPairTuple left right))
    match Core.Closure.Try.step ops none (session.heap, frame) action with
    | .ok () reached => (⟨.ok none, [], none⟩, reached.1)
    | .error (.defined error) reached =>
      (⟨.error (.ofCall (collectorError space context reached.1 error)), [], none⟩, reached.1)
    | .error _ reached => (⟨.error .unsupported, [], none⟩, reached.1)

def observeListSliceAssertion (space : Namespace) (context : CallContext)
    (plan : Core.Closure.ListSlice.Chain) : Effect × Heap :=
  match collectorSession? space context with
  | none => (⟨.error .unsupported, [], none⟩, context.heap)
  | some session =>
    let frame : Core.Closure.Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let ops := Core.Closure.Executor.tryOperations session.globals
    let action := Core.Closure.Try.Action.assert (TextAssertion.checkedTruth (.flatListSliceChain plan)) none
    match Core.Closure.Try.step ops none (session.heap, frame) action with
    | .ok () reached => (⟨.ok none, [], none⟩, reached.1)
    | .error (.defined error) reached =>
      (⟨.error (.ofCall (collectorError space context reached.1 error)), [], none⟩, reached.1)
    | .error _ reached => (⟨.error .unsupported, [], none⟩, reached.1)

def observeIdentityListAssertion (space : Namespace) (context : CallContext)
    (plan : Core.Closure.Executor.IdentityList.Assertion) : Effect × Heap := Id.run do
  let live := applyGlobalWrites space context.heap
  let name := plan.source.name
  let source := readIndexedReceiver live context name
  let .ok saved := source | return (⟨source.map (fun _ => none), [], none⟩, context.heap)
  let some value := ordinaryValue? saved | return (⟨.error .unsupported, [], none⟩, context.heap)
  let settle (calls : List CallEvent) : EStateM.Result Core.Closure.Failure Heap Unit → Effect × Heap
    | .ok () heap => (⟨.ok none, calls, none⟩, heap)
    | .error (.defined error) heap => (⟨.error (.ofCall (callbackError live error)), calls, none⟩, heap)
    | .error _ heap => (⟨.error .unsupported, calls, none⟩, heap)
  let prepared := Core.Closure.Executor.IdentityList.applySource .ordinary context.heap plan.source value
  let calls := match plan.source, value, prepared with
    | .nullary _, .generatorFunction _, .ok result _ => [⟨name, ⟨.ok (seededValue result), none⟩⟩]
    | .nullary _, .generatorFunction _, .error failure _ => [⟨name, ⟨observeNativeValue (.error failure), none⟩⟩]
    | _, _, _ => []
  match prepared with
  | .error failure heap => return settle calls (.error failure heap)
  | .ok source heap =>
    return settle calls (Core.Closure.Executor.IdentityList.check .ordinary
      (generatorGlobals live context) context.table plan.expected source heap)

def observeIdentityListCall (space : Namespace) (context : CallContext)
    (plan : Core.Closure.Executor.IdentityList.EqualityCall) : Effect × Heap := Id.run do
  let read name : EStateM ModuleFailure Heap Value := fun heap =>
    match readIndexedReceiver (applyGlobalWrites space heap) { context with heap } name with
    | .ok value => .ok value heap
    | .error error => .error error heap
  let globals := generatorGlobals (applyGlobalWrites space context.heap) context
  let fault : Core.Closure.Failure → ModuleFailure
    | .defined error => .ofCall (callbackError space error)
    | _ => .unsupported
  match plan.prepare .ordinary globals context.table read ordinaryValue? fault context.heap with
  | .error error reached => return (⟨.error error, [], none⟩, reached)
  | .ok (callee, left, right) reached =>
    let some target := ordinaryValue? callee | return (⟨.error .unsupported, [], none⟩, reached)
    let some first := ordinaryValue? left | return (⟨.error .unsupported, [], none⟩, reached)
    let result := Core.Closure.Executor.IdentityList.EqualityCall.invoke reached target first right
    match target, result with
    | .assertEqualHelper, .ok _ | .assertEqualHelper, .error (.defined _) =>
      let name := Core.Closure.Executor.IdentityList.EqualityCall.callee
      return (acceptObservation .discard name ⟨observeNativeValue result, none⟩ reached, reached)
    | _, _ => return (⟨result.mapError fault |>.map (fun _ => none), [], none⟩, reached)

/-- The outer lookup owns the captured namespace and precedes even
construction of the lambda. The inner call is observed only after actual
preparation and the checked executor run. -/
def observeKeywordCollector (space : Namespace) (context : CallContext)
    (consumer : KeywordCollector.Consumer) (fn : Core.Module.Functions.TopFunction)
    (inputs : List (String × Core.Module.Dictionary.Argument)) : Effect × Heap := Id.run do
  let live := applyGlobalWrites space context.heap
  let saved ← match consumer with
    | .bind _ => pure none
    | .call name _ =>
      match readIndexedReceiver live context name with
      | .error failure => return (⟨.error failure, [], none⟩, context.heap)
      | .ok outer => pure (some outer)
  let session := { callbackSession live context.heap with globals := generatorGlobals live context }
  let fault : Core.Closure.Failure → ModuleFailure
    | .defined error => .ofCall (callbackError live error)
    | _ => .unsupported
  match prepareKeywordCollector context.table session fn inputs
      (fun heap name => readRangeArgument space { context with heap } name) with
  | .error error heap => return (⟨.error (fault error), [], none⟩, heap)
  | .ok invocation _ =>
    let reached := (invocation.runPrefix context.table context.fuel).2.state
    let (value, calls, heap) := argumentObservation "<lambda>" (match context.frameBuiltins with
      | none => observeDirectCall live reached
      | some object => observeDirectCallWith (capturedCallbackError live object) reached)
    let object ← match value with
      | .ok (.dictionary object) => pure object
      | .ok _ => return (⟨.error .unsupported, calls, none⟩, heap)
      | .error error => return (⟨.error error, calls, none⟩, heap)
    match consumer, saved with
    | .bind name, none => return (⟨.ok (some (name, .dictionary object)), calls, none⟩, heap)
    | .call name display, some target =>
      let (expected, after) := heap.materializeDictionary display
      let some selected := ordinaryValue? target | return (⟨.error .unsupported, calls, none⟩, after)
      let checked := Core.Closure.Executor.IdentityList.EqualityCall.invoke after selected
        (.dictionary object) (.dictionary expected)
      match selected, checked with
      | .assertEqualHelper, .ok _ | .assertEqualHelper, .error (.defined _) =>
        let effect := acceptObservation .discard name ⟨observeNativeValue checked, none⟩ after
        return ({ effect with calls := calls ++ effect.calls }, after)
      | _, _ => return (⟨checked.mapError fault |>.map (fun _ => none), calls, none⟩, after)
    | _, _ => return (⟨.error .unsupported, calls, none⟩, heap)

def mappingPreparationFailure (space : Namespace) : Core.Closure.Failure → ModuleFailure
  | .defined error => .ofCall (callbackError space error)
  | _ => .unsupported

def observeDecoration (space : Namespace) (context : CallContext) (name : String)
    (target : Core.Module.Functions.TopFunction) (decorators : List DecoratedDefinition.Operand)
    (retainModule : Bool := false) : Effect × Heap :=
  let session := { callbackSession space context.heap with globals := generatorGlobals space context }
  let read heap key : Except Core.Closure.Failure (Option Core.Closure.Value) :=
    match readIndexedReceiver (applyGlobalWrites space heap) { context with heap } key with
    | .ok value => .ok (ordinaryValue? value)
    | .error (.raised (.runtime error)) => .error (.defined error)
    | .error _ => .error .unsupportedPreparedCall
  let lookup := if retainModule then
    some fun heap => Core.Module.Functions.lookupReachedModule heap (moduleGlobals space) "__name__"
    else none
  let outcome := DecoratedDefinition.run context.table (DecoratedDefinition.ordinaryRunner context.table)
    session (min 128 context.fuel) target decorators read lookup
  let (result, calls, reached) := decorationReadback space context outcome
  finishGlobalWrites space (⟨result.map (fun value => some (name, value)), calls, none⟩, reached)

def observeClassMethodAttribute (space : Namespace) (context : CallContext) (read : Attribute) :
    Except ModuleFailure Core.Closure.Value := do
  let .global receiver := read.receiver | throw .unsupported
  let selected ← readRangeArgument space context receiver |>.mapError fun
    | .defined error => .ofCall (decorationError space context context.heap error)
    | _ => .unsupported
  Core.Closure.ClassMethod.selectGet context.heap selected |>.mapError fun
    | .defined error => .ofCall (decorationError space context context.heap error)
    | _ => .unsupported

/-- Reuse argument observers after the saved accessor has been selected.
Name reads use the same frame-owned lookup as the receiver, including after
an earlier actual has changed a live global. -/
def observeClassMethodActuals (space : Namespace) (context : CallContext) :
    List Argument → Except ModuleFailure (List Value) × List CallEvent × Heap
  | [] => (.ok [], [], context.heap)
  | argument :: rest =>
    let live := applyGlobalWrites space context.heap
    let (value, calls, reached) := match argument with
      | .scalar (.readGlobal name) => (readIndexedReceiver live context name, [], context.heap)
      | _ => observeArgumentIn live context argument
    match value with
    | .error error => (.error error, calls, reached)
    | .ok value =>
      let (tail, later, final) := observeClassMethodActuals space { context with heap := reached } rest
      (tail.map (value :: ·), calls ++ later, final)

/-- Settle the accessor before deciding how its returned method is consumed.
The native getter itself does not issue a linked receipt. -/
def observeClassMethodBinding (space : Namespace) (context : CallContext)
    (read : Attribute) (arguments : List Argument) :
    Except ModuleFailure Core.Closure.BoundClassMethod × List CallEvent × Heap :=
  match observeClassMethodAttribute space context read with
  | .error error => (.error error, [], context.heap)
  | .ok (.classMethodAccess (.getter wrapper)) =>
    let (values, calls, heap) := observeClassMethodActuals space context arguments
    match values with
    | .error error => (.error error, calls, heap)
    | .ok values =>
      match values.mapM ordinaryValue? with
      | none => (.error .unsupported, calls, heap)
      | some arguments =>
        match Core.Closure.Executor.invokeClassMethodGet .ordinary heap wrapper arguments with
        | .ok (.classMethodAccess (.bound method)) reached => (.ok method, calls, reached)
        | .error (.defined error) reached => (.error (.ofCall (decorationError space context reached error)), calls, reached)
        | .ok _ reached | .error _ reached => (.error .unsupported, calls, reached)
  | .ok _ => (.error .unsupported, [], context.heap)

def observeClassMethodGet (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (read : Attribute) (arguments : List Argument) : Effect × Heap :=
  let (value, calls, heap) := observeClassMethodBinding space context read arguments
  let outcome := value.bind fun method =>
    (acceptCall destination (.classMethodAccess (.bound method)) heap).mapError .ofCall
  (⟨outcome, calls, none⟩, heap)

/-- Use the returned method and reached heap; do not reopen the receiver
lookup or manufacture an entry for either preparation phase. -/
def observeClassMethodChain (space : Namespace) (context : CallContext)
    (read : Attribute) (arguments : List Argument) : Effect × Heap :=
  let (value, calls, heap) := observeClassMethodBinding space context read arguments
  match value with
  | .error error => (⟨.error error, calls, none⟩, heap)
  | .ok method =>
    let label := match read.receiver with
      | .global name => name ++ "." ++ read.field ++ "()"
      | .display _ => read.field ++ "()"
    let (invoked, reached) := observeBoundClassMethod space { context with heap } .discard label method
    ({ invoked with calls := calls ++ invoked.calls }, reached)

/-- A numeric assertion may enter the live final decoration result through
ordinary dispatch, not the lexical target discarded during application.
Keep frame-owned builtins for the body and for exception delivery. -/
def observeDecoratedAssertion? (space : Namespace) (context : CallContext)
    (plan : CallAssertionPlan) : Option (Effect × Heap) := do
  unless !context.decorated.isEmpty && escapedNumericAssertion plan do none
  let .call name [] := plan.call | none
  let .ok (.function fn) := readIndexedReceiver (applyGlobalWrites space context.heap) context name | none
  unless fn ∈ context.decorated do none
  let session := { callbackSession space context.heap with globals := generatorGlobals space context }
  let outcome := DecoratedDefinition.invoke (DecoratedDefinition.ordinaryRunner context.table)
    session (min 128 context.fuel) name (.function fn) []
    ⟨context.heap, [], []⟩
  return settleCallAssertion space context plan (decorationReadback space context outcome)

def observeFixedKeywordCollector (space : Namespace) (context : CallContext)
    (site : FixedKeywordCollector.CallSite) : Effect × Heap := Id.run do
  let live := applyGlobalWrites space context.heap
  let outer ← match site.target with
    | .store _ | .assertNone => pure none
    | .check helper expected => match readIndexedReceiver live context helper with
      | .error error => return (⟨.error error, [], none⟩, context.heap)
      | .ok value => pure (some (helper, value, expected))
  let selected ← match readIndexedReceiver live context site.callee with
    | .error error => return (⟨.error error, [], none⟩, context.heap)
    | .ok selected => pure selected
  let session := { callbackSession live context.heap with globals := generatorGlobals live context }
  match prepareFixedKeywordCollector context.table session (ordinaryValue? selected) site.inputs
      (readRangeArgument space context) with
  | .error error heap => return (⟨.error (mappingPreparationFailure live error), [], none⟩, heap)
  | .ok invocation _ =>
    let reached := (invocation.runPrefix context.table context.fuel).2.state
    let observed := match context.frameBuiltins with
      | none => observeDirectCall live reached
      | some object => observeDirectCallWith (capturedCallbackError live object) reached
    match observed with
    | (.error error, heap) => return (⟨.error error, [], none⟩, heap)
    | (.ok result, heap) =>
      match site.target, outer with
      | .store destination, _ => return (acceptObservation (.bindGlobal destination) site.callee result heap, heap)
      | .assertNone, _ => return settlePositionalNoneObservation site.callee (.ok result, heap)
      | .check .., some (name, saved, expected) =>
        let inner := acceptObservation .discard site.callee result heap
        let .ok value := result.result | return (inner, heap)
        let some helper := ordinaryValue? saved | return ({ inner with binding := .error .unsupported }, heap)
        let some actual := ordinaryValue? value | return ({ inner with binding := .error .unsupported }, heap)
        let checked := invokeCollectorEquality heap helper actual expected
        match helper, checked with
        | .assertEqualHelper, .ok _ | .assertEqualHelper, .error (.defined _) =>
          let final := acceptObservation .discard name ⟨observeNativeValue checked, none⟩ heap
          return ({ final with calls := inner.calls ++ final.calls }, heap)
        | _, _ =>
          return ({ inner with binding := checked.mapError (mappingPreparationFailure live) |>.map (fun _ => none) }, heap)
      | .check .., none => return (⟨.error .unsupported, [], none⟩, heap)

def observeMappingTupleIndex (space : Namespace) (context : CallContext)
    (site : FixedKeywordCollector.Indexed) : Effect × Heap := Id.run do
  let live := applyGlobalWrites space context.heap
  let target ← match readIndexedReceiver live context site.callee with
    | .error error => return (⟨.error error, [], none⟩, context.heap)
    | .ok value => pure value
  let prepared : Except ModuleFailure (Core.Closure.Value × Core.Closure.Value × Heap) := do
    let source ← readIndexedReceiver live context site.receiver
    let some receiver := ordinaryValue? source | throw .unsupported
    (mappingIndexValues context.heap receiver site).mapError (mappingPreparationFailure live)
  let (left, right, heap) ← match prepared with
    | .error error => return (⟨.error error, [], none⟩, context.heap)
    | .ok result => pure result
  let some selected := ordinaryValue? target | return (⟨.error .unsupported, [], none⟩, heap)
  let checked := invokeMappingIndexEquality heap selected left right site.expected
  match selected, checked with
  | .assertEqualHelper, .ok _ | .assertEqualHelper, .error (.defined _) =>
    return (acceptObservation .discard site.callee ⟨observeNativeValue checked, none⟩ heap, heap)
  | _, _ => return (⟨checked.mapError (mappingPreparationFailure live) |>.map (fun _ => none), [], none⟩, heap)

def observeListIdentityGuard {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (guard : ListIdentity.Guard scope) : Effect × Heap :=
  match collectorSession? space context with
  | none => (⟨.error .unsupported, [], none⟩, context.heap)
  | some session =>
    match guard.execute session.globals Run.raiseValue Run.raiseText? session.heap with
    | .ok () reached => (⟨.ok none, [], none⟩, reached)
    | .error (.defined error) reached =>
      (⟨.error (.ofCall (collectorError space context reached error)), [], none⟩, reached)
    | .error _ reached => (⟨.error .unsupported, [], none⟩, reached)

def settleTryCall (before : TryReached) (space : Namespace) (recordEscape : Bool)
    (item : Effect) (heap : Heap) (recordTuple := false) : ExceptionalTry.Outcome TryReached ModuleFailure :=
  let (item, heap) := finishGlobalWrites space (item, heap)
  let reached := item.reachedNamespace space
  let rest := { before with globals := reached.moduleGlobals, heap, calls := before.calls ++ item.calls }
  match item.binding with
  | .error error => ⟨rest, .error error⟩
  | .ok binding =>
    let escaped := match recordEscape, binding with
      | true, some (_, .function closure) => closure :: rest.escaped
      | true, some (_, .functionTuple first tail) => first :: (tail ++ rest.escaped)
      | _, _ => rest.escaped
    let escaped := if recordTuple then item.returnedFunctions ++ escaped else escaped
    ⟨{ rest with globals := (applyBinding reached binding).moduleGlobals, escaped }, .ok ()⟩

def protectedStarredSignature {layout : Core.Closure.Layout}
    (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body layout) : Bool :=
  !definition.collectPositionals && definition.savedPositionals.isNone && definition.keywordCollector.isNone

/-- Only the pre-entry scalar failure is shared. In particular neither an
iterable spread nor a linked body is dispatched by this bridge. -/
def protectedStarredFailure (space : Namespace) (context : CallContext) (callee : String)
    (spread : Sum String Core.Module.Value) : ModuleFailure :=
  match readStarredName space context.heap callee with
  | .error failure => failure
  | .ok selected =>
    let readSpread := spread.elim (readStarredName space context.heap) (fun actual => .ok (some (embed actual)))
    match readSpread with
    | .error failure => failure
    | .ok actual =>
      match selected, actual with
      | some (.function closure), some argument =>
        if closure ∈ context.published then
          match protectedStarredNonListWith context.table protectedStarredSignature (.function closure) argument with
          | .raised error => .raised (.runtime error)
          | .codeFault (.missingCode key) => .directCallFault (.missingCode key)
          | .codeFault (.layoutMismatch expected actual) => .directCallFault (.layoutMismatch expected actual)
          | _ => .unsupported
        else .unsupported
      | _, _ => .unsupported

/-- The probe may replay only pure operand preparation. Everything else,
including compound arguments with effects, uses the old adapter untouched. -/
def protectedArityOperand : Core.Module.Functions.Operand → Bool
  | .literal (.int _) | .readGlobal _ => true
  | _ => false

def protectedArityOperands (arguments : List Core.Module.Functions.Operand) : Bool :=
  decide (arguments.length ≤ 3) && arguments.all protectedArityOperand

def exactArityActual : Core.Closure.Value → Bool
  | .int _ => true
  | _ => false

def prepareProtectedArityInputs (session : Core.Module.Functions.Session) (name : String)
    (arguments : List Core.Module.Functions.Operand) :
    EStateM.Result Core.Closure.Failure Heap (Core.Closure.Value × List Core.Closure.Value) :=
  let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  Core.Closure.Executor.evalCallIn session.globals session.heap frame (.readGlobal name) (arguments.map (·.lower))

/-- Bind only an already prepared mismatch. The fixed nullary slice takes
one actual; other admitted signatures have one to three slots. The ordinary
binder checks the actual descriptor's capture witnesses before reporting arity. -/
def protectedArityFailure (table : Core.Closure.Executor.CodeTable) (closure : Function)
    (arguments : List Core.Closure.Value) (heap : Heap) : Option ModuleFailure :=
  match Core.Closure.Dispatch.resolve table closure.code with
  | .error (.missingCode key) => some (.directCallFault (.missingCode key))
  | .error (.layoutMismatch expected actual) => some (.directCallFault (.layoutMismatch expected actual))
  | .error _ => none
  | .ok definition =>
    let slots := definition.parameters.slots.length
    if protectedStarredSignature definition && decide (0 < slots ∨ arguments.length = 1) &&
        decide (slots ≤ 3) && arguments.length != slots then
      match Core.Closure.Dispatch.bindDefinition closure definition arguments heap with
      | .error (.defined (.positionalArity expected actual)) => some (.raised (.runtime (.positionalArity expected actual)))
      | .error (.danglingCell identity) => some (.directCallFault (.danglingCell identity))
      | _ => none
    else none

/-- Refuse to change the existing route unless the reached descriptor and
all actual operands admit this failure-only probe. The operand evaluator
resolves the callee first and reads arguments left to right. -/
def prepareProtectedArityFailure? (space : Namespace) (context : CallContext) (name : String)
    (arguments : List Core.Module.Functions.Operand) : Option (ModuleFailure × Heap) :=
  if protectedArityOperands arguments then
    match prepareProtectedArityInputs (callbackSession space context.heap) name arguments with
    | .ok (.function closure, actuals) reached =>
      if closure ∈ context.published ∧ actuals.all exactArityActual then
        (protectedArityFailure context.table closure actuals reached).map (·, reached)
      else none
    | _ => none
  else none

def keywordPreparationFailure : Completion → ModuleFailure
  | .raised (.unexpectedKeyword closure keyword) => .raised (.runtime (.unexpectedKeyword closure keyword))
  | .codeFault (.missingCode key) => .directCallFault (.missingCode key)
  | .codeFault (.layoutMismatch expected actual) => .directCallFault (.layoutMismatch expected actual)
  | .executorFault (.danglingCell identity) => .directCallFault (.danglingCell identity)
  | _ => .unsupported

/-- Read both pure operands in order before checking the same-run ledger.
Only an exact integer actual and the existing Ordinary exact-nullary
rejection are admitted. No invocation or call observation is constructed. -/
def protectedKeywordFailure (space : Namespace) (context : CallContext) (callee keyword : String)
    (input : Sum String Int) : ModuleFailure :=
  let read := readStarredName space context.heap
  match read callee with
  | .error failure => failure
  | .ok selected =>
    match input.elim read (fun value => .ok (some (.int value))) with
    | .error failure => failure
    | .ok (some (.int _)) =>
      match selected with
      | some (.function closure) =>
        if closure ∈ context.published then
          keywordPreparationFailure (rejectNullaryKeyword context.table context.heap keyword (.function closure))
        else .unsupported
      | _ => .unsupported
    | .ok _ => .unsupported

/-- Read the selected frame's live names and distinguish an actual miss
from a selected value outside the model. No ambient fallback. -/
def tupleForScalar {value : Type} (space : Namespace) (context : CallContext)
    (read : Core.Module.Functions.Session → Except Completion value) : Except Completion value := do
  let some session := collectorSession? space context | throw .scalarProfile
  (read session).mapError fun
    | .raised error => match collectorError space context context.heap error with
      | .raised _ => .raised error
      | .unsupported => .scalarProfile
    | completion => completion

def tupleForFailure : Completion → ModuleFailure
  | .raised error => .raised (.runtime error)
  | .assertionError => .raised (.assertionError .empty)
  | _ => .unsupported

def tryCallLeaf {scope : Scope} (space : Namespace) (context : CallContext) (liveFrame : Bool)
    (enter : TryReached → Option ModuleFailure → ExceptionalTry.Plan (TryStep scope) →
      ExceptionalTry.Outcome TryReached ModuleFailure)
    (inactiveBody : Bool) (active : Option ModuleFailure) (before : TryReached) :
    TryStep scope → ExceptionalTry.Outcome TryReached ModuleFailure :=
  let current := before.namespaceIn space
  let context := { context with heap := before.heap, escaped := before.escaped }
  fun
  | .localImport body =>
    let (item, heap) := observeLocalImport current context body
    settleTryCall before current false item heap
  | .plain action =>
    match exceptionalStep before.heap current action with
    | .ok next => ⟨{ before with globals := next.moduleGlobals }, .ok ()⟩
    | .error error => ⟨before, .error error⟩
  | .augment update =>
    match tupleForScalar current context (fun session =>
        tupleForAugment session update.binding update.operator update.delta) with
    | .ok value => ⟨{ before with globals := (current.bindGlobal update.binding.val (.int value)).moduleGlobals }, .ok ()⟩
    | .error failure => ⟨before, .error (tupleForFailure failure)⟩
  | .guarded .. => ⟨before, .error .unsupported⟩
  | .assertContext test =>
    let globals name := (current.lookupGlobal name).bind ordinaryValue?
    let observed := readContextIdentity before.heap globals test
    match observed with
    | .ok true => ⟨before, .ok ()⟩
    | .ok false => ⟨before, .error (.raised (.assertionError .empty))⟩
    | .error (.defined error) => ⟨before, .error (.ofCall (callbackError current error))⟩
    | .error _ => ⟨before, .error .unsupported⟩
  | .sequenceRead destination read =>
    let (item, heap) := observeSequenceRead current before.heap destination read
    settleTryCall before current false item heap
  | .evaluateList action =>
    let (item, reached) := observeFlatListAction current context action
    settleTryCall before current false item reached
  | .textAssertion plan =>
    let (item, reached) := observeTextAssertion current before.heap plan
    settleTryCall before current false item reached
  | .sequenceUnpack plan =>
    let (item, reached) := observeUnpack current context plan
    settleTryCall before current false item reached (recordTuple := true)
  | .itemMutation operation =>
    let (item, reached) := observeItemMutation current context operation
    settleTryCall before current false item reached
  | .enter plan => enter before active plan
  | .reraise => ⟨before, .error (active.getD (.raised (.runtime .noActiveException)))⟩
  | .assertCall plan =>
    let (item, heap) := observeCallAssertionIn current context plan
    let globals name := (current.lookupGlobal name).bind ordinaryValue?
    match item.binding with
    | .error (.raised (.runtime error)) =>
      let (raised, reached) := recordFreshStop (inactiveBody && active.isNone && directExhaustion before.heap globals plan) heap error
      settleTryCall before current false { item with binding := .error (.raised (.runtime raised)) } reached
    | _ => settleTryCall before current false item heap
  | .starredDiscard callee spread =>
    let failure := protectedStarredFailure current context callee spread
    settleTryCall before current false ⟨.error failure, [], none⟩ before.heap
  | .keywordDiscard callee keyword input =>
    if inactiveBody && active.isNone then
      let failure := protectedKeywordFailure current context callee keyword input
      settleTryCall before current false ⟨.error failure, [], none⟩ before.heap
    else ⟨before, .error .unsupported⟩
  | .flat destination name arguments =>
    let rejected := match destination with
      | .discard => if inactiveBody && active.isNone then prepareProtectedArityFailure? current context name arguments else none
      | _ => none
    match rejected with
    | some (failure, reached) => settleTryCall before current false ⟨.error failure, [], none⟩ reached
    | none =>
      let (item, heap) := observeFlatCallIn current context destination name arguments
      settleTryCall before current true item heap
  | .nested destination name arguments =>
    let (item, heap) := match liveFrame, context.frameBuiltins, destination, arguments with
      | true, some object, .discard, [.scalar (.literal (.text message))] =>
        match capturedNativeRead (applyGlobalWrites current before.heap) before.heap object name with
        | .ok callee => observeRemainingCallIn current context .discard name callee [] [.scalar (.literal (.text message))]
        | .error failure => (⟨.error failure, [], none⟩, before.heap)
      | _, _, _, _ => observeNestedCallIn current context destination name arguments
    settleTryCall before current false item heap

def tryCallStepIn {scope : Scope} (space : Namespace) (context : CallContext) (liveFrame : Bool)
    (enter : TryReached → Option ModuleFailure → ExceptionalTry.Plan (TryStep scope) →
      ExceptionalTry.Outcome TryReached ModuleFailure)
    (inactiveBody : Bool) (active : Option ModuleFailure) (before : TryReached) :
    TryStep scope → ExceptionalTry.Outcome TryReached ModuleFailure
  | .guarded test selected =>
    match tupleForScalar (before.namespaceIn space) { context with heap := before.heap }
        (fun session => protectedNameGuard session test) with
    | .ok true => tryCallLeaf space context liveFrame enter inactiveBody active before selected
    | .ok false => ⟨before, .ok ()⟩
    | .error failure => ⟨before, .error (tupleForFailure failure)⟩
  | leaf => tryCallLeaf space context liveFrame enter inactiveBody active before leaf

abbrev tryCallStep {scope : Scope} (space : Namespace) (context : CallContext) :=
  tryCallStepIn (scope := scope) space context false

def finishTryPlan {scope : Scope} (space : Namespace)
    (step : Bool → Option ModuleFailure → TryReached → TryStep scope → ExceptionalTry.Outcome TryReached ModuleFailure)
    (inherited : Option ModuleFailure) (body : ExceptionalTry.Outcome TryReached ModuleFailure)
    (plan : ExceptionalTry.Plan (TryStep scope)) (faultBuiltins : Option Core.Module.Dictionary.Object := none) :
    ExceptionalTry.Outcome TryReached ModuleFailure :=
  let operations : ExceptionalTry.HandlerOperations TryReached ModuleFailure :=
    { testClass := fun before =>
        match faultBuiltins with
        | none => matchHandler (before.namespaceIn space)
        | some object => matchCapturedHandler (before.namespaceIn space) before.heap object
      bindCaught := fun before name pending =>
        (bindCaught (before.namespaceIn space) name pending).map
          (fun reached => { before with globals := reached.moduleGlobals })
      unbind := fun before name =>
        { before with globals := ((before.namespaceIn space).unbindGlobal name).moduleGlobals } }
  let suite active := ExceptionalTry.runReachedSuite (step false (active.orElse fun _ => inherited))
  let pending := ExceptionalTry.afterBodyWith suite ModuleFailure.isPythonError operations body plan.handlers plan.otherwise
  let active := match pending.completion with
    | .ok () => none
    | .error failure => some failure
  ExceptionalTry.runCleanup (suite active) ModuleFailure.isPythonError pending plan.cleanup

def closedHandlerItems (items : List Core.Closure.GlobalTupleItem) : Bool :=
  items.all fun
    | .literal _ => true
    | _ => false

/-- Classify a checked first indexed operation without evaluating it. In
particular, the named receiver must already be a live module binding, not a
value supplied by the ambient builtin table. No overload is selected here. -/
def indexedHandlerOrigin? {scope : Scope} (space : Namespace) (heap : Heap) :
    TryStep scope → Option Core.Closure.ExceptionClass :=
  let lookup name := Core.Module.SeededCall.lookupBinding (applyGlobalWrites space heap).moduleGlobals name
  let bounded (index : Int) : Bool := decide (index.natAbs ≤ 64)
  fun
  | .sequenceRead _ ⟨.list items, .literal (.int index)⟩
  | .sequenceRead _ ⟨.tuple items, .literal (.int index)⟩ =>
    if bounded index && closedHandlerItems items then some .indexError else none
  | .sequenceRead _ ⟨.global name, .literal (.text _)⟩ =>
    match lookup name with
    | some (.dictionary object) => (heap.dictionaryEntries? object).map (fun _ => .keyError)
    | _ => none
  | .itemMutation (.store (.scalar (.literal _)) (.scalar (.readGlobal name)) (.scalar (.literal (.int index)))) =>
    match lookup name with
    | some (.flatList object) => if bounded index then (heap.flatListContents? object).map (fun _ => .indexError) else none
    | _ => none
  | _ => none

/-- Only a closed, bounded RHS selects the stock unpack filter path. A
literal non-iterable can deliver `TypeError`; a closed sequence can deliver
`ValueError` from arity checking. This does not evaluate or unpack the RHS. -/
def unpackHandlerOrigin? (plan : SequenceUnpack Argument) : Option Core.Closure.ExceptionClass := do
  guard (plan.names.length ≤ 8)
  match plan.source with
  | .scalar (.literal value) =>
    (Core.Closure.Executor.nonIterableSetOperandName? value).map (fun _ => .typeError)
  | .argumentTuple items | .flatListDisplay items =>
    if items.length ≤ 8 && closedHandlerItems items then some .valueError else none
  | _ => none

def firstHandlerOrigin? {scope : Scope} (space : Namespace) (heap : Heap) :
    TryStep scope → Option Core.Closure.ExceptionClass
  | .sequenceUnpack plan => unpackHandlerOrigin? plan
  | step => indexedHandlerOrigin? space heap step

def runTryPlan {scope : Scope} (space : Namespace)
    (step : Bool → Option ModuleFailure → TryReached → TryStep scope → ExceptionalTry.Outcome TryReached ModuleFailure)
    (inherited : Option ModuleFailure) (initial : TryReached)
    (plan : ExceptionalTry.Plan (TryStep scope)) (frameBuiltins : Option Core.Module.Dictionary.Object := none) :
    ExceptionalTry.Outcome TryReached ModuleFailure :=
  let execute := step true inherited
  let finish body capture := finishTryPlan space step inherited body plan capture
  match frameBuiltins, plan.body with
  | some object, first :: rest =>
    match firstHandlerOrigin? (initial.namespaceIn space) initial.heap first with
    | none => finish (ExceptionalTry.runReachedSuite execute initial plan.body) none
    | some expected =>
      let reached := execute initial first
      match reached.completion with
      | .ok () => finish (ExceptionalTry.runReachedSuite execute reached.reached rest) none
      | .error (.raised raised) =>
        finish reached (if raised.classify = expected then some object else none)
      | .error _ => finish reached none
  | _, _ => finish (ExceptionalTry.runReachedSuite execute initial plan.body) none

def planHasStep {action : Type} (test : action → Bool) (plan : ExceptionalTry.Plan action) : Bool :=
  plan.body.any test || plan.otherwise.any test || plan.cleanup.any test || plan.handlers.any fun
    | .named _ body _ | .bare body => body.any test

def liveNamePlan {scope : Scope} (plan : ExceptionalTry.Plan (TryStep scope)) : Bool :=
  let direct : TryStep scope → Bool := fun | .augment _ | .guarded .. => true | _ => false
  planHasStep (fun | .enter nested => planHasStep direct nested | step => direct step) plan

/-- A live-name protected plan uses the same frame for filter lookup as
for the checked reads, even if the update itself is in an arm or cleanup.
Legacy-only plans keep their original fault provenance rules. -/
def runLiveNameTryPlan {scope : Scope} (space : Namespace)
    (steps : Bool → Bool → Option ModuleFailure → TryReached → TryStep scope → ExceptionalTry.Outcome TryReached ModuleFailure)
    (inherited : Option ModuleFailure) (initial : TryReached) (plan : ExceptionalTry.Plan (TryStep scope))
    (frameBuiltins : Option Core.Module.Dictionary.Object) : ExceptionalTry.Outcome TryReached ModuleFailure :=
  if liveNamePlan plan then
    let step := steps true
    let body := ExceptionalTry.runReachedSuite (step true inherited) initial plan.body
    finishTryPlan space step inherited body plan frameBuiltins
  else runTryPlan space (steps false) inherited initial plan frameBuiltins

def tryPlanStepIn {scope : Scope} (space : Namespace) (context : CallContext) (liveFrame : Bool) :=
  tryCallStepIn (scope := scope) space context liveFrame (fun before active nested =>
    runLiveNameTryPlan space (fun live => tryCallStepIn space context live
      (fun state _ _ => ⟨state, .error .unsupported⟩)) active before nested context.frameBuiltins)

abbrev tryPlanStep {scope : Scope} (space : Namespace) (context : CallContext) :=
  tryPlanStepIn (scope := scope) space context false

def runTryCalls {scope : Scope} (space : Namespace) (context : CallContext)
    (plan : ExceptionalTry.Plan (TryStep scope)) : ExceptionalTry.Outcome TryReached ModuleFailure :=
  runLiveNameTryPlan space (tryPlanStepIn space context) none ⟨space.moduleGlobals, context.heap, context.escaped, []⟩ plan
    context.frameBuiltins

/-- Entering the adjacent protected body changes no live binding. Only the
first body statement can spend the witness; residual body, arms and cleanup
run the original stepper with no adjacency privilege. -/
def runTryCallsAdjacent {scope : Scope} (space : Namespace) (context : CallContext)
    (plan : ExceptionalTry.Plan (TryStep scope)) (adjacent : Option AdjacentPublication) :
    ExceptionalTry.Outcome TryReached ModuleFailure :=
  match adjacent with
  | none => runTryCalls space context plan
  | some publication =>
    match observeAdjacentTuple? space context publication (.tryCalls plan) with
    | none => runTryCalls space context plan
    | some (item, heap) =>
      let initial : TryReached := ⟨space.moduleGlobals, context.heap, context.escaped, []⟩
      let live := liveNamePlan plan
      let step := tryPlanStepIn space context live
      let first := settleTryCall initial space false item heap
      let body := match first.completion with
        | .error _ => first
        | .ok () => ExceptionalTry.runReachedSuite (step true none) first.reached plan.body.tail
      finishTryPlan space step none body plan (if live then context.frameBuiltins else none)

def seededTupleForLiveOps (scope : Scope) (context : CallContext) :
    Core.Control.BoundedFor.Operations (TupleFor.Target scope) (TupleFor.Atom scope) (TupleFor.Test scope)
      (Namespace × Heap) Completion where
  bind := fun (space, heap) binding value => (space.bindGlobal binding.val (.int value), heap)
  perform := fun (space, heap) action =>
    let context := { context with heap }
    match action with
    | .assign binding operand =>
      (tupleForScalar space context (fun session => tupleForAssignment session operand)).map fun value =>
        (space.bindGlobal binding.val (.int value), heap)
    | .assignText binding value => .ok (space.bindGlobal binding.val (.text value), heap)
    | .subtract binding left right =>
      (tupleForScalar space context (fun session => tupleForDifference session left right)).map fun value =>
        (space.bindGlobal binding.val (.int value), heap)
    | .augment binding op delta =>
      (tupleForScalar space context (fun session => tupleForAugment session binding op delta)).map fun value =>
        (space.bindGlobal binding.val (.int value), heap)
    | .appendInt receiver operand =>
      (tupleForScalar space context (fun session => tupleForAppend session receiver operand)).map (space, ·)
    | .assertion test => do
      if ← tupleForScalar space context (fun session => tupleForTest session test) then return (space, heap)
      else throw .assertionError
    | .raiseName operand =>
      (tupleForScalar space context (fun session => tupleForRaiseName session operand)).map fun _ => (space, heap)
  decide := fun (space, heap) test => tupleForScalar space { context with heap } (fun session => tupleForTest session test)
  matchError := fun (space, heap) error filter =>
    tupleForScalar space { context with heap } (fun session => Run.matchHandler session error filter.val)
  deliverable := Completion.isPythonError
  inactiveRaise := .raised .noActiveException
  invalidExit := .scalarProfile

/-- Scalar-only client retained for callers that carry only the module names.
A heap-writing atom needs the live client and is never projected away here. -/
def seededTupleForOps (scope : Scope) (context : CallContext) :
    Core.Control.BoundedFor.Operations (TupleFor.Target scope) (TupleFor.Atom scope) (TupleFor.Test scope)
      Namespace Completion :=
  let live := seededTupleForLiveOps scope context
  { bind := fun space binding value => (live.bind (space, context.heap) binding value).1
    perform := fun space action => match action with
      | .appendInt .. => .error .scalarProfile
      | _ => (live.perform (space, context.heap) action).map Prod.fst
    decide := fun space test => live.decide (space, context.heap) test
    matchError := fun space error filter => live.matchError (space, context.heap) error filter
    deliverable := live.deliverable
    inactiveRaise := live.inactiveRaise
    invalidExit := live.invalidExit }

def observeTupleFor {scope : Scope} (space : Namespace) (context : CallContext)
    (progress : TupleFor.Progress scope Completion) : Effect × Heap :=
  let (reached, outcome) := Core.Control.BoundedFor.runPrefix (seededTupleForLiveOps scope context)
    context.fuel (applyGlobalWrites space context.heap, context.heap.clearGlobalWrites) progress
  let completion := (outcome.mapError tupleForFailure).bind fun
    | none => .ok none
    | some _ => .error .tupleForFuelExhausted
  (⟨completion, [], some reached.1.moduleGlobals⟩, reached.2)

/-- Share reached binding and receipt rules between live-name and checked
field calls. Preparation failures never reach the executor. -/
def observeLiveCall (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) :
    Except Core.Closure.Failure Core.Module.Functions.Invocation → Effect × Heap
  | .error failure => (⟨.error (membershipFailure failure), [], none⟩, context.heap)
  | .ok invocation =>
    let (events, reached) := invocation.runPrefix context.table context.fuel
    let (observed, heap) := match context.frameBuiltins with
      | none => observeDirectCall space reached.state
      | some object => observeDirectCallWith (capturedCallbackError space object) reached.state
    finishGlobalWrites space <| match observed with
    | .ok answer =>
      -- A delivered binder error is terminal, but it did not enter a frame.
      let effect := acceptObservation destination name answer heap
      let entered := events.any fun | .enter _ => true | _ => false
      let invoked := entered || answer.result.isOk || (match answer.result with
        | .error (.raised (.assertionError _)) => true
        | _ => false)
      (if invoked then effect else { effect with calls := [] }, heap)
    | .error error => (⟨.error error, [], none⟩, heap)

def effect {scope : Scope} (space : Namespace) (context : CallContext) (instruction : Instruction scope)
    (lists : ListHeap := .empty) : Effect × Heap :=
  match instruction with
  | .localImport body => finishGlobalWrites space (observeNativeModuleBody space context body)
  | .classBody body => finishGlobalWrites space (observeClassBody space context body)
  | .preparedClass plan => finishGlobalWrites space (observeClassStatement space context plan)
  | .scalar action => (⟨scalarBinding space context.heap action, [], none⟩, context.heap)
  | .tupleFor progress => observeTupleFor space context progress
  | .liveModuleLoop body => observeLiveModuleLoop space context body
  | .truthRaise plan =>
    let checked := TruthRaise.run context.heap (readTruthRaiseName space context) plan
    let settled := checked.mapError fun
      | .defined error => ModuleFailure.raised (.runtime error)
      | _ => .unsupported
    (⟨settled.map (fun _ => none), [], none⟩, context.heap)
  | .proxyMembership plan =>
    let result := match ProxyMembership.test context.heap (readRangeArgument space context) plan with
      | .ok true => .ok none
      | .ok false => .error (.raised (.assertionError .empty))
      | .error (.defined error) => .error (.raised (.runtime error))
      | .error _ => .error .unsupported
    (⟨result, [], none⟩, context.heap)
  | .ownMembership plan =>
    let result := (ProxyMembership.runNamed context.heap (readRangeArgument space context) plan).mapError membershipFailure
    (⟨result.map (fun _ => none), [], none⟩, context.heap)
  | .constructMembership plan => observeConstructMembership space context plan
  | .linkedOrder plan => observeLinkedOrder space context plan
  | .linkedIndex plan => observeLinkedIndex space context plan
  | .classSuiteInstance plan => observeClassSuiteInstance space context plan
  | .descriptorStore plan => observeDescriptor space context fun runner session fuel =>
    LinkedDescriptor.runStore runner session fuel plan
  | .descriptorSet plan allowPlain => observeDescriptor space context fun runner session fuel =>
    LinkedDescriptor.runSet runner session fuel plan allowPlain
  | .classFieldStore plan => observeDescriptor space context fun runner session fuel =>
    LinkedDescriptor.runClassFieldStore runner session fuel plan
  | .descriptorFieldComparison plan => observeDescriptor space context fun runner session fuel =>
    LinkedDescriptor.runFieldComparison runner session fuel plan
  | .descriptorAssertRead plan => observeDescriptor space context fun runner session fuel =>
    LinkedDescriptor.runAssertRead runner session fuel plan
  | .classCellBody plan => observeClassCellBody space context plan
  | .callClassCell site => observeClassCellCall space context site
  | .methodFreevars test =>
    let live := applyGlobalWrites space context.heap
    let session := moduleSession live context
    let answer := MethodFreevars.run context.table context.heap session.readLiveName test
    let settled := answer.mapError fun
      | .assertion => ModuleFailure.raised (.assertionError .empty)
      | .receiver failure => membershipFailure failure
      | .metadata failure => .codeMetadataFault failure
    (⟨settled.map (fun _ => none), [], none⟩, context.heap)
  | .exceptionalTry plan =>
    let outcome := runExceptionalTry space plan context.heap
    (⟨outcome.completion.map (fun _ => none), [], some outcome.reached.moduleGlobals⟩, context.heap)
  | .tryCalls plan =>
    let outcome := runTryCalls space context plan
    (⟨outcome.completion.map (fun _ => none), outcome.reached.calls, some outcome.reached.globals⟩,
      outcome.reached.heap)
  | .bindIdentityGenerator name stop => observeIdentityGeneratorBinding space context name stop
  | .assertIdentityList plan => finishGlobalWrites space (observeIdentityListAssertion space context plan)
  | .callIdentityList plan => finishGlobalWrites space (observeIdentityListCall space context plan)
  | .callKeywordCollector consumer fn inputs =>
    finishGlobalWrites space (observeKeywordCollector space context consumer fn inputs)
  | .assertImmediateLambda fn arguments expected =>
    finishGlobalWrites space (observeImmediateLambdaAssertion space context fn arguments expected)
  | .readInlineFunctionActual site fn =>
    finishGlobalWrites space (observeInlineFunctionActual space context site fn)
  | .callFixedKeywordCollector site => finishGlobalWrites space (observeFixedKeywordCollector space context site)
  | .checkMappingTupleIndex site => finishGlobalWrites space (observeMappingTupleIndex space context site)
  | .bindText name value => (⟨.ok (some (name, .text value)), [], none⟩, context.heap)
  | .bindDictionary name display =>
    let (object, heap) := context.heap.materializeDictionary display
    (⟨.ok (some (name, .dictionary object)), [], none⟩, heap)
  | .bindComputedDictionary name items => observeComputedDictionary space context name items
  | .augAssign name op right trackTuple => observeAugmentedAssignment space context name op right trackTuple
  | .textAssertion (.assertion test (some (.listPairTuple left right))) =>
    observeListTupleAssertion space context test left right
  | .textAssertion (.assertion (.flatListSliceChain plan) none) => observeListSliceAssertion space context plan
  | .textAssertion plan => observeTextAssertion space context.heap plan
  | .sequenceUnpack plan => finishGlobalWrites space (observeTopLevelUnpack space context plan)
  | .itemMutation operation => finishGlobalWrites space (observeItemMutation space context operation)
  | .evaluateList action => observeFlatListAction space context action
  | .starredResidual plan =>
    match prepareResidualWith .ordinary context.heap plan with
    | .ok writes heap =>
      let reached := writes.foldl (fun heap (name, value) => heap.writeGlobal name value) heap
      finishGlobalWrites space (⟨.ok none, [], none⟩, reached)
    | .error (.defined error) heap => (⟨.error (.ofCall (callbackError space error)), [], none⟩, heap)
    | .error _ heap => (⟨.error .unsupported, [], none⟩, heap)
  | .sequenceRead destination read => observeSequenceRead space context.heap destination read
  | .readDictionary name test =>
    let event := observeDictionaryGet space context.heap test
    (acceptObservation (.bindGlobal name) event.callee event.observation, context.heap)
  | .clearDictionary target call =>
    let destination := target.elim .discard Core.Module.Functions.Destination.bindGlobal
    let result := Core.Closure.clearDictionary context.heap (fun name => (space.lookupGlobal name).map Value.dictionaryRead) call
    let heap := result.toOption.getD context.heap
    let observed : Result := (result.map fun _ => .none).mapError dictionaryFailure
    (acceptObservation destination (call.receiver ++ ".clear") ⟨observed, none⟩, heap)
  | .bindTuple name items trackClosed =>
    match Core.Module.SeededCall.evalTupleContents space items with
    | .error error => (⟨.error (.ofCall error), [], none⟩, context.heap)
    | .ok contents =>
      let (value, reached) := context.heap.materializeModuleTuple items contents trackClosed
      (⟨.ok (some (name, seededValue value)), [], none⟩, reached)
  | .assertNot operand => (assertOperand space operand false context.heap, context.heap)
  | .assertCall plan => finishGlobalWrites space <| match observeDecoratedAssertion? space context plan with
    | some outcome => outcome
    | none => observeCallAssertionIn space context plan true
  | .assertStarredListNone callee spread => finishGlobalWrites space (observeStarredListIn space context callee spread)
  | .assertPositionalNone callee actuals => finishGlobalWrites space (observePositionalNoneIn space context callee actuals)
  | .assertChainedMessage test message => finishGlobalWrites space (observeChainedMessageIn space context test message)
  | .assertIntegerBuiltin test => (assertIntegerBuiltin space test, context.heap)
  | .assertBoolIdentity test => (assertBoolIdentity space test, context.heap)
  | .assertListConstruction test => ((evaluateListConstruction space lists test).effect, context.heap)
  | .assertTupleChain test =>
    (⟨((checkTupleChain space test).map fun _ => none).mapError ModuleFailure.ofCall, [], none⟩, context.heap)
  | .listIdentityGuard guard => observeListIdentityGuard space context guard
  | .textSliceGuard test =>
    (⟨((checkTextSliceGuard space test).map fun _ => none).mapError ModuleFailure.ofCall, [], none⟩, context.heap)
  | .keywordTuple site => unselectedKeywordEffect space context site
  | .deleteGlobal name =>
    let live := applyGlobalWrites space context.heap
    match deleteModuleName live name with
    | .ok remaining => (⟨.ok none, [], some remaining.moduleGlobals⟩, context.heap.clearGlobalWrites)
    | .error error => (⟨.error error, [], some live.moduleGlobals⟩, context.heap.clearGlobalWrites)
  | .bindLiveName destination source =>
    let live := applyGlobalWrites space context.heap
    let value := (readIndexedReceiver live context source).bind fun value =>
      (exactModuleValue value).mapError (fun _ => ModuleFailure.unsupported) |>.map fun _ => some (destination, value)
    (⟨value, [], some live.moduleGlobals⟩, context.heap.clearGlobalWrites)
  | .checkDoc plan =>
    let live := applyGlobalWrites space context.heap
    let session := moduleSession live context
    match LiteralDoc.run context.heap session.readLiveName plan with
    | .ok () => finishGlobalWrites live (⟨.ok none, [], none⟩, context.heap)
    | .error failure => finishGlobalWrites live (⟨.error (membershipFailure failure), [], none⟩, context.heap)
  | .functionModule plan =>
    let result := FunctionModule.run context.heap (readRangeArgument space context) plan
    (⟨(result.map (Option.map fun (name, value) => (name, seededValue value))).mapError
      (mappingPreparationFailure space), [], none⟩, context.heap)
  | .assertVarNames receiver needle =>
    (⟨(checkVarNames space context.table receiver needle).map fun _ => none, [], none⟩, context.heap)
  | .assertCodeMetadata field receiver needle =>
    (⟨(checkCodeMetadata space context.table field receiver needle).map fun _ => none, [], none⟩, context.heap)
  | .publishGenerator name definition => (⟨.ok (some (name, .generatorFunction definition)), [], none⟩, context.heap)
  | .publishKeywordCollector name function =>
    match Core.Closure.Dispatch.resolve context.table function.ref with
    | .error fault => (⟨.error (.publicationFault fault), [], none⟩, context.heap)
    | .ok _ =>
      let live := applyGlobalWrites space context.heap
      let qualifier := match Core.Module.SeededCall.lookupBinding live.moduleGlobals "__name__" with
        | none => some ""
        | some value => (ordinaryValue? value).bind
            (fun value => Core.Closure.Executor.KeywordSpread.definitionPrefix (some value))
      let heap := Core.Closure.Executor.KeywordSpread.recordOwner context.heap function.ref qualifier
      (⟨.ok (some (name, .function function.closure)), [], none⟩, heap)
  | .decorate name target decorators => observeDecoration space context name target decorators
  | .decorateFunctionModule name target decorators => observeDecoration space context name target decorators true
  | .publishFunctionModule name function =>
    match Core.Closure.Dispatch.resolve context.table function.ref with
    | .error error => (⟨.error (.publicationFault error), [], none⟩, context.heap)
    | .ok definition =>
      if definition.savedPositionals.isSome && !(savedDiscardProfile definition || savedCollectorProfile definition) then
        (⟨.error .unsupported, [], none⟩, context.heap)
      else
        match Core.Module.Functions.lookupReachedModule context.heap (moduleGlobals space) "__name__" with
        | .error failure => (⟨.error (mappingPreparationFailure space failure), [], none⟩, context.heap)
        | .ok saved =>
          let (closure, heap) := Core.Closure.FunctionModule.capture context.heap function.closure saved
          (⟨.ok (some (name, .function closure)), [], none⟩, heap)
  | .publishDoc name function doc =>
    match Core.Closure.Dispatch.resolve context.table function.ref with
    | .error error => (⟨.error (.publicationFault error), [], none⟩, context.heap)
    | .ok _ =>
      let (closure, heap) := LiteralDoc.capture context.heap function.closure doc
      (⟨.ok (some (name, .function closure)), [], none⟩, heap)
  | .publishOwnAttributes name function =>
    match Core.Closure.Dispatch.resolve context.table function.ref with
    | .error error => (⟨.error (.publicationFault error), [], none⟩, context.heap)
    | .ok definition =>
      if definition.savedPositionals.isSome && !(savedDiscardProfile definition || savedCollectorProfile definition) then
        (⟨.error .unsupported, [], none⟩, context.heap)
      else
        let (fn, heap) := Core.Closure.FunctionAttributes.create context.heap function.closure
        (⟨.ok (some (name, .function fn)), [], none⟩, heap)
  | .functionAttributeStore plan =>
    let live := applyGlobalWrites space context.heap
    let session := moduleSession live context
    match FunctionAttributeStore.run context.heap session.readLiveName plan with
    | .ok heap => finishGlobalWrites live (⟨.ok none, [], none⟩, heap)
    | .error failure => finishGlobalWrites live (⟨.error (membershipFailure failure), [], none⟩, context.heap)
  | .publish name function =>
    let binding := match Core.Closure.Dispatch.resolve context.table function.ref with
      | .error error => .error (.publicationFault error)
      | .ok definition =>
        if definition.savedPositionals.isSome && !(savedDiscardProfile definition || savedCollectorProfile definition) then
          .error .unsupported
        else .ok (some (name, .function function.closure))
    (⟨binding, [], none⟩, context.heap)
  | .callModuleResult target callee =>
    finishGlobalWrites space (match observeModuleFunctionReturn? space context target callee with
      | some observed => observed
      | none => observeModuleFlatCallIn space context (.bindGlobal target) callee [])
  | .call destination name arguments =>
    finishGlobalWrites space (observeModuleFlatCallIn space context destination name arguments)
  | .callLivePair destination name left right =>
    observeLiveCall space context destination name
      (prepareLivePair (moduleSession space context) destination name left right)
  | .callLiveFields destination name actuals =>
    observeLiveCall space context destination name
      (prepareLiveCall (moduleSession space context) destination name actuals)
  | .callTupleIdentity destination name test =>
    finishGlobalWrites space (observeTupleIdentityCall space context destination name test context.frameBuiltins.isNone)
  | .callTupleFromListDisplay destination contents outer =>
    (observeTupleFromListDisplayCall space context destination contents outer lists).1
  | .callListDisplay destination name display =>
    (observeListDisplayCall space context destination name display lists).1
  | .adjacentKeywordDiscard name value =>
    finishGlobalWrites space <| match invokeAdjacentKeywordDiscard space context name value with
    | (.ok observed, heap) => (acceptObservation .discard name observed, heap)
    | (.error error, heap) => (⟨.error error, [], none⟩, heap)
  | .nestedCall destination name arguments =>
    finishGlobalWrites space (observeModuleNestedCallIn space context destination name arguments)
  | .chainedCall destination factory inputs arguments =>
    finishGlobalWrites space (observeChainedCallIn space context destination factory inputs arguments)
  | .bindSetAlgebra name op left right =>
    let (result, calls, heap) := observeSetAlgebra space context op left right
    finishGlobalWrites space (⟨result.map (fun value => some (name, value)), calls, none⟩, heap)
  | .bindClosure .. => (⟨.error .unsupported, [], none⟩, context.heap)
  | .bindAttribute name read =>
    let (result, heap) := resolveAttribute space context.heap read
    (⟨result.map (fun value => some (name, value)), [], none⟩, heap)
  | .classMethodChain read arguments =>
    finishGlobalWrites space (observeClassMethodChain space context read arguments)
  | .attributeCall destination read arguments =>
    if read.field == Core.Closure.ClassMethod.getAttribute then
      finishGlobalWrites space (observeClassMethodGet space context destination read arguments)
    else match resolveAttribute space context.heap read with
    | (.ok callee, heap) => finishGlobalWrites space (observeRemainingCallIn space { context with heap } destination read.name callee [] arguments)
    | (.error error, heap) => (⟨.error error, [], none⟩, heap)

structure Observation where
  residual : Namespace
  completion : Except ModuleFailure Unit
  calls : List CallEvent
  heap : Heap
  lists : ListHeap

def effectWithLists {scope : Scope} (space : Namespace) (context : CallContext)
    (instruction : Instruction scope) (lists : ListHeap) : (Effect × Heap) × ListHeap :=
  match instruction with
  | .assertListConstruction test =>
    let outcome := evaluateListConstruction space lists test
    ((outcome.effect, context.heap), outcome.lists)
  | .callTupleFromListDisplay destination contents outer =>
    let (outcome, reached) := observeTupleFromListDisplayCall space context destination contents outer lists
    (finishGlobalWrites space outcome, reached)
  | .callListDisplay destination name display =>
    let (outcome, reached) := observeListDisplayCall space context destination name display lists
    (finishGlobalWrites space outcome, reached)
  | instruction => (effect space context instruction lists, lists)

/-- Only a settled call may retain the original witness; check the raw
executor state before publishing and clearing its writes. -/
def settleAdjacentCallback (space : Namespace) (globals : Core.Closure.Executor.GlobalLookup)
    (witness : AdjacentPublication) (outer : String) (selected : SelectedCallback.Selected)
    (state : Core.Closure.Executor.State) : AdjacentCallResult :=
  let expectation : Expectation := ⟨selected.expected, selected.diagnostic.elim .empty .text⟩
  let (observed, heap) := observeCallback space expectation state
  let (effect, retained) := match observed with
    | .ok result =>
      (acceptObservation .discard outer result heap,
        if result.result.isOk && selected.retainsPublication globals state then some witness else none)
    | .error error => (⟨.error error, [], none⟩, none)
  ⟨finishGlobalWrites space (effect, heap), retained⟩

def observeAdjacentCallbackResult? {scope : Scope} (space : Namespace) (context : CallContext)
    (adjacent : Option AdjacentPublication) (instruction : Instruction scope) : Option AdjacentCallResult := do
  let witness ← adjacent
  let site ← SelectedCallback.Site.check? witness.name instruction
  unless witness.closure ∈ context.savedPublished ∧ witness.closure ∉ context.published do none
  let current := applyGlobalWrites space context.heap
  let session := callbackSession space context.heap
  let (lookup, session, captured) ← match context.frameBuiltins with
    | none => some (SelectedTupleEquality.seededLookup current, session, false)
    | some object => do
      let .ok definition := Core.Closure.Dispatch.resolve context.table witness.closure.code | none
      unless site.outer == "___assertRaises" && SelectedTupleEquality.returnProfile definition do none
      let lookup := match context.heap.namespaceDictionaryEntries? object with
        | some entries => capturedKeywordLookup space context.heap entries
        | none => fun _ => .error .unsupported
      some (lookup, { session with globals := fun name => (lookup name).toOption, classBuilder := .missing }, true)
  let fallback := if captured then some ⟨capturedKeywordRefusal space context .unsupported, none⟩ else none
  let outer := lookup site.outer
  let .ok (.assertRaisesHelper diagnostic) := outer | match outer with
    | .error stop => if captured then some ⟨capturedKeywordRefusal space context stop, none⟩ else none
    | .ok _ => fallback
  match SelectedCallback.select lookup context.table witness.closure site diagnostic with
  | .error stop =>
    if captured then return ⟨capturedKeywordRefusal space context stop, none⟩
    else return ⟨finishGlobalWrites space (⟨.error (stop.seededFailure current context.heap), [], none⟩, context.heap), none⟩
  | .ok selected =>
    let state := (Core.Closure.Executor.runPrefixWith context.table session.globals session.classBuilder context.fuel
      (.running context.heap SelectedTupleEquality.callerFrame selected.body [])).2
    return settleAdjacentCallback space session.globals witness site.outer selected state

def observeAdjacentCallback? {scope : Scope} (space : Namespace) (context : CallContext)
    (adjacent : Option AdjacentPublication) (instruction : Instruction scope) : Option (Effect × Heap) :=
  (observeAdjacentCallbackResult? space context adjacent instruction).map (·.outcome)

@[simp] theorem observeAdjacentCallback_none {scope : Scope} (space : Namespace) (context : CallContext)
    (instruction : Instruction scope) : observeAdjacentCallback? space context none instruction = none := rfl

/-- Settle reached effects before choosing whether to continue.
A compound instruction can carry several completed writes through a failure. -/
def runInstructionsIn {scope : Scope} (space : Namespace) (context : CallContext)
    (instructions : List (Instruction scope)) (lists : ListHeap := .empty)
    (adjacent : Option AdjacentPublication := none) : Observation :=
  match instructions with
  | [] => ⟨space, .ok (), [], context.heap, lists⟩
  | .tryCalls plan :: rest =>
    let outcome := runTryCallsAdjacent space context plan adjacent
    let reached := outcome.reached
    let residual := reached.namespaceIn space
    match outcome.completion with
    | .error error => ⟨residual, .error error, reached.calls, reached.heap, lists⟩
    | .ok () =>
      let tail := runInstructionsIn residual { context with heap := reached.heap, escaped := reached.escaped } rest lists
      { tail with calls := reached.calls ++ tail.calls }
  | instruction :: rest =>
    let pending := match adjacent with
      | none => none
      | some publication =>
        (observeAdjacentTupleResult? space context publication instruction).orElse fun _ =>
          (observeCapturedKeyword? space context publication instruction).orElse fun _ =>
            (observeCapturedPositionalTuple? space context publication instruction).orElse fun _ =>
              observeAdjacentCallbackResult? space context adjacent instruction
    let ((item, heap), updatedLists) := match pending with
      | none => effectWithLists space context instruction lists
      | some observed => (observed.outcome, lists)
    let reached := item.reachedNamespace space
    match item.binding with
    | .error error => ⟨reached, .error error, item.calls, heap, updatedLists⟩
    | .ok binding =>
      let updated := applyBinding reached binding
      let recorded := match instruction with
        | .publish _ function => context.recordPublication function
        | .publishDoc _ function _ | .publishOwnAttributes _ function | .publishFunctionModule _ function => match binding with
          | some (_, .function closure) => context.recordPublication function closure
          | _ => context
        | .decorate .. | .decorateFunctionModule .. => match binding with
          | some (_, .function fn) => { context with decorated := fn :: context.decorated }
          | _ => context
        | _ => context
      let escaped := match instruction, binding with
        | .call (.bindGlobal _) _ _, some (_, .function closure)
        | .callModuleResult .., some (_, .function closure) => closure :: context.escaped
        | .call (.bindGlobal _) _ _, some (_, .functionTuple first tail) => first :: (tail ++ context.escaped)
        | .sequenceUnpack _, _ => item.returnedFunctions ++ context.escaped
        | _, _ => context.escaped
      let next := match instruction, binding with
        | .publish name _, some (_, .function closure)
        | .publishDoc name _ _, some (_, .function closure)
        | .publishOwnAttributes name _, some (_, .function closure)
        | .publishFunctionModule name _, some (_, .function closure) => some (⟨name, closure⟩ : AdjacentPublication)
        | _, _ => carriedAdjacent? pending rest
      let tail := runInstructionsIn updated { recorded with heap, escaped } rest updatedLists next
      { tail with calls := item.calls ++ tail.calls }

def runInstructions {scope : Scope} (space : Namespace) (instructions : List (Instruction scope))
    (table : CodeTable := fun _ => none) (heap : Heap := .empty) (callbackFuel : Nat := 1000)
    (lists : ListHeap := .empty)
    (frameBuiltins : Option Core.Module.Dictionary.Object := none) : Observation :=
  runInstructionsIn space { table, heap, fuel := callbackFuel, frameBuiltins } instructions lists

/-- Seeded execution starts from the same compiled instruction stream as
ordinary module execution. The caller supplies the namespace explicitly. -/
def run {source : Source.Module} (space : Namespace) (compiled : Compiled source)
    (heap : Heap := .empty) (callbackFuel : Nat := 1000) (lists : ListHeap := .empty) : Observation :=
  runInstructions space compiled.instructions compiled.table heap callbackFuel lists

/-- Source entry with an explicitly captured frame builtins object. The
object must already be present in the initial heap. -/
def runWithFrameBuiltins {source : Source.Module} (space : Namespace) (compiled : Compiled source)
    (heap : Heap) (builtins : Core.Module.Dictionary.Object)
    (callbackFuel : Nat := 1000) (lists : ListHeap := .empty) : Observation :=
  runInstructions space compiled.instructions compiled.table heap callbackFuel lists (some builtins)

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
