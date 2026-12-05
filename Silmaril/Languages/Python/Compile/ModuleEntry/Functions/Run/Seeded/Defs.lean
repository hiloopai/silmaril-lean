module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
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
  | .boundMethod _ | .tupleIterator _ | .listIterator _ | .boundIteratorNext _ | .boundDictionary .. => true
  | .returnedTuple items => !items.isEmpty
  | .functionTuple .. => true
  | .exceptionTypeTuple classes => !classes.isEmpty
  | .updateSequence value => !value.items.isEmpty
  | .tupleObject object => !object.contents.isEmpty
  | .dictionary object => (Core.Closure.Value.dictionary object).truth heap
  | .dictionaryViewData .. | .stockSetData _ | .nestedListData .. | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .tupleIteratorData _ | .listIteratorData _ => false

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
  | callbackFault (fault : Fault)
  | callbackFuelExhausted
  | directCallFault (fault : Fault)
  | directCallFuelExhausted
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
  | .returnedTuple items => some (.tuple items)
  | .functionTuple first rest => some (.functionTuple first rest)
  | .tupleObject object => some (.tupleObject object)
  | .dictionary object => some (.dictionary object)
  | .dictionaryData entries => some (.dictionaryData entries)
  | .namespaceDictionaryData entries => some (.namespaceDictionaryData entries)
  | .linkedInstanceData .. | .tupleIteratorData _ | .listIteratorData _ => none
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
  | .tuple items => .returnedTuple items
  | .functionTuple first rest => .functionTuple first rest
  | .tupleObject object => .tupleObject object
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

def callbackSession (space : Namespace) (heap : Heap) : Core.Module.Functions.Session :=
  ⟨fun name => (space.lookupGlobal name).bind ordinaryValue?, heap, .empty, classBuilder space⟩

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
def observeCallback (space : Namespace) (expectation : Expectation) :
    Core.Closure.Executor.State → Except ModuleFailure CallObservation × Heap
  | .finished heap result =>
    let inner := (result.map seededValue).mapError (callbackError (applyGlobalWrites space heap))
    (.ok ⟨expectation.deliver inner, expectation.caught? inner⟩, heap)
  | .faulted heap _ fault => (.error (.callbackFault fault), heap)
  | .running heap .. | .delivering heap .. | .receiving heap .. =>
    (.error .callbackFuelExhausted, heap)

structure CallContext where
  table : CodeTable
  heap : Heap
  fuel : Nat
  published : List Function := []
  escaped : List Function := []
  /-- The frame-owned builtins object used by explicit-globals exec. -/
  frameBuiltins : Option Core.Module.Dictionary.Object := none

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

def invokeCallback (space : Namespace) (context : CallContext)
    (expectation : Expectation) (closure : Function) : Except ModuleFailure CallObservation × Heap :=
  let invocation := callbackInvocation space context.heap closure
  observeCallback space expectation (invocation.runPrefix context.table context.fuel).2.state

def invokeIterator (heap : Heap) (native : Core.Closure.NativeCallable)
    (arguments : List Value) : CallObservation × Heap :=
  match arguments.mapM ordinaryValue? with
  | none => (⟨.error .unsupported, none⟩, heap)
  | some values =>
    match Core.Closure.Executor.invokeImmediate .ordinary heap values native with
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
    (frameBuiltins : Option Core.Module.Dictionary.Object := none) : CallObservation × Heap :=
  match callee, arguments with
  | .builtin (.iterator operation), values => invokeIterator heap (.stockIterator operation) values
  | .boundIteratorNext receiver, values => invokeIterator heap (.boundIteratorNext receiver) values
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
    (⟨observeNativeValue (Core.Closure.Executor.invokeStockRange heap ordinaryValue? values), none⟩, heap)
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

def invokeCall (space : Namespace) (context : CallContext) (callee : Value) (arguments : List Value) :
    Except ModuleFailure CallObservation × Heap :=
  match Core.Module.SeededCall.Request.decode callee arguments with
  | .expect expectation (.function closure) [] _ =>
    if context.acceptsPublishedCall closure then invokeCallback space context expectation closure
    else (.ok ⟨.error .unsupported, none⟩, context.heap)
  | _ => let (result, heap) := invokeDescriptor context.heap callee arguments context.frameBuiltins; (.ok result, heap)

/-- Only a finished invocation issues a receipt. Faults and live prefixes
carry the exact heap reached by ordinary execution. -/
def observeDirectCall (space : Namespace) :
    Core.Closure.Executor.State → Except ModuleFailure CallObservation × Heap
  | .finished heap result =>
    (.ok ⟨(result.map seededValue).mapError (callbackError (applyGlobalWrites space heap)), none⟩, heap)
  | .faulted heap _ fault => (.error (.directCallFault fault), heap)
  | .running heap .. | .delivering heap .. | .receiving heap .. =>
    (.error .directCallFuelExhausted, heap)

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
  | .finished heap (.ok (.functionTuple ..))
  | .finished heap (.ok (.localModule _)) | .finished heap (.ok (.bytes _))
  | .finished heap (.ok (.text _)) | .finished heap (.ok (.tuple _)) | .finished heap (.ok (.tupleObject _))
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
  | .finished heap (.ok (.boundDictionary ..)) | .finished heap (.ok (.assertRaisesHelper _))
  | .finished heap (.ok .stockStrClass) | .finished heap (.ok .stockBoolClass) | .finished heap (.ok .assertInHelper)
  | .finished heap (.ok .assertNotInHelper)
  | .finished heap (.ok (.boundMethod _)) =>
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

/-- Dispatch an already resolved flat call. Factory binding uses the current
run's recorded descriptors and the bounded fixed integer argument profile. -/
def invokeFlatCall (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (callee : Value) (arguments : List Value) :
    Except ModuleFailure CallObservation × Heap :=
  match destination, callee, arguments with
  | .discard, .function closure, [] =>
    if context.acceptsPublishedCall closure then
      let invocation := callbackInvocation space context.heap closure
      observeDirectCall space (invocation.runPrefix context.table context.fuel).2.state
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
    | none => invokePublishedFloat space context closure values
  | _, .linkedClass definition, values => invokeOrdinaryValue space context (.linkedClass definition) values
  | _, .linkedInstance instanceValue, values => invokeLinkedInstance space context instanceValue values
  | _, .boundMethod method, values => invokeOrdinaryValue space context (.boundMethod method) values
  | _, .function closure, [.float64 value] => invokePublishedFloat space context closure [.float64 value]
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

def acceptObservation (destination : Core.Module.Functions.Destination)
    (name : String) (observed : CallObservation) (heap : Heap := .empty) : Effect :=
  ⟨(observed.result.bind fun value => acceptCall destination value heap).mapError ModuleFailure.ofCall, [⟨name, observed⟩], none⟩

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
  | .setAlgebra .. | .setDisplay _ | .flatListDisplay _ | .dictionaryDisplay _ | .dictionaryNot _ | .callDictionary .. | .callIndex .. =>
    (.error .unsupported, [])
  | .argumentTuple items => (observeArgumentTuple space items, [])
  | .updateSequence value => (observeUpdateSequence space value, [])
  | .dictionaryMembership negated key receiver => (evalDictionaryMembership space .empty negated key receiver, [])
  | .dictionaryGet test =>
    let event := observeDictionaryGet space .empty test
    (event.observation.result, [event])
  | .scalar operand => ((lowerCallOperand operand).eval space #v[], [])
  | .attribute _ | .attributeCall .. | .callAttribute .. => (.error .unsupported, [])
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
  | .function closure, [.float64 value] => invokePublishedFloat space context closure [.float64 value]
  | .linkedClass definition, _ => invokeOrdinaryValue space context (.linkedClass definition) values
  | .linkedInstance instanceValue, _ => invokeLinkedInstance space context instanceValue values
  | .boundMethod method, _ => invokeOrdinaryValue space context (.boundMethod method) values
  | _, _ => let (result, heap) := invokeDescriptor context.heap callee values context.frameBuiltins; (.ok result, heap)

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

def observeArgumentIn (space : Namespace) (context : CallContext) (argument : Argument)
    (allowEscaped : Bool := false) : Except ModuleFailure Value × List CallEvent × Heap :=
  match argument with
  | .scalar operand =>
    (((lowerCallOperand operand).eval space #v[]).mapError .ofCall, [], context.heap)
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
  | .call name arguments => observeNamedArgument space context allowEscaped name arguments
  | .callIndex name argument index =>
    let (result, calls, reached) := observeNamedArgument space context allowEscaped name [argument]
    let checked : Except ModuleFailure Value := do
      let value ← result
      let some receiver := ordinaryValue? value | throw .unsupported
      (readIndexIn (applyGlobalWrites space reached) reached receiver index).mapError .ofCall
    (checked, calls, reached)

def observeCallAssertionIn (space : Namespace) (context : CallContext)
    (plan : CallAssertionPlan) : Effect × Heap :=
  let (result, calls, heap) := observeArgumentIn space context plan.call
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
      | .ok lhs, .dictionaryEqual operand =>
        let (right, events, reached) := observeArgumentIn (applyGlobalWrites space heap) { context with heap } operand
        let compared := right.bind (equal (Core.Closure.Executor.compareDictionaryValues reached) lhs)
        (compared, calls ++ events, reached)
      | .ok value, .andBoolean right => (.ok (if right then value else .bool false), calls, heap)
  let (test, receipts, reached) := observation
  let checked := test.bind fun value => (assertTruthAs true value reached).mapError ModuleFailure.ofCall
  (⟨checked.map (fun _ => none), receipts, none⟩, reached)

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

def observeUnpack (space : Namespace) (context : CallContext) (plan : SequenceUnpack Argument) :
    Effect × Heap :=
  let (observed, calls, reached) := observeArgumentIn space context plan.source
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

/-- Use the existing reached argument observations and retain their receipts
before applying the same native mutation as ordinary execution. -/
def observeItemMutation (space : Namespace) (context : CallContext) (operation : ItemMutation Argument) :
    Effect × Heap :=
  let prepare (argument : Argument) : EStateM ModuleFailure (Heap × List CallEvent) Value :=
    fun (heap, calls) =>
      let (result, events, reached) := observeArgumentIn (applyGlobalWrites space heap) { context with heap } argument
      match result with
      | .ok value => .ok value (reached, calls ++ events)
      | .error error => .error error (reached, calls ++ events)
  match operation.mapM prepare (context.heap, []) with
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
  | _, _ => let (result, heap) := invokeDescriptor context.heap callee values context.frameBuiltins; (.ok result, heap)

/-- The callee and any earlier argument values have already been resolved.
Later arguments retain the closure heap reached by the existing executor. -/
def observeRemainingCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (callee : Value)
    (initial : List Value) (arguments : List Argument) : Effect × Heap :=
  let (values, calls, heap) := observeArgumentsIn space context arguments (allowsEscapedArgument destination callee)
  match values with
  | .error error => (⟨.error error, calls, none⟩, heap)
  | .ok values =>
    match invokeNestedTarget (applyGlobalWrites space heap) { context with heap } callee (initial ++ values) with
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

/-- Settle the factory once, then use the returned value as the saved outer callee. -/
def observeChainedCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (factory : String)
    (inputs : List Core.Module.Functions.Operand) (arguments : List Argument) : Effect × Heap :=
  let observed :=
    match Core.Module.SeededCall.resolveCall space #v[] (.global factory) (inputs.map lowerCallOperand) with
    | .error error => (.ok ⟨.error error, none⟩, context.heap)
    | .ok (.function closure, values) => invokePublishedArgument space context closure values
    | .ok (callee, values) => invokeNestedTarget space context callee values
  match argumentObservation factory observed with
  | (.error error, calls, heap) => (⟨.error error, calls, none⟩, heap)
  | (.ok callee, calls, heap) =>
    let (effect, reached) := observeRemainingCallIn (applyGlobalWrites space heap) { context with heap } destination (factory ++ "()")
      callee [] arguments
    ({ effect with calls := calls ++ effect.calls }, reached)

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
  | some (.tupleObject _) | some (.exceptionInstance _) | some (.dictionary _) | some (.dictionaryData _) | some (.namespaceDictionaryData _) | some (.linkedInstanceData ..)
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
    | .tupleObject _ | .exceptionInstance _ | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObject _ =>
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
  (space.lookupGlobal "tuple").map fun
    | .builtin .tuple => .stockTuple
    | .none => .noneValue
    | .localModule _ | .int _ | .bool _ | .float64 _ | .text _ | .bytes _ | .returnedTuple _ | .functionTuple .. | .listObject _ | .flatList _ | .nestedListData ..
    | .tupleObject _ | .exceptionInstance _ | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObject _ | .linkedInstance _
    | .tupleIterator _ | .listIterator _ | .tupleIteratorData _ | .listIteratorData _ | .exceptionTypeTuple _ | .updateSequence _ | .dictionaryView _ | .dictionaryViewData .. | .stockSet _ | .stockSetData _ => .nonCallable
    | .exceptionClass _ | .helper _ | .builtin _ | .function _ | .boundMethod _ | .boundIteratorNext _ | .boundDictionary .. | .stockObjectClass | .stockTypeClass | .linkedClass _ => .outsideProfile

def tupleLookup (space : Namespace) : TupleChain.Lookup :=
  ⟨fun _ => tupleBinding space, fun name =>
    (space.lookupGlobal name).map fun value =>
      (ordinaryValue? value).elim .outsideProfile TupleChain.Compared.ofClosure⟩

def observeTupleFromListDisplay (space : Namespace) (heap : Heap) (lists : ListHeap)
    (contents : List Core.Module.Value) : (CallObservation × Heap) × ListHeap :=
  let (result, reachedLists) := Core.Module.TupleDispatch.constructFromListDisplay lists (tupleBinding space) contents
  match result with
  | .ok snapshot =>
    let (value, reached) := heap.materializeFreshTuple (snapshot.map .scalar)
    ((⟨.ok (seededValue value), none⟩, reached), reachedLists)
  | .error error =>
    let failure := (TupleChain.runtimeError? error).elim Failure.unsupported (Failure.raised ∘ .runtime)
    ((⟨.error failure, none⟩, heap), reachedLists)

def observeTupleFromListDisplayCall (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (contents : List Core.Module.Value)
    (outer : Option (String × List Argument)) (lists : ListHeap) : (Effect × Heap) × ListHeap :=
  match outer with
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

def observeTupleIdentityCall (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (test : TupleIdentity.Test) : Effect × Heap :=
  let read name := (Core.Module.SeededCall.Operand.global name).eval space #v[]
  let checked : Except Failure (Value × Bool) := do
    let callee ← read name
    let answer ← test.evaluate context.heap (fun name => (read name).map ordinaryValue?) .unsupported
    return (callee, answer)
  match checked with
  | .error error => (⟨.error (.ofCall error), [], none⟩, context.heap)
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

def exceptionalStep {scope : Scope} (heap : Heap) (space : Namespace) : ExceptionalTry.Step scope → Except ModuleFailure Namespace
  | .scalar action => scalarStep space action heap
  | .raiseName operand => .error ((operand.checkedError space.lookupGlobal raiseValue).elim .unsupported (.raised ∘ .runtime))
  | .raiseCall call =>
    .error ((call.error space.lookupGlobal raiseValue raiseText?).elim .unsupported (.raised ∘ .runtime))
  | .raiseInactive => .error (.raised (.runtime .noActiveException))

def handlerClass : Value → ExceptionalTry.HandlerClass
  | .exceptionClass kind => .stock kind
  | .returnedTuple _ | .functionTuple .. | .tupleObject _ => .outsideProfile
  | _ => .invalid

def matchHandler (space : Namespace) (error : ModuleFailure) (name : String) : Except ModuleFailure Bool :=
  match error with
  | .raised raised =>
    (ExceptionalTry.matchClass space.lookupGlobal handlerClass raised.classify name).mapError
      (fun failure => failure.elim .unsupported (.raised ∘ .runtime))
  | _ => .error .unsupported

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

def observeFlatCallIn (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String)
    (arguments : List Core.Module.Functions.Operand) : Effect × Heap :=
  match Core.Module.SeededCall.resolveCall space #v[] (.global name) (arguments.map lowerCallOperand) with
  | .error error => (acceptObservation destination name ⟨.error error, none⟩, context.heap)
  | .ok (callee, values) =>
    let (observed, heap) := invokeFlatCall space context destination callee values
    match observed with
    | .ok result => (acceptObservation destination name result heap, heap)
    | .error error => (⟨.error error, [], none⟩, heap)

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

def observeNativeModuleBody (space : Namespace) (context : CallContext)
    (body : Core.Closure.Executor.Body ⟨1, 0, 0⟩) : Effect × Heap :=
  let invocation := prepareNativeModuleBody (callbackSession space context.heap) body
  let (observed, reached) := observeDirectCall space (invocation.runPrefix context.table context.fuel).2.state
  let completion := observed.bind fun receipt => receipt.result.mapError .ofCall
  (⟨completion.map (fun _ => none), [], none⟩, reached)

abbrev observeLocalImport := observeNativeModuleBody

def observeModuleEvaluation (space : Namespace) (heap : Heap) (action : ModuleEvaluation) :
    Effect × Heap :=
  let globals name := (space.lookupGlobal name).bind ordinaryValue?
  let frame : Core.Closure.Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  match action.operand.prepareIn globals heap frame with
  | .ok value reached =>
    (⟨(acceptCall action.destination (seededValue value) reached).mapError .ofCall, [], none⟩, reached)
  | .error (.defined error) reached => (⟨.error (.ofCall (callbackError space error)), [], none⟩, reached)
  | .error _ reached => (⟨.error .unsupported, [], none⟩, reached)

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

def tryCallStep {scope : Scope} (space : Namespace) (context : CallContext)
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
    let (item, reached) := observeModuleEvaluation current before.heap action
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
  | .flat destination name arguments =>
    let (item, heap) := observeFlatCallIn current context destination name arguments
    settleTryCall before current true item heap
  | .nested destination name arguments =>
    let (item, heap) := observeNestedCallIn current context destination name arguments
    settleTryCall before current false item heap

def runTryPlan {scope : Scope} (space : Namespace)
    (step : Bool → Option ModuleFailure → TryReached → TryStep scope → ExceptionalTry.Outcome TryReached ModuleFailure)
    (inherited : Option ModuleFailure) (initial : TryReached)
    (plan : ExceptionalTry.Plan (TryStep scope)) : ExceptionalTry.Outcome TryReached ModuleFailure :=
  let operations : ExceptionalTry.HandlerOperations TryReached ModuleFailure :=
    { testClass := fun before => matchHandler (before.namespaceIn space)
      bindCaught := fun before name pending =>
        (bindCaught (before.namespaceIn space) name pending).map
          (fun reached => { before with globals := reached.moduleGlobals })
      unbind := fun before name =>
        { before with globals := ((before.namespaceIn space).unbindGlobal name).moduleGlobals } }
  let body := ExceptionalTry.runReachedSuite (step true inherited) initial plan.body
  let suite active := ExceptionalTry.runReachedSuite (step false (active.orElse fun _ => inherited))
  let pending := ExceptionalTry.afterBodyWith suite ModuleFailure.isPythonError operations body plan.handlers plan.otherwise
  let active := match pending.completion with
    | .ok () => none
    | .error failure => some failure
  ExceptionalTry.runCleanup (suite active) ModuleFailure.isPythonError pending plan.cleanup

def runTryCalls {scope : Scope} (space : Namespace) (context : CallContext)
    (plan : ExceptionalTry.Plan (TryStep scope)) : ExceptionalTry.Outcome TryReached ModuleFailure :=
  let step := tryCallStep space context
  let leaf := runTryPlan space (step (fun before _ _ => ⟨before, .error .unsupported⟩))
  runTryPlan space (step (fun before active nested => leaf active before nested)) none
    ⟨space.moduleGlobals, context.heap, context.escaped, []⟩ plan

def effect {scope : Scope} (space : Namespace) (context : CallContext) (instruction : Instruction scope)
    (lists : ListHeap := .empty) : Effect × Heap :=
  match instruction with
  | .localImport body | .classBody body => finishGlobalWrites space (observeNativeModuleBody space context body)
  | .scalar action => (⟨scalarBinding space context.heap action, [], none⟩, context.heap)
  | .exceptionalTry plan =>
    let outcome := runExceptionalTry space plan context.heap
    (⟨outcome.completion.map (fun _ => none), [], some outcome.reached.moduleGlobals⟩, context.heap)
  | .tryCalls plan =>
    let outcome := runTryCalls space context plan
    (⟨outcome.completion.map (fun _ => none), outcome.reached.calls, some outcome.reached.globals⟩,
      outcome.reached.heap)
  | .bindText name value => (⟨.ok (some (name, .text value)), [], none⟩, context.heap)
  | .bindDictionary name display =>
    let (object, heap) := context.heap.materializeDictionary display
    (⟨.ok (some (name, .dictionary object)), [], none⟩, heap)
  | .bindComputedDictionary name items => observeComputedDictionary space context name items
  | .augAssign name op right trackTuple => observeAugmentedAssignment space context name op right trackTuple
  | .textAssertion plan => observeTextAssertion space context.heap plan
  | .sequenceUnpack plan => finishGlobalWrites space (observeUnpack space context plan)
  | .itemMutation operation => finishGlobalWrites space (observeItemMutation space context operation)
  | .evaluateList action => observeModuleEvaluation space context.heap action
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
  | .assertCall plan => finishGlobalWrites space (observeCallAssertionIn space context plan)
  | .assertIntegerBuiltin test => (assertIntegerBuiltin space test, context.heap)
  | .assertBoolIdentity test => (assertBoolIdentity space test, context.heap)
  | .assertListConstruction test => ((evaluateListConstruction space lists test).effect, context.heap)
  | .assertTupleChain test =>
    (⟨((checkTupleChain space test).map fun _ => none).mapError ModuleFailure.ofCall, [], none⟩, context.heap)
  | .textSliceGuard test =>
    (⟨((checkTextSliceGuard space test).map fun _ => none).mapError ModuleFailure.ofCall, [], none⟩, context.heap)
  | .assertVarNames receiver needle =>
    (⟨(checkVarNames space context.table receiver needle).map fun _ => none, [], none⟩, context.heap)
  | .publish name function =>
    let resolved := Core.Closure.Dispatch.resolve context.table function.ref
    (⟨(resolved.map fun _ => some (name, .function function.closure)).mapError .publicationFault, [], none⟩, context.heap)
  | .call destination name arguments => finishGlobalWrites space (observeFlatCallIn space context destination name arguments)
  | .callTupleIdentity destination name test => finishGlobalWrites space (observeTupleIdentityCall space context destination name test)
  | .callTupleFromListDisplay destination contents outer =>
    (observeTupleFromListDisplayCall space context destination contents outer lists).1
  | .callListDisplay destination name display =>
    (observeListDisplayCall space context destination name display lists).1
  | .adjacentKeywordDiscard name value =>
    finishGlobalWrites space <| match invokeAdjacentKeywordDiscard space context name value with
    | (.ok observed, heap) => (acceptObservation .discard name observed, heap)
    | (.error error, heap) => (⟨.error error, [], none⟩, heap)
  | .nestedCall destination name arguments => finishGlobalWrites space (observeNestedCallIn space context destination name arguments)
  | .chainedCall destination factory inputs arguments =>
    finishGlobalWrites space (observeChainedCallIn space context destination factory inputs arguments)
  | .bindSetAlgebra name op left right =>
    let (result, calls, heap) := observeSetAlgebra space context op left right
    finishGlobalWrites space (⟨result.map (fun value => some (name, value)), calls, none⟩, heap)
  | .bindAttribute name read =>
    let (result, heap) := resolveAttribute space context.heap read
    (⟨result.map (fun value => some (name, value)), [], none⟩, heap)
  | .attributeCall destination read arguments =>
    match resolveAttribute space context.heap read with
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

/-- Settle reached effects before choosing whether to continue.
A compound instruction can carry several completed writes through a failure. -/
def runInstructionsIn {scope : Scope} (space : Namespace) (context : CallContext)
    (instructions : List (Instruction scope)) (lists : ListHeap := .empty) : Observation :=
  match instructions with
  | [] => ⟨space, .ok (), [], context.heap, lists⟩
  | .tryCalls plan :: rest =>
    let outcome := runTryCalls space context plan
    let reached := outcome.reached
    let residual := reached.namespaceIn space
    match outcome.completion with
    | .error error => ⟨residual, .error error, reached.calls, reached.heap, lists⟩
    | .ok () =>
      let tail := runInstructionsIn residual { context with heap := reached.heap, escaped := reached.escaped } rest lists
      { tail with calls := reached.calls ++ tail.calls }
  | instruction :: rest =>
    let ((item, heap), updatedLists) := effectWithLists space context instruction lists
    let reached := item.reachedNamespace space
    match item.binding with
    | .error error => ⟨reached, .error error, item.calls, heap, updatedLists⟩
    | .ok binding =>
      let updated := applyBinding reached binding
      let published := match instruction with
        | .publish _ function => function.closure :: context.published
        | _ => context.published
      let escaped := match instruction, binding with
        | .call (.bindGlobal _) _ _, some (_, .function closure) => closure :: context.escaped
        | .call (.bindGlobal _) _ _, some (_, .functionTuple first tail) => first :: (tail ++ context.escaped)
        | .sequenceUnpack _, _ => item.returnedFunctions ++ context.escaped
        | _, _ => context.escaped
      let tail := runInstructionsIn updated { context with heap, published, escaped } rest updatedLists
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
